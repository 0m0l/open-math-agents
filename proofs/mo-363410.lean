import OMAStatements.S_mo_363410
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.Compactness.Lindelof

-- Adapted from the Apache-2.0 open batch PR #192093 by xor2k.

open MeasureTheory Filter Topology Set Metric
open scoped BigOperators Matrix ENNReal Convolution

noncomputable section

namespace OMA.P_mo_363410

open OMA.S_mo_363410

private abbrev X := Fin 2 → ℝ
private abbrev G := X → Matrix (Fin 2) (Fin 2) ℝ
private abbrev Y (K : ℕ) := Fin K → ℝ
private abbrev TargetField (K : ℕ) := (Fin K → ℝ) → Matrix (Fin K) (Fin K) ℝ

private theorem metricDet_pos {Ω : Set X} {g : G}
    (hg : IsSmoothRiemannianMetricOn Ω g) {x : X} (hx : x ∈ Ω) :
    0 < g x 0 0 ∧ 0 < metricDet g x := by
  have ha := hg.2.2 x hx ![1, 0] (by
    intro h
    have := congrFun h 0
    norm_num at this)
  simp [Fin.sum_univ_two] at ha
  refine ⟨ha, ?_⟩
  have hb := hg.2.2 x hx ![-g x 0 1, g x 0 0] (by
    intro h
    have := congrFun h 1
    exact ha.ne' (by simpa using this))
  have hs := hg.2.1 x hx 1 0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hs] at hb
  unfold metricDet
  rw [hs]
  by_contra! h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h]

private def orthoFrame (g : G) (x : X) (a : Fin 2) : X :=
  ![orthoBasis0 g x, orthoBasis1 g x] a

private theorem mapOrtho_sum {K : ℕ} (g : G) (x : X) (L : Fin 2 → Y K) (a : Fin 2) :
    mapOrtho g x L a = ∑ i, orthoFrame g x a i • L i := by
  fin_cases a <;> ext k <;> simp [Fin.sum_univ_two, orthoFrame, mapOrtho]

private theorem tangent_frame {K : ℕ} (g : G) (x : X) (P : Matrix (Fin K) (Fin K) ℝ)
    (L : Fin 2 → Y K) (h : ∀ i, P *ᵥ L i = L i) (a : Fin 2) :
    P *ᵥ mapOrtho g x L a = mapOrtho g x L a := by
  rw [mapOrtho_sum, Fin.sum_univ_two, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, h, h]

/-- For tangent columns, the rotation preserves length and the defect is half the squared
norm of the Cauchy–Riemann residual. -/
private theorem defect_identity {K : ℕ} (g : G) (J : TargetField K) (P : TargetField K) (x : X)
    (y : Y K) (L : Fin 2 → Y K)
    (hJt : (J y)ᵀ = -J y) (hJ2 : J y * J y = -P y)
    (hP : ∀ i, P y *ᵥ L i = L i) :
    distSqCO2 g J x y L =
      (1 / 2 : ℝ) * ∑ k, (mapOrtho g x L 1 k - (J y *ᵥ mapOrtho g x L 0) k) ^ 2 := by
  let u := mapOrtho g x L 0
  let v := mapOrtho g x L 1
  have hnorm : (J y *ᵥ u) ⬝ᵥ (J y *ᵥ u) = u ⬝ᵥ u := by
    calc
      _ = ((J y)ᵀ *ᵥ (J y *ᵥ u)) ⬝ᵥ u := by
        rw [dotProduct_comm ((J y)ᵀ *ᵥ (J y *ᵥ u)) u,
          Matrix.dotProduct_transpose_mulVec]
      _ = _ := by
        rw [Matrix.mulVec_mulVec, hJt, Matrix.neg_mul, hJ2, neg_neg, tangent_frame g x _ L hP]
  simp only [dotProduct, ← sq] at hnorm
  unfold distSqCO2 hsNormSq jacMap
  change _ * ((∑ k, u k ^ 2) + (∑ k, v k ^ 2) -
    2 * ∑ k, (J y *ᵥ u) k * v k) = _ * ∑ k, (v k - (J y *ᵥ u) k) ^ 2
  simp_rw [sub_sq, mul_assoc (2 : ℝ), mul_comm (v _) (_ : ℝ), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm]
  ring

private theorem in_cone {K : ℕ} (g : G) (P J : TargetField K) (x : X) (y : Y K)
    (L : Fin 2 → Y K) (hP : ∀ i, P y *ᵥ L i = L i)
    (hw : ∃ w : Y K, P y *ᵥ w = w ∧ ∑ k, w k ^ 2 = 1)
    (h : mapOrtho g x L 1 = J y *ᵥ mapOrtho g x L 0) :
    IsInCO2 g P J x y L := by
  refine ⟨hP, ?_⟩
  let u := mapOrtho g x L 0
  have hu : P y *ᵥ u = u := tangent_frame g x _ L hP 0
  by_cases h0 : u = 0
  · obtain ⟨w, hw₁, hw₂⟩ := hw
    exact ⟨0, w, le_rfl, hw₁, hw₂, by simpa using h0, by rw [h]; change J y *ᵥ u = 0 • (J y *ᵥ w); simp [h0]⟩
  · let r := Real.sqrt (∑ k, u k ^ 2)
    have hr : 0 < r := by
      apply Real.sqrt_pos_of_pos
      obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
        by_contra! h
        exact h0 (funext h)
      exact (sq_pos_of_ne_zero hk).trans_le
        (Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ k))
    have hr₂ : r ^ 2 = ∑ k, u k ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (u k))
    let w := r⁻¹ • u
    have huw : u = r • w := by simp [w, smul_smul, hr.ne']
    refine ⟨r, w, hr.le, by rw [Matrix.mulVec_smul, hu], ?_, huw, ?_⟩
    · simp only [w, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hr₂, inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ hr.ne')
    · rw [h, ← Matrix.mulVec_smul, ← huw]

section WeakPairings

open scoped InnerProductSpace

variable {μ : Measure X}

private theorem pairing_eq_inner {u v : X → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, u x * v x ∂μ) = ⟪hu.toLp u, hv.toLp v⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply]
  simp [mul_comm]

private theorem weak_bound {u : ℕ → X → ℝ} {u₀ : X → ℝ}
    (hu : ∀ n, MemLp (u n) 2 μ)
    (hw : ∀ ψ, MemLp ψ 2 μ → Tendsto (fun n => ∫ x, u n x * ψ x ∂μ) atTop
      (𝓝 (∫ x, u₀ x * ψ x ∂μ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖(hu n).toLp (u n)‖ ≤ C := by
  let F : ℕ → Lp ℝ 2 μ →L[ℝ] ℝ := fun n => innerSL ℝ ((hu n).toLp (u n))
  have hF (v : Lp ℝ 2 μ) :
      Tendsto (fun n => ‖F n v‖) atTop (𝓝 ‖∫ x, u₀ x * v x ∂μ‖) := by
    apply Tendsto.norm
    refine (hw v (Lp.memLp v)).congr fun n => ?_
    rw [pairing_eq_inner (hu n) (Lp.memLp v), Lp.toLp_coeFn]
    rfl
  obtain ⟨C, hC⟩ := banach_steinhaus (g := F) (fun v => by
    obtain ⟨C, hC⟩ := (hF v).bddAbove_range
    exact ⟨C, fun n => hC (mem_range_self n)⟩)
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun n => by simpa [F, innerSL_apply_norm] using hC n⟩

private theorem mul_memLp {p : ℝ≥0∞} {a u : X → ℝ} (hu : MemLp u p μ)
    (ha : AEStronglyMeasurable a μ) {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) :
    MemLp (fun x => a x * u x) p μ := by
  apply hu.of_le_mul (ha.mul hu.1)
  filter_upwards [hb] with x hx using
    (norm_mul (a x) (u x)).le.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private theorem weak_restrict {Ω B : Set X} (hB : MeasurableSet B) (hsub : B ⊆ Ω)
    {u : ℕ → X → ℝ} {u₀ : X → ℝ} (h : WeaklyConvergesL2On Ω u u₀) :
    WeaklyConvergesL2On B u u₀ := by
  have hm := Measure.restrict_mono hsub (le_refl (volume : Measure X))
  refine ⟨fun n => (h.1 n).mono_measure hm, h.2.1.mono_measure hm, fun ψ hψ => ?_⟩
  have hi : MemLp (B.indicator ψ) 2 (volume.restrict Ω) := by
    rw [memLp_indicator_iff_restrict hB, Measure.restrict_restrict hB, inter_eq_left.mpr hsub]
    exact hψ
  have he (v : X → ℝ) :
      (∫ x in Ω, v x * B.indicator ψ x ∂volume) = ∫ x in B, v x * ψ x ∂volume := by
    simp_rw [← Set.indicator_mul_right, integral_indicator hB, Measure.restrict_restrict hB,
      inter_eq_left.mpr hsub]
  simpa only [he] using h.2.2 _ hi

/-- Uniformly bounded coefficients that converge almost everywhere can multiply a weakly
convergent sequence in L². -/
private theorem weak_mul {B : Set X} {u : ℕ → X → ℝ} {u₀ : X → ℝ}
    (hu : WeaklyConvergesL2On B u u₀)
    {a : ℕ → X → ℝ} {a₀ : X → ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) (volume.restrict B))
    (ha₀ : AEStronglyMeasurable a₀ (volume.restrict B))
    (hb : ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ᵐ x ∂(volume.restrict B), ‖a n x‖ ≤ C) ∧
      ∀ᵐ x ∂(volume.restrict B), ‖a₀ x‖ ≤ C)
    (hc : ∀ᵐ x ∂(volume.restrict B), Tendsto (fun n => a n x) atTop (𝓝 (a₀ x))) :
    WeaklyConvergesL2On B (fun n x => a n x * u n x) (fun x => a₀ x * u₀ x) := by
  obtain ⟨C, hC, hCa, hCa₀⟩ := hb
  obtain ⟨D, hD, hDu⟩ := weak_bound hu.1 hu.2.2
  refine ⟨fun n => mul_memLp (hu.1 n) (ha n) (hCa n),
    mul_memLp hu.2.1 ha₀ hCa₀, fun ψ hψ => ?_⟩
  let q := fun n x => (a n x - a₀ x) * ψ x
  have hq : ∀ n, MemLp (q n) 2 (volume.restrict B) := fun n =>
    (MemLp.sub (mul_memLp hψ (ha n) (hCa n)) (mul_memLp hψ ha₀ hCa₀)).ae_eq
      (Eventually.of_forall fun x => (sub_mul _ _ _).symm)
  have hqnorm : Tendsto (fun n => ‖(hq n).toLp (q n)‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => ∫ x in B, (q n x) ^ 2 ∂volume) atTop (𝓝 0) := by
      have hh := tendsto_integral_of_dominated_convergence
        (μ := volume.restrict B) (f := fun _ => 0)
        (fun x => (2 * C) ^ 2 * ψ x ^ 2)
        (fun n => show AEStronglyMeasurable (fun x => q n x ^ 2) _ from (hq n).1.pow 2) (hψ.integrable_sq.const_mul _)
        (fun n => ?_) ?_
      · simpa using hh
      · filter_upwards [hCa n, hCa₀] with x hx hy
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), show q n x ^ 2 =
          (a n x - a₀ x) ^ 2 * ψ x ^ 2 by simp [q, mul_pow]]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hnorm := (norm_sub_le (a n x) (a₀ x)).trans (add_le_add hx hy)
        rw [← sq_abs (a n x - a₀ x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs, two_mul] using hnorm) _
      · filter_upwards [hc] with x hx
        have h := ((hx.sub (tendsto_const_nhds (x := a₀ x))).mul
          (tendsto_const_nhds (x := ψ x))).pow 2
        simpa [q] using h
    have hself (n : ℕ) :
        ‖(hq n).toLp (q n)‖ ^ 2 = ∫ x in B, q n x ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq, ← pairing_eq_inner (hq n) (hq n)]
      simp_rw [pow_two]
    have hn (n : ℕ) : Real.sqrt (∫ x in B, q n x ^ 2 ∂volume) =
        ‖(hq n).toLp (q n)‖ := by rw [← hself, Real.sqrt_sq_eq_abs, abs_norm]
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def, hn, Real.sqrt_zero] using ht
  have herr : Tendsto (fun n => ∫ x in B, u n x * q n x ∂volume) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => D * ‖(hq n).toLp (q n)‖)
    · exact Eventually.of_forall fun n => by
        rw [pairing_eq_inner (hu.1 n) (hq n)]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hDu n) (norm_nonneg _))
    · simpa using tendsto_const_nhds.mul hqnorm
  have hfixed := hu.2.2 _ (mul_memLp hψ ha₀ hCa₀)
  have he : (0 + ∫ x in B, u₀ x * (a₀ x * ψ x) ∂volume) =
      ∫ x in B, (a₀ x * u₀ x) * ψ x ∂volume := by
    rw [zero_add]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  rw [← he]
  refine (herr.add hfixed).congr fun n => ?_
  · rw [← integral_add
      (show Integrable (fun x => u n x * q n x) _ from (hu.1 n).integrable_mul (hq n))
      (show Integrable (fun x => u n x * (a₀ x * ψ x)) _ from
        (hu.1 n).integrable_mul (mul_memLp hψ ha₀ hCa₀))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [q]; ring

end WeakPairings

private theorem weak_add {B : Set X} {u v : ℕ → X → ℝ} {u₀ v₀ : X → ℝ}
    (hu : WeaklyConvergesL2On B u u₀) (hv : WeaklyConvergesL2On B v v₀) :
    WeaklyConvergesL2On B (fun n x => u n x + v n x) (fun x => u₀ x + v₀ x) := by
  refine ⟨fun n => (hu.1 n).add (hv.1 n), hu.2.1.add hv.2.1, fun ψ hp => ?_⟩
  have hInt (a b : X → ℝ) (ha : MemLp a 2 (volume.restrict B)) (hb : MemLp b 2 (volume.restrict B)) :
      (∫ x in B, (a x + b x) * ψ x ∂volume) =
        (∫ x in B, a x * ψ x ∂volume) + ∫ x in B, b x * ψ x ∂volume := by
    simp_rw [add_mul]
    exact integral_add (ha.integrable_mul hp) (hb.integrable_mul hp)
  simp_rw [hInt _ _ (hu.1 _) (hv.1 _)]
  rw [hInt _ _ hu.2.1 hv.2.1]
  exact (hu.2.2 ψ hp).add (hv.2.2 ψ hp)

private theorem weak_neg {B : Set X} {u : ℕ → X → ℝ} {u₀ : X → ℝ}
    (hu : WeaklyConvergesL2On B u u₀) :
    WeaklyConvergesL2On B (fun n x => -u n x) (fun x => -u₀ x) := by
  refine ⟨fun n => (hu.1 n).neg, hu.2.1.neg, fun ψ hp => ?_⟩
  simp_rw [neg_mul, integral_neg]
  exact (hu.2.2 ψ hp).neg

private theorem weak_sub {B : Set X} {u v : ℕ → X → ℝ} {u₀ v₀ : X → ℝ}
    (hu : WeaklyConvergesL2On B u u₀) (hv : WeaklyConvergesL2On B v v₀) :
    WeaklyConvergesL2On B (fun n x => u n x - v n x) (fun x => u₀ x - v₀ x) := by
  simpa only [sub_eq_add_neg] using weak_add hu (weak_neg hv)

private theorem weak_sum {ι : Type*} [Fintype ι] {B : Set X} {u : ι → ℕ → X → ℝ}
    {u₀ : ι → X → ℝ} (h : ∀ i, WeaklyConvergesL2On B (u i) (u₀ i)) :
    WeaklyConvergesL2On B (fun n x => ∑ i, u i n x) (fun x => ∑ i, u₀ i x) := by
  classical
  have H (s : Finset ι) :
      WeaklyConvergesL2On B (fun n x => ∑ i ∈ s, u i n x) (fun x => ∑ i ∈ s, u₀ i x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun n => by simp, by simp, fun ψ _ => by simp⟩
    | insert i s hi ih => simpa only [Finset.sum_insert hi] using weak_add (h i) ih
  exact H Finset.univ

private theorem weak_subseq {B : Set X} {u : ℕ → X → ℝ} {u₀ : X → ℝ}
    (h : WeaklyConvergesL2On B u u₀) {s : ℕ → ℕ} (hs : StrictMono s) :
    WeaklyConvergesL2On B (fun n => u (s n)) u₀ :=
  ⟨fun n => h.1 (s n), h.2.1, fun ψ hp => (h.2.2 ψ hp).comp hs.tendsto_atTop⟩

private theorem weak_vanish {B : Set X} {u : ℕ → X → ℝ} {u₀ : X → ℝ}
    (h : WeaklyConvergesL2On B u u₀)
    (hz : Tendsto (fun n => ∫ x in B, u n x ^ 2 ∂volume) atTop (𝓝 0)) :
    u₀ =ᵐ[volume.restrict B] 0 := by
  have hnorm (n : ℕ) :
      ‖(h.1 n).toLp (u n)‖ = Real.sqrt (∫ x in B, u n x ^ 2 ∂volume) := by
    rw [show (∫ x in B, u n x ^ 2 ∂volume) = ‖(h.1 n).toLp (u n)‖ ^ 2 by
      simp only [pow_two, pairing_eq_inner (h.1 n) (h.1 n), real_inner_self_eq_norm_sq],
      Real.sqrt_sq_eq_abs, abs_norm]
  have hlim : Tendsto (fun n => ‖(h.1 n).toLp (u n)‖) atTop (𝓝 0) := by
    simpa only [hnorm, Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hz
  have hψ := h.2.2 _ h.2.1
  have hzero : Tendsto (fun n => ∫ x in B, u n x * u₀ x ∂volume) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => ‖(h.1 n).toLp (u n)‖ * ‖h.2.1.toLp u₀‖)
    · exact Eventually.of_forall fun n => by
        rw [pairing_eq_inner (h.1 n) h.2.1]
        exact norm_inner_le_norm _ _
    · simpa using hlim.mul (tendsto_const_nhds (x := ‖h.2.1.toLp u₀‖))
  have hs : (∫ x in B, u₀ x ^ 2 ∂volume) = 0 := by
    simpa only [pow_two] using tendsto_nhds_unique hψ hzero
  have hsq := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (u₀ x))
    h.2.1.integrable_sq).mp hs
  filter_upwards [hsq] with x hx
  exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hx

private theorem weak_vanish_ae {B : Set X} {u : ℕ → X → ℝ} {u₀ : X → ℝ}
    (h : WeaklyConvergesL2On B u u₀) (hz : ∀ n, u n =ᵐ[volume.restrict B] 0) :
    u₀ =ᵐ[volume.restrict B] 0 := by
  apply weak_vanish h
  have he (n : ℕ) : (∫ x in B, u n x ^ 2 ∂volume) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz n] with x hx
    simp [hx]
  simp [he]

private theorem continuousOn_det {Ω : Set X} {g : G}
    (hg : IsSmoothRiemannianMetricOn Ω g) : ContinuousOn (metricDet g) Ω :=
  ((hg.1 0 0).continuousOn.mul (hg.1 1 1).continuousOn).sub
    ((hg.1 0 1).continuousOn.mul (hg.1 1 0).continuousOn)

private theorem continuousOn_frame {Ω : Set X} {g : G}
    (hg : IsSmoothRiemannianMetricOn Ω g) (a i : Fin 2) :
    ContinuousOn (fun x => orthoFrame g x a i) Ω := by
  have h0 := Real.continuous_sqrt.comp_continuousOn (hg.1 0 0).continuousOn
  have hd := Real.continuous_sqrt.comp_continuousOn (continuousOn_det hg)
  have hp := Real.continuous_sqrt.comp_continuousOn
    ((hg.1 0 0).continuousOn.mul (continuousOn_det hg))
  have hn x (hx : x ∈ Ω) := metricDet_pos hg hx
  fin_cases a <;> fin_cases i <;>
    simp only [orthoFrame, orthoBasis0, orthoBasis1]
  · exact continuousOn_const.div h0 fun x hx => (Real.sqrt_pos_of_pos (hn x hx).1).ne'
  · exact continuousOn_const
  · exact (hg.1 0 1).continuousOn.neg.div hp fun x hx =>
      (Real.sqrt_pos_of_pos (mul_pos (hn x hx).1 (hn x hx).2)).ne'
  · exact h0.div hd fun x hx => (Real.sqrt_pos_of_pos (hn x hx).2).ne'

section LocalCompactness

private abbrev conv (u κ : X → ℝ) : X → ℝ :=
  u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] κ

private def smallBump (r : ℝ) (hr : 0 < r) (n : ℕ) : ContDiffBump (0 : X) where
  rIn := (r / ((n : ℝ) + 1)) / 2
  rOut := r / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

private theorem smallBump_le {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (smallBump r hr n).rOut ≤ r :=
  div_le_self hr.le (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

private theorem smallBump_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (smallBump r hr n).rOut) atTop (𝓝 0) := by
  have ha := tendsto_natCast_atTop_atTop (R := ℝ)
  have hb : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ha
  have hi := tendsto_inv_atTop_zero.comp hb
  simpa [smallBump, div_eq_mul_inv, Function.comp_def] using
    (tendsto_const_nhds (x := r)).mul hi

private theorem approx_ae {u : X → ℝ} (hu : Integrable u) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂(volume : Measure X),
      Tendsto (fun n => conv u ((smallBump r hr n).normed volume) x) atTop (𝓝 (u x)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure X)) (K := 2) (smallBump_tendsto hr)
    (Eventually.of_forall fun n => by dsimp [smallBump]; linarith) hu.locallyIntegrable
  filter_upwards [h] with x hx
  refine hx.congr fun n => ?_
  rw [convolution_eq_swap]
  simp only [conv, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]

/-- A translated kernel supported inside the chart can be used as a test function for
the weak derivative. -/
private theorem deriv_conv_at {Ω D : Set X} (hΩ : IsOpen Ω) (hD : IsCompact D) (hDΩ : D ⊆ Ω)
    {u : X → ℝ} {v : Fin 2 → X → ℝ} (hw : ∀ i, IsWeakDerivOn Ω u i (v i))
    (hu : Integrable (D.indicator u))
    {κ : X → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hc : HasCompactSupport κ)
    (x : X) (hsub : tsupport (fun y => κ (x - y)) ⊆ D) (b : X) :
    fderiv ℝ (conv (D.indicator u) κ) x b =
      ∑ i, b i * conv (D.indicator (v i)) κ x := by
  let φ : X → ℝ := fun y => κ (x - y)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hκ.comp (by fun_prop)
  have hφc : HasCompactSupport φ := by
    exact hD.of_isClosed_subset isClosed_closure hsub
  have hker (i : Fin 2) (y : X) :
      fderiv ℝ φ y (Pi.single i 1) = -fderiv ℝ κ (x - y) (Pi.single i 1) := by
    have hh := ((hκ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    simpa [φ, Function.comp_def, Pi.sub_apply] using congrArg (fun L : X →L[ℝ] ℝ => L (Pi.single i 1)) hh.fderiv
  have hzero (y : X) (hy : y ∉ D) : φ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hsub h))
  have hzder (y : X) (hy : y ∉ D) : fderiv ℝ φ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hsub (tsupport_fderiv_subset ℝ h)))
  have hext (w a : X → ℝ) (ha : ∀ y, y ∉ D → a y = 0) :
      (∫ y, D.indicator w y * a y) = ∫ y in Ω, w y * a y := by
    have hpt : (fun y => D.indicator w y * a y) = Ω.indicator (fun y => w y * a y) := by
      funext y
      by_cases hy : y ∈ D
      · simp [hy, hDΩ hy]
      · by_cases h : y ∈ Ω <;> simp [hy, h, ha y hy]
    rw [hpt]
    exact integral_indicator hΩ.measurableSet
  have hb : b = ∑ i, b i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hfd := (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hu.locallyIntegrable (hκ.of_le (by simp)) x).fderiv
  have hcomp (i : Fin 2) :
      fderiv ℝ (conv (D.indicator u) κ) x (Pi.single i 1) =
        conv (D.indicator (v i)) κ x := by
    rw [hfd, convolution_def, ContinuousLinearMap.integral_apply]
    · change (∫ y, D.indicator u y * fderiv ℝ κ (x - y) (Pi.single i 1)) =
        ∫ y, D.indicator (v i) y * φ y
      have hker' (y : X) : fderiv ℝ κ (x - y) (Pi.single i 1) =
          -fderiv ℝ φ y (Pi.single i 1) := by rw [hker, neg_neg]
      simp_rw [hker', mul_neg, integral_neg]
      rw [hext u (fun y => fderiv ℝ φ y (Pi.single i 1))
        (fun y hy => by rw [hzder y hy, zero_apply]),
        (hw i).2.2 φ hφ hφc (hsub.trans hDΩ), neg_neg, hext _ _ hzero]
    · exact (hc.fderiv ℝ).convolutionExists_right _ hu.locallyIntegrable
        ((hκ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))).continuous_fderiv
          one_ne_zero) x
  conv_lhs => rw [hb]
  simp only [map_sum, map_smul, smul_eq_mul, hcomp]

/-- Integrating the derivatives of the mollifications along a segment gives an L¹ translation
estimate, which passes to the limit by Fatou’s lemma. -/
private theorem translate_bound {Ω : Set X} (hΩ : IsOpen Ω) {c : X} {r : ℝ} (hr : 0 < r)
    (hDΩ : closedBall c (3 * r) ⊆ Ω)
    {u : X → ℝ} {v : Fin 2 → X → ℝ} (hw : ∀ i, IsWeakDerivOn Ω u i (v i))
    (hu : Integrable ((closedBall c (3 * r)).indicator u))
    (hv : ∀ i, Integrable ((closedBall c (3 * r)).indicator (v i)))
    {b : X} (hb : ‖b‖ ≤ r) :
    (∫⁻ x in ball c r, ‖(closedBall c (3 * r)).indicator u (x + b) -
      (closedBall c (3 * r)).indicator u x‖ₑ) ≤
      ‖b‖ₑ * ∑ i, ∫⁻ x, ‖(closedBall c (3 * r)).indicator (v i) x‖ₑ := by
  let D := closedBall c (3 * r)
  let U := D.indicator u
  let V := fun i => D.indicator (v i)
  let κ := fun n => (smallBump r hr n).normed (volume : Measure X)
  let S := fun n => conv U (κ n)
  have hS (n : ℕ) : ContDiff ℝ 1 (S n) :=
    (smallBump r hr n).hasCompactSupport_normed.contDiff_convolution_right _
      hu.locallyIntegrable (smallBump r hr n).contDiff_normed
  let W := fun n i => conv (fun x => ‖V i x‖) (κ n)
  have hWi (n : ℕ) (i : Fin 2) : Integrable (W n i) :=
    (hv i).norm.integrable_convolution _ (smallBump r hr n).integrable_normed
  have hWc (n : ℕ) (i : Fin 2) : Continuous (W n i) :=
    (smallBump r hr n).hasCompactSupport_normed.continuous_convolution_right _
      (hv i).norm.locallyIntegrable (smallBump r hr n).continuous_normed
  have hW₀ (n : ℕ) (i : Fin 2) (x : X) : 0 ≤ W n i x := by
    rw [show W n i x = _ from convolution_mul]
    exact integral_nonneg fun y => mul_nonneg (norm_nonneg _) ((smallBump r hr n).nonneg_normed _)
  have hWint (n : ℕ) (i : Fin 2) : (∫⁻ x, ‖W n i x‖ₑ) = ∫⁻ x, ‖V i x‖ₑ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hWi n i),
      ← ofReal_integral_norm_eq_lintegral_enorm (hv i)]
    simp_rw [Real.norm_of_nonneg (hW₀ n i _)]
    congr 1
    rw [show (∫ x, W n i x) = _ from
      integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hv i).norm
        (smallBump r hr n).integrable_normed, (smallBump r hr n).integral_normed]
    simp [V, D]
  have smooth_bound (n : ℕ) :
      (∫⁻ x in ball c r, ‖S n (x + b) - S n x‖ₑ) ≤
        ‖b‖ₑ * ∑ i, ∫⁻ x, ‖V i x‖ₑ := by
    have hpoint (x : X) (hx : x ∈ ball c r) :
        ‖S n (x + b) - S n x‖ₑ ≤
          ∫⁻ t in Icc (0 : ℝ) 1, ‖b‖ₑ * ∑ i, ‖W n i (x + t • b)‖ₑ := by
      have hpath : ContDiff ℝ 1 (fun t : ℝ => S n (x + t • b)) := (hS n).comp (by fun_prop)
      refine (show ‖S n (x + b) - S n x‖ₑ ≤
          ∫⁻ t in Icc (0 : ℝ) 1, ‖deriv (fun t : ℝ => S n (x + t • b)) t‖ₑ by
        simpa using enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hpath.contDiffOn zero_le_one).trans ?_
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hcenter : dist (x + t • b) c ≤ 2 * r := by
        have hdist : dist (x + t • b) x = ‖t • b‖ := by rw [dist_eq_norm]; simp
        have hh : ‖t • b‖ ≤ r := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg b)).trans (by simpa using hb)
        linarith [dist_triangle (x + t • b) x c, mem_ball.mp hx]
      have hsub : tsupport (fun y => κ n (x + t • b - y)) ⊆ D := by
        apply closure_minimal _ isClosed_closedBall
        intro y hy
        have hy' : x + t • b - y ∈ Function.support (κ n) := hy
        rw [(smallBump r hr n).support_normed_eq] at hy'
        have hd := (mem_ball.mp hy').le.trans (smallBump_le hr n)
        rw [dist_zero_right, ← dist_eq_norm, dist_comm] at hd
        exact mem_closedBall.mpr (by linarith [dist_triangle y (x + t • b) c])
      have hder : deriv (fun t : ℝ => S n (x + t • b)) t =
          fderiv ℝ (S n) (x + t • b) b := by
        have hline : HasDerivAt (fun t : ℝ => x + t • b) b t := by
          simpa using (((hasDerivAt_id t).smul_const b).const_add x)
        exact (((hS n).differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt t hline).deriv
      rw [hder, deriv_conv_at hΩ (isCompact_closedBall _ _) hDΩ hw hu
        (smallBump r hr n).contDiff_normed (smallBump r hr n).hasCompactSupport_normed _ hsub]
      refine (enorm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [enorm_mul]
      apply mul_le_mul'
      · simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (norm_le_pi_norm b i)
      · change ‖∫ y, V i y * κ n (x + t • b - y)‖ₑ ≤ _
        apply (enorm_integral_le_lintegral_enorm _).trans_eq
        have hnorm (y : X) : ‖V i y * κ n (x + t • b - y)‖ₑ =
            ENNReal.ofReal (‖V i y‖ * κ n (x + t • b - y)) := by
          rw [← ofReal_norm, norm_mul, Real.norm_of_nonneg ((smallBump r hr n).nonneg_normed _)]
        simp_rw [hnorm]
        have hi : Integrable (fun y => ‖V i y‖ * κ n (x + t • b - y)) :=
          (smallBump r hr n).hasCompactSupport_normed.convolutionExists_right
            (ContinuousLinearMap.lsmul ℝ ℝ) (hv i).norm.locallyIntegrable
            (smallBump r hr n).continuous_normed _
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun y => mul_nonneg (norm_nonneg _) ((smallBump r hr n).nonneg_normed _)),
          ← ofReal_norm, Real.norm_of_nonneg (hW₀ n i _)]
        rfl
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono hpoint)).trans ?_
    rw [lintegral_lintegral_swap (by
      apply Measurable.aemeasurable
      apply Measurable.const_mul
      exact Finset.measurable_sum _ fun i _ => (hWc n i).enorm.measurable.comp (by fun_prop))]
    calc
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖b‖ₑ * ∑ i, ∫⁻ x, ‖W n i x‖ₑ := by
        apply lintegral_mono
        intro t
        refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
        let F := fun (i : Fin 2) (x : X) => ‖W n i (x + t • b)‖ₑ
        have hF (i : Fin 2) : Measurable (F i) :=
          (hWc n i).enorm.measurable.comp (by fun_prop)
        change (∫⁻ x, ‖b‖ₑ * ∑ i, F i x) = ‖b‖ₑ * ∑ i, ∫⁻ x, ‖W n i x‖ₑ
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hF i),
          lintegral_finsetSum _ (fun i _ => hF i)]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact lintegral_add_right_eq_self (fun x => ‖W n i x‖ₑ) (t • b)
      _ = _ := by simp [hWint, Real.volume_Icc]
  have ha := approx_ae hu hr
  have hb' := (measurePreserving_add_right (volume : Measure X) b).quasiMeasurePreserving.ae ha
  have hlim : ∀ᵐ x ∂(volume.restrict (ball c r)),
      Tendsto (fun n => ‖S n (x + b) - S n x‖ₑ) atTop (𝓝 ‖U (x + b) - U x‖ₑ) := by
    filter_upwards [ae_mono Measure.restrict_le_self ha, ae_mono Measure.restrict_le_self hb'] with x hx hy
    exact (hy.sub hx).enorm
  calc
    _ = ∫⁻ x in ball c r, liminf (fun n => ‖S n (x + b) - S n x‖ₑ) atTop :=
      lintegral_congr_ae (hlim.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x in ball c r, ‖S n (x + b) - S n x‖ₑ) atTop :=
      lintegral_liminf_le fun n => by
        exact (((hS n).continuous.comp (by fun_prop)).sub (hS n).continuous).enorm.measurable
    _ ≤ _ := liminf_le_of_le (h := fun _ hh => (eventually_atTop.mp hh).elim fun n hn =>
      (hn n le_rfl).trans (smooth_bound n))

/-- Average the translation estimate against the normalized mollifier to bound the local L¹ error. -/
private theorem approximation_bound {Ω : Set X} (hΩ : IsOpen Ω) {c : X} {r : ℝ} (hr : 0 < r)
    (hDΩ : closedBall c (3 * r) ⊆ Ω)
    {u : X → ℝ} {v : Fin 2 → X → ℝ} (hw : ∀ i, IsWeakDerivOn Ω u i (v i))
    (hu : Integrable ((closedBall c (3 * r)).indicator u))
    (hv : ∀ i, Integrable ((closedBall c (3 * r)).indicator (v i))) (j : ℕ) :
    (∫⁻ x in ball c r, ‖conv ((closedBall c (3 * r)).indicator u)
        ((smallBump r hr j).normed volume) x - (closedBall c (3 * r)).indicator u x‖ₑ) ≤
      ENNReal.ofReal (smallBump r hr j).rOut *
        ∑ i, ∫⁻ x, ‖(closedBall c (3 * r)).indicator (v i) x‖ₑ := by
  let U := (closedBall c (3 * r)).indicator u
  let b := smallBump r hr j
  let κ := b.normed (volume : Measure X)
  let A := ENNReal.ofReal b.rOut *
    ∑ i, ∫⁻ x, ‖(closedBall c (3 * r)).indicator (v i) x‖ₑ
  have hn (y : X) : ‖κ y‖ₑ = ENNReal.ofReal (κ y) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (b.nonneg_normed y)]
  have he (x : X) : conv U κ x - U x = ∫ y, U (x - y) * κ y - U x * κ y := by
    have hc : ConvolutionExistsAt U κ x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      b.hasCompactSupport_normed.convolutionExists_right _ hu.locallyIntegrable b.continuous_normed x
    rw [integral_sub]
    · rw [integral_const_mul, b.integral_normed, mul_one]
      unfold conv
      rw [convolution_eq_swap]
      rfl
    · exact hc.integrable_swap
    · exact b.integrable_normed.const_mul _
  calc
    _ ≤ ∫⁻ x in ball c r, ∫⁻ y, ‖κ y‖ₑ * ‖U (x - y) - U x‖ₑ := by
      apply lintegral_mono
      intro x
      change ‖conv U κ x - U x‖ₑ ≤ _
      rw [he]
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      congr 1
      ext y
      rw [← sub_mul, enorm_mul, mul_comm]
    _ = ∫⁻ y, ‖κ y‖ₑ * (∫⁻ x in ball c r, ‖U (x - y) - U x‖ₑ) := by
      rw [lintegral_lintegral_swap]
      · congr 1
        ext y
        rw [lintegral_const_mul' _ _ (by simp)]
      · apply AEMeasurable.mono_measure _ (Measure.prod_mono Measure.restrict_le_self le_rfl)
        exact (b.continuous_normed.enorm.measurable.comp measurable_snd).aemeasurable.mul
          ((hu.1.aemeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_of_right_invariant volume volume)).sub
            (hu.1.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).enorm
    _ ≤ ∫⁻ y, ‖κ y‖ₑ * A := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ ball (0 : X) b.rOut
      · have hb : ‖-y‖ ≤ b.rOut := by simpa [dist_zero_right] using (mem_ball.mp hy).le
        have h := translate_bound hΩ hr hDΩ hw hu hv (hb.trans (smallBump_le hr j))
        simp only [← sub_eq_add_neg] at h
        change ‖κ y‖ₑ * (∫⁻ x in ball c r, ‖U (x - y) - U x‖ₑ) ≤ ‖κ y‖ₑ * A
        exact mul_le_mul' le_rfl (h.trans (mul_le_mul'
          (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hb) le_rfl))
      · have hzero : κ y = 0 := Function.notMem_support.mp (by simpa [κ, b.support_normed_eq] using hy)
        simp [hzero]
    _ = _ := by
      rw [lintegral_mul_const _ b.continuous_normed.enorm.measurable]
      change (∫⁻ y, ‖κ y‖ₑ) * A = _
      simp_rw [hn]
      rw [← ofReal_integral_eq_lintegral_ofReal b.integrable_normed
        (Eventually.of_forall b.nonneg_normed), b.integral_normed]
      simp [A, b]

private theorem bounded_extensions {D : Set X} (hD : IsCompact D) {u : ℕ → X → ℝ}
    {u₀ : X → ℝ} (hw : WeaklyConvergesL2On D u u₀) :
    (∀ n, Integrable (D.indicator (u n))) ∧ Integrable (D.indicator u₀) ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧ (∀ n, (∫⁻ x, ‖D.indicator (u n) x‖ₑ) ≤ C) ∧
        (∫⁻ x, ‖D.indicator u₀ x‖ₑ) ≤ C := by
  let ν := volume.restrict D
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using hD.measure_lt_top (μ := volume)⟩
  have hI {w : X → ℝ} (h : MemLp w 2 ν) : Integrable (D.indicator w) :=
    (integrable_indicator_iff hD.measurableSet).mpr (h.integrable (by norm_num))
  refine ⟨fun n => hI (hw.1 n), hI hw.2.1, ?_⟩
  obtain ⟨C, hC, hCn⟩ := weak_bound hw.1 hw.2.2
  let m := ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hm : m < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top ν univ)
  have hnorm (n : ℕ) : eLpNorm (u n) 2 ν ≤ ENNReal.ofReal C := by
    apply (ENNReal.le_ofReal_iff_toReal_le (hw.1 n).2.ne hC).mpr
    simpa [Lp.norm_def, eLpNorm_congr_ae (hw.1 n).coeFn_toLp] using hCn n
  have hle (n : ℕ) : (∫⁻ x, ‖D.indicator (u n) x‖ₑ) ≤ ENNReal.ofReal C * m := by
    rw [show (fun x => ‖D.indicator (u n) x‖ₑ) = D.indicator (fun x => ‖u n x‖ₑ) by
      ext x; by_cases hx : x ∈ D <;> simp [hx],
      lintegral_indicator hD.measurableSet, ← eLpNorm_one_eq_lintegral_enorm]
    exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) (hw.1 n).1).trans
      (mul_le_mul' (hnorm n) le_rfl)
  exact ⟨_, ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm, (hI hw.2.1).2⟩,
    fun n => (hle n).trans le_self_add, le_add_self⟩

/-- At each fixed mollification scale weak convergence is pointwise after convolution,
and the approximation error tends to zero uniformly in the sequence. -/
private theorem local_scalar {Ω : Set X} (hΩ : IsOpen Ω) {c : X} {r : ℝ} (hr : 0 < r)
    (hDΩ : closedBall c (3 * r) ⊆ Ω)
    {u : ℕ → X → ℝ} {u₀ : X → ℝ} {v : ℕ → Fin 2 → X → ℝ} {v₀ : Fin 2 → X → ℝ}
    (hu : WeaklyConvergesL2On Ω u u₀)
    (hv : ∀ i, WeaklyConvergesL2On Ω (fun n => v n i) (v₀ i))
    (hw : ∀ n i, IsWeakDerivOn Ω (u n) i (v n i))
    (hw₀ : ∀ i, IsWeakDerivOn Ω u₀ i (v₀ i)) :
    TendstoInMeasure (volume.restrict (ball c r)) u atTop u₀ := by
  let B := ball c r
  let D := closedBall c (3 * r)
  let ν : Measure X := volume.restrict B
  have hBD : B ⊆ D := fun x hx => mem_closedBall.mpr ((mem_ball.mp hx).le.trans (by linarith))
  have hBc : IsCompact (closedBall c r) := isCompact_closedBall _ _
  have hν : ν univ < ∞ := by
    simpa [ν, B] using ((measure_mono ball_subset_closedBall).trans_lt (hBc.measure_lt_top (μ := volume)))
  have hBΩ := hBD.trans hDΩ
  let U := fun n => D.indicator (u n)
  let U₀ := D.indicator u₀
  let κ := fun j => (smallBump r hr j).normed (volume : Measure X)
  let R := fun j => ENNReal.ofReal (smallBump r hr j).rOut
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa only [R, Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (smallBump_tendsto hr)
  have hdu := weak_restrict isClosed_closedBall.measurableSet hDΩ hu
  obtain ⟨hU, hU₀, C, hC, hCn, hC₀⟩ := bounded_extensions (isCompact_closedBall _ _) hdu
  have hV (i : Fin 2) := bounded_extensions (isCompact_closedBall c (3 * r))
    (weak_restrict isClosed_closedBall.measurableSet hDΩ (hv i))
  choose hVn hV₀ V hVfin hVbd hVbd₀ using hV
  let L : ℝ≥0∞ := ∑ i, V i
  have hL : L < ∞ := ENNReal.sum_lt_top.mpr (fun i _ => hVfin i)
  have hab (j n : ℕ) :
      (∫⁻ x, ‖conv (U n) (κ j) x - U n x‖ₑ ∂ν) ≤ R j * L :=
    (approximation_bound hΩ hr hDΩ (hw n) (hU n) (fun i => hVn i n) j).trans
      (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hVbd i n))
  have hab₀ (j : ℕ) :
      (∫⁻ x, ‖conv U₀ (κ j) x - U₀ x‖ₑ ∂ν) ≤ R j * L :=
    (approximation_bound hΩ hr hDΩ hw₀ hU₀ hV₀ j).trans
      (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hVbd₀ i))
  have hconv (j : ℕ) :
      Tendsto (fun n => ∫⁻ x, ‖conv (U n) (κ j) x - conv U₀ (κ j) x‖ₑ ∂ν) atTop (𝓝 0) := by
    let b := smallBump r hr j
    have hCont {w : X → ℝ} (h : Integrable w) : Continuous (conv w (κ j)) :=
      b.hasCompactSupport_normed.continuous_convolution_right _
        h.locallyIntegrable b.continuous_normed
    have hb (x : X) :
        Tendsto (fun n => conv (U n) (κ j) x) atTop (𝓝 (conv U₀ (κ j) x)) := by
      let ψ := fun y => κ j (x - y)
      have hψ : MemLp ψ 2 (volume.restrict D) := by
        apply MemLp.mono_measure Measure.restrict_le_self
        exact (b.continuous_normed.comp (by fun_prop)).memLp_of_hasCompactSupport
          (b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x))
      have he (w : X → ℝ) : conv (D.indicator w) (κ j) x = ∫ y in D, w y * ψ y := by
        change (∫ y, D.indicator w y * ψ y) = _
        have hpt : (fun y => D.indicator w y * ψ y) = D.indicator (fun y => w y * ψ y) := by
          ext y
          by_cases hy : y ∈ D <;> simp [hy]
        rw [hpt, integral_indicator isClosed_closedBall.measurableSet]
      change Tendsto (fun n => conv (D.indicator (u n)) (κ j) x) atTop
        (𝓝 (conv (D.indicator u₀) (κ j) x))
      simpa only [he] using hdu.2.2 ψ hψ
    obtain ⟨Q, hQ⟩ := (b.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous b.continuous_normed
    let bound := ENNReal.ofReal (max Q 0) * C
    have hle {w : X → ℝ} (h : Integrable w) (hc : (∫⁻ x, ‖w x‖ₑ) ≤ C) (x : X) :
        ‖conv w (κ j) x‖ₑ ≤ bound := by
      change ‖∫ y, w y * κ j (x - y)‖ₑ ≤ _
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      calc
        _ ≤ ∫⁻ y, ENNReal.ofReal (max Q 0) * ‖w y‖ₑ := by
          apply lintegral_mono
          intro y
          change ‖w y * κ j (x - y)‖ₑ ≤ _
          rw [enorm_mul, mul_comm ‖w y‖ₑ]
          apply mul_le_mul' _ le_rfl
          simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal
            ((hQ (x - y)).trans (le_max_left _ _))
        _ ≤ _ := by
          rw [lintegral_const_mul'' _ h.1.aemeasurable.enorm]
          exact mul_le_mul' le_rfl hc
    have ht := tendsto_lintegral_of_dominated_convergence (μ := ν) (f := fun _ => 0)
      (fun _ => bound + bound)
      (fun n => ((hCont (hU n)).sub (hCont hU₀)).enorm.measurable)
      (fun n => Eventually.of_forall fun x => enorm_sub_le.trans
        (add_le_add (hle (hU n) (hCn n) x) (hle hU₀ hC₀ x)))
      (by rw [lintegral_const]; exact (ENNReal.mul_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC⟩) hν).ne)
      (Eventually.of_forall fun x => by
        simpa using ((hb x).sub (tendsto_const_nhds (x := conv U₀ (κ j) x))).enorm)
    simpa using ht
  have hL1 : Tendsto (fun n => ∫⁻ x, ‖U n x - U₀ x‖ₑ ∂ν) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => (not_lt_zero ha).elim, fun a ha => ?_⟩
    have hRL := ENNReal.Tendsto.mul_const hR (b := L) (Or.inr hL.ne)
    have hRL₂ : Tendsto (fun j => R j * L + R j * L) atTop (𝓝 0) := by
      simpa using hRL.add hRL
    obtain ⟨j, hj⟩ := ((tendsto_order.mp hRL₂).2 a ha).exists
    let A := R j * L + R j * L
    have hsum : Tendsto (fun n => A +
        ∫⁻ x, ‖conv (U n) (κ j) x - conv U₀ (κ j) x‖ₑ ∂ν) atTop (𝓝 A) := by
      simpa using (tendsto_const_nhds (x := A)).add (hconv j)
    filter_upwards [(tendsto_order.mp hsum).2 a hj] with n hn
    refine lt_of_le_of_lt ?_ hn
    calc
      _ ≤ ∫⁻ x, (‖conv (U n) (κ j) x - U n x‖ₑ + ‖conv U₀ (κ j) x - U₀ x‖ₑ) +
          ‖conv (U n) (κ j) x - conv U₀ (κ j) x‖ₑ ∂ν := by
        apply lintegral_mono
        intro x
        change ‖U n x - U₀ x‖ₑ ≤ _
        rw [show U n x - U₀ x = -(conv (U n) (κ j) x - U n x) +
          (conv U₀ (κ j) x - U₀ x) + (conv (U n) (κ j) x - conv U₀ (κ j) x) by ring]
        have htri : ‖-(conv (U n) (κ j) x - U n x) + (conv U₀ (κ j) x - U₀ x)‖ₑ ≤
            ‖conv (U n) (κ j) x - U n x‖ₑ + ‖conv U₀ (κ j) x - U₀ x‖ₑ := by
          simpa only [enorm_neg] using
            (enorm_add_le (a := -(conv (U n) (κ j) x - U n x)) (b := conv U₀ (κ j) x - U₀ x))
        exact (enorm_add_le (a := _) (b := _)).trans (add_le_add htri le_rfl)
      _ ≤ _ := by
        have hMeas {w : X → ℝ} (h : Integrable w) : AEStronglyMeasurable (conv w (κ j)) ν :=
          ((smallBump r hr j).hasCompactSupport_normed.continuous_convolution_right _
            h.locallyIntegrable (smallBump r hr j).continuous_normed).aestronglyMeasurable
        have hMe {w : X → ℝ} (h : Integrable w) :
            AEMeasurable (fun x => ‖conv w (κ j) x - w x‖ₑ) ν :=
          ((hMeas h).sub (h.1.mono_measure Measure.restrict_le_self)).aemeasurable.enorm
        let Dn := fun x => ‖conv (U n) (κ j) x - U n x‖ₑ
        let D₀ := fun x => ‖conv U₀ (κ j) x - U₀ x‖ₑ
        let E := fun x => ‖conv (U n) (κ j) x - conv U₀ (κ j) x‖ₑ
        have hDn : AEMeasurable Dn ν := hMe (hU n)
        have hD₀ : AEMeasurable D₀ ν := hMe hU₀
        have hd : AEMeasurable (fun x => Dn x + D₀ x) ν := hDn.add hD₀
        change (∫⁻ x, (Dn x + D₀ x) + E x ∂ν) ≤ A + ∫⁻ x, E x ∂ν
        rw [lintegral_add_left' hd E, lintegral_add_left' hDn D₀]
        exact add_le_add (add_le_add (hab j n) (hab₀ j)) le_rfl
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    (fun n => ((hu.1 n).mono_measure (Measure.restrict_mono hBΩ le_rfl)).1)
    (hu.2.1.mono_measure (Measure.restrict_mono hBΩ le_rfl)).1
  simp only [eLpNorm_one_eq_lintegral_enorm]
  refine hL1.congr fun n => lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  simp [U, U₀, hBD hx]

end LocalCompactness

private theorem local_subsequence {K : ℕ} {Ω : Set X} {c : X} {r : ℝ}
    (hr : 0 < r) (hΩ : IsOpen Ω) (hB : closedBall c (3 * r) ⊆ Ω)
    (f : ℕ → X → Y K) (f₀ : X → Y K)
    (df : ℕ → X → Fin 2 → Y K) (df₀ : X → Fin 2 → Y K)
    (hf : ∀ n i k, IsWeakDerivOn Ω (fun x => f n x k) i (fun x => df n x i k))
    (hf₀ : ∀ i k, IsWeakDerivOn Ω (fun x => f₀ x k) i (fun x => df₀ x i k))
    (hw : ∀ k, WeaklyConvergesL2On Ω (fun n x => f n x k) (fun x => f₀ x k))
    (hd : ∀ i k, WeaklyConvergesL2On Ω (fun n x => df n x i k) (fun x => df₀ x i k)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂(volume.restrict (ball c r)),
      Tendsto (fun n => f (s n) x) atTop (𝓝 (f₀ x)) := by
  classical
  have hscalar (k : Fin K) := local_scalar hΩ hr hB (hw k) (fun i => hd i k)
    (fun n i => hf n i k) (fun i => hf₀ i k)
  have hfinite (t : Finset (Fin K)) : ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ x ∂(volume.restrict (ball c r)), ∀ k ∈ t,
        Tendsto (fun n => f (s n) x k) atTop (𝓝 (f₀ x k)) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, Eventually.of_forall (by simp)⟩
    | insert k t hk ih =>
      obtain ⟨s, hs, hst⟩ := ih
      obtain ⟨q, hq, hqt⟩ := ((hscalar k).comp hs.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨s ∘ q, hs.comp hq, ?_⟩
      filter_upwards [hst, hqt] with x hx hy i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hy
      · exact (hx i hi).comp hq.tendsto_atTop
  obtain ⟨s, hs, ht⟩ := hfinite Finset.univ
  exact ⟨s, hs, ht.mono fun _ hx => tendsto_pi_nhds.mpr fun k => hx k (Finset.mem_univ _)⟩

private theorem on_ball {K : ℕ} {Ω : Set X} {g : G}
    {N : Set (Y K)} {P J : TargetField K} {c : X} {r : ℝ}
    (hr : 0 < r) (hΩ : IsOpen Ω) (hB : closedBall c (3 * r) ⊆ Ω)
    (hg : IsSmoothRiemannianMetricOn Ω g)
    (hN : IsOrientedSurfaceTarget N P J)
    {f : ℕ → X → Y K} {df : ℕ → X → Fin 2 → Y K} {f₀ : X → Y K}
    {df₀ : X → Fin 2 → Y K}
    (hf : ∀ n i k, IsWeakDerivOn Ω (fun x => f n x k) i (fun x => df n x i k))
    (hf₀ : ∀ i k, IsWeakDerivOn Ω (fun x => f₀ x k) i (fun x => df₀ x i k))
    (hw : ∀ k, WeaklyConvergesL2On Ω (fun n x => f n x k) (fun x => f₀ x k))
    (hd : ∀ i k, WeaklyConvergesL2On Ω (fun n x => df n x i k) (fun x => df₀ x i k))
    (ht : ∀ n, ∀ᵐ x ∂(volume.restrict Ω), f n x ∈ N ∧ ∀ i, P (f n x) *ᵥ df n x i = df n x i)
    (hi : ∀ n, IntegrableOn
      (fun x => distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x)) Ω volume)
    (hz : Tendsto (fun n =>
      ∫ x in Ω, distSqCO2 g J x (f n x) (df n x) * Real.sqrt (metricDet g x) ∂volume)
      atTop (𝓝 0)) :
    ∀ᵐ x ∂(volume.restrict (ball c r)), f₀ x ∈ N ∧ IsInCO2 g P J x (f₀ x) (df₀ x) := by
  let B := ball c r
  let μ := volume.restrict B
  have hBc : closedBall c r ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hB
  have hsub : B ⊆ Ω := ball_subset_closedBall.trans hBc
  have hm : μ ≤ volume.restrict Ω := Measure.restrict_mono hsub le_rfl
  obtain ⟨s, hs, hlim⟩ := local_subsequence hr hΩ hB f f₀ df df₀ hf hf₀ hw hd
  have hTs (n : ℕ) : ∀ᵐ x ∂μ, f (s n) x ∈ N ∧ ∀ i, P (f (s n) x) *ᵥ df (s n) x i = df (s n) x i :=
    ae_mono hm (ht (s n))
  have hN₀ : ∀ᵐ x ∂μ, f₀ x ∈ N := by
    filter_upwards [hlim, ae_all_iff.mpr (fun n => (hTs n).mono fun _ h => h.1)] with x hx hxN
    exact hN.1.isClosed.mem_of_tendsto hx (Eventually.of_forall hxN)
  have hMeas (n : ℕ) : AEStronglyMeasurable (f (s n)) μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_pi_lambda
    intro k
    exact (((hw k).1 (s n)).mono_measure hm).1.aemeasurable
  have hMeas₀ : AEStronglyMeasurable f₀ μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_pi_lambda
    intro k
    exact ((hw k).2.1.mono_measure hm).1.aemeasurable
  have field_mul {A : (Fin K → ℝ) → ℝ} (hA : Continuous A) {u : ℕ → X → ℝ} {u₀ : X → ℝ}
      (hu : WeaklyConvergesL2On B u u₀) :
      WeaklyConvergesL2On B (fun n x => A (f (s n) x) * u n x)
        (fun x => A (f₀ x) * u₀ x) := by
    apply weak_mul hu (fun n => hA.comp_aestronglyMeasurable (hMeas n))
      (hA.comp_aestronglyMeasurable hMeas₀)
    · obtain ⟨C, hC⟩ := hN.1.exists_bound_of_continuousOn hA.continuousOn
      exact ⟨max C 0, le_max_right _ _, fun n => (hTs n).mono fun x hx =>
        (hC _ hx.1).trans (le_max_left _ _),
        hN₀.mono fun _ hx => (hC _ hx).trans (le_max_left _ _)⟩
    · filter_upwards [hlim] with x hx
      exact hA.continuousAt.tendsto.comp hx
  have hD (i : Fin 2) (k : Fin K) :=
    weak_subseq (weak_restrict measurableSet_ball hsub (hd i k)) hs
  have hFrame (a : Fin 2) (k : Fin K) : WeaklyConvergesL2On B
      (fun n x => mapOrtho g x (df (s n) x) a k) (fun x => mapOrtho g x (df₀ x) a k) := by
    simp_rw [mapOrtho_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply weak_sum
    intro i
    have hc := (continuousOn_frame hg a i).mono hBc
    have hme := (hc.mono ball_subset_closedBall).aestronglyMeasurable
      (μ := volume) measurableSet_ball
    obtain ⟨C, hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hc
    have hCa : ∀ᵐ x ∂μ, ‖orthoFrame g x a i‖ ≤ max C 0 :=
      ae_restrict_of_forall_mem measurableSet_ball fun x hx =>
        (hC x (ball_subset_closedBall hx)).trans (le_max_left _ _)
    exact weak_mul (hD i k) (fun _ => hme) hme
      ⟨_, le_max_right _ _, fun _ => hCa, hCa⟩ (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hTan (i : Fin 2) (k : Fin K) : WeaklyConvergesL2On B
      (fun n x => (P (f (s n) x) *ᵥ df (s n) x i) k - df (s n) x i k)
      (fun x => (P (f₀ x) *ᵥ df₀ x i) k - df₀ x i k) := by
    simp_rw [Matrix.mulVec, dotProduct]
    apply weak_sub _ (hD i k)
    apply weak_sum
    intro j
    exact field_mul (hN.2.1 k j).continuous (hD i j)
  have hTan₀ : ∀ᵐ x ∂μ, ∀ i, P (f₀ x) *ᵥ df₀ x i = df₀ x i := by
    have hzero (i : Fin 2) (k : Fin K) := weak_vanish_ae (hTan i k) (fun n => by
      filter_upwards [hTs n] with x hx
      change (P (f (s n) x) *ᵥ df (s n) x i) k - df (s n) x i k = 0
      rw [hx.2 i, sub_self])
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun k => hzero i k))] with x hx i
    exact funext fun k => sub_eq_zero.mp (hx i k)
  let defect := fun (y : Y K) (x : X) (L : Fin 2 → Y K) (k : Fin K) =>
    mapOrtho g x L 1 k - (J y *ᵥ mapOrtho g x L 0) k
  have hDef (k : Fin K) : WeaklyConvergesL2On B
      (fun n x => defect (f (s n) x) x (df (s n) x) k)
      (fun x => defect (f₀ x) x (df₀ x) k) := by
    simp_rw [defect, Matrix.mulVec, dotProduct]
    apply weak_sub (hFrame 1 k)
    apply weak_sum
    intro j
    exact field_mul (hN.2.2.1 k j).continuous (hFrame 0 j)
  let weight := fun x => Real.sqrt (metricDet g x)
  let energy := fun n x => distSqCO2 g J x (f n x) (df n x) * weight x
  have hId (n : ℕ) : ∀ᵐ x ∂(volume.restrict Ω),
      energy n x = (1 / 2 : ℝ) * (∑ k, defect (f n x) x (df n x) k ^ 2) * weight x := by
    filter_upwards [ht n] with x hx
    have h := hN.2.2.2 _ hx.1
    exact congrArg (fun t => t * weight x) (defect_identity g J P x _ _ h.2.2.1 h.2.2.2.2.2.1 hx.2)
  have hPos (n : ℕ) : 0 ≤ᵐ[volume.restrict Ω] energy n := by
    filter_upwards [hId n] with x hx
    exact hx.ge.trans' (mul_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun k _ => sq_nonneg _)) (Real.sqrt_nonneg _))
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall c r).exists_isMinOn
    ⟨c, mem_closedBall_self hr.le⟩
    ((Real.continuous_sqrt.comp_continuousOn (continuousOn_det hg)).mono hBc)
  let m := weight x₀
  have hmpos : 0 < m := Real.sqrt_pos_of_pos (metricDet_pos hg (hBc hx₀)).2
  have hEnergy (k : Fin K) : Tendsto
      (fun n => ∫ x in B, defect (f (s n) x) x (df (s n) x) k ^ 2 ∂volume)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _)
      (g := fun n => (2 / m) * ∫ x in Ω, energy (s n) x ∂volume)
    · intro n
      have hle : ∀ᵐ x ∂μ, defect (f (s n) x) x (df (s n) x) k ^ 2 ≤
          (2 / m) * energy (s n) x := by
        filter_upwards [ae_mono hm (hId (s n)), ae_restrict_mem measurableSet_ball] with x hx hxB
        have hminx : m ≤ weight x := hmin (ball_subset_closedBall hxB)
        rw [hx]
        have hsum : defect (f (s n) x) x (df (s n) x) k ^ 2 ≤
            ∑ j, defect (f (s n) x) x (df (s n) x) j ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ k)
        apply (le_div_iff₀ hmpos).mpr
          (show defect (f (s n) x) x (df (s n) x) k ^ 2 * m ≤
              (∑ j, defect (f (s n) x) x (df (s n) x) j ^ 2) * weight x from
            mul_le_mul hsum hminx hmpos.le (Finset.sum_nonneg fun j _ => sq_nonneg _)) |>.trans_eq
        ring
      calc
        _ ≤ ∫ x in B, (2 / m) * energy (s n) x ∂volume :=
          integral_mono_ae ((hDef k).1 n).integrable_sq
            ((Integrable.mono_measure (hi (s n)) hm).const_mul _) hle
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (hi (s n)) (hPos (s n))
              (Eventually.of_forall hsub))
            (by positivity)
    · simpa [energy] using tendsto_const_nhds.mul (hz.comp hs.tendsto_atTop)
  have hDef₀ : ∀ᵐ x ∂μ, mapOrtho g x (df₀ x) 1 = J (f₀ x) *ᵥ mapOrtho g x (df₀ x) 0 := by
    filter_upwards [ae_all_iff.mpr (fun k => weak_vanish (hDef k) (hEnergy k))] with x hx
    exact funext fun k => sub_eq_zero.mp (hx k)
  filter_upwards [hN₀, hTan₀, hDef₀] with x hx ht₀ hd₀
  exact ⟨hx, in_cone g P J x _ _ ht₀ (hN.2.2.2 _ hx).2.2.2.2.2.2 hd₀⟩

end OMA.P_mo_363410

open OMA.P_mo_363410 in
theorem OMA.solution : type_of% @OMA.S_mo_363410.main := by
  classical
  intro K Ω g N P J f df f₀ df₀ hΩ hg hN hf hf₀ hw hd ht hi hz
  have localBall (x : Ω) : ∃ r : ℝ, 0 < r ∧ closedBall (x : Fin 2 → ℝ) (3 * r) ⊆ Ω := by
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds x.property)
    exact ⟨r / 3, by positivity, by convert h using 2; ring⟩
  choose r hr hs using localBall
  let B := fun x : Ω => ball (x : Fin 2 → ℝ) (r x)
  have hcov : Ω ⊆ ⋃ x : Ω, B x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨S, hS, hcover⟩ := IsLindelof.elim_countable_subcover
    (HereditarilyLindelofSpace.isLindelof Ω) B (fun _ => isOpen_ball) hcov
  apply ae_mono (Measure.restrict_mono hcover le_rfl)
  apply (ae_restrict_biUnion_iff B hS _).mpr
  intro x _
  exact on_ball (hr x) hΩ (hs x) hg hN hf hf₀ hw hd
    (fun n => (ht n).mono fun _ h => ⟨h.1, h.2.1⟩) hi hz
