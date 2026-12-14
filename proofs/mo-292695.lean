import OMAStatements.S_mo_292695

open scoped BigOperators ContDiff ENNReal Topology
open MeasureTheory Matrix OMA.S_mo_292695

namespace OMA.P_mo_292695

private def ballDefFn (x : Fin 4 → ℝ) : ℝ :=
  (∑ i : Fin 4, (x i) ^ 2) - 1

private lemma ballDefFn_smooth : ContDiff ℝ ∞ ballDefFn := by
  unfold ballDefFn
  refine ContDiff.sub ?_ contDiff_const
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_apply ℝ ℝ i).pow 2

private abbrev proj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

private lemma hasFDerivAt_ballDefFn (x : Fin 4 → ℝ) :
    HasFDerivAt ballDefFn
      (∑ i : Fin 4, (2 * x i) • proj4 i) x := by
  unfold ballDefFn
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ => ∑ i : Fin 4, (y i) ^ 2)
      (∑ i : Fin 4, (2 * x i) • proj4 i) x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hproj : HasFDerivAt (fun y : Fin 4 → ℝ => y i) (proj4 i) x :=
      (proj4 i).hasFDerivAt
    simpa [nsmul_eq_mul] using hproj.pow 2
  simpa using h1.sub_const 1

private lemma ballDefFn_reg_bdy (x : Fin 4 → ℝ) (hx : ballDefFn x = 0) :
    fderiv ℝ ballDefFn x ≠ 0 := by
  rw [(hasFDerivAt_ballDefFn x).fderiv]
  intro h0
  have hval : (∑ i : Fin 4, (2 * x i) • proj4 i) x = 0 := by
    rw [h0]
    simp
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    proj4, ContinuousLinearMap.proj_apply, smul_eq_mul] at hval
  have hsum : ∑ i : Fin 4, (x i) ^ 2 = 1 := by
    unfold ballDefFn at hx
    linarith
  have h2 : ∑ i : Fin 4, 2 * x i * x i = 2 * ∑ i : Fin 4, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

private lemma ballDefFn_compact : IsCompact {x : Fin 4 → ℝ | ballDefFn x ≤ 0} := by
  have hclosed : IsClosed {x : Fin 4 → ℝ | ballDefFn x ≤ 0} :=
    isClosed_le ballDefFn_smooth.continuous continuous_const
  have hsub : {x : Fin 4 → ℝ | ballDefFn x ≤ 0} ⊆ Metric.closedBall (0 : Fin 4 → ℝ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsum : ∑ j : Fin 4, (x j) ^ 2 ≤ 1 := by
      change (∑ j : Fin 4, (x j) ^ 2) - 1 ≤ 0 at hx
      linarith
    have hle : (x i) ^ 2 ≤ ∑ j : Fin 4, (x j) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin 4 => (x j) ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hsq : (x i) ^ 2 ≤ 1 := hle.trans hsum
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  exact (isCompact_closedBall (0 : Fin 4 → ℝ) 1).of_isClosed_subset hclosed hsub

private lemma ballDefFn_connected : IsConnected {x : Fin 4 → ℝ | ballDefFn x ≤ 0} := by
  have hne : ({x : Fin 4 → ℝ | ballDefFn x ≤ 0}).Nonempty := by
    refine ⟨0, ?_⟩
    change (∑ i : Fin 4, ((0 : Fin 4 → ℝ) i) ^ 2) - 1 ≤ 0
    norm_num
  have hconv : Convex ℝ {x : Fin 4 → ℝ | ballDefFn x ≤ 0} := by
    intro x hx y hy a b ha hb hab
    change (∑ i : Fin 4, (x i) ^ 2) - 1 ≤ 0 at hx
    change (∑ i : Fin 4, (y i) ^ 2) - 1 ≤ 0 at hy
    change (∑ i : Fin 4, (a * x i + b * y i) ^ 2) - 1 ≤ 0
    have hterm : ∀ i : Fin 4, (a * x i + b * y i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2 := by
      intro i
      have : a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2 =
          a * b * (x i - y i) ^ 2 := by
        calc a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2
            = a * (a + b) * (x i) ^ 2 + b * (a + b) * (y i) ^ 2 - (a * x i + b * y i) ^ 2 := by
              rw [hab]; ring
          _ = a * b * (x i - y i) ^ 2 := by ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x i - y i)]
    have hsum : ∑ i : Fin 4, (a * x i + b * y i) ^ 2 ≤
        a * ∑ i : Fin 4, (x i) ^ 2 + b * ∑ i : Fin 4, (y i) ^ 2 := by
      calc ∑ i : Fin 4, (a * x i + b * y i) ^ 2
          ≤ ∑ i : Fin 4, (a * (x i) ^ 2 + b * (y i) ^ 2) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = a * ∑ i : Fin 4, (x i) ^ 2 + b * ∑ i : Fin 4, (y i) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith
  exact hconv.isConnected hne

private def unitBall4 : SmoothCompactDomain 4 where
  definingFn := ballDefFn
  smooth_fn := ballDefFn_smooth
  reg_bdy := ballDefFn_reg_bdy
  compact_set := ballDefFn_compact
  connected_set := ballDefFn_connected
  nonempty_int := ⟨0, by change (∑ i : Fin 4, ((0 : Fin 4 → ℝ) i) ^ 2) - 1 < 0; norm_num⟩

private def diagEntry (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then 1 + (x 2) ^ 2 else 1

private lemma diagEntry_pos (x : Fin 4 → ℝ) (i : Fin 4) : 0 < diagEntry x i := by
  unfold diagEntry
  split_ifs
  · positivity
  · norm_num

private def metricG : SmoothMetric 4 where
  mat x := Matrix.diagonal (diagEntry x)
  smooth_mat i j := by
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, diagEntry]
      split_ifs
      · exact contDiff_const.add ((contDiff_apply ℝ ℝ 2).pow 2)
      · exact contDiff_const
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact contDiff_const
  posDef x := Matrix.posDef_diagonal_iff.mpr (diagEntry_pos x)

private def metricH : SmoothMetric 4 where
  mat _ := (1 : Matrix (Fin 4) (Fin 4) ℝ)
  smooth_mat _ _ := contDiff_const
  posDef _ := Matrix.PosDef.one

/-! ### Part 1: Conformal L^5 energy infimum is 0 via scaling immersions -/

private lemma scale_isSmoothImmersion {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsSmoothImmersion unitBall4 unitBall4 (fun x => t • x) := by
  refine ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _,
    (contDiff_id.const_smul t).contDiffOn⟩, ?_, ?_⟩
  · intro x hx
    change (∑ i : Fin 4, (x i) ^ 2) - 1 ≤ 0 at hx
    change (∑ i : Fin 4, (t * x i) ^ 2) - 1 ≤ 0
    have hsum : ∑ i : Fin 4, (t * x i) ^ 2 = t ^ 2 * ∑ i : Fin 4, (x i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hx1 : ∑ i : Fin 4, (x i) ^ 2 ≤ 1 := by linarith
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hx0 : 0 ≤ ∑ i : Fin 4, (x i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    nlinarith
  · intro x _
    have hf : fderiv ℝ (fun y : Fin 4 → ℝ => t • y) x = t • ContinuousLinearMap.id ℝ (Fin 4 → ℝ) := by
      exact ((hasFDerivAt_id x).const_smul t).fderiv
    have hjac : jacMat (fun y : Fin 4 → ℝ => t • y) x = t • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      unfold jacMat
      rw [hf]
      ext i j
      simp [LinearMap.toMatrix_apply, Matrix.one_apply, Pi.single_apply]
    rw [hjac, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact pow_ne_zero 4 ht0.ne'

private lemma distToCO_nonneg (G H A : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ distToCO G H A := by
  unfold distToCO
  apply Real.sInf_nonneg
  rintro r ⟨B, _, rfl⟩
  exact Real.sqrt_nonneg _

private lemma distToCO_scale_le (x : Fin 4 → ℝ) (hx : x ∈ unitBall4.carrier)
    {t : ℝ} (ht0 : 0 < t) :
    distToCO (metricG.mat x) (metricH.mat (t • x)) (jacMat (fun y => t • y) x) ≤ t := by
  have hf : fderiv ℝ (fun y : Fin 4 → ℝ => t • y) x = t • ContinuousLinearMap.id ℝ (Fin 4 → ℝ) :=
    ((hasFDerivAt_id x).const_smul t).fderiv
  have hjac : jacMat (fun y : Fin 4 → ℝ => t • y) x = t • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    unfold jacMat
    rw [hf]
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.one_apply, Pi.single_apply]
  rw [hjac]
  change distToCO (Matrix.diagonal (diagEntry x)) 1 (t • 1) ≤ t
  let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (fun i => Real.sqrt (diagEntry x i))
  have hR_so : R ∈ soPair (Matrix.diagonal (diagEntry x)) 1 := by
    refine ⟨?_, ?_⟩
    · simp only [R, Matrix.diagonal_transpose, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact Real.mul_self_sqrt (diagEntry_pos x i).le
    · simp only [R, Matrix.det_diagonal]
      exact Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (diagEntry_pos x i)
  have htR_co : t • R ∈ coPair (Matrix.diagonal (diagEntry x)) 1 :=
    ⟨t, R, ht0, hR_so, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ B ∈ coPair (Matrix.diagonal (diagEntry x)) 1,
      r = homNorm (Matrix.diagonal (diagEntry x)) 1 (t • 1 - B)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨B, _, rfl⟩
    exact Real.sqrt_nonneg _
  have hle : distToCO (Matrix.diagonal (diagEntry x)) 1 (t • 1) ≤
      homNorm (Matrix.diagonal (diagEntry x)) 1 (t • 1 - t • R) :=
    csInf_le hbdd ⟨t • R, htR_co, rfl⟩
  refine hle.trans ?_
  unfold homNorm
  have hinv : (Matrix.diagonal (diagEntry x))⁻¹ = Matrix.diagonal (fun i => (diagEntry x i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => diagEntry x i * (diagEntry x i)⁻¹) = fun _ => (1 : ℝ) := by
      ext i
      exact mul_inv_cancel₀ (diagEntry_pos x i).ne'
    rw [h1, Matrix.diagonal_one]
  have hdiff : t • (1 : Matrix (Fin 4) (Fin 4) ℝ) - t • R =
      Matrix.diagonal (fun i => t * (1 - Real.sqrt (diagEntry x i))) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [R, Matrix.diagonal_apply_eq, mul_sub]
    · simp [R, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hinv, hdiff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have htr : ∑ i : Fin 4, (diagEntry x i)⁻¹ * (t * (1 - Real.sqrt (diagEntry x i))) *
      (t * (1 - Real.sqrt (diagEntry x i))) ≤ t ^ 2 := by
    rw [Fin.sum_univ_four]
    simp only [diagEntry, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      Real.sqrt_one, sub_self, mul_zero, add_zero]
    have hx2_sq : (x 2) ^ 2 ≤ 1 := by
      change (∑ j : Fin 4, (x j) ^ 2) - 1 ≤ 0 at hx
      have hle2 : (x 2) ^ 2 ≤ ∑ j : Fin 4, (x j) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin 4 => (x j) ^ 2)
          (fun j _ => sq_nonneg (x j)) (Finset.mem_univ 2)
      linarith
    have ha1 : 1 ≤ 1 + (x 2) ^ 2 := by nlinarith [sq_nonneg (x 2)]
    have ha2 : 1 + (x 2) ^ 2 ≤ 4 := by linarith
    have hs1 : 1 ≤ Real.sqrt (1 + (x 2) ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + (x 2) ^ 2) := Real.sqrt_le_sqrt ha1
    have hs2 : Real.sqrt (1 + (x 2) ^ 2) ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt ha2
    have hdiff_sq : (1 - Real.sqrt (1 + (x 2) ^ 2)) ^ 2 ≤ 1 := by nlinarith
    have hinv_le : (1 + (x 2) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
    have hinv_pos : 0 ≤ (1 + (x 2) ^ 2)⁻¹ := by positivity
    have hprod : (1 + (x 2) ^ 2)⁻¹ * (1 - Real.sqrt (1 + (x 2) ^ 2)) ^ 2 ≤ 1 := by
      nlinarith
    calc (1 + (x 2) ^ 2)⁻¹ * (t * (1 - Real.sqrt (1 + (x 2) ^ 2))) *
            (t * (1 - Real.sqrt (1 + (x 2) ^ 2)))
        = t ^ 2 * ((1 + (x 2) ^ 2)⁻¹ * (1 - Real.sqrt (1 + (x 2) ^ 2)) ^ 2) := by ring
      _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hprod (sq_nonneg t)
      _ = t ^ 2 := mul_one _
  calc Real.sqrt (∑ i : Fin 4, (diagEntry x i)⁻¹ * (t * (1 - Real.sqrt (diagEntry x i))) *
          (t * (1 - Real.sqrt (diagEntry x i))))
      ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt htr
    _ = t := Real.sqrt_sq ht0.le

private lemma conformalEnergy_inf_eq_zero :
    sInf {e : ℝ≥0∞ | ∃ f, IsSmoothImmersion unitBall4 unitBall4 f ∧
      e = conformalEnergy unitBall4 metricG metricH 5 f} = 0 := by
  let S : Set ℝ≥0∞ := {e : ℝ≥0∞ | ∃ f, IsSmoothImmersion unitBall4 unitBall4 f ∧
      e = conformalEnergy unitBall4 metricG metricH 5 f}
  change sInf S = 0
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  have hvol_lt : volume unitBall4.carrier < ⊤ := unitBall4.compact_set.measure_lt_top
  set V : ℝ := (volume unitBall4.carrier).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set t : ℝ := min 1 ((ε : ℝ) / (2 * (V + 1)))
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hε_pos (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht_bound : t ≤ (ε : ℝ) / (2 * (V + 1)) := min_le_right _ _
  have hmem : conformalEnergy unitBall4 metricG metricH 5 (fun x => t • x) ∈ S :=
    ⟨fun x => t • x, scale_isSmoothImmersion ht0 ht1, rfl⟩
  refine (sInf_le hmem).trans ?_
  unfold conformalEnergy
  have hmeas : MeasurableSet unitBall4.carrier := unitBall4.compact_set.measurableSet
  have hpt : ∀ x ∈ unitBall4.carrier,
      ENNReal.ofReal ((distToCO (metricG.mat x) (metricH.mat (t • x))
        (jacMat (fun y => t • y) x)) ^ (5 : ℝ) * Real.sqrt (metricG.mat x).det) ≤
      ENNReal.ofReal (t ^ (5 : ℝ) * 2) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hd0 : 0 ≤ distToCO (metricG.mat x) (metricH.mat (t • x)) (jacMat (fun y => t • y) x) :=
      distToCO_nonneg _ _ _
    have hdt : distToCO (metricG.mat x) (metricH.mat (t • x)) (jacMat (fun y => t • y) x) ≤ t :=
      distToCO_scale_le x hx ht0
    have hpow : (distToCO (metricG.mat x) (metricH.mat (t • x))
        (jacMat (fun y => t • y) x)) ^ (5 : ℝ) ≤ t ^ (5 : ℝ) :=
      Real.rpow_le_rpow hd0 hdt (by norm_num)
    have hdet : Real.sqrt (metricG.mat x).det ≤ 2 := by
      have hdet_eq : (metricG.mat x).det = 1 + (x 2) ^ 2 := by
        change (Matrix.diagonal (diagEntry x)).det = 1 + (x 2) ^ 2
        rw [Matrix.det_diagonal, Fin.prod_univ_four]
        simp [diagEntry]
      rw [hdet_eq]
      have hx2_sq : (x 2) ^ 2 ≤ 1 := by
        change (∑ j : Fin 4, (x j) ^ 2) - 1 ≤ 0 at hx
        have hle2 : (x 2) ^ 2 ≤ ∑ j : Fin 4, (x j) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin 4 => (x j) ^ 2)
            (fun j _ => sq_nonneg (x j)) (Finset.mem_univ 2)
        linarith
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by linarith)
    exact mul_le_mul hpow hdet (Real.sqrt_nonneg _) (Real.rpow_nonneg ht0.le _)
  have hint : ∫⁻ x in unitBall4.carrier,
      ENNReal.ofReal ((distToCO (metricG.mat x) (metricH.mat (t • x))
        (jacMat (fun y => t • y) x)) ^ (5 : ℝ) * Real.sqrt (metricG.mat x).det) ≤
      ENNReal.ofReal (t ^ (5 : ℝ) * 2) * volume unitBall4.carrier := by
    calc ∫⁻ x in unitBall4.carrier,
          ENNReal.ofReal ((distToCO (metricG.mat x) (metricH.mat (t • x))
            (jacMat (fun y => t • y) x)) ^ (5 : ℝ) * Real.sqrt (metricG.mat x).det)
        ≤ ∫⁻ _x in unitBall4.carrier, ENNReal.ofReal (t ^ (5 : ℝ) * 2) :=
          MeasureTheory.lintegral_mono_ae (ae_restrict_of_forall_mem hmeas hpt)
      _ = ENNReal.ofReal (t ^ (5 : ℝ) * 2) * volume unitBall4.carrier :=
          setLIntegral_const _ _
  refine hint.trans ?_
  have hvol_eq : volume unitBall4.carrier = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal hvol_lt.ne).symm
  rw [hvol_eq, ← ENNReal.ofReal_mul (by positivity)]
  have hreal : t ^ (5 : ℝ) * 2 * V ≤ (ε : ℝ) := by
    have ht5 : t ^ (5 : ℝ) ≤ t := by
      have : t ^ (5 : ℝ) = t ^ (5 : ℕ) := Real.rpow_natCast t 5
      rw [this]
      calc t ^ 5 = t * t ^ 4 := by ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le ht1) ht0.le
        _ = t := mul_one t
    have h1 : t * (2 * (V + 1)) ≤ (ε : ℝ) :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (V + 1))).mp ht_bound
    have h2 : t * (2 * V) ≤ t * (2 * (V + 1)) := by nlinarith
    nlinarith
  calc ENNReal.ofReal (t ^ (5 : ℝ) * 2 * V)
      ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hreal
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-! ### Part 2: No smooth conformal immersion from (unitBall4, metricG) to (unitBall4, metricH) -/

private noncomputable def pderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 4) (φ : (Fin 4 → ℝ) → E) (x : Fin 4 → ℝ) : E :=
  fderiv ℝ φ x (Pi.single i (1 : ℝ))

private def dot4 (u v : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, u a * v a

private lemma dot4_comm (u v : Fin 4 → ℝ) : dot4 u v = dot4 v u := by
  unfold dot4
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma pderiv_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (hφ : ContDiffAt ℝ ∞ φ x) (i : Fin 4) :
    ContDiffAt ℝ ∞ (pderiv i φ) x := by
  have h1 : ContDiffAt ℝ (∞ : ℕ∞ω) (fderiv ℝ φ) x :=
    hφ.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  exact (ContinuousLinearMap.apply ℝ E (Pi.single i (1 : ℝ))).contDiff.contDiffAt.comp x h1

private lemma pderiv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (hφ : ContDiffAt ℝ ∞ φ x) (i j : Fin 4) :
    pderiv i (pderiv j φ) x = pderiv j (pderiv i φ) x := by
  have hfd_cd : ContDiffAt ℝ (∞ : ℕ∞ω) (fderiv ℝ φ) x :=
    hφ.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  have hfd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    hfd_cd.differentiableAt (by simp)
  have h1 : pderiv i (pderiv j φ) x =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single j 1) := by
    unfold pderiv
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  have h2 : pderiv j (pderiv i φ) x =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single j 1) (Pi.single i 1) := by
    unfold pderiv
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact hφ.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
    (Pi.single i 1) (Pi.single j 1)

private lemma pderiv_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ ψ : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ} (h : φ =ᶠ[𝓝 x] ψ) (i : Fin 4) :
    pderiv i φ x = pderiv i ψ x := by
  unfold pderiv
  rw [h.fderiv_eq]

private lemma pderiv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 4) (c : E) (x : Fin 4 → ℝ) : pderiv i (fun _ => c) x = 0 := by
  simp [pderiv]

private lemma pderiv_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ ψ : (Fin 4 → ℝ) → E} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (i : Fin 4) :
    pderiv i (fun y => φ y + ψ y) x = pderiv i φ x + pderiv i ψ x := by
  unfold pderiv
  rw [fderiv_fun_add hφ hψ]
  rfl

private lemma pderiv_const_mul {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (c : ℝ) (i : Fin 4) :
    pderiv i (fun y => c * φ y) x = c * pderiv i φ x := by
  unfold pderiv
  rw [fderiv_const_mul hφ]
  rfl

private lemma pderiv_mul {φ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (i : Fin 4) :
    pderiv i (fun y => φ y * ψ y) x = pderiv i φ x * ψ x + φ x * pderiv i ψ x := by
  unfold pderiv
  rw [fderiv_fun_mul hφ hψ]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma pderiv_coord (i k : Fin 4) (x : Fin 4 → ℝ) :
    pderiv i (fun y : Fin 4 → ℝ => y k) x = if k = i then 1 else 0 := by
  unfold pderiv
  have h : HasFDerivAt (fun y : Fin 4 → ℝ => y k) (proj4 k) x :=
    (proj4 k).hasFDerivAt
  rw [h.fderiv]
  simp [proj4, Pi.single_apply]

private lemma pderiv_dot4 {u v : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {x : Fin 4 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 4) :
    pderiv i (fun y => dot4 (u y) (v y)) x =
      dot4 (pderiv i u x) (v x) + dot4 (u x) (pderiv i v x) := by
  unfold dot4 pderiv
  have hcoord : ∀ a : Fin 4,
      HasFDerivAt (fun y => u y a * v y a)
        ((u x a) • ((proj4 a).comp (fderiv ℝ v x)) +
         (v x a) • ((proj4 a).comp (fderiv ℝ u x))) x := by
    intro a
    have hua : HasFDerivAt (fun y => u y a) ((proj4 a).comp (fderiv ℝ u x)) x :=
      ((proj4 a).hasFDerivAt).comp x hu.hasFDerivAt
    have hva : HasFDerivAt (fun y => v y a) ((proj4 a).comp (fderiv ℝ v x)) x :=
      ((proj4 a).hasFDerivAt).comp x hv.hasFDerivAt
    exact hua.mul hva
  have hsum : HasFDerivAt (fun y => ∑ a : Fin 4, u y a * v y a)
      (∑ a : Fin 4, ((u x a) • ((proj4 a).comp (fderiv ℝ v x)) +
         (v x a) • ((proj4 a).comp (fderiv ℝ u x)))) x :=
    HasFDerivAt.fun_sum fun a _ => hcoord a
  rw [hsum.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    proj4, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma no_conformal_immersion :
    ¬ ∃ f, IsSmoothConformalImmersion unitBall4 metricG unitBall4 metricH f := by
  rintro ⟨f, ⟨⟨U, hU_open, hMU, hf_smooth⟩, _, _⟩, hconf⟩
  let W : Set (Fin 4 → ℝ) := {x | ballDefFn x < 0}
  have hW_open : IsOpen W := isOpen_lt ballDefFn_smooth.continuous continuous_const
  have hW_sub : W ⊆ unitBall4.carrier := fun x hx => show ballDefFn x ≤ 0 from le_of_lt hx
  have h0W : (0 : Fin 4 → ℝ) ∈ W := by
    change (∑ i : Fin 4, ((0 : Fin 4 → ℝ) i) ^ 2) - 1 < 0
    norm_num
  have hW_nhds : ∀ x ∈ W, W ∈ 𝓝 x := fun x hx => hW_open.mem_nhds hx
  have hf_cd : ∀ x ∈ W, ContDiffAt ℝ ∞ f x := fun x hx =>
    hf_smooth.contDiffAt (hU_open.mem_nhds (hMU (hW_sub hx)))
  let e : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun i => pderiv i f
  have he_cd : ∀ i, ∀ x ∈ W, ContDiffAt ℝ ∞ (e i) x :=
    fun i x hx => pderiv_contDiffAt (hf_cd x hx) i
  have he_symm : ∀ i j, ∀ x ∈ W, pderiv i (e j) x = pderiv j (e i) x :=
    fun i j x hx => pderiv_comm (hf_cd x hx) i j
  let μ : (Fin 4 → ℝ) → ℝ := fun x => dot4 (e 1 x) (e 1 x)
  have hμ_cd : ∀ x ∈ W, ContDiffAt ℝ ∞ μ x := by
    intro x hx
    unfold μ dot4
    refine ContDiffAt.sum fun a _ => ?_
    have ha : ContDiffAt ℝ ∞ (fun y => e 1 y a) x :=
      (proj4 a).contDiff.contDiffAt.comp x (he_cd 1 x hx)
    exact ha.mul ha
  have hdot_eq : ∀ x ∈ unitBall4.carrier, ∀ i j : Fin 4,
      dot4 (e i x) (e j x) = μ x * (if i = j then diagEntry x i else 0) := by
    intro x hx i j
    rcases hconf x hx with ⟨lam, R, hlam, ⟨hR, _⟩, hA⟩
    have hAtA : (jacMat f x).transpose * jacMat f x = (lam ^ 2) • metricG.mat x := by
      rw [hA, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
      have hR' : R.transpose * R = metricG.mat x := by simpa [metricH] using hR
      rw [hR']
    have hentry : ∀ p q : Fin 4, dot4 (e p x) (e q x) = lam ^ 2 * (metricG.mat x p q) := by
      intro p q
      have h1 := congr_fun (congr_fun hAtA p) q
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at h1
      have hcol : ∀ a r : Fin 4, jacMat f x a r = e r x a := by
        intro a r
        unfold jacMat e pderiv
        simp [LinearMap.toMatrix_apply]
      simp_rw [hcol] at h1
      exact h1
    have hμ_val : μ x = lam ^ 2 := by
      have := hentry 1 1
      simp only [metricG, Matrix.diagonal_apply_eq, diagEntry, Fin.reduceEq,
        ↓reduceIte, mul_one] at this
      exact this
    rw [hμ_val, hentry i j]
    simp only [metricG]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hij, hij]
  have hμ0_pos : 0 < μ 0 := by
    rcases hconf 0 (hW_sub h0W) with ⟨lam, R, hlam, ⟨hR, _⟩, hA⟩
    have hAtA : (jacMat f 0).transpose * jacMat f 0 = (lam ^ 2) • metricG.mat 0 := by
      rw [hA, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
      have hR' : R.transpose * R = metricG.mat 0 := by simpa [metricH] using hR
      rw [hR']
    have h1 := congr_fun (congr_fun hAtA 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      metricG, Matrix.diagonal_apply_eq, diagEntry, Fin.reduceEq, ↓reduceIte, mul_one] at h1
    have hcol : ∀ a : Fin 4, jacMat f 0 a 1 = e 1 0 a := by
      intro a; unfold jacMat e pderiv; simp [LinearMap.toMatrix_apply]
    simp_rw [hcol] at h1
    change 0 < dot4 (e 1 0) (e 1 0)
    unfold dot4
    rw [h1]
    positivity
  let gTilde : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ :=
    fun i j x => μ x * (if i = j then diagEntry x i else 0)
  have hgTilde_eq : ∀ i j, ∀ x ∈ W, dot4 (e i x) (e j x) = gTilde i j x :=
    fun i j x hx => hdot_eq x (hW_sub hx) i j
  have hkoszul : ∀ i j k, ∀ x ∈ W,
      dot4 (pderiv i (e j) x) (e k x) =
        (1 / 2 : ℝ) * (pderiv i (gTilde j k) x + pderiv j (gTilde i k) x -
          pderiv k (gTilde i j) x) := by
    intro i j k x hx
    have hdiff : ∀ p q r, pderiv p (gTilde q r) x =
        dot4 (pderiv p (e q) x) (e r x) + dot4 (e q x) (pderiv p (e r) x) := by
      intro p q r
      have hev : gTilde q r =ᶠ[𝓝 x] fun y => dot4 (e q y) (e r y) := by
        filter_upwards [hW_nhds x hx] with y hy
        exact (hgTilde_eq q r y hy).symm
      rw [pderiv_congr hev p]
      exact pderiv_dot4 ((he_cd q x hx).differentiableAt (by simp))
        ((he_cd r x hx).differentiableAt (by simp)) p
    rw [hdiff i j k, hdiff j i k, hdiff k i j]
    have s1 : pderiv j (e i) x = pderiv i (e j) x := he_symm j i x hx
    have s2 : pderiv k (e i) x = pderiv i (e k) x := he_symm k i x hx
    have s3 : pderiv k (e j) x = pderiv j (e k) x := he_symm k j x hx
    rw [s1, s2, s3]
    have c1 : dot4 (e j x) (pderiv i (e k) x) = dot4 (pderiv i (e k) x) (e j x) := dot4_comm _ _
    have c2 : dot4 (e i x) (pderiv j (e k) x) = dot4 (pderiv j (e k) x) (e i x) := dot4_comm _ _
    linarith
  -- Parseval identity at x = 0
  have hparseval : ∀ v w : Fin 4 → ℝ,
      ∑ m : Fin 4, dot4 v (e m 0) * dot4 w (e m 0) = μ 0 * dot4 v w := by
    let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun a m => e m 0 a)
    have hBtB : B.transpose * B = μ 0 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, B,
        Matrix.of_apply]
      have h := hgTilde_eq i j 0 h0W
      unfold dot4 at h
      simp only [gTilde, diagEntry] at h
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one] at h ⊢
        split_ifs at h with hi0
        · simp at h; exact h
        · simpa using h
      · simp [hij] at h ⊢
        exact h
    have hleft : ((μ 0)⁻¹ • B.transpose) * B = 1 := by
      rw [Matrix.smul_mul, hBtB, smul_smul, inv_mul_cancel₀ hμ0_pos.ne', one_smul]
    have hright : B * ((μ 0)⁻¹ • B.transpose) = 1 :=
      mul_eq_one_comm.mp hleft
    have hBBt : B * B.transpose = μ 0 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      have h1 := congr_arg (fun M => μ 0 • M) hright
      simp only [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hμ0_pos.ne', one_smul] at h1
      exact h1
    intro v w
    calc ∑ m : Fin 4, dot4 v (e m 0) * dot4 w (e m 0)
        = ∑ m : Fin 4, (∑ a : Fin 4, v a * B a m) * (∑ b : Fin 4, w b * B b m) := rfl
      _ = ∑ a : Fin 4, ∑ b : Fin 4, v a * w b * (∑ m : Fin 4, B a m * B b m) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ a : Fin 4, ∑ b : Fin 4, v a * w b * (if a = b then μ 0 else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hab := congr_fun (congr_fun hBBt a) b
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hab
          rw [hab]
      _ = μ 0 * dot4 v w := by
          unfold dot4
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
  -- Second derivative / sectional curvature identity at x = 0 for i ≠ j
  have hcurv : ∀ i j : Fin 4, i ≠ j →
      (1 / 2 : ℝ) * μ 0 * (pderiv i (pderiv i (gTilde j j)) 0 + pderiv j (pderiv j (gTilde i i)) 0) =
      ∑ m : Fin 4,
        (dot4 (pderiv j (e i) 0) (e m 0) * dot4 (pderiv i (e j) 0) (e m 0) -
         dot4 (pderiv i (e i) 0) (e m 0) * dot4 (pderiv j (e j) 0) (e m 0)) := by
    intro i j hij
    have hji : j ≠ i := hij.symm
    have hG1 : (fun x => dot4 (pderiv j (e i) x) (e j x)) =ᶠ[𝓝 0]
        fun x => (1 / 2 : ℝ) * pderiv i (gTilde j j) x := by
      filter_upwards [hW_nhds 0 h0W] with x hx
      rw [hkoszul j i j x hx]
      have h01 : gTilde i j = fun _ => (0 : ℝ) := by ext y; simp [gTilde, hij]
      have h02 : gTilde j i = fun _ => (0 : ℝ) := by ext y; simp [gTilde, hji]
      rw [h01, h02, pderiv_const]
      ring
    have hG2 : (fun x => dot4 (pderiv i (e i) x) (e j x)) =ᶠ[𝓝 0]
        fun x => -(1 / 2 : ℝ) * pderiv j (gTilde i i) x := by
      filter_upwards [hW_nhds 0 h0W] with x hx
      rw [hkoszul i i j x hx]
      have h01 : gTilde i j = fun _ => (0 : ℝ) := by ext y; simp [gTilde, hij]
      rw [h01, pderiv_const]
      ring
    have hgTilde_cd : ∀ k : Fin 4, ContDiffAt ℝ ∞ (gTilde k k) 0 := by
      intro k
      have h1 : gTilde k k = fun y => μ y * diagEntry y k := by ext y; simp [gTilde]
      rw [h1]
      refine (hμ_cd 0 h0W).mul ?_
      unfold diagEntry
      split_ifs
      · exact (contDiff_const.add ((contDiff_apply ℝ ℝ 2).pow 2)).contDiffAt
      · exact contDiff_const.contDiffAt
    have hD1 : pderiv i (fun x => dot4 (pderiv j (e i) x) (e j x)) 0 =
        (1 / 2 : ℝ) * pderiv i (pderiv i (gTilde j j)) 0 := by
      rw [pderiv_congr hG1 i]
      exact pderiv_const_mul ((pderiv_contDiffAt (hgTilde_cd j) i).differentiableAt (by simp)) _ i
    have hD2 : pderiv j (fun x => dot4 (pderiv i (e i) x) (e j x)) 0 =
        -(1 / 2 : ℝ) * pderiv j (pderiv j (gTilde i i)) 0 := by
      rw [pderiv_congr hG2 j]
      exact pderiv_const_mul ((pderiv_contDiffAt (hgTilde_cd i) j).differentiableAt (by simp)) _ j
    have hP1 : pderiv i (fun x => dot4 (pderiv j (e i) x) (e j x)) 0 =
        dot4 (pderiv i (pderiv j (e i)) 0) (e j 0) + dot4 (pderiv j (e i) 0) (pderiv i (e j) 0) :=
      pderiv_dot4 ((pderiv_contDiffAt (he_cd i 0 h0W) j).differentiableAt (by simp))
        ((he_cd j 0 h0W).differentiableAt (by simp)) i
    have hP2 : pderiv j (fun x => dot4 (pderiv i (e i) x) (e j x)) 0 =
        dot4 (pderiv j (pderiv i (e i)) 0) (e j 0) + dot4 (pderiv i (e i) 0) (pderiv j (e j) 0) :=
      pderiv_dot4 ((pderiv_contDiffAt (he_cd i 0 h0W) i).differentiableAt (by simp))
        ((he_cd j 0 h0W).differentiableAt (by simp)) j
    have hcomm : pderiv i (pderiv j (e i)) 0 = pderiv j (pderiv i (e i)) 0 :=
      pderiv_comm (he_cd i 0 h0W) i j
    have hsub : (1 / 2 : ℝ) * (pderiv i (pderiv i (gTilde j j)) 0 + pderiv j (pderiv j (gTilde i i)) 0) =
        dot4 (pderiv j (e i) 0) (pderiv i (e j) 0) - dot4 (pderiv i (e i) 0) (pderiv j (e j) 0) := by
      rw [hcomm] at hP1
      linarith [hD1, hD2, hP1, hP2]
    calc (1 / 2 : ℝ) * μ 0 * (pderiv i (pderiv i (gTilde j j)) 0 + pderiv j (pderiv j (gTilde i i)) 0)
        = μ 0 * ((1 / 2 : ℝ) * (pderiv i (pderiv i (gTilde j j)) 0 + pderiv j (pderiv j (gTilde i i)) 0)) := by ring
      _ = μ 0 * dot4 (pderiv j (e i) 0) (pderiv i (e j) 0) -
          μ 0 * dot4 (pderiv i (e i) 0) (pderiv j (e j) 0) := by rw [hsub]; ring
      _ = ∑ m : Fin 4, dot4 (pderiv j (e i) 0) (e m 0) * dot4 (pderiv i (e j) 0) (e m 0) -
          ∑ m : Fin 4, dot4 (pderiv i (e i) 0) (e m 0) * dot4 (pderiv j (e j) 0) (e m 0) := by
            rw [← hparseval, ← hparseval]
      _ = ∑ m : Fin 4,
            (dot4 (pderiv j (e i) 0) (e m 0) * dot4 (pderiv i (e j) 0) (e m 0) -
             dot4 (pderiv i (e i) 0) (e m 0) * dot4 (pderiv j (e j) 0) (e m 0)) := by
            rw [Finset.sum_sub_distrib]
  -- Evaluate first derivatives of gTilde at 0
  have hx2_diff : ∀ y : Fin 4 → ℝ, DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z 2) y :=
    fun y => (proj4 2).differentiableAt
  have h1x2_diff : ∀ y : Fin 4 → ℝ, DifferentiableAt ℝ (fun z : Fin 4 → ℝ => 1 + (z 2) ^ 2) y :=
    fun y => (differentiableAt_const _).add ((hx2_diff y).pow 2)
  have hd_1x2 : ∀ (p : Fin 4) (y : Fin 4 → ℝ),
      pderiv p (fun z : Fin 4 → ℝ => 1 + (z 2) ^ 2) y = if (2 : Fin 4) = p then 2 * y 2 else 0 := by
    intro p y
    have hsq : (fun z : Fin 4 → ℝ => 1 + (z 2) ^ 2) = fun z => 1 + z 2 * z 2 := by ext z; ring
    have hsq_diff : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z 2 * z 2) y :=
      (hx2_diff y).mul (hx2_diff y)
    rw [hsq, pderiv_add (differentiableAt_const (1 : ℝ)) hsq_diff p,
      pderiv_const, zero_add, pderiv_mul (hx2_diff y) (hx2_diff y) p, pderiv_coord p 2 y]
    split_ifs <;> ring
  have hd_1x2_0 : ∀ p : Fin 4, pderiv p (fun y : Fin 4 → ℝ => 1 + (y 2) ^ 2) 0 = 0 := by
    intro p
    rw [hd_1x2 p 0]
    simp
  have hd_diag : ∀ p k : Fin 4, pderiv p (gTilde k k) 0 = pderiv p μ 0 := by
    intro p k
    have h1 : gTilde k k = fun y => μ y * diagEntry y k := by ext y; simp [gTilde]
    rw [h1]
    unfold diagEntry
    split_ifs
    · rw [pderiv_mul ((hμ_cd 0 h0W).differentiableAt (by simp)) (h1x2_diff 0) p, hd_1x2_0 p]
      simp
    · simp
  have hd_off : ∀ p q r : Fin 4, q ≠ r → pderiv p (gTilde q r) 0 = 0 := by
    intro p q r hqr
    have h1 : gTilde q r = fun _ => (0 : ℝ) := by ext y; simp [gTilde, hqr]
    rw [h1, pderiv_const]
  -- Evaluate second derivatives of gTilde at 0
  have hdd_eq : ∀ p k : Fin 4,
      pderiv p (pderiv p (gTilde k k)) 0 =
        pderiv p (pderiv p μ) 0 + (if k = 0 ∧ p = 2 then 2 * μ 0 else 0) := by
    intro p k
    have h1 : gTilde k k = fun y => μ y * diagEntry y k := by ext y; simp [gTilde]
    rw [h1]
    by_cases hk0 : k = 0
    · subst hk0
      have heq1 : (fun y => μ y * diagEntry y 0) = fun y => μ y * (1 + (y 2) ^ 2) := by
        ext y; simp [diagEntry]
      rw [heq1]
      have hfirst : pderiv p (fun y => μ y * (1 + (y 2) ^ 2)) =ᶠ[𝓝 0]
          fun y => pderiv p μ y * (1 + (y 2) ^ 2) + μ y * (if 2 = p then 2 * y 2 else 0) := by
        filter_upwards [hW_nhds 0 h0W] with y hy
        rw [pderiv_mul ((hμ_cd y hy).differentiableAt (by simp)) (h1x2_diff y) p, hd_1x2 p y]
      rw [pderiv_congr hfirst p]
      have hA_diff : DifferentiableAt ℝ (fun y => pderiv p μ y * (1 + (y 2) ^ 2)) 0 :=
        ((pderiv_contDiffAt (hμ_cd 0 h0W) p).differentiableAt (by simp)).mul (h1x2_diff 0)
      have hB_diff : DifferentiableAt ℝ (fun y => μ y * (if (2 : Fin 4) = p then 2 * y 2 else 0)) 0 := by
        split_ifs
        · exact ((hμ_cd 0 h0W).differentiableAt (by simp)).mul ((hx2_diff 0).const_mul 2)
        · exact ((hμ_cd 0 h0W).differentiableAt (by simp)).mul (differentiableAt_const _)
      rw [pderiv_add hA_diff hB_diff p]
      have hA : pderiv p (fun y => pderiv p μ y * (1 + (y 2) ^ 2)) 0 = pderiv p (pderiv p μ) 0 := by
        rw [pderiv_mul ((pderiv_contDiffAt (hμ_cd 0 h0W) p).differentiableAt (by simp)) (h1x2_diff 0) p,
          hd_1x2_0 p]
        simp
      have hB : pderiv p (fun y => μ y * (if (2 : Fin 4) = p then 2 * y 2 else 0)) 0 =
          if (0 : Fin 4) = 0 ∧ p = 2 then 2 * μ 0 else 0 := by
        by_cases hp2 : p = 2
        · subst hp2
          simp only [↓reduceIte, true_and]
          rw [pderiv_mul ((hμ_cd 0 h0W).differentiableAt (by simp)) ((hx2_diff 0).const_mul 2) 2]
          rw [pderiv_const_mul (hx2_diff 0) 2 2, pderiv_coord 2 2 0]
          simp [mul_comm]
        · have hp2' : ¬ (2 : Fin 4) = p := fun h => hp2 h.symm
          simp only [hp2', ↓reduceIte, hp2, and_false, mul_zero]
          exact pderiv_const p 0 0
      rw [hA, hB]
    · simp only [diagEntry, hk0, ↓reduceIte, mul_one, false_and, add_zero]
  -- Evaluate Christoffel values at 0
  have hG0 : ∀ p q m : Fin 4,
      dot4 (pderiv p (e q) 0) (e m 0) =
        (1 / 2 : ℝ) * ((if q = m then pderiv p μ 0 else 0) +
          (if p = m then pderiv q μ 0 else 0) -
          (if p = q then pderiv m μ 0 else 0)) := by
    intro p q m
    rw [hkoszul p q m 0 h0W]
    have h1 : pderiv p (gTilde q m) 0 = if q = m then pderiv p μ 0 else 0 := by
      split_ifs with hqm
      · subst hqm; exact hd_diag p q
      · exact hd_off p q m hqm
    have h2 : pderiv q (gTilde p m) 0 = if p = m then pderiv q μ 0 else 0 := by
      split_ifs with hpm
      · subst hpm; exact hd_diag q p
      · exact hd_off q p m hpm
    have h3 : pderiv m (gTilde p q) 0 = if p = q then pderiv m μ 0 else 0 := by
      split_ifs with hpq
      · subst hpq; exact hd_diag m p
      · exact hd_off m p q hpq
    rw [h1, h2, h3]
  -- Combine the four pairs (0, 2), (1, 3), (0, 1), (2, 3)
  have h02 := hcurv 0 2 (by decide)
  have h13 := hcurv 1 3 (by decide)
  have h01 := hcurv 0 1 (by decide)
  have h23 := hcurv 2 3 (by decide)
  simp only [hdd_eq, hG0, Fin.sum_univ_four, Fin.reduceEq, ↓reduceIte,
    and_self, and_false, false_and] at h02 h13 h01 h23
  ring_nf at h02 h13 h01 h23
  have hsq : μ 0 ^ 2 = 0 := by linarith
  have hpos : 0 < μ 0 ^ 2 := sq_pos_of_pos hμ0_pos
  linarith

end OMA.P_mo_292695

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292695.main) := by
  intro hmain
  have hinf := OMA.P_mo_292695.conformalEnergy_inf_eq_zero
  have hex := hmain 4 (by omega) 5 (by norm_num)
    OMA.P_mo_292695.unitBall4 OMA.P_mo_292695.unitBall4
    OMA.P_mo_292695.metricG OMA.P_mo_292695.metricH hinf
  exact OMA.P_mo_292695.no_conformal_immersion hex
