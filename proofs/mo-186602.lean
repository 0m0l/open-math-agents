import OMAStatements.S_mo_186602
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

noncomputable section

open Set MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace DensityCounterexample

private abbrev I := Fin 32
private abbrev V := EuclideanSpace ℝ I
private abbrev unit (i : I) : V := EuclideanSpace.single i 1
private abbrev q : ℝ := 1 / 32
private abbrev w (i : I) : ℝ := (i.val : ℝ) + 1

private def term (a : ℕ → I) (k : ℕ) : V :=
  (q ^ k * (1 - q)) • unit (a k)

private theorem geom : Summable (fun k : ℕ ↦ q ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem termSummable (a : ℕ → I) : Summable (term a) :=
  (geom.mul_right (1 - q)).of_norm_bounded (fun k ↦ by
    rw [term, norm_smul, show ‖unit (a k)‖ = 1 by simp, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)])

private def code (a : ℕ → I) : V := ∑' k, term a k

private def dust : Set V := range code

private def affine (v : V) (c : ℝ) (x : V) := v + c • x

private def piece (i : I) : V → V := affine ((1 - q) • unit i) q

private theorem codeTail (a : ℕ → I) :
    code a = piece (a 0) (code (fun k ↦ a (k + 1))) := by
  unfold code
  rw [← (termSummable a).sum_add_tsum_nat_add 1, Finset.sum_range_one]
  change term a 0 + _ = ((1 - q) • unit (a 0)) + q • _
  rw [← (termSummable (fun k ↦ a (k + 1))).tsum_const_smul]
  congr 1
  · simp [term]
  · congr 1
    funext k
    simp [term, pow_succ', smul_smul, mul_assoc]

private theorem dustPieces : dust = ⋃ i : I, piece i '' dust := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact mem_iUnion.mpr ⟨a 0, _, mem_range_self _, (codeTail a).symm⟩
  · intro hx
    obtain ⟨i, _, ⟨a, rfl⟩, rfl⟩ := mem_iUnion.mp hx
    let b : ℕ → I := fun j ↦ match j with
      | 0 => i
      | k + 1 => a k
    exact ⟨b, by simpa [b] using codeTail b⟩

private theorem codeCoord (a : ℕ → I) (i : I) :
    code a i = Real.ofDigits (fun k ↦ if a k = i then (31 : I) else 0) := by
  change EuclideanSpace.proj i (∑' k, term a k) = _
  rw [ContinuousLinearMap.map_tsum _ (termSummable a)]
  unfold Real.ofDigits
  congr 1
  funext k
  simp only [term, Real.ofDigitsTerm, EuclideanSpace.coe_proj, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul]
  by_cases h : a k = i
  · simp [h, pow_succ, mul_comm]
    ring
  · simp [h, Ne.symm h]

private theorem coordinate01 {x : V} (hx : x ∈ dust) (i : I) : x i ∈ Icc 0 1 := by
  obtain ⟨a, rfl⟩ := hx
  rw [codeCoord]
  exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

private theorem dustCompact : IsCompact dust := by
  apply isCompact_range
  apply (EuclideanSpace.equiv I ℝ).symm.continuous.comp'
  apply continuous_pi
  intro i
  change Continuous (fun a ↦ code a i)
  simp only [codeCoord]
  apply Real.continuous_ofDigits.comp
  apply continuous_pi
  intro k
  exact (continuous_of_discreteTopology : Continuous (fun j : I ↦ if j = i then (31 : I) else 0)).comp
    (continuous_apply k : Continuous (fun a : ℕ → I ↦ a k))

private theorem unitDist (i j : I) : ‖unit i - unit j‖ ≤ 3 / 2 := by
  by_cases hij : i = j
  · subst j
    norm_num
  · have hh : ‖unit i - unit j‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have he : ∀ k : I, ((unit i - unit j) k) ^ 2 =
          (if k = i then (1 : ℝ) else 0) + if k = j then 1 else 0 := by
        intro k
        by_cases hi : k = i <;> by_cases hj : k = j <;>
          simp_all
      simp_rw [he]
      norm_num [Finset.sum_add_distrib]
    nlinarith [norm_nonneg (unit i - unit j)]

private theorem dustDist {x y : V} (hx : x ∈ dust) (hy : y ∈ dust) :
    dist x y ≤ 3 / 2 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [dist_eq_norm, code, code, ← (termSummable a).tsum_sub (termSummable b)]
  have hs : HasSum (fun k : ℕ ↦ q ^ k * ((1 - q) * (3 / 2))) (3 / 2) := by
    have h : (∑' k : ℕ, q ^ k * ((1 - q) * (3 / 2))) = 3 / 2 := by
      rw [geom.tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hsum := (geom.mul_right ((1 - q) * (3 / 2))).hasSum
    rwa [h] at hsum
  refine tsum_of_norm_bounded hs fun k ↦ ?_
  rw [term, term, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (unitDist _ _) (by positivity)

private theorem affineDist (v x y : V) {c : ℝ} (hc : 0 ≤ c) :
    dist (affine v c x) (affine v c y) = c * dist x y := by
  simp [affine, dist_eq_norm, ← smul_sub, norm_smul, abs_of_nonneg hc]

private theorem affineMeasure (v : V) {c : ℝ} (hc : 0 < c) (A : Set V) :
    μH[1] (affine v c '' A) = ENNReal.ofReal c * μH[1] A := by
  have he : affine v c '' A = (IsometryEquiv.addLeft v) '' ((c • ·) '' A) := by
    rw [image_image]
    rfl
  rw [he, IsometryEquiv.hausdorffMeasure_image, Set.image_smul,
    Measure.hausdorffMeasure_smul₀ zero_le_one hc.ne']
  simp [Real.nnnorm_of_nonneg hc.le, ENNReal.ofReal, Real.toNNReal_of_nonneg hc.le]

private theorem coordinateDist (x y : V) (i : I) :
    |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (x - y) i

private theorem pieceSep {i j : I} (hij : i ≠ j) {x y : V}
    (hx : x ∈ dust) (hy : y ∈ dust) :
    15 / 16 ≤ dist (piece i x) (piece j y) := by
  have h : |1 - q + q * x i - q * y i| ≤ dist (piece i x) (piece j y) := by
    simpa [piece, affine, hij] using coordinateDist (piece i x) (piece j y) i
  have hxi := coordinate01 hx i
  have hyi := coordinate01 hy i
  have hb : (15 / 16 : ℝ) ≤ 1 - q + q * x i - q * y i := by
    norm_num
    linarith [hxi.1, hyi.2]
  exact hb.trans ((le_abs_self _).trans h)

private def linearProjection : V →L[ℝ] ℝ := ∑ i : I, w i • EuclideanSpace.proj i

private theorem projUnit (i : I) : linearProjection (unit i) = w i := by
  simp [linearProjection, PiLp.single_apply, mul_ite, eq_comm]

private theorem projCode (a : ℕ → I) : linearProjection (code a) = 1 + 31 * Real.ofDigits a := by
  rw [code, ContinuousLinearMap.map_tsum _ (termSummable a)]
  have he (k : ℕ) : linearProjection (term a k) =
      q ^ k * (1 - q) + 31 * Real.ofDigitsTerm a k := by
    rw [term, map_smul, projUnit, Real.ofDigitsTerm, smul_eq_mul, pow_succ]
    simp only [Nat.cast_ofNat, div_pow]
    ring
  simp_rw [he]
  rw [Summable.tsum_add (geom.mul_right _) (Real.summable_ofDigitsTerm.mul_left _),
    geom.tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    Real.summable_ofDigitsTerm.tsum_mul_left]
  norm_num [Real.ofDigits]

private theorem affineComp (v u : V) (c d : ℝ) (x : V) :
    affine v c (affine u d x) = affine (v + c • u) (c * d) x := by
  simp [affine, smul_add, smul_smul, add_assoc]

/-- Centers of all cylinders at a fixed depth, listed with multiplicity. -/
private def centers : (n : ℕ) → (Fin n → I) → V
  | 0, _ => 0
  | n+1, b => (1 - q) • unit (b 0) + q • centers n (fun i ↦ b i.succ)

private theorem codePrefix (a : ℕ → I) (n : ℕ) :
    code a = affine (centers n (fun i ↦ a i.val)) (q ^ n) (code (fun k ↦ a (k + n))) := by
  induction n generalizing a with
  | zero => simp [centers, affine]
  | succ n ih =>
    conv_lhs => rw [codeTail a, ih (fun k ↦ a (k + 1))]
    simp [piece, affineComp, centers, pow_succ', Nat.add_assoc, Nat.add_comm 1 n]

private theorem dustFinite : μH[1] dust ≤ ENNReal.ofReal (3 / 2) := by
  let C (n : ℕ) (b : Fin n → I) := affine (centers n b) (q ^ n) '' dust
  let R (n : ℕ) := ENNReal.ofReal ((3 / 2) * q ^ n)
  have hq : Tendsto (fun n : ℕ ↦ q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hR : Tendsto R atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hq : Tendsto (fun n ↦ (3 / 2 : ℝ) * q ^ n) atTop (𝓝 ((3 / 2) * 0)))
    change Tendsto (ENNReal.ofReal ∘ fun n ↦ (3 / 2 : ℝ) * q ^ n) atTop (𝓝 0)
    simpa only [mul_zero, ENNReal.ofReal_zero] using h
  have hdiam (n) (b : Fin n → I) : ediam (C n b) ≤ R n := by
    apply ediam_le
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [edist_dist, affineDist _ _ _ (by positivity)]
    dsimp [R]
    rw [mul_comm (3 / 2) (q ^ n)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (dustDist hx hy) (by positivity))
  have hcov (n) : dust ⊆ ⋃ b, C n b := by
    rintro _ ⟨a, rfl⟩
    exact mem_iUnion.mpr ⟨fun i ↦ a i.val, _, mem_range_self _, (codePrefix a n).symm⟩
  apply (Measure.hausdorffMeasure_le_liminf_sum 1 dust R hR C
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov)).trans
  have h (n : ℕ) : (∑ b : Fin n → I, ediam (C n b) ^ (1 : ℝ)) ≤
      ENNReal.ofReal (3 / 2) := by
    calc
      _ ≤ ∑ _b : Fin n → I, R n := Finset.sum_le_sum (fun b _ ↦ by simpa using hdiam n b)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, R, Nat.cast_pow, Nat.cast_ofNat]
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
        have hq' : ENNReal.ofReal q * 32 = 1 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32)]
          simpa using (ENNReal.div_mul_cancel (b := 1) (a := 32) (by norm_num) (by simp))
        rw [mul_comm (ENNReal.ofReal (3 / 2)), ← mul_assoc, ← mul_pow, mul_comm 32, hq', one_pow,
          one_mul]
  exact (liminf_le_liminf (Eventually.of_forall h)).trans_eq (liminf_const _)

private theorem massBound (x : V) (hx : x ∈ dust) {r : ℝ} (hr : 0 < r) :
    μH[1] (dust ∩ ball x r) ≤ ENNReal.ofReal ((8 / 5) * r) := by
  have hq : Tendsto (fun n : ℕ ↦ (15 / 16 : ℝ) * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ q) (by norm_num) :
        Tendsto (fun n : ℕ ↦ q ^ n) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ ↦ (15 / 16 : ℝ) * q ^ n) atTop (𝓝 ((15 / 16) * 0)))
  obtain ⟨n, hn⟩ := (hq.eventually (gt_mem_nhds hr)).exists
  clear hq
  suffices ∀ n : ℕ, ∀ x ∈ dust, ∀ r : ℝ, 0 < r → (15 / 16) * q ^ n ≤ r →
      μH[1] (dust ∩ ball x r) ≤ ENNReal.ofReal ((8 / 5) * r) by
    exact this n x hx r hr hn.le
  intro n
  induction n with
  | zero =>
    intro x hx r hr h
    apply (measure_mono inter_subset_left).trans (dustFinite.trans _)
    apply ENNReal.ofReal_le_ofReal
    norm_num at h ⊢
    linarith
  | succ n ih =>
    intro x hx r hr h
    by_cases hlarge : (15 / 16 : ℝ) ≤ r
    · apply (measure_mono inter_subset_left).trans (dustFinite.trans _)
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [dustPieces] at hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    have hsub : dust ∩ ball (piece i y) r ⊆ piece i '' (dust ∩ ball y (r / q)) := by
      rintro z ⟨hz, hb⟩
      rw [dustPieces] at hz
      obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.mp hz
      have hij : j = i := by
        by_contra hji
        exact hlarge (le_trans (pieceSep hji hw hy) (mem_ball.mp hb).le)
      subst j
      refine ⟨w, ⟨hw, mem_ball.mpr ((lt_div_iff₀ (by norm_num : 0 < q)).2 ?_)⟩, rfl⟩
      rw [mul_comm, ← affineDist _ _ _ (by norm_num : 0 ≤ q)]
      exact mem_ball.mp hb
    have hsmall : (15 / 16) * q ^ n ≤ r / q := by
      apply (le_div_iff₀ (by norm_num : 0 < q)).2
      simpa [pow_succ, mul_assoc] using h
    refine (measure_mono hsub).trans ?_
    rw [piece, affineMeasure _ (by norm_num : 0 < q)]
    refine (mul_le_mul_right (ih y hy (r / q) (by positivity) hsmall) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ q)]
    congr 1
    ring

private abbrev eps : ℝ := 1 / 100

private def flatten : V →L[ℝ] V :=
  eps • ContinuousLinearMap.id ℝ V +
    (linearProjection - eps • EuclideanSpace.proj (0 : I)).smulRight (unit 0)

private theorem flattenFormula (x : V) :
    flatten x = eps • x + (linearProjection x - eps * x 0) • unit 0 := by
  simp [flatten, ContinuousLinearMap.smulRight_apply]

@[simp] private theorem flattenZero (x : V) : flatten x 0 = linearProjection x := by
  rw [flattenFormula]
  simp

private theorem flattenOther (x : V) (i : I) (hi : i ≠ 0) :
    flatten x i = eps * x i := by simp [flattenFormula, hi]

private theorem flattenBij : Function.Bijective flatten := by
  change Function.Bijective flatten.toLinearMap
  have hi : Function.Injective flatten.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change flatten x = 0 at hx
    have hother (i : I) (hi : i ≠ 0) : x i = 0 := by
      have hh := congr_arg (fun y : V ↦ y i) hx
      rw [flattenOther x i hi] at hh
      norm_num at hh
      exact hh
    have he : x = x 0 • unit 0 := by
      ext i
      by_cases hi : i = 0
      · subst i
        simp
      · simp [hi, hother i hi]
    have h0 := congr_arg (fun y : V ↦ y 0) hx
    rw [flattenZero, he, map_smul, projUnit] at h0
    simp at h0
    rw [he, show x 0 = 0 by simpa [w] using h0, zero_smul]
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

private def flatDust : Set V := flatten '' dust

private theorem flatMass : ENNReal.ofReal 31 ≤ μH[1] flatDust := by
  have hsub : Icc (1 : ℝ) 32 ⊆ (fun x : V ↦ x 0) '' flatDust := by
    intro t ht
    have hs : (t - 1) / 31 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨a, _, ha⟩ := Real.ofDigits_SurjOn (b := 32) (by decide) hs
    exact ⟨flatten (code a), ⟨_, mem_range_self _, rfl⟩, by
      change flatten (code a) 0 = t
      rw [flattenZero, projCode, ha]
      ring⟩
  have hp : LipschitzWith 1 (fun x : V ↦ x 0) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [Real.dist_eq] using coordinateDist x y 0
  have h := (measure_mono (μ := (μH[1] : Measure ℝ)) hsub).trans
    (hp.hausdorffMeasure_image_le zero_le_one flatDust)
  norm_num [hausdorffMeasure_real, Real.volume_Icc] at h ⊢
  exact h

private theorem dustPositive : 0 < μH[1] dust := by
  have h := flatten.lipschitz.hausdorffMeasure_image_le zero_le_one dust
  by_contra! hn
  rw [le_zero_iff.mp hn, mul_zero] at h
  exact (by norm_num : (0 : ℝ≥0∞) < ENNReal.ofReal 31).not_ge (flatMass.trans h)

private theorem middleDist (a : ℕ → I) (ha : a 0 = 15) {y : V} (hy : y ∈ dust) :
    dist (flatten (code a)) (flatten y) < 17 := by
  have hw (x : V) (hx : x ∈ dust) : linearProjection x ∈ Icc 1 32 := by
    obtain ⟨b, rfl⟩ := hx
    rw [projCode]
    exact ⟨by linarith [Real.ofDigits_nonneg b], by linarith [Real.ofDigits_le_one b]⟩
  have hc : linearProjection (code a) ∈ Icc (31 / 2) 17 := by
    rw [codeTail a, piece, affine, map_add, map_smul, map_smul, projUnit, ha]
    have h := hw _ (mem_range_self (fun k ↦ a (k + 1)))
    norm_num [w] at *
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hd := dustDist (mem_range_self a) hy
  have hz := coordinateDist (code a) y 0
  have hp : |linearProjection (code a) - linearProjection y| ≤ 33 / 2 := by
    exact abs_le.mpr ⟨by linarith [hc.1, (hw y hy).2], by linarith [hc.2, (hw y hy).1]⟩
  rw [dist_eq_norm, ← map_sub, flattenFormula]
  apply (norm_add_le ..).trans_lt
  rw [norm_smul, norm_smul, show ‖unit 0‖ = 1 by simp, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < eps), map_sub]
  have hh := abs_sub (linearProjection (code a) - linearProjection y) (eps * ((code a) 0 - y 0))
  rw [abs_mul, abs_of_pos (by norm_num : 0 < eps)] at hh
  change |(linearProjection (code a) - linearProjection y) - eps * (code a 0 - y 0)| ≤ _ at hh
  rw [← dist_eq_norm]
  change eps * dist (code a) y + |linearProjection (code a) - linearProjection y -
    eps * (code a 0 - y 0)| < 17
  norm_num at hh ⊢
  linarith

/-- The addresses that never use the middle digit after the given index. -/
private def bad (n : ℕ) : Set V :=
  {x | ∃ a : ℕ → I, code a = x ∧ ∀ k ≥ n, a k ≠ 15}

private theorem badSub (n : ℕ) : bad n ⊆ dust := by
  rintro x ⟨a, rfl, _⟩
  exact mem_range_self a

private theorem badNull (n : ℕ) : μH[1] (bad n) = 0 := by
  induction n with
  | zero =>
    let J := {i : I // i ≠ 15}
    have hsub : bad 0 ⊆ ⋃ j : J, piece j.val '' bad 0 := by
      rintro x ⟨a, rfl, ha⟩
      refine mem_iUnion.mpr ⟨⟨a 0, ha 0 le_rfl⟩, code (fun k ↦ a (k + 1)), ?_, (codeTail a).symm⟩
      exact ⟨_, rfl, fun k _ ↦ ha _ (Nat.zero_le _)⟩
    have hl := (measure_mono (μ := (μH[1] : Measure V)) hsub).trans (measure_iUnion_le (fun j : J ↦ piece j.val '' bad 0))
    simp_rw [piece, affineMeasure _ (by norm_num : 0 < q)] at hl
    have hc : Fintype.card J = 31 := by decide
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, ← mul_assoc] at hl
    have hfactor : (31 : ℝ≥0∞) * ENNReal.ofReal q < 1 := by
      have hf : (31 : ℝ) * q < 1 := by norm_num
      simpa [ENNReal.ofReal_mul] using
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr hf
    have hfin : μH[1] (bad 0) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono (badSub 0)).trans dustFinite)
    by_contra hn
    exact (not_lt_of_ge hl)
      (by simpa [mul_comm] using ENNReal.mul_lt_mul_right hn hfin hfactor)
  | succ n ih =>
    have hsub : bad (n + 1) ⊆ ⋃ j : I, piece j '' bad n := by
      rintro x ⟨a, rfl, ha⟩
      refine mem_iUnion.mpr ⟨a 0, code (fun k ↦ a (k + 1)), ?_, (codeTail a).symm⟩
      exact ⟨_, rfl, fun k hk ↦ ha _ (Nat.succ_le_succ hk)⟩
    have hl := (measure_mono (μ := (μH[1] : Measure V)) hsub).trans (measure_iUnion_le (fun j : I ↦ piece j '' bad n))
    simp_rw [piece, affineMeasure _ (by norm_num : 0 < q), ih, mul_zero, tsum_zero] at hl
    exact le_zero_iff.mp hl

set_option maxRecDepth 2048 in
private theorem flatBall (a : ℕ → I) {n : ℕ} (ha : a n = 15) :
    ENNReal.ofReal (q ^ n) * ENNReal.ofReal 31 ≤
      μH[1] (flatDust ∩ ball (flatten (code a)) (17 * q ^ n)) := by
  let v := centers n (fun i ↦ a i.val)
  have hsub : affine v (q ^ n) '' dust ⊆ dust := by
    clear ha
    induction n generalizing a with
    | zero =>
      rintro _ ⟨y, hy, rfl⟩
      simpa [v, centers, affine] using hy
    | succ n ih =>
      rintro _ ⟨y, hy, rfl⟩
      rw [show affine v (q ^ (n + 1)) y =
          piece (a 0) (affine (centers n (fun i ↦ a (i.val + 1))) (q ^ n) y) by
        simp [v, piece, centers, affineComp, pow_succ', Fin.val_succ]]
      rw [dustPieces]
      exact mem_iUnion.mpr ⟨a 0, _, ih (fun k ↦ a (k + 1)) ⟨y, hy, rfl⟩, rfl⟩
  have hflat : affine (flatten v) (q ^ n) '' flatDust ⊆
      flatDust ∩ ball (flatten (code a)) (17 * q ^ n) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨affine v (q ^ n) y, hsub ⟨y, hy, rfl⟩, ?_⟩
      simp [affine, map_smul]
    · have hr := middleDist (fun k ↦ a (k + n)) (by simpa using ha) hy
      have hcode : code a = affine v (q ^ n) (code (fun k ↦ a (k + n))) := codePrefix a n
      rw [mem_ball, hcode]
      change dist (affine (flatten v) (q ^ n) (flatten y))
        (flatten (affine v (q ^ n) (code (fun k ↦ a (k + n))))) < _
      rw [show flatten (affine v (q ^ n) (code (fun k ↦ a (k + n)))) =
          affine (flatten v) (q ^ n) (flatten (code (fun k ↦ a (k + n)))) by simp [affine]]
      rw [affineDist _ _ _ (by positivity), dist_comm (flatten y), mul_comm 17]
      exact mul_lt_mul_of_pos_left hr (by positivity)
  have ht := measure_mono (μ := (μH[1] : Measure V)) hflat
  rw [affineMeasure _ (by positivity)] at ht
  exact (mul_le_mul_right flatMass _).trans ht

private theorem upper (x : V) (hx : x ∈ dust) :
    OMA.S_mo_186602.upperDensity 1 dust x ≤ ENNReal.ofReal (4 / 5) := by
  unfold OMA.S_mo_186602.upperDensity
  refine (iInf_le_of_le 1 (iInf_le_of_le (by norm_num : (0 : ℝ) < 1) ?_))
  refine iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun _ ↦ ?_
  rw [ENNReal.rpow_one, ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  convert massBound x hx hr using 2
  ring

private theorem lower (a : ℕ → I) (ha : ∀ n, ∃ k ≥ n, a k = 15) :
    ENNReal.ofReal (9 / 10) ≤ OMA.S_mo_186602.upperDensity 1 flatDust (flatten (code a)) := by
  unfold OMA.S_mo_186602.upperDensity
  refine le_iInf fun δ ↦ le_iInf fun hδ ↦ ?_
  have hq : Tendsto (fun n : ℕ ↦ 17 * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ q) (by norm_num) :
        Tendsto (fun n : ℕ ↦ q ^ n) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ ↦ (17 : ℝ) * q ^ n) atTop (𝓝 (17 * 0)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hq.eventually (gt_mem_nhds hδ))
  obtain ⟨n, hn, hmid⟩ := ha N
  let r := 17 * q ^ n
  have hr : 0 < r := by positivity
  refine le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le (hN n hn) ?_))
  rw [ENNReal.rpow_one, ENNReal.le_div_iff_mul_le (Or.inl (by positivity : ENNReal.ofReal (2 * r) ≠ 0))
      (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  refine le_trans ?_ (flatBall a hmid)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ q ^ n)]
  exact ENNReal.ofReal_le_ofReal (by dsimp [r]; nlinarith [show 0 ≤ q ^ n by positivity])

private theorem fails :
    ¬ ∀ᵐ x ∂(μH[1].restrict dust),
      OMA.S_mo_186602.upperDensity 1 dust x = OMA.S_mo_186602.upperDensity 1 flatDust (flatten x) := by
  intro he
  have hm : MeasurableSet dust := dustCompact.isClosed.measurableSet
  let μ : Measure V := μH[1].restrict dust
  have hne : μ ≠ 0 := by
    intro hzero
    have hh : μ univ = μH[1] dust := by simp [μ, Measure.restrict_apply]
    simp only [hzero, Measure.coe_zero, Pi.zero_apply] at hh
    exact dustPositive.ne' hh.symm
  let : NeBot (ae μ) := ae_neBot.2 hne
  have hnull : μ (⋃ n, bad n) = 0 := by
    exact le_zero_iff.mp ((Measure.restrict_le_self (μ := (μH[1] : Measure V)) (⋃ n, bad n)).trans
      (by simp [badNull]))
  have hgood : ∀ᵐ x ∂μ, x ∉ ⋃ n, bad n := ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)
  have hall : ∀ᵐ x ∂μ, x ∈ dust ∧ x ∉ (⋃ n, bad n) ∧
      OMA.S_mo_186602.upperDensity 1 dust x = OMA.S_mo_186602.upperDensity 1 flatDust (flatten x) := by
    filter_upwards [ae_restrict_mem (μ := (μH[1] : Measure V)) hm, hgood, he] with x hx hg hEq
    exact ⟨hx, hg, hEq⟩
  obtain ⟨x, hx, hgoodx, heqx⟩ := hall.exists
  obtain ⟨a, rfl⟩ := hx
  have ha (n : ℕ) : ∃ k ≥ n, a k = 15 := by
    by_contra! hn
    exact hgoodx (mem_iUnion.mpr ⟨n, a, rfl, hn⟩)
  have h := (lower a ha).trans (heqx ▸ upper (code a) (mem_range_self a))
  norm_num at h

end DensityCounterexample

open DensityCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186602.main) := by
  intro h
  apply fails
  refine h 32 1 dust flatten (by norm_num) dustCompact.isClosed.measurableSet dustPositive
    (dustFinite.trans_lt ENNReal.ofReal_lt_top) flatten.contDiff ?_
  intro x
  simpa using flattenBij
