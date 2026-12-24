import OMAStatements.S_mo_186602
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

noncomputable section

open Set MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace DensityCounterexample

private abbrev q0 := Fin 32
private abbrev q1 := EuclideanSpace ℝ q0
private abbrev q2 (i : q0) : q1 := EuclideanSpace.single i 1
private abbrev q3 : ℝ := 1 / 32
private abbrev q4 (i : q0) : ℝ := (i.val : ℝ) + 1

private def q5 (a : ℕ → q0) (k : ℕ) : q1 :=
  (q3 ^ k * (1 - q3)) • q2 (a k)

private theorem q6 : Summable (fun k : ℕ ↦ q3 ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem q7 (a : ℕ → q0) : Summable (q5 a) :=
  (q6.mul_right (1 - q3)).of_norm_bounded (fun k ↦ by
    rw [q5, norm_smul, show ‖q2 (a k)‖ = 1 by simp, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)])

private def q8 (a : ℕ → q0) : q1 := ∑' k, q5 a k

private def q9 : Set q1 := range q8

private def q10 (v : q1) (c : ℝ) (x : q1) := v + c • x

private def q11 (i : q0) : q1 → q1 := q10 ((1 - q3) • q2 i) q3

private theorem q12 (a : ℕ → q0) :
    q8 a = q11 (a 0) (q8 (fun k ↦ a (k + 1))) := by
  unfold q8
  rw [← (q7 a).sum_add_tsum_nat_add 1, Finset.sum_range_one]
  change q5 a 0 + _ = ((1 - q3) • q2 (a 0)) + q3 • _
  rw [← (q7 (fun k ↦ a (k + 1))).tsum_const_smul]
  congr 1
  · simp [q5]
  · congr 1
    funext k
    simp [q5, pow_succ', smul_smul, mul_assoc]

private theorem q13 : q9 = ⋃ i : q0, q11 i '' q9 := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact mem_iUnion.mpr ⟨a 0, _, mem_range_self _, (q12 a).symm⟩
  · intro hx
    obtain ⟨i, _, ⟨a, rfl⟩, rfl⟩ := mem_iUnion.mp hx
    let b : ℕ → q0 := fun j ↦ match j with
      | 0 => i
      | k + 1 => a k
    exact ⟨b, by simpa [b] using q12 b⟩

private theorem q14 (a : ℕ → q0) (i : q0) :
    q8 a i = Real.ofDigits (fun k ↦ if a k = i then (31 : q0) else 0) := by
  change EuclideanSpace.proj i (∑' k, q5 a k) = _
  rw [ContinuousLinearMap.map_tsum _ (q7 a)]
  unfold Real.ofDigits
  congr 1
  funext k
  simp only [q5, Real.ofDigitsTerm, EuclideanSpace.coe_proj, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul]
  by_cases h : a k = i
  · simp [h, pow_succ, mul_comm]
    ring
  · simp [h, Ne.symm h]

private theorem q15 {x : q1} (hx : x ∈ q9) (i : q0) : x i ∈ Icc 0 1 := by
  obtain ⟨a, rfl⟩ := hx
  rw [q14]
  exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

private theorem q16 : IsCompact q9 := by
  apply isCompact_range
  apply (EuclideanSpace.equiv q0 ℝ).symm.continuous.comp'
  apply continuous_pi
  intro i
  change Continuous (fun a ↦ q8 a i)
  simp only [q14]
  apply Real.continuous_ofDigits.comp
  apply continuous_pi
  intro k
  exact (continuous_of_discreteTopology : Continuous (fun j : q0 ↦ if j = i then (31 : q0) else 0)).comp
    (continuous_apply k : Continuous (fun a : ℕ → q0 ↦ a k))

private theorem q17 (i j : q0) : ‖q2 i - q2 j‖ ≤ 3 / 2 := by
  by_cases hij : i = j
  · subst j
    norm_num
  · have hh : ‖q2 i - q2 j‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have he : ∀ k : q0, ((q2 i - q2 j) k) ^ 2 =
          (if k = i then (1 : ℝ) else 0) + if k = j then 1 else 0 := by
        intro k
        by_cases hi : k = i <;> by_cases hj : k = j <;>
          simp_all
      simp_rw [he]
      norm_num [Finset.sum_add_distrib]
    nlinarith [norm_nonneg (q2 i - q2 j)]

private theorem q18 {x y : q1} (hx : x ∈ q9) (hy : y ∈ q9) :
    dist x y ≤ 3 / 2 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [dist_eq_norm, q8, q8, ← (q7 a).tsum_sub (q7 b)]
  have hs : HasSum (fun k : ℕ ↦ q3 ^ k * ((1 - q3) * (3 / 2))) (3 / 2) := by
    have h : (∑' k : ℕ, q3 ^ k * ((1 - q3) * (3 / 2))) = 3 / 2 := by
      rw [q6.tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hsum := (q6.mul_right ((1 - q3) * (3 / 2))).hasSum
    rwa [h] at hsum
  refine tsum_of_norm_bounded hs fun k ↦ ?_
  rw [q5, q5, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (q17 _ _) (by positivity)

private theorem q19 (v x y : q1) {c : ℝ} (hc : 0 ≤ c) :
    dist (q10 v c x) (q10 v c y) = c * dist x y := by
  simp [q10, dist_eq_norm, ← smul_sub, norm_smul, abs_of_nonneg hc]

private theorem q20 (v : q1) {c : ℝ} (hc : 0 < c) (A : Set q1) :
    μH[1] (q10 v c '' A) = ENNReal.ofReal c * μH[1] A := by
  have he : q10 v c '' A = (IsometryEquiv.addLeft v) '' ((c • ·) '' A) := by
    rw [image_image]
    rfl
  rw [he, IsometryEquiv.hausdorffMeasure_image, Set.image_smul,
    Measure.hausdorffMeasure_smul₀ zero_le_one hc.ne']
  simp [Real.nnnorm_of_nonneg hc.le, ENNReal.ofReal, Real.toNNReal_of_nonneg hc.le]

private theorem q21 (x y : q1) (i : q0) :
    |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (x - y) i

private theorem q22 {i j : q0} (hij : i ≠ j) {x y : q1}
    (hx : x ∈ q9) (hy : y ∈ q9) :
    15 / 16 ≤ dist (q11 i x) (q11 j y) := by
  have h : |1 - q3 + q3 * x i - q3 * y i| ≤ dist (q11 i x) (q11 j y) := by
    simpa [q11, q10, hij] using q21 (q11 i x) (q11 j y) i
  have hxi := q15 hx i
  have hyi := q15 hy i
  have hb : (15 / 16 : ℝ) ≤ 1 - q3 + q3 * x i - q3 * y i := by
    norm_num
    linarith [hxi.1, hyi.2]
  exact hb.trans ((le_abs_self _).trans h)

private def q23 : q1 →L[ℝ] ℝ := ∑ i : q0, q4 i • EuclideanSpace.proj i

private theorem q24 (i : q0) : q23 (q2 i) = q4 i := by
  simp [q23, PiLp.single_apply, mul_ite, eq_comm]

private theorem q25 (a : ℕ → q0) : q23 (q8 a) = 1 + 31 * Real.ofDigits a := by
  rw [q8, ContinuousLinearMap.map_tsum _ (q7 a)]
  have he (k : ℕ) : q23 (q5 a k) =
      q3 ^ k * (1 - q3) + 31 * Real.ofDigitsTerm a k := by
    rw [q5, map_smul, q24, Real.ofDigitsTerm, smul_eq_mul, pow_succ]
    simp only [Nat.cast_ofNat, div_pow]
    ring
  simp_rw [he]
  rw [Summable.tsum_add (q6.mul_right _) (Real.summable_ofDigitsTerm.mul_left _),
    q6.tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    Real.summable_ofDigitsTerm.tsum_mul_left]
  norm_num [Real.ofDigits]

private theorem q26 (v u : q1) (c d : ℝ) (x : q1) :
    q10 v c (q10 u d x) = q10 (v + c • u) (c * d) x := by
  simp [q10, smul_add, smul_smul, add_assoc]

/-- Centers of all cylinders at a fixed depth, listed with multiplicity. -/
private def q27 : (n : ℕ) → (Fin n → q0) → q1
  | 0, _ => 0
  | n+1, b => (1 - q3) • q2 (b 0) + q3 • q27 n (fun i ↦ b i.succ)

private theorem q28 (a : ℕ → q0) (n : ℕ) :
    q8 a = q10 (q27 n (fun i ↦ a i.val)) (q3 ^ n) (q8 (fun k ↦ a (k + n))) := by
  induction n generalizing a with
  | zero => simp [q27, q10]
  | succ n ih =>
    conv_lhs => rw [q12 a, ih (fun k ↦ a (k + 1))]
    simp [q11, q26, q27, pow_succ', Nat.add_assoc, Nat.add_comm 1 n]

private theorem q29 : μH[1] q9 ≤ ENNReal.ofReal (3 / 2) := by
  let C (n : ℕ) (b : Fin n → q0) := q10 (q27 n b) (q3 ^ n) '' q9
  let R (n : ℕ) := ENNReal.ofReal ((3 / 2) * q3 ^ n)
  have hq : Tendsto (fun n : ℕ ↦ q3 ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hR : Tendsto R atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hq : Tendsto (fun n ↦ (3 / 2 : ℝ) * q3 ^ n) atTop (𝓝 ((3 / 2) * 0)))
    change Tendsto (ENNReal.ofReal ∘ fun n ↦ (3 / 2 : ℝ) * q3 ^ n) atTop (𝓝 0)
    simpa only [mul_zero, ENNReal.ofReal_zero] using h
  have hdiam (n) (b : Fin n → q0) : ediam (C n b) ≤ R n := by
    apply ediam_le
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [edist_dist, q19 _ _ _ (by positivity)]
    dsimp [R]
    rw [mul_comm (3 / 2) (q3 ^ n)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (q18 hx hy) (by positivity))
  have hcov (n) : q9 ⊆ ⋃ b, C n b := by
    rintro _ ⟨a, rfl⟩
    exact mem_iUnion.mpr ⟨fun i ↦ a i.val, _, mem_range_self _, (q28 a n).symm⟩
  apply (Measure.hausdorffMeasure_le_liminf_sum 1 q9 R hR C
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov)).trans
  have h (n : ℕ) : (∑ b : Fin n → q0, ediam (C n b) ^ (1 : ℝ)) ≤
      ENNReal.ofReal (3 / 2) := by
    calc
      _ ≤ ∑ _b : Fin n → q0, R n := Finset.sum_le_sum (fun b _ ↦ by simpa using hdiam n b)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, R, Nat.cast_pow, Nat.cast_ofNat]
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
        have hq' : ENNReal.ofReal q3 * 32 = 1 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32)]
          simpa using (ENNReal.div_mul_cancel (b := 1) (a := 32) (by norm_num) (by simp))
        rw [mul_comm (ENNReal.ofReal (3 / 2)), ← mul_assoc, ← mul_pow, mul_comm 32, hq', one_pow,
          one_mul]
  exact (liminf_le_liminf (Eventually.of_forall h)).trans_eq (liminf_const _)

private theorem q30 (x : q1) (hx : x ∈ q9) {r : ℝ} (hr : 0 < r) :
    μH[1] (q9 ∩ ball x r) ≤ ENNReal.ofReal ((8 / 5) * r) := by
  have hq : Tendsto (fun n : ℕ ↦ (15 / 16 : ℝ) * q3 ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ q3) (by norm_num) :
        Tendsto (fun n : ℕ ↦ q3 ^ n) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ ↦ (15 / 16 : ℝ) * q3 ^ n) atTop (𝓝 ((15 / 16) * 0)))
  obtain ⟨n, hn⟩ := (hq.eventually (gt_mem_nhds hr)).exists
  clear hq
  suffices ∀ n : ℕ, ∀ x ∈ q9, ∀ r : ℝ, 0 < r → (15 / 16) * q3 ^ n ≤ r →
      μH[1] (q9 ∩ ball x r) ≤ ENNReal.ofReal ((8 / 5) * r) by
    exact this n x hx r hr hn.le
  intro n
  induction n with
  | zero =>
    intro x hx r hr h
    apply (measure_mono inter_subset_left).trans (q29.trans _)
    apply ENNReal.ofReal_le_ofReal
    norm_num at h ⊢
    linarith
  | succ n ih =>
    intro x hx r hr h
    by_cases hlarge : (15 / 16 : ℝ) ≤ r
    · apply (measure_mono inter_subset_left).trans (q29.trans _)
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [q13] at hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    have hsub : q9 ∩ ball (q11 i y) r ⊆ q11 i '' (q9 ∩ ball y (r / q3)) := by
      rintro z ⟨hz, hb⟩
      rw [q13] at hz
      obtain ⟨j, q4, hw, rfl⟩ := mem_iUnion.mp hz
      have hij : j = i := by
        by_contra hji
        exact hlarge (le_trans (q22 hji hw hy) (mem_ball.mp hb).le)
      subst j
      refine ⟨q4, ⟨hw, mem_ball.mpr ((lt_div_iff₀ (by norm_num : 0 < q3)).2 ?_)⟩, rfl⟩
      rw [mul_comm, ← q19 _ _ _ (by norm_num : 0 ≤ q3)]
      exact mem_ball.mp hb
    have hsmall : (15 / 16) * q3 ^ n ≤ r / q3 := by
      apply (le_div_iff₀ (by norm_num : 0 < q3)).2
      simpa [pow_succ, mul_assoc] using h
    refine (measure_mono hsub).trans ?_
    rw [q11, q20 _ (by norm_num : 0 < q3)]
    refine (mul_le_mul_right (ih y hy (r / q3) (by positivity) hsmall) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ q3)]
    congr 1
    ring

private abbrev q31 : ℝ := 1 / 100

private def q32 : q1 →L[ℝ] q1 :=
  q31 • ContinuousLinearMap.id ℝ q1 +
    (q23 - q31 • EuclideanSpace.proj (0 : q0)).smulRight (q2 0)

private theorem q33 (x : q1) :
    q32 x = q31 • x + (q23 x - q31 * x 0) • q2 0 := by
  simp [q32, ContinuousLinearMap.smulRight_apply]

@[simp] private theorem flattenZero (x : q1) : q32 x 0 = q23 x := by
  rw [q33]
  simp

private theorem q34 (x : q1) (i : q0) (hi : i ≠ 0) :
    q32 x i = q31 * x i := by simp [q33, hi]

private theorem q35 : Function.Bijective q32 := by
  change Function.Bijective q32.toLinearMap
  have hi : Function.Injective q32.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    change q32 x = 0 at hx
    have hother (i : q0) (hi : i ≠ 0) : x i = 0 := by
      have hh := congr_arg (fun y : q1 ↦ y i) hx
      rw [q34 x i hi] at hh
      norm_num at hh
      exact hh
    have he : x = x 0 • q2 0 := by
      ext i
      by_cases hi : i = 0
      · subst i
        simp
      · simp [hi, hother i hi]
    have h0 := congr_arg (fun y : q1 ↦ y 0) hx
    rw [flattenZero, he, map_smul, q24] at h0
    simp at h0
    rw [he, show x 0 = 0 by simpa [q4] using h0, zero_smul]
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

private def q36 : Set q1 := q32 '' q9

private theorem q37 : ENNReal.ofReal 31 ≤ μH[1] q36 := by
  have hsub : Icc (1 : ℝ) 32 ⊆ (fun x : q1 ↦ x 0) '' q36 := by
    intro t ht
    have hs : (t - 1) / 31 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨a, _, ha⟩ := Real.ofDigits_SurjOn (b := 32) (by decide) hs
    exact ⟨q32 (q8 a), ⟨_, mem_range_self _, rfl⟩, by
      change q32 (q8 a) 0 = t
      rw [flattenZero, q25, ha]
      ring⟩
  have hp : LipschitzWith 1 (fun x : q1 ↦ x 0) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [Real.dist_eq] using q21 x y 0
  have h := (measure_mono (μ := (μH[1] : Measure ℝ)) hsub).trans
    (hp.hausdorffMeasure_image_le zero_le_one q36)
  norm_num [hausdorffMeasure_real, Real.volume_Icc] at h ⊢
  exact h

private theorem q38 : 0 < μH[1] q9 := by
  have h := q32.lipschitz.hausdorffMeasure_image_le zero_le_one q9
  by_contra! hn
  rw [le_zero_iff.mp hn, mul_zero] at h
  exact (by norm_num : (0 : ℝ≥0∞) < ENNReal.ofReal 31).not_ge (q37.trans h)

private theorem q39 (a : ℕ → q0) (ha : a 0 = 15) {y : q1} (hy : y ∈ q9) :
    dist (q32 (q8 a)) (q32 y) < 17 := by
  have hw (x : q1) (hx : x ∈ q9) : q23 x ∈ Icc 1 32 := by
    obtain ⟨b, rfl⟩ := hx
    rw [q25]
    exact ⟨by linarith [Real.ofDigits_nonneg b], by linarith [Real.ofDigits_le_one b]⟩
  have hc : q23 (q8 a) ∈ Icc (31 / 2) 17 := by
    rw [q12 a, q11, q10, map_add, map_smul, map_smul, q24, ha]
    have h := hw _ (mem_range_self (fun k ↦ a (k + 1)))
    norm_num [q4] at *
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hd := q18 (mem_range_self a) hy
  have hz := q21 (q8 a) y 0
  have hp : |q23 (q8 a) - q23 y| ≤ 33 / 2 := by
    exact abs_le.mpr ⟨by linarith [hc.1, (hw y hy).2], by linarith [hc.2, (hw y hy).1]⟩
  rw [dist_eq_norm, ← map_sub, q33]
  apply (norm_add_le ..).trans_lt
  rw [norm_smul, norm_smul, show ‖q2 0‖ = 1 by simp, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < q31), map_sub]
  have hh := abs_sub (q23 (q8 a) - q23 y) (q31 * ((q8 a) 0 - y 0))
  rw [abs_mul, abs_of_pos (by norm_num : 0 < q31)] at hh
  change |(q23 (q8 a) - q23 y) - q31 * (q8 a 0 - y 0)| ≤ _ at hh
  rw [← dist_eq_norm]
  change q31 * dist (q8 a) y + |q23 (q8 a) - q23 y -
    q31 * (q8 a 0 - y 0)| < 17
  norm_num at hh ⊢
  linarith

/-- The addresses that never use the middle digit after the given index. -/
private def q40 (n : ℕ) : Set q1 :=
  {x | ∃ a : ℕ → q0, q8 a = x ∧ ∀ k ≥ n, a k ≠ 15}

private theorem q41 (n : ℕ) : q40 n ⊆ q9 := by
  rintro x ⟨a, rfl, _⟩
  exact mem_range_self a

private theorem q42 (n : ℕ) : μH[1] (q40 n) = 0 := by
  induction n with
  | zero =>
    let J := {i : q0 // i ≠ 15}
    have hsub : q40 0 ⊆ ⋃ j : J, q11 j.val '' q40 0 := by
      rintro x ⟨a, rfl, ha⟩
      refine mem_iUnion.mpr ⟨⟨a 0, ha 0 le_rfl⟩, q8 (fun k ↦ a (k + 1)), ?_, (q12 a).symm⟩
      exact ⟨_, rfl, fun k _ ↦ ha _ (Nat.zero_le _)⟩
    have hl := (measure_mono (μ := (μH[1] : Measure q1)) hsub).trans (measure_iUnion_le (fun j : J ↦ q11 j.val '' q40 0))
    simp_rw [q11, q20 _ (by norm_num : 0 < q3)] at hl
    have hc : Fintype.card J = 31 := by decide
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, ← mul_assoc] at hl
    have hfactor : (31 : ℝ≥0∞) * ENNReal.ofReal q3 < 1 := by
      have hf : (31 : ℝ) * q3 < 1 := by norm_num
      simpa [ENNReal.ofReal_mul] using
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr hf
    have hfin : μH[1] (q40 0) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono (q41 0)).trans q29)
    by_contra hn
    exact (not_lt_of_ge hl)
      (by simpa [mul_comm] using ENNReal.mul_lt_mul_right hn hfin hfactor)
  | succ n ih =>
    have hsub : q40 (n + 1) ⊆ ⋃ j : q0, q11 j '' q40 n := by
      rintro x ⟨a, rfl, ha⟩
      refine mem_iUnion.mpr ⟨a 0, q8 (fun k ↦ a (k + 1)), ?_, (q12 a).symm⟩
      exact ⟨_, rfl, fun k hk ↦ ha _ (Nat.succ_le_succ hk)⟩
    have hl := (measure_mono (μ := (μH[1] : Measure q1)) hsub).trans (measure_iUnion_le (fun j : q0 ↦ q11 j '' q40 n))
    simp_rw [q11, q20 _ (by norm_num : 0 < q3), ih, mul_zero, tsum_zero] at hl
    exact le_zero_iff.mp hl

set_option maxRecDepth 2048 in
private theorem q43 (a : ℕ → q0) {n : ℕ} (ha : a n = 15) :
    ENNReal.ofReal (q3 ^ n) * ENNReal.ofReal 31 ≤
      μH[1] (q36 ∩ ball (q32 (q8 a)) (17 * q3 ^ n)) := by
  let v := q27 n (fun i ↦ a i.val)
  have hsub : q10 v (q3 ^ n) '' q9 ⊆ q9 := by
    clear ha
    induction n generalizing a with
    | zero =>
      rintro _ ⟨y, hy, rfl⟩
      simpa [v, q27, q10] using hy
    | succ n ih =>
      rintro _ ⟨y, hy, rfl⟩
      rw [show q10 v (q3 ^ (n + 1)) y =
          q11 (a 0) (q10 (q27 n (fun i ↦ a (i.val + 1))) (q3 ^ n) y) by
        simp [v, q11, q27, q26, pow_succ', Fin.val_succ]]
      rw [q13]
      exact mem_iUnion.mpr ⟨a 0, _, ih (fun k ↦ a (k + 1)) ⟨y, hy, rfl⟩, rfl⟩
  have hflat : q10 (q32 v) (q3 ^ n) '' q36 ⊆
      q36 ∩ ball (q32 (q8 a)) (17 * q3 ^ n) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨q10 v (q3 ^ n) y, hsub ⟨y, hy, rfl⟩, ?_⟩
      simp [q10, map_smul]
    · have hr := q39 (fun k ↦ a (k + n)) (by simpa using ha) hy
      have hcode : q8 a = q10 v (q3 ^ n) (q8 (fun k ↦ a (k + n))) := q28 a n
      rw [mem_ball, hcode]
      change dist (q10 (q32 v) (q3 ^ n) (q32 y))
        (q32 (q10 v (q3 ^ n) (q8 (fun k ↦ a (k + n))))) < _
      rw [show q32 (q10 v (q3 ^ n) (q8 (fun k ↦ a (k + n)))) =
          q10 (q32 v) (q3 ^ n) (q32 (q8 (fun k ↦ a (k + n)))) by simp [q10]]
      rw [q19 _ _ _ (by positivity), dist_comm (q32 y), mul_comm 17]
      exact mul_lt_mul_of_pos_left hr (by positivity)
  have ht := measure_mono (μ := (μH[1] : Measure q1)) hflat
  rw [q20 _ (by positivity)] at ht
  exact (mul_le_mul_right q37 _).trans ht

private theorem q44 (x : q1) (hx : x ∈ q9) :
    OMA.S_mo_186602.upperDensity 1 q9 x ≤ ENNReal.ofReal (4 / 5) := by
  unfold OMA.S_mo_186602.upperDensity
  refine (iInf_le_of_le 1 (iInf_le_of_le (by norm_num : (0 : ℝ) < 1) ?_))
  refine iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun _ ↦ ?_
  rw [ENNReal.rpow_one, ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  convert q30 x hx hr using 2
  ring

private theorem q45 (a : ℕ → q0) (ha : ∀ n, ∃ k ≥ n, a k = 15) :
    ENNReal.ofReal (9 / 10) ≤ OMA.S_mo_186602.upperDensity 1 q36 (q32 (q8 a)) := by
  unfold OMA.S_mo_186602.upperDensity
  refine le_iInf fun δ ↦ le_iInf fun hδ ↦ ?_
  have hq : Tendsto (fun n : ℕ ↦ 17 * q3 ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ q3) (by norm_num) :
        Tendsto (fun n : ℕ ↦ q3 ^ n) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ ↦ (17 : ℝ) * q3 ^ n) atTop (𝓝 (17 * 0)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hq.eventually (gt_mem_nhds hδ))
  obtain ⟨n, hn, hmid⟩ := ha N
  let r := 17 * q3 ^ n
  have hr : 0 < r := by positivity
  refine le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le (hN n hn) ?_))
  rw [ENNReal.rpow_one, ENNReal.le_div_iff_mul_le (Or.inl (by positivity : ENNReal.ofReal (2 * r) ≠ 0))
      (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  refine le_trans ?_ (q43 a hmid)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ q3 ^ n)]
  exact ENNReal.ofReal_le_ofReal (by dsimp [r]; nlinarith [show 0 ≤ q3 ^ n by positivity])

private theorem q46 :
    ¬ ∀ᵐ x ∂(μH[1].restrict q9),
      OMA.S_mo_186602.upperDensity 1 q9 x = OMA.S_mo_186602.upperDensity 1 q36 (q32 x) := by
  intro he
  have hm : MeasurableSet q9 := q16.isClosed.measurableSet
  let μ : Measure q1 := μH[1].restrict q9
  have hne : μ ≠ 0 := by
    intro hzero
    have hh : μ univ = μH[1] q9 := by simp [μ, Measure.restrict_apply]
    simp only [hzero, Measure.coe_zero, Pi.zero_apply] at hh
    exact q38.ne' hh.symm
  let : NeBot (ae μ) := ae_neBot.2 hne
  have hnull : μ (⋃ n, q40 n) = 0 := by
    exact le_zero_iff.mp ((Measure.restrict_le_self (μ := (μH[1] : Measure q1)) (⋃ n, q40 n)).trans
      (by simp [q42]))
  have hgood : ∀ᵐ x ∂μ, x ∉ ⋃ n, q40 n := ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)
  have hall : ∀ᵐ x ∂μ, x ∈ q9 ∧ x ∉ (⋃ n, q40 n) ∧
      OMA.S_mo_186602.upperDensity 1 q9 x = OMA.S_mo_186602.upperDensity 1 q36 (q32 x) := by
    filter_upwards [ae_restrict_mem (μ := (μH[1] : Measure q1)) hm, hgood, he] with x hx hg hEq
    exact ⟨hx, hg, hEq⟩
  obtain ⟨x, hx, hgoodx, heqx⟩ := hall.exists
  obtain ⟨a, rfl⟩ := hx
  have ha (n : ℕ) : ∃ k ≥ n, a k = 15 := by
    by_contra! hn
    exact hgoodx (mem_iUnion.mpr ⟨n, a, rfl, hn⟩)
  have h := (q45 a ha).trans (heqx ▸ q44 (q8 a) (mem_range_self a))
  norm_num at h

end DensityCounterexample

open DensityCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186602.main) := by
  intro h
  apply q46
  refine h 32 1 q9 q32 (by norm_num) q16.isClosed.measurableSet q38
    (q29.trans_lt ENNReal.ofReal_lt_top) q32.contDiff ?_
  intro x
  simpa using q35
