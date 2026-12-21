import OMAStatements.S_mo_279167
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set
open scoped BigOperators Topology
open OMA.S_mo_279167

noncomputable section

section

variable {A : Type*} [Fintype A]

private theorem reward_change (p x : A → ℝ) (γ : ℝ) (H : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    stoppedReward p x H n a =
      Real.exp (-γ * a) *
        stoppedReward (tiltedWeight p x γ) x (fun d => Real.exp (-γ * d) * H d) n a := by
  have hInstant (a : ℝ) : Real.exp (-γ * a) * (Real.exp (-γ * -a) * H (-a)) = H (-a) := by
    rw [← mul_assoc, ← Real.exp_add, show -γ * a + -γ * -a = 0 by ring, Real.exp_zero, one_mul]
  induction n generalizing a with
  | zero =>
    by_cases h : a < 0
    · simpa only [stoppedReward, if_pos h] using (hInstant a).symm
    · simp [stoppedReward, h]
  | succ n ih =>
    by_cases h : a < 0
    · simpa only [stoppedReward, if_pos h] using (hInstant a).symm
    · simp only [stoppedReward, if_neg h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih]
      change p i * (Real.exp (-γ * (a + x i)) * _) =
        Real.exp (-γ * a) * ((p i * Real.exp (-γ * x i)) * _)
      rw [show -γ * (a + x i) = -γ * a + -γ * x i by ring, Real.exp_add]
      ring

private theorem reward_compare (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (B : ℝ)
    (hB : ∀ i, -B ≤ x i) (H K : ℝ → ℝ) (c : ℝ)
    (hHK : ∀ d, 0 < d → d ≤ B → H d ≤ c * K d) :
    ∀ n a, -B ≤ a → stoppedReward p x H n a ≤ c * stoppedReward p x K n a := by
  intro n
  induction n with
  | zero =>
    intro a ha
    by_cases hn : a < 0
    · simpa only [stoppedReward, if_pos hn] using hHK (-a) (by linarith) (by linarith)
    · simp [stoppedReward, hn]
  | succ n ih =>
    intro a ha
    by_cases hn : a < 0
    · simpa only [stoppedReward, if_pos hn] using hHK (-a) (by linarith) (by linarith)
    · simp only [stoppedReward, if_neg hn, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [show c * (p i * stoppedReward p x K n (a + x i)) =
        p i * (c * stoppedReward p x K n (a + x i)) by ring]
      exact mul_le_mul_of_nonneg_left (ih _ (by linarith [hB i, le_of_not_gt hn])) (hp i)

private theorem ruinBy_bounds (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1) :
    ∀ n a, 0 ≤ ruinBy p x n a ∧ ruinBy p x n a ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro a
    by_cases h : a < 0 <;> simp [ruinBy, stoppedReward, h]
  | succ n ih =>
    intro a
    by_cases h : a < 0
    · simp [ruinBy, stoppedReward, h]
    · unfold ruinBy
      rw [stoppedReward, if_neg h]
      constructor
      · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (ih (a + x i)).1)
      · calc
          _ ≤ ∑ i, p i * 1 :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih (a + x i)).2 (hp i))
          _ = 1 := by simpa only [mul_one] using hP

omit [Fintype A] in
private theorem tilted_nonnegative (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (γ : ℝ) :
    ∀ i, 0 ≤ tiltedWeight p x γ i := by
  intro i
  exact mul_nonneg (hp i) (Real.exp_pos _).le

private theorem finite_sandwich (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (γ : ℝ) (hγ : 0 ≤ γ)
    (B : ℝ) (hB : 0 ≤ B) (hx : ∀ i, -B ≤ x i) (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    Real.exp (-γ * (a + B)) * ruinBy (tiltedWeight p x γ) x n a ≤ ruinBy p x n a ∧
      ruinBy p x n a ≤ Real.exp (-γ * a) * ruinBy (tiltedWeight p x γ) x n a := by
  let q := tiltedWeight p x γ
  let H (d : ℝ) := Real.exp (-γ * d) * 1
  have hq := tilted_nonnegative p x hp γ
  have hChange : ruinBy p x n a = Real.exp (-γ * a) * stoppedReward q x H n a :=
    reward_change p x γ (fun _ => 1) n a
  have hA : -B ≤ a := by linarith
  rw [hChange]
  constructor
  · have hL : ∀ d, 0 < d → d ≤ B → Real.exp (-γ * B) ≤ H d := by
      intro d _ hd
      unfold H
      rw [mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hγ))
    have hLow := reward_compare q x hq B hx (fun _ => 1) H (Real.exp (γ * B))
      (by
        intro d hd hdb
        have hh := hL d hd hdb
        simpa only [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero] using
          mul_le_mul_of_nonneg_left hh (Real.exp_pos (γ * B)).le) n a hA
    have hMultiply := mul_le_mul_of_nonneg_left hLow (Real.exp_pos (-γ * (a + B))).le
    change Real.exp (-γ * (a + B)) * stoppedReward q x (fun _ => 1) n a ≤
      Real.exp (-γ * a) * stoppedReward q x H n a
    rwa [← mul_assoc, ← Real.exp_add, show -γ * (a + B) + γ * B = -γ * a by ring] at hMultiply
  · have hUpper : ∀ d, 0 < d → d ≤ B → H d ≤ (1 : ℝ) * 1 := by
      intro d hd _
      simp only [H, mul_one, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) hd.le
    have hU := reward_compare q x hq B hx H (fun _ => 1) 1 hUpper n a hA
    rw [one_mul] at hU
    exact mul_le_mul_of_nonneg_left hU (Real.exp_pos _).le

private theorem ruinBy_mono (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (a : ℝ) : Monotone (fun n => ruinBy p x n a) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing a with
  | zero =>
    by_cases h : a < 0
    · simp [ruinBy, stoppedReward, h]
    · simpa only [ruinBy, stoppedReward, if_neg h] using (ruinBy_bounds p x hp hP 1 a).1
  | succ n ih =>
    by_cases h : a < 0
    · simp [ruinBy, stoppedReward, h]
    · simp only [ruinBy, stoppedReward, if_neg h]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih (a + x i)) (hp i))

private theorem tilted_moment_lt_one (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (γ : ℝ) (hγ : 0 < γ) (hq : ∑ i, tiltedWeight p x γ i = 1)
    (hNonzero : ∃ i, 0 < p i ∧ x i ≠ 0) :
    exponentialMoment (tiltedWeight p x γ) x (γ / 2) < 1 := by
  let b (i : A) := Real.exp (-(γ / 2) * x i)
  have hSq (i : A) : b i ^ 2 = Real.exp (-γ * x i) := by
    unfold b
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hQ (i : A) : tiltedWeight p x γ i * Real.exp ((γ / 2) * x i) = p i * b i := by
    unfold tiltedWeight b
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hQSum : exponentialMoment (tiltedWeight p x γ) x (γ / 2) =
      ∑ i : A, p i * b i := Finset.sum_congr rfl fun i _ => hQ i
  obtain ⟨i, hi, hxi⟩ := hNonzero
  have hbi : b i ≠ 1 := by
    unfold b
    rw [ne_eq, Real.exp_eq_one_iff]
    exact mul_ne_zero (by linarith) hxi
  have hPos : 0 < p i * (b i - 1) ^ 2 :=
    mul_pos hi (sq_pos_of_ne_zero (sub_ne_zero.mpr hbi))
  have hPosSum : 0 < ∑ i : A, p i * (b i - 1) ^ 2 := by
    exact hPos.trans_le (Finset.single_le_sum (fun j _ => mul_nonneg (hp j) (sq_nonneg (b j - 1))) (Finset.mem_univ i))
  have hSum :
      (∑ i : A, p i * (b i - 1) ^ 2) =
        (∑ i : A, tiltedWeight p x γ i) -
          2 * (∑ i : A, p i * b i) + (∑ i : A, p i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold tiltedWeight
    rw [← hSq]
    ring
  rw [hSum, hq, hP, ← hQSum] at hPosSum
  linarith

private theorem survival_bound (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    ∀ n a, 1 - ruinBy p x n a ≤ Real.exp (θ * a) * (exponentialMoment p x θ) ^ n := by
  have hm : 0 ≤ exponentialMoment p x θ :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le)
  intro n
  induction n with
  | zero =>
    intro a
    by_cases h : a < 0
    · simp [ruinBy, stoppedReward, h, (Real.exp_pos _).le]
    · simp only [ruinBy, stoppedReward, if_neg h, sub_zero, pow_zero, mul_one, Real.one_le_exp_iff]
      exact mul_nonneg hθ (le_of_not_gt h)
  | succ n ih =>
    intro a
    by_cases h : a < 0
    · simp only [ruinBy, stoppedReward, if_pos h, sub_self]
      positivity
    · have hAux : 1 - ruinBy p x (n + 1) a = ∑ i, p i * (1 - ruinBy p x n (a + x i)) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hP, ruinBy, stoppedReward, if_neg h]
      rw [hAux]
      calc
        _ ≤ ∑ i, p i * (Real.exp (θ * (a + x i)) * (exponentialMoment p x θ) ^ n) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih _) (hp i))
        _ = Real.exp (θ * a) * (exponentialMoment p x θ) ^ (n + 1) := by
          rw [pow_succ, ← mul_assoc, exponentialMoment, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [show θ * (a + x i) = θ * a + θ * x i by ring, Real.exp_add]
          ring

private theorem tilt_ruin_tendsto (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (γ : ℝ) (hγ : 0 < γ) (hq : ∑ i, tiltedWeight p x γ i = 1)
    (hNonzero : ∃ i, 0 < p i ∧ x i ≠ 0) (a : ℝ) :
    Tendsto (fun n : ℕ => ruinBy (tiltedWeight p x γ) x n a) atTop (𝓝 1) := by
  let q := tiltedWeight p x γ
  let m := exponentialMoment q x (γ / 2)
  have hq₀ := tilted_nonnegative p x hp γ
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun i _ => mul_nonneg (hq₀ i) (Real.exp_pos _).le)
  have hm1 : m < 1 := tilted_moment_lt_one p x hp hP γ hγ hq hNonzero
  have hPow : Tendsto (fun n : ℕ => m ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hm0 hm1
  have hBound : Tendsto (fun n : ℕ => Real.exp ((γ / 2) * a) * m ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hPow
  have hDiff : Tendsto (fun n : ℕ => 1 - ruinBy q x n a) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
      (fun n => sub_nonneg.mpr (ruinBy_bounds q x hq₀ hq n a).2)
      (fun n => survival_bound q x hq₀ hq (γ / 2) (by positivity) n a)
  have hR := (tendsto_const_nhds (x := (1 : ℝ))).sub hDiff
  simpa only [sub_sub_cancel, sub_zero] using hR

private theorem ultimate_sandwich (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (γ : ℝ) (hγ : 0 < γ) (hq : ∑ i, tiltedWeight p x γ i = 1)
    (hNonzero : ∃ i, 0 < p i ∧ x i ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hx : ∀ i, -B ≤ x i) (a : ℝ) (ha : 0 ≤ a) :
    Real.exp (-γ * (a + B)) ≤ ruinProbability p x a ∧
      ruinProbability p x a ≤ Real.exp (-γ * a) := by
  let q := tiltedWeight p x γ
  have hq0 := tilted_nonnegative p x hp γ
  have hFinite := fun n => finite_sandwich p x hp γ hγ.le B hB hx n a ha
  have hBdd : BddAbove (Set.range (fun n => ruinBy p x n a)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (ruinBy_bounds p x hp hP n a).2⟩
  constructor
  · have hLim : Tendsto (fun n => Real.exp (-γ * (a + B)) * ruinBy q x n a)
        atTop (𝓝 (Real.exp (-γ * (a + B)))) := by
      simpa only [mul_one] using
        tendsto_const_nhds.mul (tilt_ruin_tendsto p x hp hP γ hγ hq hNonzero a)
    apply le_of_tendsto hLim
    refine Filter.Eventually.of_forall fun n => ?_
    exact (hFinite n).1.trans (le_ciSup hBdd n)
  · unfold ruinProbability
    apply ciSup_le
    intro n
    apply (hFinite n).2.trans
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (ruinBy_bounds q x hq0 hq n a).2 (Real.exp_pos _).le

private theorem ultimate_change (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (γ : ℝ) (hγ : 0 ≤ γ) (hq : ∑ i, tiltedWeight p x γ i = 1)
    (B : ℝ) (hB : 0 ≤ B) (hx : ∀ i, -B ≤ x i) (a : ℝ) (ha : 0 ≤ a) :
    ruinProbability p x a =
      Real.exp (-γ * a) *
        (⨆ n : ℕ, stoppedReward (tiltedWeight p x γ) x (fun d => Real.exp (-γ * d)) n a) := by
  let q := tiltedWeight p x γ
  let H := fun d => Real.exp (-γ * d)
  let c := Real.exp (-γ * a)
  have hc : 0 < c := Real.exp_pos _
  have hq₀ := tilted_nonnegative p x hp γ
  have hTransform (n : ℕ) :
      ruinBy p x n a = c * stoppedReward q x H n a := by
    simpa only [ruinBy, H, mul_one] using reward_change p x γ (fun _ => 1) n a
  have hTiltBound (n : ℕ) : stoppedReward q x H n a ≤ 1 := by
    have h := reward_compare q x hq₀ B hx H (fun _ => 1) 1
      (fun d hd _ => by
        simp only [mul_one, H, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) hd.le)
        n a (by linarith)
    exact (by simpa only [ruinBy, one_mul] using h :
      stoppedReward q x H n a ≤ ruinBy q x n a).trans (ruinBy_bounds q x hq₀ hq n a).2
  have hTilt : BddAbove (range (fun n : ℕ => stoppedReward q x H n a)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hTiltBound n⟩
  have hOriginal : BddAbove (range (fun n : ℕ => ruinBy p x n a)) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨n, rfl⟩
    change ruinBy p x n a ≤ c
    rw [hTransform]
    calc
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left (hTiltBound n) hc.le
      _ = c := mul_one _
  change (⨆ n, ruinBy p x n a) = c * ⨆ n, stoppedReward q x H n a
  apply le_antisymm
  · refine ciSup_le fun n => ?_
    rw [hTransform]
    exact mul_le_mul_of_nonneg_left (le_ciSup hTilt n) hc.le
  · rw [mul_comm, ← le_div_iff₀ hc]
    refine ciSup_le fun n => ?_
    rw [le_div_iff₀ hc, mul_comm, ← hTransform]
    exact le_ciSup hOriginal n

private theorem exact_logarithmic_rate (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (γ : ℝ) (hγ : 0 < γ) (hq : ∑ i, tiltedWeight p x γ i = 1)
    (hNonzero : ∃ i, 0 < p i ∧ x i ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hx : ∀ i, -B ≤ x i) :
    Tendsto (fun a : ℝ => Real.log (ruinProbability p x a) / a) atTop (𝓝 (-γ)) := by
  have hLim : Tendsto (fun a : ℝ => -γ - γ * B / a) atTop (𝓝 (-γ)) := by
    have hInv := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have hCombined := (tendsto_const_nhds (x := -γ)).sub ((tendsto_const_nhds (x := γ * B)).mul hInv)
    simpa only [← div_eq_mul_inv, mul_zero, sub_zero] using hCombined
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLim tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have h := ultimate_sandwich p x hp hP γ hγ hq hNonzero B hB hx a ha.le
    have hLog := Real.log_le_log (Real.exp_pos _) h.1
    apply (le_div_iff₀ ha).2
    rw [Real.log_exp] at hLog
    calc
      _ = -γ * (a + B) := by field_simp; ring
      _ ≤ _ := hLog
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have h := ultimate_sandwich p x hp hP γ hγ hq hNonzero B hB hx a ha.le
    have hLog := Real.log_le_log ((Real.exp_pos _).trans_le h.1) h.2
    rw [Real.log_exp] at hLog
    exact (div_le_iff₀ ha).2 hLog

private theorem exists_unique_adjustment (p x : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (hMean : 0 < ∑ i, p i * x i) (hNeg : ∃ i, 0 < p i ∧ x i < 0) :
    ∃! γ : ℝ, 0 < γ ∧ ∑ i, tiltedWeight p x γ i = 1 := by
  let M (r : ℝ) := ∑ i, tiltedWeight p x r i
  let μ := ∑ i, p i * x i
  have hAtZero : M 0 = 1 := by simpa [M, tiltedWeight] using hP
  have hDeriv : HasDerivAt M (-μ) 0 := by
    have hSingle (i : A) : HasDerivAt (fun r => tiltedWeight p x r i) (-(p i * x i)) 0 := by
      have hLinear : HasDerivAt (fun r : ℝ => -r * x i) (-x i) 0 := by
        simpa only [neg_mul, mul_neg, one_mul, id_eq] using (hasDerivAt_id (0 : ℝ)).mul_const (-x i)
      have h := hLinear.exp.const_mul (p i)
      simpa only [tiltedWeight, neg_zero, zero_mul, Real.exp_zero, one_mul, mul_neg] using h
    unfold M μ
    rw [← Finset.sum_neg_distrib]
    exact HasDerivAt.fun_sum (fun i _ => hSingle i)
  have hSlope := hDeriv.tendsto_slope_zero_right.eventually (Iio_mem_nhds (show -μ < 0 by
    exact neg_lt_zero.mpr hMean))
  let hNeBot : NeBot (𝓝[Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨r, hr, hSlopeR⟩ := (eventually_mem_nhdsWithin.and hSlope).exists
  have hr₀ : 0 < r := hr
  simp only [zero_add, smul_eq_mul] at hSlopeR
  have hSmall : M r < 1 := by
    rw [← hAtZero]
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hr₀.le) (sub_nonneg.mpr h))) hSlopeR
  obtain ⟨j, hj, hxj⟩ := hNeg
  let R := max r (Real.log (1 / p j) / (-x j)) + 1
  have hrR : r < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hLarge : 1 < M R := by
    have hNorm : Real.log (1 / p j) / (-x j) < R :=
      (le_max_right _ _).trans_lt (lt_add_one _)
    have hLog : Real.log (1 / p j) < -R * x j := by
      simpa only [mul_neg, neg_mul] using (div_lt_iff₀ (neg_pos.mpr hxj)).1 hNorm
    have hTerm := Real.exp_lt_exp.mpr hLog
    rw [Real.exp_log (div_pos one_pos hj)] at hTerm
    have hTerm' : 1 < tiltedWeight p x R j := by
      unfold tiltedWeight
      simpa only [mul_comm] using (div_lt_iff₀ hj).1 hTerm
    exact hTerm'.trans_le (Finset.single_le_sum (fun i _ => tilted_nonnegative p x hp R i)
      (Finset.mem_univ j))
  have hCont : Continuous M := by
    unfold M tiltedWeight
    fun_prop
  obtain ⟨γ, hγ, hRoot⟩ := intermediate_value_Icc hrR.le hCont.continuousOn
    (show 1 ∈ Icc (M r) (M R) from ⟨hSmall.le, hLarge.le⟩)
  have hγ₀ : 0 < γ := hr₀.trans_le hγ.1
  refine ⟨γ, ⟨hγ₀, hRoot⟩, ?_⟩
  intro γ' hγ'
  let B : ℝ := ∑ i : A, |x i|
  have hB₀ : 0 ≤ B := Finset.sum_nonneg (fun i _ => abs_nonneg (x i))
  have hB (i : A) : -B ≤ x i := by
    have hTotal : |x i| ≤ B :=
      Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ i)
    exact (neg_le_neg hTotal).trans (neg_abs_le _)
  have hNonzero : ∃ i, 0 < p i ∧ x i ≠ 0 := ⟨j, hj, hxj.ne⟩
  have hL := exact_logarithmic_rate p x hp hP γ hγ₀ hRoot hNonzero B hB₀ hB
  have hL' := exact_logarithmic_rate p x hp hP γ' hγ'.1 hγ'.2 hNonzero B hB₀ hB
  have hEq := tendsto_nhds_unique hL' hL
  linarith

private theorem skip_free_reward (q : A → ℝ) (x : A → ℤ) (hx : ∀ i, -1 ≤ x i) (H : ℝ → ℝ) :
    ∀ n (a : ℤ), -1 ≤ a →
      stoppedReward q (fun i => (x i : ℝ)) H n (a : ℝ) =
        H 1 * ruinBy q (fun i => (x i : ℝ)) n (a : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro a ha
    by_cases h : a < 0
    · have hEq : a = -1 := by omega
      subst a
      norm_num [ruinBy, stoppedReward]
    · have hReal : ¬ (a : ℝ) < 0 := by exact_mod_cast h
      simp [ruinBy, stoppedReward, hReal]
  | succ n ih =>
    intro a ha
    by_cases h : a < 0
    · have hEq : a = -1 := by omega
      subst a
      norm_num [ruinBy, stoppedReward]
    · have hReal : ¬ (a : ℝ) < 0 := by exact_mod_cast h
      simp only [ruinBy, stoppedReward, if_neg hReal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hNext : -1 ≤ a + x i := by linarith [hx i, le_of_not_gt h]
      have hAdvance := ih (a + x i) hNext
      push_cast at hAdvance
      rw [hAdvance, mul_left_comm, ruinBy]

private theorem skip_free_exact (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hP : ∑ i, p i = 1)
    (x : A → ℤ) (hx : ∀ i, -1 ≤ x i) (γ : ℝ) (hγ : 0 < γ)
    (hq : ∑ i, tiltedWeight p (fun j => (x j : ℝ)) γ i = 1)
    (hNonzero : ∃ i, 0 < p i ∧ x i ≠ 0) (a : ℤ) (ha : 0 ≤ a) :
    ruinProbability p (fun i => (x i : ℝ)) (a : ℝ) = Real.exp (-γ * ((a : ℝ) + 1)) := by
  let y : A → ℝ := fun i => x i
  let q := tiltedWeight p y γ
  let H (d : ℝ) := Real.exp (-γ * d) * (1 : ℝ)
  have hq₀ := tilted_nonnegative p y hp γ
  have hNonzero' : ∃ i, 0 < p i ∧ y i ≠ 0 := by
    obtain ⟨i, hi, hxi⟩ := hNonzero
    refine ⟨i, hi, ?_⟩
    change (x i : ℝ) ≠ 0
    exact_mod_cast hxi
  have hBound (n : ℕ) :
      ruinBy p y n (a : ℝ) =
        Real.exp (-γ * ((a : ℝ) + 1)) * ruinBy q y n (a : ℝ) := by
    have hChange : ruinBy p y n (a : ℝ) =
      Real.exp (-γ * (a : ℝ)) * stoppedReward q y H n (a : ℝ) :=
      reward_change p y γ (fun _ => 1) n (a : ℝ)
    have hSkip : stoppedReward q y H n (a : ℝ) = H 1 * ruinBy q y n (a : ℝ) :=
      skip_free_reward q x hx H n a (by linarith)
    rw [hChange, hSkip, ← mul_assoc]
    unfold H
    rw [mul_one, ← Real.exp_add]
    congr 2
    ring
  have hAim : Tendsto (fun n => ruinBy p y n (a : ℝ)) atTop
      (𝓝 (Real.exp (-γ * ((a : ℝ) + 1)))) := by
    simp_rw [hBound]
    simpa only [mul_one] using
      tendsto_const_nhds.mul (tilt_ruin_tendsto p y hp hP γ hγ hq hNonzero' (a : ℝ))
  have hBdd : BddAbove (Set.range (fun n => ruinBy p y n (a : ℝ))) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (ruinBy_bounds p y hp hP n (a : ℝ)).2⟩
  apply le_antisymm
  · unfold ruinProbability
    apply ciSup_le
    intro n
    rw [hBound]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (ruinBy_bounds q y hq₀ hq n (a : ℝ)).2 (Real.exp_pos _).le
  · exact le_of_tendsto hAim (Filter.Eventually.of_forall fun n => le_ciSup hBdd n)

omit A in
private theorem clock_ruin_iff {T : Type*} (N : T → ℕ) (hN : Function.Surjective N) (reserve : ℕ → ℝ) :
    (∃ t : T, reserve (N t) < 0) ↔ ∃ k : ℕ, reserve k < 0 := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨N t, ht⟩
  · rintro ⟨k, hk⟩
    obtain ⟨t, ht⟩ := hN k
    exact ⟨t, ht ▸ hk⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_279167.main := by
  refine ⟨@clock_ruin_iff, @exists_unique_adjustment, @reward_change, ?_,
    @ultimate_change, ?_, @skip_free_exact⟩
  · intro U _ p x hp hP γ hγ hq hNonzero
    exact ⟨tilted_moment_lt_one p x hp hP γ hγ hq hNonzero,
      survival_bound (tiltedWeight p x γ) x (tilted_nonnegative p x hp γ) hq (γ / 2)
        (by positivity)⟩
  · intro U _ p x hp hP γ hγ hq hNonzero B hB hx
    exact ⟨ultimate_sandwich p x hp hP γ hγ hq hNonzero B hB hx,
      exact_logarithmic_rate p x hp hP γ hγ hq hNonzero B hB hx⟩

end
