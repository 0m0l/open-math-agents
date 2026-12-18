import OMAStatements.S_mo_284613
import Mathlib
open OMA.S_mo_284613
open MeasureTheory Set Filter
open scoped FourierTransform ENNReal NNReal Topology BigOperators

noncomputable section

def osc (t : ℝ) : ℂ := Complex.exp ((-2 * Real.pi * t : ℝ) * Complex.I)

lemma osc_add (s t : ℝ) : osc (s + t) = osc s * osc t := by
  unfold osc
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

lemma osc_norm (t : ℝ) : ‖osc t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma osc_cont : Continuous osc := by
  unfold osc
  fun_prop

lemma osc_nat (t : ℝ) (k : ℕ) : osc (t * k) = osc t ^ k := by
  induction k with
  | zero => simp [osc]
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, osc_add, ih, pow_succ]

lemma fourier_osc (f : ℝ → ℂ) (x : ℝ) :
    𝓕 f x = ∫ t, osc (t * x) * f t := by
  rw [Real.fourier_eq']
  simp [osc, RCLike.inner_apply, mul_comm, mul_left_comm, mul_assoc]

def coeff : ℕ → Bool → ℕ → ℝ
  | 0, _, _ => 1
  | m + 1, b, k => if k < 2 ^ m then coeff m false k
      else if b then -coeff m true (k - 2 ^ m) else coeff m true (k - 2 ^ m)

lemma coeff_sign (m : ℕ) (b : Bool) (k : ℕ) :
    coeff m b k = 1 ∨ coeff m b k = -1 := by
  induction m generalizing b k with
  | zero => simp [coeff]
  | succ m ih =>
    rw [coeff]
    split_ifs
    · exact ih _ _
    · rcases ih true (k - 2 ^ m) with h | h <;> simp [h]
    · exact ih _ _

def pol (m : ℕ) (b : Bool) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (2 ^ m), (coeff m b k : ℂ) * z ^ k

lemma pol_rec (m : ℕ) (b : Bool) (z : ℂ) :
    pol (m + 1) b z = pol m false z +
      (if b then -1 else 1) * (z ^ (2 ^ m) * pol m true z) := by
  unfold pol
  rw [pow_succ, mul_two, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    simp [coeff, Finset.mem_range.mp hk]
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have h : ¬ 2 ^ m + k < 2 ^ m := by omega
    cases b <;> simp [coeff, h, pow_add] <;> ring

lemma pol_energy (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖pol m false z‖ ^ 2 + ‖pol m true z‖ ^ 2 = 2 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num [pol, coeff]
  | succ m ih =>
    rw [pol_rec, pol_rec]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
    change ‖pol m false z + z ^ (2 ^ m) * pol m true z‖ ^ 2 +
      ‖pol m false z - z ^ (2 ^ m) * pol m true z‖ ^ 2 = _
    rw [parallelogram_law_with_norm ℂ, norm_mul, norm_pow, hz, one_pow, one_mul, ih, pow_succ]
    ring

def flipSign (m : ℕ) : ℝ :=
  if 0 ≤ ∑ k ∈ Finset.range (2 ^ m), coeff m false k then 1 else -1

def signAt (m k : ℕ) : ℝ := flipSign m * coeff m false k

lemma signAt_sign (m k : ℕ) : signAt m k = 1 ∨ signAt m k = -1 := by
  rcases coeff_sign m false k with h | h <;>
    unfold signAt flipSign <;> rw [h] <;> split <;> norm_num

def good (m : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter (fun k => signAt m k = 1)

lemma good_card (m : ℕ) : (2 : ℝ) ^ m / 2 ≤ (good m).card := by
  have hn : 0 ≤ ∑ k ∈ Finset.range (2 ^ m), signAt m k := by
    simp only [signAt, ← Finset.mul_sum, flipSign]
    split_ifs with h
    · simpa using h
    · simp
      linarith
  have he : (2 : ℝ) * (good m).card =
      ∑ k ∈ Finset.range (2 ^ m), (1 + signAt m k) := by
    rw [show (2 : ℝ) * (good m).card = ∑ _k ∈ good m, (2 : ℝ) by simp [mul_comm]]
    rw [good, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    rcases signAt_sign m k with h | h <;> norm_num [h]
  rw [Finset.sum_add_distrib] at he
  simp at he
  linarith

lemma sign_pol_bound (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∑ k ∈ Finset.range (2 ^ m), (signAt m k : ℂ) * z ^ k‖ ^ 4 ≤
      (2 * (2 : ℝ) ^ m) ^ 2 := by
  have he : ‖pol m false z‖ ^ 2 ≤ 2 * (2 : ℝ) ^ m := by
    linarith [pol_energy m z hz, sq_nonneg ‖pol m true z‖]
  have hsum : (∑ k ∈ Finset.range (2 ^ m), (signAt m k : ℂ) * z ^ k) =
      (flipSign m : ℂ) * pol m false z := by
    simp only [signAt, Complex.ofReal_mul, pol, Finset.mul_sum, mul_assoc]
  have hn : ‖(flipSign m : ℂ)‖ = 1 := by
    unfold flipSign
    split <;> norm_num
  rw [hsum, norm_mul, hn, one_mul, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) he _

def width (m : ℕ) : ℝ := (1 / 2) ^ (m * m + m + 4)

lemma width_pos (m : ℕ) : 0 < width m := by unfold width; positivity

lemma width_small (m : ℕ) : (2 : ℝ)^m * width m ≤ 1 / 16 := by
  have he : m * m + m + 4 = m + (m * m + 4) := by omega
  unfold width
  rw [he, pow_add, ← mul_assoc, ← mul_pow]
  norm_num only [mul_one_div, div_self (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
  calc
    (1 / 2 : ℝ) ^ (m * m + 4) = (1 / 2) ^ (m * m) * (1 / 2) ^ 4 := pow_add ..
    _ ≤ 1 / 16 := by
      have hh : (1 / 2 : ℝ) ^ (m * m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      norm_num at *
      linarith

lemma width_summable {θ : ℝ} (hθ : 0 < θ) :
    Summable (fun m => (2 : ℝ)^m * (2 * width m) ^ θ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / θ)
  have hK' : 2 < (K : ℝ) * θ := (div_lt_iff₀ hθ).mp hK
  apply (summable_nat_add_iff K).mp
  apply Summable.of_nonneg_of_le (f := fun m => (1 / 2 : ℝ)^ (m + K))
  · intro m
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [width_pos (m + K)]) _)
  · intro m
    let j := m + K
    have hj : (K : ℝ) ≤ j := by exact_mod_cast (show K ≤ m + K by omega)
    have hju : 2 * (j : ℝ) ≤ ((j * j + j + 3 : ℕ) : ℝ) * θ := by
      push_cast
      have h₁ : 2 ≤ (j : ℝ) * θ := hK'.le.trans (mul_le_mul_of_nonneg_right hj hθ.le)
      nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) j)]
    change (2 : ℝ)^j * (2 * width j)^θ ≤ _
    have he : 2 * width j = (1 / 2 : ℝ) ^ (j * j + j + 3) := by
      rw [width, show j * j + j + 4 = j * j + j + 3 + 1 by omega, pow_succ]
      ring
    rw [he, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      _ ≤ (2 : ℝ)^j * (1 / 2 : ℝ) ^ (2 * (j : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hju) (by positivity)
      _ = (1 / 2 : ℝ)^j := by
        rw [show 2 * (j : ℝ) = ((j + j : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, pow_add (1 / 2 : ℝ) j j, ← mul_assoc, ← mul_pow]
        norm_num
  · exact (summable_nat_add_iff K).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

def freqCenter (m k : ℕ) : ℝ := m + 3 * width m * (k + 1)

def raw (m k : ℕ) : Set ℝ :=
  Ioc (freqCenter m k - width m) (freqCenter m k + width m)

lemma raw_sub (m k : ℕ) (hk : k < 2 ^ m) : raw m k ⊆ Ioo (m : ℝ) (m + 1) := by
  intro t ht
  have h1 : (k : ℝ) + 1 ≤ (2 : ℝ)^m := by exact_mod_cast (show k + 1 ≤ 2 ^ m by omega)
  have h2 : (1 : ℝ) ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hp := width_pos m
  have hs := width_small m
  have h3 := mul_le_mul_of_nonneg_left h1 hp.le
  have h4 := mul_le_mul_of_nonneg_left h2 hp.le
  change freqCenter m k - width m < t ∧ t ≤ freqCenter m k + width m at ht
  unfold freqCenter at ht
  have h5 : 0 ≤ (k : ℝ) * width m := by positivity
  constructor <;> nlinarith [ht.1, ht.2]

lemma raw_index_disjoint (m k l : ℕ) (h : k ≠ l) : Disjoint (raw m k) (raw m l) := by
  rw [Set.disjoint_left]
  intro t ht hu
  change freqCenter m k - width m < t ∧ t ≤ freqCenter m k + width m at ht
  change freqCenter m l - width m < t ∧ t ≤ freqCenter m l + width m at hu
  unfold freqCenter at ht hu
  have hp := width_pos m
  rcases lt_or_gt_of_ne h with h | h
  · have hh : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
    have hmul := mul_le_mul_of_nonneg_left hh hp.le
    nlinarith [ht.2, hu.1]
  · have hh : (l : ℝ) + 1 ≤ k := by exact_mod_cast (show l + 1 ≤ k by omega)
    have hmul := mul_le_mul_of_nonneg_left hh hp.le
    nlinarith [hu.2, ht.1]

def cell (m : ℕ) (k : Fin (2 ^ m)) : Set ℝ :=
  if signAt m k = 1 then raw m k else ∅

def block (m : ℕ) : Set ℝ := ⋃ k, cell m k

def rA : Set ℝ := ⋃ m, block m

lemma cell_meas (m : ℕ) (k : Fin (2 ^ m)) : MeasurableSet (cell m k) := by
  unfold cell raw
  split <;> simp

lemma cell_sub (m : ℕ) (k : Fin (2 ^ m)) : cell m k ⊆ raw m k := by
  unfold cell
  split <;> simp

lemma block_meas (m : ℕ) : MeasurableSet (block m) := MeasurableSet.iUnion (cell_meas m)

lemma rA_meas : MeasurableSet rA := MeasurableSet.iUnion block_meas

lemma cell_disjoint (m : ℕ) : Pairwise (Function.onFun Disjoint (cell m)) := by
  intro k l h
  exact (raw_index_disjoint m k l (fun e => h (Fin.ext e))).mono (cell_sub m k) (cell_sub m l)

lemma raw_block_disjoint {m n k l : ℕ} (hm : k < 2 ^ m) (hn : l < 2 ^ n) (h : m ≠ n) :
    Disjoint (raw m k) (raw n l) := by
  rw [Set.disjoint_left]
  intro t ht hu
  have ht' := raw_sub m k hm ht
  have hu' := raw_sub n l hn hu
  rcases lt_or_gt_of_ne h with h | h
  · have hh : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
    exact (not_lt_of_ge hh) (hu'.1.trans ht'.2)
  · have hh : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
    exact (not_lt_of_ge hh) (ht'.1.trans hu'.2)

lemma block_disjoint : Pairwise (Function.onFun Disjoint block) := by
  intro m n h
  rw [Function.onFun, Set.disjoint_left]
  intro t ht hu
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ht
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hu
  exact Set.disjoint_left.mp (raw_block_disjoint k.isLt l.isLt h)
    (cell_sub m k hk) (cell_sub n l hl)

lemma raw_vol (m k : ℕ) : volume (raw m k) = ENNReal.ofReal (2 * width m) := by
  rw [raw, Real.volume_Ioc]
  congr 1
  ring

lemma cell_vol (m : ℕ) (k : Fin (2 ^ m)) :
    volume (cell m k) ≤ ENNReal.ofReal (2 * width m) :=
  (measure_mono (cell_sub m k)).trans_eq (raw_vol m k)

lemma rA_finite : volume rA < ∞ := by
  apply lt_of_le_of_lt (measure_iUnion_le block)
  have hsum : Summable (fun m => (2 : ℝ)^m * (2 * width m)) := by
    simpa using (width_summable (θ := 1) (by norm_num))
  calc
    (∑' m, volume (block m)) ≤ ∑' m, ENNReal.ofReal ((2 : ℝ)^m * (2 * width m)) := by
      apply ENNReal.tsum_le_tsum
      intro m
      refine (measure_iUnion_le (cell m)).trans ?_
      rw [tsum_fintype]
      calc
        _ ≤ ∑ _k : Fin (2 ^ m), ENNReal.ofReal (2 * width m) :=
          Finset.sum_le_sum (fun k _ => cell_vol m k)
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity)]
          simp [nsmul_eq_mul]
    _ < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (by positivity) (by linarith [width_pos m])) hsum]
      exact ENNReal.ofReal_lt_top

def rk (A : Set ℝ) (x : ℝ) : ℂ := ∫ t in A, osc (t * x)

lemma rk_fourier (A : Set ℝ) (hA : MeasurableSet A) :
    rk A = 𝓕 (A.indicator (fun _ => (1 : ℂ))) := by
  funext x
  rw [fourier_osc, rk, ← integral_indicator hA]
  congr 1
  funext t
  by_cases ht : t ∈ A <;> simp [ht]

lemma rk_bound (A : Set ℝ) (hA : volume A < ∞) (x : ℝ) :
    ‖rk A x‖ ≤ volume.real A := by
  let : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA⟩
  simpa [rk, measureReal_def] using
    (norm_integral_le_of_norm_le_const (μ := volume.restrict A)
      (f := fun t => osc (t * x)) (C := 1) (Eventually.of_forall fun t => (osc_norm _).le))

lemma rk_cont (A : Set ℝ) (hA : volume A < ∞) : Continuous (rk A) := by
  let : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA⟩
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict A) (fun _ => 1)
  · exact Eventually.of_forall fun w => (osc_cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  · exact Eventually.of_forall fun w => Eventually.of_forall fun t => (osc_norm _).le
  · exact integrable_const 1
  · exact Eventually.of_forall fun t => (osc_cont.comp (continuous_const.mul continuous_id)).continuousAt

lemma rk_interval (a d x : ℝ) (hd : 0 < d) (hx : x ≠ 0) :
    ‖rk (Ioc a (a + d)) x‖ ≤ |x|⁻¹ := by
  let c : ℂ := ((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity [Real.pi_pos])) Complex.I_ne_zero
  have he (t : ℝ) : osc (t * x) = Complex.exp (c * t) := by
    unfold osc c
    push_cast
    congr 1
    ring
  have hnorm : ‖c‖ = 2 * Real.pi * |x| := by
    simp [c, abs_of_pos Real.pi_pos]
  rw [rk, show (fun t : ℝ => osc (t * x)) = (fun t : ℝ => Complex.exp (c * t)) from funext he,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + d), integral_exp_mul_complex hc,
    norm_div, hnorm, div_le_iff₀ (by positivity [Real.pi_pos, abs_pos.mpr hx])]
  rw [← he, ← he]
  have hh := norm_sub_le (osc ((a + d) * x)) (osc (a * x))
  rw [osc_norm, osc_norm] at hh
  have hz : |x| ≠ 0 := abs_ne_zero.mpr hx
  calc
    _ ≤ 1 + 1 := hh
    _ ≤ |x|⁻¹ * (2 * Real.pi * |x|) := by
      field_simp
      linarith [Real.pi_gt_three]

lemma rk_interval_weight (a d x θ : ℝ) (hd : 0 < d) (hx : x ≠ 0)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ‖rk (Ioc a (a + d)) x‖ ≤ d ^ θ * |x| ^ (θ - 1) := by
  have hx' : 0 < |x| := abs_pos.mpr hx
  have hvol : volume (Ioc a (a + d)) = ENNReal.ofReal d := by
    rw [Real.volume_Ioc]
    congr 1
    ring
  have h1 : ‖rk (Ioc a (a + d)) x‖ ≤ d := by
    simpa [measureReal_def, hvol, hd.le] using rk_bound (Ioc a (a + d)) (hvol ▸ ENNReal.ofReal_lt_top) x
  have h2 := rk_interval a d x hd hx
  let v : ℝ := |x|⁻¹
  have hv : 0 < v := inv_pos.mpr hx'
  have he : v ^ (1 - θ) = |x| ^ (θ - 1) := by
    rw [show v = |x| ^ (-(1 : ℝ)) by simp [v, Real.rpow_neg hx'.le],
      ← Real.rpow_mul hx'.le]
    congr 1
    ring
  rw [← he]
  by_cases h : d ≤ v
  · refine h1.trans ?_
    calc
      d = d ^ θ * d ^ (1 - θ) := by rw [← Real.rpow_add hd, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le h (by linarith)) (by positivity)
  · refine h2.trans ?_
    calc
      v = v ^ θ * v ^ (1 - θ) := by rw [← Real.rpow_add hv, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hv.le (le_of_not_ge h) hθ) (by positivity)

lemma rk_union {ι : Type*} [Countable ι] (s : ι → Set ℝ) (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) (hf : volume (⋃ i, s i) < ∞) (x : ℝ) :
    rk (⋃ i, s i) x = ∑' i, rk (s i) x := by
  apply integral_iUnion hm hd
  let : IsFiniteMeasure (volume.restrict (⋃ i, s i)) := ⟨by simpa using hf⟩
  exact (integrable_const (1 : ℝ)).mono'
    (osc_cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun t => (osc_norm _).le)

lemma block_subset_rA (m : ℕ) : block m ⊆ rA := subset_iUnion block m

lemma cell_weight (m : ℕ) (k : Fin (2 ^ m)) (x θ : ℝ) (hx : x ≠ 0)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ‖rk (cell m k) x‖ ≤ (2 * width m) ^ θ * |x| ^ (θ - 1) := by
  unfold cell
  split
  · have hh : raw m k = Ioc (freqCenter m k - width m) (freqCenter m k - width m + 2 * width m) := by
      unfold raw
      congr 1
      ring
    rw [hh]
    exact rk_interval_weight _ _ _ _ (by linarith [width_pos m]) hx hθ hθ'
  · simp [rk]
    exact mul_nonneg (Real.rpow_nonneg (by linarith [width_pos m]) _) (Real.rpow_nonneg (abs_nonneg _) _)

lemma block_weight (m : ℕ) (x θ : ℝ) (hx : x ≠ 0) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ‖rk (block m) x‖ ≤ ((2 : ℝ)^m * (2 * width m) ^ θ) * |x| ^ (θ - 1) := by
  have hv := (measure_mono (μ := volume) (block_subset_rA m)).trans_lt rA_finite
  change ‖rk (⋃ k, cell m k) x‖ ≤ _
  rw [rk_union (cell m) (cell_meas m) (cell_disjoint m) hv, tsum_fintype]
  calc
    _ ≤ ∑ k, ‖rk (cell m k) x‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin (2 ^ m), (2 * width m) ^ θ * |x| ^ (θ - 1) :=
      Finset.sum_le_sum (fun k _ => cell_weight m k x θ hx hθ hθ')
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

lemma rA_weight (x θ : ℝ) (hx : x ≠ 0) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    ‖rk rA x‖ ≤ (∑' m, (2 : ℝ)^m * (2 * width m) ^ θ) * |x| ^ (θ - 1) := by
  have hs := (width_summable hθ).mul_right (|x| ^ (θ - 1))
  have hsn := hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => block_weight m x θ hx hθ.le hθ')
  rw [rA, rk_union block block_meas block_disjoint rA_finite, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hsn).trans
    (Summable.tsum_le_tsum (fun m => block_weight m x θ hx hθ.le hθ') hsn hs)

lemma real_mul_map (d : ℝ) (hd : d ≠ 0) :
    Measure.map (fun x : ℝ => d * x) volume = ENNReal.ofReal |d⁻¹| • volume := by
  simpa [smul_eq_mul] using Measure.map_addHaar_smul (volume : Measure ℝ) hd

lemma neg_mp : MeasurePreserving (fun x : ℝ => -x) volume volume := by
  refine ⟨continuous_neg.measurable, ?_⟩
  simp

lemma rk_mem (q : ℝ) (hq : 1 < q) : MemLp (rk rA) (ENNReal.ofReal q) := by
  have hq0 : 0 < q := by linarith
  let θ := (1 - 1 / q) / 2
  have hθ : 0 < θ := by
    have hh : 1 / q < 1 := (div_lt_iff₀ hq0).mpr (by simpa using hq)
    dsimp [θ]
    linarith
  have hθ' : θ ≤ 1 := by
    have hh : 0 ≤ 1 / q := by positivity
    dsimp [θ]
    linarith
  have ha : (θ - 1) * q < -1 := by
    dsimp [θ]
    rw [show (1 - 1 / q) / 2 - 1 = (-1 - 1 / q) / 2 by ring, div_mul_eq_mul_div, sub_mul, div_mul_cancel₀ _ hq0.ne']
    linarith
  let D := ∑' m, (2 : ℝ)^m * (2 * width m) ^ θ
  have hD : 0 ≤ D := tsum_nonneg fun m =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [width_pos m]) _)
  have hc := (rk_cont rA rA_finite).norm.rpow_const (p := q) (fun _ => Or.inr hq0.le)
  apply (integrable_norm_rpow_iff (rk_cont rA rA_finite).aestronglyMeasurable
    (by simpa using hq0) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hq0.le]
  let F : ℝ → ℝ := fun x => ‖rk rA x‖ ^ q
  let a := (θ - 1) * q
  have hdom (x : ℝ) (hx : x ≠ 0) : ‖F x‖ ≤ D ^ q * |x| ^ a := by
    have h := Real.rpow_le_rpow (norm_nonneg _) (rA_weight x θ hx hθ hθ') hq0.le
    rw [Real.mul_rpow hD (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)] at h
    simpa only [F, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)] using h
  have htail : IntegrableOn (fun x : ℝ => D ^ q * x ^ a) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul _
  have hp : IntegrableOn F (Ioi 1) := by
    apply htail.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := lt_trans zero_lt_one hx
    simpa [abs_of_pos hx'] using hdom x hx'.ne'
  have hn : IntegrableOn F (Iio (-1)) := by
    have hm := neg_mp.restrict_preimage (s := Ioi (1 : ℝ)) measurableSet_Ioi
    have he : (fun x : ℝ => -x) ⁻¹' Ioi (1 : ℝ) = Iio (-1) := by
      ext x
      change 1 < -x ↔ x < -1
      constructor <;> intro hh <;> linarith
    rw [he] at hm
    have ht := hm.integrable_comp_of_integrable htail
    apply ht.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    have hx' : x < 0 := lt_trans hx (by norm_num)
    simpa [Function.comp_def, abs_of_neg hx'] using hdom x hx'.ne
  have hm : IntegrableOn F (Icc (-1) 1) :=
    ContinuousOn.integrableOn_compact isCompact_Icc hc.continuousOn
  have hh := (hm.union hp).union hn
  have he : Icc (-1 : ℝ) 1 ∪ Ioi 1 ∪ Iio (-1) = univ := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioi, mem_Iio, mem_univ, iff_true]
    by_cases h : x < -1
    · exact Or.inr h
    · by_cases h' : 1 < x
      · exact Or.inl (Or.inr h')
      · exact Or.inl (Or.inl ⟨le_of_not_gt h, le_of_not_gt h'⟩)
  simpa [he] using hh

def rc (A : Set ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y, g y * rk A (x - y)

lemma rc_cont (A : Set ℝ) (hA : volume A < ∞) {g : ℝ → ℂ}
    (hg : Continuous g) (hi : Integrable g) : Continuous (rc A g) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖ * volume.real A)
  · exact Eventually.of_forall fun w =>
      (hg.mul ((rk_cont A hA).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun w => Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (rk_bound A hA _) (norm_nonneg _)
  · exact hi.norm.mul_const _
  · exact Eventually.of_forall fun y =>
      (continuous_const.mul ((rk_cont A hA).comp (continuous_id.sub continuous_const))).continuousAt

lemma rc_fourier (A : Set ℝ) (hA : MeasurableSet A) (hv : volume A < ∞) (g : ℝ → ℂ)
    (hg : Continuous g) (hi : Integrable g) :
    rc A g = 𝓕 (A.indicator (𝓕⁻ g)) := by
  let : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hv⟩
  funext x
  rw [rc, fourier_osc]
  have he : (∫ t, osc (t * x) * A.indicator (𝓕⁻ g) t) =
      ∫ t in A, osc (t * x) * (𝓕⁻ g) t := by
    rw [← integral_indicator hA]
    congr 1
    funext t
    by_cases ht : t ∈ A <;> simp [ht]
  rw [he]
  have hswap : Integrable (Function.uncurry (fun y t : ℝ => g y * osc (t * (x - y))))
      (volume.prod (volume.restrict A)) := by
    refine (hi.norm.comp_fst (volume.restrict A)).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((hg.comp continuous_fst).mul
        (osc_cont.comp (continuous_snd.mul (continuous_const.sub continuous_fst)))).aestronglyMeasurable
    · simp [Function.uncurry, osc_norm]
  calc
    (∫ y, g y * rk A (x - y)) = ∫ y, ∫ t in A, g y * osc (t * (x - y)) := by
      simp only [rk, integral_const_mul]
    _ = ∫ t in A, ∫ y, g y * osc (t * (x - y)) := integral_integral_swap hswap
    _ = _ := by
      apply setIntegral_congr_fun hA
      intro t ht
      change (∫ y, g y * osc (t * (x - y))) = osc (t * x) * 𝓕⁻ g t
      rw [Real.fourierInv_eq', ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [show t * (x - y) = t * x + -(y * t) by ring, osc_add]
      simp only [osc, RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul]
      push_cast
      have he : (-2 * (Real.pi : ℂ) * -(↑y * ↑t)) * Complex.I =
          (2 * (Real.pi : ℂ) * (↑t * ↑y)) * Complex.I := by ring
      rw [he]
      ring

def J4 (f : ℝ → ℂ) : ENNReal := ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 4)

lemma J4_eq (f : ℝ → ℂ) : J4 f = eLpNorm f 4 ^ (4 : ℕ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have ht : (4 : ENNReal).toReal = 4 := by norm_num
  rw [ht]
  change J4 f = (∫⁻ x, ‖f x‖ₑ ^ (4 : ℝ)) ^ ((1 / (4 : ℝ)) * 4)
  rw [show (1 / (4 : ℝ)) * (4 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  unfold J4
  congr 1
  funext x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
  norm_num

def cut (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨n + 1, n + 2, by positivity, by linarith⟩

lemma cut_eventually (x : ℝ) : ∀ᶠ n in atTop, cut n x = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop n] with k hk
  apply (cut k).one_of_mem_closedBall
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  change |x| ≤ (k : ℝ) + 1
  linarith

lemma extend_J4 (C : NNReal)
    (hC : ∀ g : ℝ → ℂ, Continuous g → HasCompactSupport g →
      eLpNorm (rc rA g) 4 ≤ (C : ENNReal) * eLpNorm g 4)
    {g : ℝ → ℂ} (hg : Continuous g) (gi : Integrable g) :
    J4 (rc rA g) ≤ (C : ENNReal)^4 * J4 g := by
  let G (n : ℕ) (x : ℝ) : ℂ := (cut n x : ℂ) * g x
  have hGc (n : ℕ) : Continuous (G n) :=
    (Complex.continuous_ofReal.comp (cut n).continuous).mul hg
  have hGs (n : ℕ) : HasCompactSupport (G n) := by
    have h : HasCompactSupport (fun x => (cut n x : ℂ)) :=
      (cut n).hasCompactSupport.comp_left Complex.ofReal_zero
    exact h.mul_right (f' := g)
  have hnorm (n : ℕ) (x : ℝ) : ‖G n x‖ ≤ ‖g x‖ := by
    change ‖(cut n x : ℂ) * g x‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cut n).nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut n).le_one
  have hpt (x : ℝ) : Tendsto (fun n => rc rA (G n) x) atTop (𝓝 (rc rA g x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖ * volume.real rA)
    · exact Eventually.of_forall fun n => ((hGc n).mul
        ((rk_cont rA rA_finite).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun y => by
        rw [norm_mul]
        exact mul_le_mul (hnorm n y) (rk_bound rA rA_finite _) (norm_nonneg _) (norm_nonneg _)
    · exact gi.norm.mul_const _
    · apply Eventually.of_forall
      intro y
      apply tendsto_const_nhds.congr'
      filter_upwards [cut_eventually y] with n hn
      simp [G, hn]
  have hlim (x : ℝ) : liminf (fun n => ENNReal.ofReal (‖rc rA (G n) x‖ ^ 4)) atTop =
      ENNReal.ofReal (‖rc rA g x‖ ^ 4) :=
    ((ENNReal.continuous_ofReal.tendsto _).comp ((hpt x).norm.pow 4)).liminf_eq
  have hmono (n : ℕ) : J4 (rc rA (G n)) ≤ (C : ENNReal)^4 * J4 g := by
    simp only [J4_eq, ← mul_pow]
    exact pow_le_pow_left' ((hC _ (hGc n) (hGs n)).trans (by gcongr; exact eLpNorm_mono (hnorm n))) _
  calc
    J4 (rc rA g) =
        ∫⁻ x, liminf (fun n => ENNReal.ofReal (‖rc rA (G n) x‖ ^ 4)) atTop := by simp only [hlim, J4]
    _ ≤ liminf (fun n => J4 (rc rA (G n))) atTop := by
      apply lintegral_liminf_le
      intro n
      exact (ENNReal.continuous_ofReal.comp ((rc_cont _ rA_finite (hGc n)
        ((hGc n).integrable_of_hasCompactSupport (hGs n))).norm.pow 4)).measurable
    _ ≤ _ := liminf_le_of_frequently_le (Eventually.of_forall hmono).frequently

def bshape : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

def bump (t : ℝ) : ℂ := bshape t

lemma bump_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) bump :=
  Complex.ofRealCLM.contDiff.comp bshape.contDiff

lemma bump_compact : HasCompactSupport bump :=
  bshape.hasCompactSupport.comp_left Complex.ofReal_zero

def env : ℝ → ℂ := 𝓕 bump

lemma env_schwartz : ∃ f : SchwartzMap ℝ ℂ, ⇑f = env := by
  exact ⟨𝓕 (bump_compact.toSchwartzMap bump_smooth), SchwartzMap.fourier_coe _⟩

lemma env_cont : Continuous env := by
  obtain ⟨f, hf⟩ := env_schwartz
  rw [← hf]
  exact f.continuous

lemma env_Jfinite : J4 env ≠ ∞ := by
  obtain ⟨f, hf⟩ := env_schwartz
  rw [← hf, J4_eq]
  have hf' : MemLp (⇑f) 4 (volume : Measure ℝ) := f.memLp 4 volume
  exact ENNReal.pow_ne_top (n := 4) hf'.eLpNorm_lt_top.ne

lemma env_zero_pos : 0 < ‖env 0‖ := by
  have hb : 0 < ∫ t : ℝ, bshape t := by
    refine bshape.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero bshape.hasCompactSupport
      (fun _ => bshape.nonneg) (x := 0) ?_
    have h := bshape.one_of_mem_closedBall (x := 0) (by simp [bshape])
    rw [h]
    norm_num
  have he : env 0 = Complex.ofReal (∫ t : ℝ, bshape t) := by
    rw [env, fourier_osc]
    simp only [mul_zero, osc, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, bump]
    exact integral_ofReal
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
  exact hb

lemma env_near : ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ε ≤ 1 / 96 ∧
    ∀ x : ℝ, |x| ≤ ε → r ≤ ‖env x‖ := by
  let r := ‖env 0‖ / 2
  have hr : 0 < r := half_pos env_zero_pos
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp env_cont.norm.continuousAt r hr
  refine ⟨r, min (δ / 2) (1 / 96), hr, lt_min (half_pos hδ) (by norm_num), min_le_right _ _, ?_⟩
  intro x hx
  have hd : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    exact hx.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hh := hclose hd
  rw [Real.dist_eq] at hh
  have hhh := neg_lt_of_abs_lt hh
  dsimp [r] at *
  linarith

def atom (m k : ℕ) (t : ℝ) : ℂ := bump ((t - freqCenter m k) / width m)

lemma atom_support (m k : ℕ) : Function.support (atom m k) ⊆ raw m k := by
  intro t ht
  change atom m k t ≠ 0 at ht
  have hs : (t - freqCenter m k) / width m ∈ Function.support (⇑bshape) := by
    intro hz
    exact ht (by simpa [atom, bump] using hz)
  rw [bshape.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  change |(t - freqCenter m k) / width m| < 1 at hs
  rw [abs_div, abs_of_pos (width_pos m), div_lt_iff₀ (width_pos m), one_mul] at hs
  have hh := abs_lt.mp hs
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

lemma atom_compact (m k : ℕ) : HasCompactSupport (atom m k) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((atom_support m k).trans Ioc_subset_Icc_self)

lemma atom_smooth (m k : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (atom m k) :=
  bump_smooth.comp (by fun_prop)

lemma atom_integrable (m k : ℕ) : Integrable (atom m k) :=
  (atom_smooth m k).continuous.integrable_of_hasCompactSupport (atom_compact m k)

def band (m : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ s, (a k : ℂ) * atom m k t

lemma band_smooth (m : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (band m s a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show band m ∅ a = fun _ => 0 by funext t; simp [band]]
    exact contDiff_const
  | insert k s hk ih =>
    rw [show band m (insert k s) a = fun t => (a k : ℂ) * atom m k t + band m s a t by
      funext t; simp [band, Finset.sum_insert hk]]
    exact (contDiff_const.mul (atom_smooth m k)).add ih

lemma band_compact (m : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) : HasCompactSupport (band m s a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show band m ∅ a = 0 by funext t; simp [band]]
    exact HasCompactSupport.zero
  | insert k s hk ih =>
    have hh : HasCompactSupport (fun x => (a k : ℂ) * atom m k x) := (atom_compact m k).mul_left
    rw [show band m (insert k s) a = (fun t => (a k : ℂ) * atom m k t) + band m s a by
      funext t; simp [band, Finset.sum_insert hk]]
    exact hh.add ih

lemma atom_fourier (m k : ℕ) (x : ℝ) :
    𝓕 (atom m k) x = (width m : ℂ) * osc (freqCenter m k * x) * env (width m * x) := by
  let c := freqCenter m k
  let d := width m
  have hd : 0 < d := width_pos m
  let T (t : ℝ) := (t - c) / d
  have hmap : Measure.map T volume = ENNReal.ofReal d • volume := by
    have hT : T = (fun t => d⁻¹ * t) ∘ (fun t => -c + t) := by
      funext t
      simp only [T, Function.comp_apply, div_eq_mul_inv]
      ring
    rw [hT, ← Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_add_left (volume : Measure ℝ) (-c)).map_eq,
      real_mul_map d⁻¹ (inv_ne_zero hd.ne'), inv_inv, abs_of_pos hd]
  let F (t : ℝ) := osc ((c + d * t) * x) * bump t
  have hF : Continuous F := (osc_cont.comp (by fun_prop)).mul bump_smooth.continuous
  have hcomp (t : ℝ) : F (T t) = osc (t * x) * atom m k t := by
    have he : c + d * T t = t := by dsimp [T]; field_simp; ring
    simp [F, he, atom, T, c, d]
  calc
    𝓕 (atom m k) x = ∫ t, F (T t) := by simp [fourier_osc, hcomp]
    _ = ∫ t, F t ∂Measure.map T volume :=
      (integral_map (show Continuous T by dsimp [T]; fun_prop).measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hd.le, env, fourier_osc]
      change (d : ℂ) * (∫ t, F t) = (d : ℂ) * osc (c * x) * ∫ t, osc (t * (d * x)) * bump t
      rw [mul_assoc]
      apply congrArg (fun z : ℂ => (d : ℂ) * z)
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      change osc ((c + d * t) * x) * bump t = _
      rw [show (c + d * t) * x = c * x + t * (d * x) by ring, osc_add, mul_assoc]

lemma band_fourier (m : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) :
    𝓕 (band m s a) x = ((width m : ℂ) * osc (((m : ℝ) + 3 * width m) * x) *
      env (width m * x)) * ∑ k ∈ s, (a k : ℂ) * osc (3 * width m * x) ^ k := by
  rw [fourier_osc]
  simp only [band, Finset.mul_sum]
  rw [integral_finsetSum s]
  · apply Finset.sum_congr rfl
    intro k hk
    have he : (∫ t, osc (t * x) * ((a k : ℂ) * atom m k t)) = (a k : ℂ) * 𝓕 (atom m k) x := by
      rw [fourier_osc, ← integral_const_mul]
      congr 1
      funext t
      ring
    rw [he, atom_fourier, show freqCenter m k * x =
      ((m : ℝ) + 3 * width m) * x + (3 * width m * x) * k by unfold freqCenter; ring, osc_add, osc_nat]
    ring
  · intro k hk
    exact ((atom_integrable m k).const_mul (a k : ℂ)).bdd_mul
      (osc_cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun t => (osc_norm (t * x)).le)

lemma mem_raw_iff_sign {m k : ℕ} (hk : k < 2 ^ m) {t : ℝ} (ht : t ∈ raw m k) :
    t ∈ rA ↔ signAt m k = 1 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hn
    have hu := cell_sub n l hl
    have hmn : m = n := by
      by_contra he
      exact Set.disjoint_left.mp (raw_block_disjoint hk l.isLt he) ht hu
    subst n
    have hkl : k = (l : ℕ) := by
      by_contra he
      exact Set.disjoint_left.mp (raw_index_disjoint m k l he) ht hu
    rw [hkl]
    by_contra he
    simp [cell, he] at hl
  · intro hs
    apply Set.mem_iUnion.mpr
    refine ⟨m, Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩⟩
    simpa [cell, hs] using ht

def gtest (m : ℕ) : ℝ → ℂ := 𝓕 (band m (Finset.range (2 ^ m)) (signAt m))

lemma gtest_cont_int (m : ℕ) : Continuous (gtest m) ∧ Integrable (gtest m) := by
  let f := (band_compact m _ (signAt m)).toSchwartzMap (band_smooth m (Finset.range (2 ^ m)) (signAt m))
  change Continuous (𝓕 (⇑f)) ∧ Integrable (𝓕 (⇑f))
  rw [← SchwartzMap.fourier_coe]
  exact ⟨(𝓕 f).continuous, (𝓕 f).integrable⟩

lemma gtest_output (m : ℕ) : rc rA (gtest m) = 𝓕 (band m (good m) (fun _ => 1)) := by
  rw [rc_fourier rA rA_meas rA_finite _ (gtest_cont_int m).1 (gtest_cont_int m).2]
  let f := band m (Finset.range (2 ^ m)) (signAt m)
  have hc : Continuous f := (band_smooth m _ _).continuous
  have hi : Integrable f := hc.integrable_of_hasCompactSupport (band_compact m _ _)
  have hinv : 𝓕⁻ (gtest m) = f := hc.fourierInv_fourier_eq hi (gtest_cont_int m).2
  rw [hinv]
  congr 1
  funext t
  change rA.indicator (band m (Finset.range (2 ^ m)) (signAt m)) t = _
  rw [band, good, Finset.sum_filter]
  by_cases ht : t ∈ rA
  · rw [Set.indicator_of_mem ht, band]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hz : atom m k t = 0
    · simp [hz]
    · have h := (mem_raw_iff_sign (Finset.mem_range.mp hk) (atom_support m k hz)).mp ht
      simp [h]
  · rw [Set.indicator_of_notMem ht]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hz : atom m k t = 0
    · simp [hz]
    · have h := mt (mem_raw_iff_sign (Finset.mem_range.mp hk) (atom_support m k hz)).mpr ht
      simp [h]

lemma env_scale (d : ℝ) (hd : 0 < d) :
    (∫⁻ x, ENNReal.ofReal (‖env (d * x)‖ ^ 4)) = ENNReal.ofReal d⁻¹ * J4 env := by
  have hF : Measurable (fun x : ℝ => ENNReal.ofReal (‖env x‖ ^ (4 : ℕ))) :=
    ENNReal.continuous_ofReal.measurable.comp (env_cont.norm.measurable.pow_const 4)
  rw [← lintegral_map hF (show Measurable (fun x : ℝ => d * x) by fun_prop),
    real_mul_map d hd.ne', abs_of_pos (inv_pos.mpr hd), lintegral_smul_measure, J4, smul_eq_mul]

lemma gtest_upper (m : ℕ) :
    J4 (gtest m) ≤ ENNReal.ofReal (width m ^ 3 * (2 * (2 : ℝ)^m) ^ 2 * (J4 env).toReal) := by
  have hd := width_pos m
  have hp (x : ℝ) : ‖gtest m x‖ ^ 4 ≤
      (width m ^ 4 * (2 * (2 : ℝ)^m) ^ 2) * ‖env (width m * x)‖ ^ 4 := by
    rw [gtest, band_fourier, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd, osc_norm, mul_one, mul_pow, mul_pow]
    have h := sign_pol_bound m (osc (3 * width m * x)) (osc_norm _)
    calc
      _ ≤ (width m ^ 4 * ‖env (width m * x)‖ ^ 4) * (2 * (2 : ℝ)^m) ^ 2 :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  calc
    J4 (gtest m) ≤ ∫⁻ x, ENNReal.ofReal (width m ^ 4 * (2 * (2 : ℝ)^m) ^ 2) *
        ENNReal.ofReal (‖env (width m * x)‖ ^ 4) := by
      apply lintegral_mono
      intro x
      simpa only [ENNReal.ofReal_mul (show 0 ≤ width m ^ 4 * (2 * (2 : ℝ)^m) ^ 2 by positivity)] using
        ENNReal.ofReal_le_ofReal (hp x)
    _ = _ := by
      have hF : Measurable (fun x : ℝ => ENNReal.ofReal (‖env (width m * x)‖ ^ (4 : ℕ))) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((env_cont.comp (continuous_const.mul continuous_id)).norm.measurable.pow_const 4)
      rw [lintegral_const_mul _ hF, env_scale _ hd]
      nth_rw 1 [← ENNReal.ofReal_toReal env_Jfinite]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply congrArg ENNReal.ofReal
      field_simp [hd.ne']
      <;> ring

lemma osc_small_re (t : ℝ) (ht : |t| ≤ 1 / 32) : 1 / 2 ≤ (osc t).re := by
  let z : ℂ := ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 1 / 4 := by
    have he : ‖z‖ = 2 * Real.pi * |t| := by simp [z, abs_of_pos Real.pi_pos]
    rw [he]
    calc
      _ ≤ 2 * Real.pi * (1 / 32) := mul_le_mul_of_nonneg_left ht (by positivity [Real.pi_pos])
      _ ≤ _ := by linarith [Real.pi_lt_four]
  have h := Complex.norm_exp_sub_one_le (hz.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
  have hre := Complex.abs_re_le_norm (Complex.exp z - 1)
  have hh : |(osc t).re - 1| ≤ 1 / 2 := by
    exact (by simpa [osc, z] using hre.trans (h.trans (by linarith)))
  have hh' := neg_le_of_abs_le hh
  linarith

lemma gtest_lower (m : ℕ) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) (hsmall : ε ≤ 1 / 96)
    (hnear : ∀ x : ℝ, |x| ≤ ε → r ≤ ‖env x‖) :
    ENNReal.ofReal (width m ^ 3 * ((2 : ℝ)^m)^3 * (r / 4)^4 * ε) ≤ J4 (rc rA (gtest m)) := by
  let d := width m
  let N := (2 : ℝ)^m
  let L := ε / (d * N)
  have hd : 0 < d := width_pos m
  have hN : 0 < N := by dsimp [N]; positivity
  have hN' : 1 ≤ N := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hL : 0 < L := div_pos hε (mul_pos hd hN)
  have hp (x : ℝ) (hx : x ∈ Icc 0 L) : d * N * (r / 4) ≤ ‖rc rA (gtest m) x‖ := by
    have hx0 : 0 ≤ x := hx.1
    have hx1 : d * x * N ≤ ε := by
      have hh := (le_div_iff₀ (mul_pos hd hN)).mp hx.2
      linarith only [show x * (d * N) = d * x * N by ring, hh]
    have hdx : 0 ≤ d * x := mul_nonneg hd.le hx0
    have hdx' : d * x ≤ ε := (le_mul_of_one_le_right hdx hN').trans hx1
    have hb := hnear (d * x) (by rwa [abs_of_nonneg hdx])
    have hre (k : ℕ) (hk : k ∈ good m) : 1 / 2 ≤ (osc (3 * d * x) ^ k).re := by
      rw [← osc_nat]
      apply osc_small_re
      have hk' : (k : ℝ) ≤ N := by
        dsimp [N]
        exact_mod_cast (Finset.mem_range.mp (Finset.mem_filter.mp hk).1).le
      rw [abs_of_nonneg (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hk' hdx
      nlinarith
    have hs : N / 4 ≤ ‖∑ k ∈ good m, osc (3 * d * x)^k‖ := by
      have hh : (∑ k ∈ good m, (1 / 2 : ℝ)) ≤ ∑ k ∈ good m, (osc (3 * d * x)^k).re :=
        Finset.sum_le_sum hre
      have hj := Complex.re_le_norm (∑ k ∈ good m, osc (3 * d * x)^k)
      rw [Complex.re_sum] at hj
      simp [nsmul_eq_mul] at hh
      linarith [good_card m, hh, hj]
    rw [gtest_output, band_fourier, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd, osc_norm, mul_one]
    simp only [Complex.ofReal_one, one_mul]
    have hh := mul_le_mul hb hs (by positivity : 0 ≤ N / 4) (norm_nonneg _)
    calc
      d * N * (r / 4) = d * (r * (N / 4)) := by ring
      _ ≤ _ := by
        simpa [d, mul_assoc] using mul_le_mul_of_nonneg_left hh hd.le
  let V := (d * N * (r / 4)) ^ 4
  have hV : 0 ≤ V := by dsimp [V]; positivity
  calc
    ENNReal.ofReal (width m ^ 3 * ((2 : ℝ)^m)^3 * (r / 4)^4 * ε) =
        ∫⁻ _ in Icc 0 L, ENNReal.ofReal V := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc,
        sub_zero, ← ENNReal.ofReal_mul hV]
      congr 1
      dsimp [V, L]
      field_simp
      <;> ring
    _ ≤ ∫⁻ x in Icc 0 L, ENNReal.ofReal (‖rc rA (gtest m) x‖^4) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (hp x hx) _)
    _ ≤ J4 (rc rA (gtest m)) := setLIntegral_le_lintegral _ _

lemma real_unbounded (C : NNReal) : ∃ g : ℝ → ℂ, Continuous g ∧ HasCompactSupport g ∧
    (C : ENNReal) * eLpNorm g 4 < eLpNorm (rc rA g) 4 := by
  by_contra! h
  obtain ⟨r, ε, hr, hε, hsmall, hnear⟩ := env_near
  let B : ℝ := (r / 4)^4 * ε
  let D : ℝ := 4 * (C : ℝ)^4 * (J4 env).toReal
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (eventually_gt_atTop (D / B))).exists
  have hbig : D < (2 : ℝ)^m * B := (div_lt_iff₀ hB).mp hm
  have hu := gtest_upper m
  have hl := gtest_lower m r ε hr hε hsmall hnear
  have hb := extend_J4 C h (gtest_cont_int m).1 (gtest_cont_int m).2
  have hh := hl.trans (hb.trans (show (C : ENNReal)^4 * J4 (gtest m) ≤
      (C : ENNReal)^4 * ENNReal.ofReal (width m ^ 3 * (2 * (2 : ℝ)^m) ^ 2 * (J4 env).toReal) by gcongr))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity : 0 ≤ (C : ℝ)),
    ← ENNReal.ofReal_mul (by positivity)] at hh
  have hnonneg : 0 ≤ (C : ℝ)^4 * (width m ^ 3 * (2 * (2 : ℝ)^m) ^ 2 * (J4 env).toReal) := by
    have := width_pos m
    positivity
  have hc := (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hh
  have hd := width_pos m
  have hrew : (width m ^ 3 * ((2 : ℝ)^m)^2) * (((2 : ℝ)^m) * B) ≤
      (width m ^ 3 * ((2 : ℝ)^m)^2) * D := by
    convert hc using 1 <;> dsimp [B, D] <;> ring
  have hpos : 0 < width m ^ 3 * ((2 : ℝ)^m)^2 := by positivity
  nlinarith only [hrew, mul_pos hpos (sub_pos.mpr hbig)]

def coord : Space 1 ≃ₗᵢ[ℝ] ℝ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (LinearMap.proj (0 : Fin 1)).comp (EuclideanSpace.equiv (Fin 1) ℝ).toLinearMap
      norm_map' := by
        intro x
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
        rfl }
    (by
      intro r
      refine ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => r), ?_⟩
      change ((EuclideanSpace.equiv (Fin 1) ℝ)
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => r))) 0 = r
      simp)

lemma coord_mp : MeasurePreserving coord volume volume := coord.measurePreserving

lemma coord_emb : MeasurableEmbedding coord := coord.toHomeomorph.toMeasurableEquiv.measurableEmbedding

lemma coord_kernel (x : Space 1) : kernel (coord ⁻¹' rA) x = rk rA (coord x) := by
  rw [rk_fourier rA rA_meas, kernel, Real.fourier_eq', Real.fourier_eq']
  rw [← coord_mp.integral_comp coord_emb]
  apply integral_congr_ae
  filter_upwards with t
  rw [coord.inner_map_map]
  by_cases ht : coord t ∈ rA <;> simp [ht]

lemma coord_conv (g : ℝ → ℂ) (x : Space 1) :
    convolve (kernel (coord ⁻¹' rA)) (g ∘ coord) x = rc rA g (coord x) := by
  rw [convolve, rc, ← coord_mp.integral_comp coord_emb]
  apply integral_congr_ae
  filter_upwards with t
  simp [coord_kernel, map_sub]

end

theorem OMA.solution : type_of% @OMA.S_mo_284613.main := by
  refine ⟨1, by decide, coord ⁻¹' rA, rA_meas.preimage coord_mp.measurable, ?_, ?_, 4, by norm_num, ?_⟩
  · rw [coord_mp.measure_preimage rA_meas.nullMeasurableSet]
    exact rA_finite
  · intro q hq
    have hk : kernel (coord ⁻¹' rA) = rk rA ∘ coord := funext coord_kernel
    rw [hk]
    refine ⟨((rk_cont rA rA_finite).comp coord.continuous).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_comp_measurePreserving (rk_cont rA rA_finite).aestronglyMeasurable coord_mp]
    exact (rk_mem q hq).eLpNorm_lt_top
  · intro C
    obtain ⟨g, hg, hs, hb⟩ := real_unbounded C
    refine ⟨g ∘ coord, hg.comp coord.continuous, hs.comp_homeomorph coord.toHomeomorph, ?_⟩
    have he : convolve (kernel (coord ⁻¹' rA)) (g ∘ coord) = rc rA g ∘ coord :=
      funext (coord_conv g)
    rw [he, eLpNorm_comp_measurePreserving hg.aestronglyMeasurable coord_mp,
      eLpNorm_comp_measurePreserving
        (rc_cont rA rA_finite hg (hg.integrable_of_hasCompactSupport hs)).aestronglyMeasurable coord_mp]
    norm_num
    exact hb
