import OMAStatements.S_mo_396080
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

-- Adapted from the Apache-2.0 open batch PR #191930 by xor2k.

/-!
Landau's degree-two estimate uses the square of $1+z/2+3z^2/8$ in the
coefficient integral. On the bidisk, the weights $1,3/2$ at cutoff $5/2$
retain the mixed term of $\phi(w\phi(z))$ and omit its negative $w^2$
coefficient, where $\phi(z)=(1+2z)/(2+z)$.
-/

open scoped BigOperators Interval NNReal
open Complex MeasureTheory Set OMA.S_mo_396080

noncomputable section

private def unitCircle : ℝ → ℂ := circleMap 0 1

private theorem unitCircle_norm (t : ℝ) : ‖unitCircle t‖ = 1 := by
  simp [unitCircle]

private theorem unitCircle_ne_zero (t : ℝ) : unitCircle t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [unitCircle_norm]; norm_num)

private def circleLength : ℝ := 2 * Real.pi

private theorem circleLength_pos : 0 < circleLength := by
  unfold circleLength
  positivity

private theorem integral_zpow (k : ℤ) :
    (∫ t in 0..circleLength, (unitCircle t) ^ k) =
      if k = 0 then (circleLength : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  rw [if_neg hk]
  have h : circleIntegral (fun z : ℂ => z ^ (k - 1)) 0 1 = 0 := by
    simpa only [sub_zero] using
      (circleIntegral.integral_sub_zpow_of_ne (n := k - 1) (by omega) 0 0 1)
  have heq : circleIntegral (fun z : ℂ => z ^ (k - 1)) 0 1 =
      (∫ t in 0..circleLength, (unitCircle t) ^ k) * I := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t _
    change deriv (circleMap 0 1) t * (unitCircle t) ^ (k - 1) =
      (unitCircle t) ^ k * I
    rw [deriv_circleMap]
    change (unitCircle t * I) * (unitCircle t) ^ (k - 1) = _
    calc
      _ = ((unitCircle t) ^ (1 : ℤ) * (unitCircle t) ^ (k - 1)) * I := by
        rw [zpow_one, mul_right_comm]
      _ = _ := by rw [← zpow_add₀ (unitCircle_ne_zero t), show 1 + (k - 1) = k by omega]
  rw [heq, mul_eq_zero] at h
  exact h.resolve_right I_ne_zero

private def circleAverage (g : ℂ → ℂ) : ℂ :=
  (circleLength : ℂ)⁻¹ * ∫ t in 0..circleLength, g (unitCircle t)

private def circleMoment (n : ℤ) (g : ℂ → ℂ) : ℂ :=
  circleAverage (fun u => u ^ (-n) * g u)

private theorem circleMoment_hasSum {ι : Type*} [Countable ι] (k : ι → ℤ)
    (c : ι → ℂ) (hc : Summable fun i => ‖c i‖) (n : ℤ) {g : ℂ → ℂ}
    (hg : ∀ u : ℂ, ‖u‖ = 1 → HasSum (fun i => c i * u ^ (k i)) (g u)) :
    HasSum (fun i => if k i = n then c i else 0) (circleMoment n g) := by
  classical
  have hs : HasSum
      (fun i => ∫ t in 0..circleLength, c i * (unitCircle t) ^ (k i - n))
      (∫ t in 0..circleLength, (unitCircle t) ^ (-n) * g (unitCircle t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => ‖c i‖)
      (fun i => ?_) (fun i => ?_) (ae_of_all _ fun _ _ => hc)
      intervalIntegrable_const (ae_of_all _ fun t _ => ?_)
    · apply Continuous.aestronglyMeasurable
      apply continuous_const.mul
      exact (continuous_circleMap 0 1).zpow₀ _ (fun t => Or.inl (unitCircle_ne_zero t))
    · exact ae_of_all _ fun t _ => by simp [norm_zpow, unitCircle_norm]
    · refine ((hg _ (unitCircle_norm t)).mul_left ((unitCircle t) ^ (-n))).congr_fun ?_
      intro i
      rw [sub_eq_add_neg, zpow_add₀ (unitCircle_ne_zero t)]
      ring
  refine (hs.mul_left ((circleLength : ℂ)⁻¹)).congr_fun fun i => ?_
  rw [intervalIntegral.integral_const_mul, integral_zpow]
  by_cases h : k i = n
  · have hL : (circleLength : ℂ) ≠ 0 := by exact_mod_cast circleLength_pos.ne'
    simp [h, mul_left_comm, inv_mul_cancel₀ hL]
  · have h' : k i - n ≠ 0 := sub_ne_zero.mpr h
    simp [h, h']

private theorem circleMoment_pow (c : ℕ → ℂ) (hc : Summable fun i => ‖c i‖)
    {g : ℂ → ℂ} (hg : ∀ u : ℂ, ‖u‖ = 1 →
      HasSum (fun i => c i * u ^ i) (g u)) (n : ℤ) :
    circleMoment n g = if 0 ≤ n then c n.toNat else 0 := by
  have h := circleMoment_hasSum (fun i : ℕ => (i : ℤ)) c hc n
    (fun u hu => by simpa using hg u hu)
  rw [← h.tsum_eq]
  split_ifs with hn
  · rw [tsum_eq_single n.toNat]
    · simp [Int.toNat_of_nonneg hn]
    · intro i hi
      have : (i : ℤ) ≠ n := by omega
      simp [this]
  · have hzero (i : ℕ) : (if (i : ℤ) = n then c i else 0) = 0 := by
      have : (i : ℤ) ≠ n := by omega
      simp [this]
    simp [hzero]

private theorem circleMoment_polynomial (a : ℕ → ℂ) (N : ℕ) {g : ℂ → ℂ}
    (hg : CircleIntegrable g 0 1) (n : ℤ) :
    circleMoment n (fun u => g u * ∑ j ∈ Finset.range N, a j * u ^ j) =
      ∑ j ∈ Finset.range N, a j * circleMoment (n - j) g := by
  have hi (j : ℕ) :
      CircleIntegrable (fun u => a j * (u ^ ((j : ℤ) - n) * g u)) 0 1 := by
    have hz : ContinuousOn (fun u : ℂ => u ^ ((j : ℤ) - n)) (Metric.sphere 0 |(1 : ℝ)|) :=
      continuousOn_id.zpow₀ _ (fun u hu => Or.inl (by
        intro he
        change u = 0 at he
        subst u
        simp at hu))
    exact (hg.continuousOn_mul hz).const_smul (a := a j)
  unfold circleMoment circleAverage
  have heq (u : ℂ) (hu : u ≠ 0) (j : ℕ) :
      u ^ (-n) * (g u * (a j * u ^ j)) = a j * (u ^ ((j : ℤ) - n) * g u) := by
    rw [sub_eq_add_neg, zpow_add₀ hu, zpow_natCast]
    ring
  simp_rw [Finset.mul_sum]
  rw [show (fun t : ℝ => ∑ j ∈ Finset.range N,
      unitCircle t ^ (-n) * (g (unitCircle t) * (a j * unitCircle t ^ j))) =
      fun t => ∑ j ∈ Finset.range N,
        a j * (unitCircle t ^ ((j : ℤ) - n) * g (unitCircle t)) from
    funext fun t => Finset.sum_congr rfl fun j _ => heq _ (unitCircle_ne_zero t) j]
  have hi' (j : ℕ) (_ : j ∈ Finset.range N) : IntervalIntegrable
      (fun t => a j * (unitCircle t ^ ((j : ℤ) - n) * g (unitCircle t)))
      volume 0 circleLength := hi j
  rw [intervalIntegral.integral_finsetSum hi', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, mul_left_comm, neg_sub]

private theorem norm_circleMoment_le (n : ℤ) {g : ℂ → ℂ} (hg : CircleIntegrable g 0 1)
    {B : ℝ → ℝ} (hB : IntervalIntegrable B volume 0 circleLength)
    (h : ∀ t, ‖g (unitCircle t)‖ ≤ B t) :
    ‖circleMoment n g‖ ≤ circleLength⁻¹ * ∫ t in 0..circleLength, B t := by
  have hz : ContinuousOn (fun u : ℂ => u ^ (-n)) (Metric.sphere 0 |(1 : ℝ)|) :=
    continuousOn_id.zpow₀ _ (fun u hu => Or.inl (by
      intro he
      change u = 0 at he
      subst u
      simp at hu))
  have hgi := (hg.continuousOn_mul hz).norm
  unfold circleMoment circleAverage
  rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg circleLength_pos.le]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr circleLength_pos.le)
  refine (intervalIntegral.norm_integral_le_integral_norm circleLength_pos.le).trans ?_
  apply intervalIntegral.integral_mono_on circleLength_pos.le hgi hB
  intro t _
  change ‖unitCircle t ^ (-n) * g (unitCircle t)‖ ≤ B t
  simpa [norm_mul, norm_zpow, unitCircle_norm] using h t

private theorem circleMoment_one (n : ℤ) :
    circleMoment n (fun _ => 1) = if n = 0 then 1 else 0 := by
  have hL : (circleLength : ℂ) ≠ 0 := by exact_mod_cast circleLength_pos.ne'
  simp only [circleMoment, circleAverage, mul_one, integral_zpow]
  by_cases h : n = 0 <;> simp [h, hL]

private def diskKernel (u : ℂ) : ℂ := 1 + u / 2 + 3 * u ^ 2 / 8

private def kernelSqCoeff : ℕ → ℂ
  | 0 | 1 | 2 => 1
  | 3 => 3 / 8
  | 4 => 9 / 64
  | _ => 0

private def kernelNormCoeff : ℕ → ℂ
  | 0 | 4 => 3 / 8
  | 1 | 3 => 11 / 16
  | 2 => 89 / 64
  | _ => 0

private theorem diskKernel_sq (u : ℂ) :
    diskKernel u ^ 2 = ∑ j ∈ Finset.range 5, kernelSqCoeff j * u ^ j := by
  simp [diskKernel, kernelSqCoeff, Finset.sum_range_succ]
  ring

private theorem diskKernel_norm_sq (u : ℂ) (hu : ‖u‖ = 1) :
    (↑(‖diskKernel u‖ ^ 2) : ℂ) =
      u ^ (-(2 : ℤ)) * ∑ j ∈ Finset.range 5, kernelNormCoeff j * u ^ j := by
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hc : (starRingEnd ℂ) u = u⁻¹ := by simp [Complex.inv_def, ← Complex.sq_norm, hu]
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp [diskKernel, kernelNormCoeff, Finset.sum_range_succ, hc, zpow_neg, map_ofNat]
  field_simp
  ring

private theorem diskKernel_integral :
    circleLength⁻¹ * ∫ t in 0..circleLength, ‖diskKernel (unitCircle t)‖ ^ 2 = 89 / 64 := by
  have hm : circleMoment 2 (fun u => ∑ j ∈ Finset.range 5, kernelNormCoeff j * u ^ j) =
      89 / 64 := by
    simpa [circleMoment_one, kernelNormCoeff, Finset.sum_range_succ] using
      (circleMoment_polynomial kernelNormCoeff 5 (circleIntegrable_const (1 : ℂ) 0 1) 2)
  have he : circleMoment 2 (fun u => ∑ j ∈ Finset.range 5, kernelNormCoeff j * u ^ j) =
      (↑(circleLength⁻¹ * ∫ t in 0..circleLength, ‖diskKernel (unitCircle t)‖ ^ 2) : ℂ) := by
    unfold circleMoment circleAverage
    push_cast
    rw [← intervalIntegral.integral_ofReal]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => (diskKernel_norm_sq _ (unitCircle_norm t)).symm
  rw [he] at hm
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_ofNat, Complex.ofReal_div] using hm

private theorem cutoff_floor : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
  apply (Nat.floor_eq_iff (by norm_num)).2
  norm_num

/-- Landau's degree-two upper bound, using the square of $1+z/2+3z^2/8$. -/
private theorem disk_trunc_bound {c : ℕ → ℂ} (ha : Admissible c) {z : ℂ}
    (hz : z ∈ disk) : ‖trunc (5 / 2) c z‖ ≤ 89 / 64 := by
  obtain ⟨f, hfa, hf⟩ := ha
  let g (u : ℂ) := f (z * u)
  let d (i : ℕ) := c i * z ^ i
  have hd : Summable fun i => ‖d i‖ := (hf z hz).2.summable.norm
  have hz' (u : ℂ) (hu : ‖u‖ = 1) : z * u ∈ disk := by
    change ‖z * u‖ < 1
    simpa [disk, norm_mul, hu] using hz
  have hg (u : ℂ) (hu : ‖u‖ = 1) : HasSum (fun i => d i * u ^ i) (g u) := by
    simpa [d, g, mul_pow, mul_assoc] using (hf (z * u) (hz' u hu)).2
  have hgc : ContinuousOn g (Metric.sphere 0 |(1 : ℝ)|) :=
    hfa.continuousOn.comp (by fun_prop) (fun u hu => hz' u (by simpa using hu))
  have hgi := hgc.circleIntegrable'
  have hm : circleMoment 2 (fun u => g u * diskKernel u ^ 2) = trunc (5 / 2) c z := by
    simp only [diskKernel_sq]
    rw [circleMoment_polynomial _ _ hgi]
    simp [circleMoment_pow d hd hg, kernelSqCoeff, trunc, cutoff_floor, d,
      Finset.sum_range_succ]
    ring
  have hcont : Continuous fun u : ℂ => diskKernel u ^ 2 := by
    unfold diskKernel
    fun_prop
  have hB : IntervalIntegrable (fun t => ‖diskKernel (unitCircle t)‖ ^ 2)
      volume 0 circleLength := by
    apply Continuous.intervalIntegrable
    unfold diskKernel unitCircle
    fun_prop
  rw [← hm, ← diskKernel_integral]
  refine norm_circleMoment_le 2 (hgi.mul_continuousOn hcont.continuousOn) hB (fun t => ?_)
  change ‖g (unitCircle t) * diskKernel (unitCircle t) ^ 2‖ ≤ _
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (hf _ (hz' _ (unitCircle_norm t))).1

private theorem disk_norm_bound : truncNorm (5 / 2) ≤ 89 / 64 := by
  apply csSup_le
  · refine ⟨0, (fun _ => 0), 0, ?_, ?_, by simp [trunc]⟩
    · refine ⟨fun _ => 0, fun _ _ => analyticAt_const, fun _ _ => ?_⟩
      simp [hasSum_zero]
    · simp [disk]
  · rintro r ⟨c, z, hc, hz, rfl⟩
    exact disk_trunc_bound hc hz

private def weightedIndices : Finset (ℕ × ℕ) :=
  {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)}

private theorem mem_weightedIndices (mn : ℕ × ℕ) :
    mn ∈ weightedIndices ↔ 2 * mn.1 + 3 * mn.2 ≤ 5 := by
  obtain ⟨m, n⟩ := mn
  simp [weightedIndices]
  omega

private theorem fixed_trunc₂ (c : ℕ × ℕ → ℂ) (p : ℂ × ℂ) :
    trunc₂ 1 (3 / 2) (5 / 2) c p =
      ∑ mn ∈ weightedIndices, c mn * p.1 ^ mn.1 * p.2 ^ mn.2 := by
  unfold trunc₂
  rw [cutoff_floor]
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ⟨m, n⟩
  have he : (1 : ℝ) * (m : ℝ) + (3 / 2) * (n : ℝ) ≤ 5 / 2 ↔
      2 * m + 3 * n ≤ 5 := by
    have hr : ((2 * m + 3 * n : ℕ) : ℝ) ≤ (5 : ℝ) ↔ 2 * m + 3 * n ≤ 5 := by
      exact_mod_cast Iff.rfl
    rw [← hr]
    push_cast
    constructor <;> intro h <;> linarith
  simp only [mem_weightedIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    he]
  omega

private theorem bidisk_term_bound {c : ℕ × ℕ → ℂ} (ha : Admissible₂ c)
    {p : ℂ × ℂ} (hp : p ∈ bidisk) (mn : ℕ × ℕ) (hmn : mn ∈ weightedIndices) :
    ‖c mn * p.1 ^ mn.1 * p.2 ^ mn.2‖ ≤ 1 := by
  obtain ⟨f, hfa, hf⟩ := ha
  let d (j : ℕ × ℕ) := c j * p.1 ^ j.1 * p.2 ^ j.2
  let k (j : ℕ × ℕ) : ℤ := 2 * (j.1 : ℤ) + 3 * (j.2 : ℤ)
  let g (u : ℂ) := f (p.1 * u ^ 2, p.2 * u ^ 3)
  have hd : Summable fun j => ‖d j‖ := (hf p hp).2.summable.norm
  have hp' (u : ℂ) (hu : ‖u‖ = 1) : (p.1 * u ^ 2, p.2 * u ^ 3) ∈ bidisk := by
    rcases hp with ⟨hp₁, hp₂⟩
    change ‖p.1‖ < 1 at hp₁
    change ‖p.2‖ < 1 at hp₂
    change ‖p.1 * u ^ 2‖ < 1 ∧ ‖p.2 * u ^ 3‖ < 1
    simpa [norm_mul, norm_pow, hu] using And.intro hp₁ hp₂
  have hg (u : ℂ) (hu : ‖u‖ = 1) : HasSum (fun j => d j * u ^ k j) (g u) := by
    refine ((hf _ (hp' u hu)).2).congr_fun fun j => ?_
    have hk : k j = ((2 * j.1 + 3 * j.2 : ℕ) : ℤ) := by simp [k]
    rw [hk, zpow_natCast, pow_add, pow_mul u 2, pow_mul u 3]
    simp only [d, mul_pow]
    ring
  have hgc : ContinuousOn g (Metric.sphere 0 |(1 : ℝ)|) :=
    hfa.continuousOn.comp (by fun_prop) (fun u hu => hp' u (by simpa using hu))
  have hm := circleMoment_hasSum k d hd (k mn) hg
  have hex : circleMoment (k mn) g = d mn := by
    rw [← hm.tsum_eq, tsum_eq_single mn, if_pos rfl]
    intro j hj
    have hne : k j ≠ k mn := by
      rcases mn with ⟨m, n⟩
      rcases j with ⟨i, j⟩
      have hmn' := (mem_weightedIndices (m, n)).mp hmn
      change 2 * m + 3 * n ≤ 5 at hmn'
      intro he
      change 2 * (i : ℤ) + 3 * (j : ℤ) = 2 * (m : ℤ) + 3 * (n : ℤ) at he
      have hn : n ≤ 1 := by omega
      have hj' : j ≤ 1 := by omega
      have hh : i = m ∧ j = n := by
        interval_cases n <;> interval_cases j <;> omega
      exact hj (Prod.ext hh.1 hh.2)
    simp [hne]
  change ‖d mn‖ ≤ 1
  rw [← hex]
  calc
    ‖circleMoment (k mn) g‖ ≤
        circleLength⁻¹ * ∫ _ in 0..circleLength, (1 : ℝ) :=
      norm_circleMoment_le _ hgc.circleIntegrable' intervalIntegrable_const
        (fun t => (hf _ (hp' _ (unitCircle_norm t))).1)
    _ = 1 := by simp [circleLength_pos.ne']

private theorem bidisk_bddAbove :
    BddAbove {r : ℝ | ∃ (c : ℕ × ℕ → ℂ) (p : ℂ × ℂ),
      Admissible₂ c ∧ p ∈ bidisk ∧ r = ‖trunc₂ 1 (3 / 2) (5 / 2) c p‖} := by
  refine ⟨(weightedIndices.card : ℝ), ?_⟩
  rintro r ⟨c, p, ha, hp, rfl⟩
  rw [fixed_trunc₂]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (fun mn hmn => bidisk_term_bound ha hp mn hmn)

private def mobius (z : ℂ) : ℂ := (1 + 2 * z) / (2 + z)

private theorem mobius_denom {z : ℂ} (hz : ‖z‖ ≤ 1) : 2 + z ≠ 0 := by
  intro h
  have he : z = -(2 : ℂ) := by linear_combination h
  rw [he, norm_neg, Complex.norm_ofNat] at hz
  norm_num at hz

private theorem mobius_analytic {z : ℂ} (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ mobius z := by
  unfold mobius
  exact (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
    (analyticAt_const.add analyticAt_id) (mobius_denom hz)

private theorem mobius_bound {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖mobius z‖ ≤ 1 := by
  have hsq : ‖(2 : ℂ) + z‖ ^ 2 - ‖1 + 2 * z‖ ^ 2 = 3 * (1 - ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
    norm_num
    ring
  have hzsq : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  have hs : ‖1 + 2 * z‖ ^ 2 ≤ ‖(2 : ℂ) + z‖ ^ 2 := by linarith
  rw [mobius, norm_div, div_le_one (norm_pos_iff.mpr (mobius_denom hz))]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

private def outerCoeff : ℕ → ℂ
  | 0 => 1 / 2
  | n + 1 => (3 / 4) * (-(1 / 2 : ℂ)) ^ n

private theorem outerCoeff_bound (n : ℕ) : ‖outerCoeff n‖ ≤ 1 := by
  cases n with
  | zero => norm_num [outerCoeff, norm_div, Complex.norm_ofNat]
  | succ n =>
    simp only [outerCoeff, norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat,
      norm_one]
    exact (mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans (by norm_num)

private theorem outer_hasSum {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n => outerCoeff n * u ^ n) (mobius u) := by
  have hn : ‖(-(1 / 2 : ℂ)) * u‖ < 1 := by
    rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    linarith
  have he : ((3 / 4 : ℂ) * u) * (1 - (-(1 / 2 : ℂ)) * u)⁻¹ = mobius u - 1 / 2 := by
    have hden := mobius_denom hu.le
    have hden' : 1 - (-(1 / 2 : ℂ)) * u ≠ 0 := by
      intro h
      apply hden
      linear_combination 2 * h
    unfold mobius
    field_simp [hden, hden']
    ring
  apply (hasSum_nat_add_iff' 1).1
  simp only [Finset.sum_range_one, outerCoeff, pow_zero, mul_one]
  rw [← he]
  refine ((hasSum_geometric_of_norm_lt_one hn).mul_left ((3 / 4 : ℂ) * u)).congr_fun ?_
  intro n
  rw [pow_succ, mul_pow]
  ring

private def innerSeries (n : ℕ) :=
  cauchyPowerSeries (fun z : ℂ => mobius z ^ n) 0 1

private def innerCoeff (n m : ℕ) : ℂ := innerSeries n m (fun _ => 1)

private theorem innerSeries_spec (n : ℕ) :
    HasFPowerSeriesOnBall (fun z : ℂ => mobius z ^ n) (innerSeries n) 0 1 := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => mobius z ^ n) (Metric.closedBall 0 (1 : ℝ)) := by
    intro z hz
    exact ((mobius_analytic (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).pow
      n).differentiableAt.differentiableWithinAt
  simpa [innerSeries] using hd.hasFPowerSeriesOnBall (R := 1) (by norm_num)

private theorem inner_hasSum (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m => innerCoeff n m * z ^ m) (mobius z ^ n) := by
  have hb : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.coe_one, Metric.eball_coe]
    simpa [Metric.mem_ball, dist_zero_right] using hz
  simpa [innerCoeff, innerSeries, cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply,
    Finset.prod_const, smul_eq_mul, mul_comm] using (innerSeries_spec n).hasSum hb

private theorem innerCoeff_bound (n m : ℕ) : ‖innerCoeff n m‖ ≤ 1 := by
  have hcont : Continuous fun t => mobius (unitCircle t) := by
    have hm : ContinuousOn mobius (Metric.sphere (0 : ℂ) 1) := by
      intro z hz
      have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      exact (mobius_analytic hnorm.le).continuousAt.continuousWithinAt
    exact hm.comp_continuous (continuous_circleMap 0 1) (circleMap_mem_sphere 0 zero_le_one)
  have hi : (∫ t in 0..circleLength, ‖mobius (unitCircle t) ^ n‖) ≤ circleLength := by
    calc
      _ ≤ ∫ _ in 0..circleLength, (1 : ℝ) :=
        intervalIntegral.integral_mono_on circleLength_pos.le
          ((hcont.pow n).norm.intervalIntegrable _ _) intervalIntegrable_const
          (fun t _ => by
            change ‖mobius (unitCircle t) ^ n‖ ≤ 1
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg _) (mobius_bound (unitCircle_norm t).le))
      _ = _ := by simp
  calc
    ‖innerCoeff n m‖ ≤ ‖innerSeries n m‖ := by
      have h := (innerSeries n m).le_opNorm (fun _ => 1)
      simp only [norm_one, Finset.prod_const, one_pow, mul_one] at h
      exact h
    _ ≤ circleLength⁻¹ * ∫ t in 0..circleLength, ‖mobius (unitCircle t) ^ n‖ := by
      simpa [innerSeries, circleLength, unitCircle] using
        norm_cauchyPowerSeries_le (fun z => mobius z ^ n) 0 1 m
    _ ≤ 1 := by
      calc
        _ ≤ circleLength⁻¹ * circleLength :=
          mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr circleLength_pos.le)
        _ = _ := inv_mul_cancel₀ circleLength_pos.ne'

private theorem innerCoeff_const (m : ℕ) (hm : m ≠ 0) : innerCoeff 0 m = 0 := by
  have hs : HasFPowerSeriesAt (fun _ : ℂ => (1 : ℂ)) (innerSeries 0) 0 := by
    simpa using (innerSeries_spec 0).hasFPowerSeriesAt
  have he := hs.eq_formalMultilinearSeries hasFPowerSeriesAt_const
  simp [innerCoeff, he, constFormalMultilinearSeries]

private theorem innerCoeff_zero (n : ℕ) : innerCoeff n 0 = (1 / 2 : ℂ) ^ n := by
  rw [innerCoeff, (innerSeries_spec n).hasFPowerSeriesAt.coeff_zero]
  norm_num [mobius]

private theorem innerCoeff_one : innerCoeff 1 1 = 3 / 4 := by
  have h₁ : HasDerivAt (fun z : ℂ => mobius z ^ 1) (innerCoeff 1 1) 0 :=
    (innerSeries_spec 1).hasFPowerSeriesAt.hasDerivAt
  simp only [pow_one] at h₁
  have hid := hasDerivAt_id (0 : ℂ)
  have h₂ := ((hid.const_mul 2).const_add 1).div (hid.const_add 2) (by norm_num [id])
  have hnum : ((2 : ℂ) * 1 * (2 + id (0 : ℂ)) - (1 + 2 * id 0) * 1) /
      (2 + id 0) ^ 2 = 3 / 4 := by norm_num [id]
  rw [hnum] at h₂
  exact h₁.unique h₂

private theorem mobius_argument_lt {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖w * mobius z‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg w) (mobius_bound hz.le)).trans_lt hw

/-- The coefficient of $z^m w^n$ in the function $\phi(w\phi(z))$. -/
private def witnessCoeff (mn : ℕ × ℕ) : ℂ :=
  outerCoeff mn.2 * innerCoeff mn.2 mn.1

private theorem witness_hasSum {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun mn : ℕ × ℕ => witnessCoeff mn * z ^ mn.1 * w ^ mn.2)
      (mobius (w * mobius z)) := by
  let row (n m : ℕ) := witnessCoeff (m, n) * z ^ m * w ^ n
  have hs : Summable (fun nm : ℕ × ℕ => row nm.1 nm.2) := by
    have hg := (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg z) hz) (fun _ => by positivity)
      (fun _ => by positivity)
    apply hg.of_norm_bounded
    intro ⟨n, m⟩
    have hc : ‖witnessCoeff (m, n)‖ ≤ 1 := by
      rw [witnessCoeff, norm_mul]
      exact mul_le_one₀ (outerCoeff_bound n) (norm_nonneg _) (innerCoeff_bound n m)
    dsimp [row]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_comm (‖w‖ ^ n)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) hc) (by positivity)
  have hrow (n : ℕ) : HasSum (row n) (outerCoeff n * (w * mobius z) ^ n) := by
    rw [mul_pow, ← mul_assoc]
    refine ((inner_hasSum n hz).mul_left (outerCoeff n * w ^ n)).congr_fun fun m => ?_
    dsimp [row, witnessCoeff]
    ring
  have he := (hs.hasSum.prod_fiberwise hrow).unique (outer_hasSum (mobius_argument_lt hz hw))
  have hh : HasSum (fun nm : ℕ × ℕ => row nm.1 nm.2) (mobius (w * mobius z)) :=
    he ▸ hs.hasSum
  exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hh

private theorem witness_admissible : Admissible₂ witnessCoeff := by
  refine ⟨fun p => mobius (p.2 * mobius p.1), ?_, ?_⟩
  · intro p hp
    have hz : ‖p.1‖ < 1 := hp.1
    have hw : ‖p.2‖ < 1 := hp.2
    have h₁ : AnalyticAt ℂ (fun q : ℂ × ℂ => mobius q.1) p :=
      (mobius_analytic hz.le).comp analyticAt_fst
    have h₂ : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2 * mobius q.1) p := analyticAt_snd.mul h₁
    exact AnalyticAt.comp (g := mobius) (f := fun q : ℂ × ℂ => q.2 * mobius q.1)
      (mobius_analytic (mobius_argument_lt hz hw).le) h₂
  · intro p hp
    have hz : ‖p.1‖ < 1 := hp.1
    have hw : ‖p.2‖ < 1 := hp.2
    exact ⟨mobius_bound (mobius_argument_lt hz hw).le, witness_hasSum hz hw⟩

private def witnessPoint : ℂ × ℂ := (((49 / 50 : ℝ) : ℂ), ((49 / 50 : ℝ) : ℂ))

private theorem witnessPoint_mem : witnessPoint ∈ bidisk := by
  norm_num [witnessPoint, bidisk, disk, norm_real, Real.norm_eq_abs]

private theorem witness_value :
    trunc₂ 1 (3 / 2) (5 / 2) witnessCoeff witnessPoint = ((56309 / 40000 : ℝ) : ℂ) := by
  rw [fixed_trunc₂]
  simp [weightedIndices, witnessCoeff, innerCoeff_const, innerCoeff_zero, innerCoeff_one,
    outerCoeff, witnessPoint, Finset.sum_insert]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_396080.main := by
  refine ⟨1, 3 / 2, 5 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := le_csSup bidisk_bddAbove
    ⟨witnessCoeff, witnessPoint, witness_admissible, witnessPoint_mem, rfl⟩
  rw [witness_value, norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at h
  exact disk_norm_bound.trans_lt ((by norm_num : (89 / 64 : ℝ) < 56309 / 40000).trans_le h)
