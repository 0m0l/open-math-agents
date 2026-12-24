import OMAReductions.R_arxiv_2601_10584_R1
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for Zalcman's Conjecture (arXiv:2601.10584)

Proves `OMA.R_arxiv_2601_10584_R1.H1`, establishing the Krushkal / Zalcman coefficient inequality
`‖a_n^2 - a_{2n-1}‖ ≤ (n - 1)^2` and rotated Koebe equality characterization for all `n ≥ 3`
across the rotated Koebe family and three classical subclasses of univalent functions `S`:
* **Core engine (Carathéodory's coefficient theorem)**: if `p : ℂ → ℂ` is analytic on `disk` with
  `p 0 = 1` and `0 < (p z).re` on `disk`, then `‖coefficient p k‖ ≤ 2` for every `k ≥ 1`.
  This is proved by combining Cauchy's integral formula on `|z| = r < 1` with the complex
  conjugate mean value property of `z ↦ z^k * p z`, expressing `coefficient p k` as the circle
  average of `z⁻¹ ^ k * (2 * (p z).re)`, bounding the norm by `2 / r^k`, and letting `r → 1⁻`.
* **Rotated Koebe functions** (`z / (1 - u * z)^2`, `‖u‖ = 1`): induction on `m` computes
  `coefficient f k = k * u^(k - 1)` for `k ≥ 1`, giving `‖a_n^2 - a_{2n-1}‖ = (n - 1)^2` and
  witnessing `u` directly.
* **Starlike functions of order `1/2`** (`S*(1/2)`): removable singularity via `dslope f 0`
  makes `q(z) = 2 * (deriv f z / dslope f 0 z) - 1` a Carathéodory function on `disk`;
  Cauchy product of `z * f'(z) = p(z) * f(z)` and strong induction give `‖a_k‖ ≤ 1` for `k ≥ 1`.
* **Convex univalent functions** (`K`): `p(z) = 1 + z * f''(z) / f'(z)` is a Carathéodory
  function on `disk`; Cauchy product of `z * f''(z) = (p(z) - 1) * f'(z)` and strong induction
  prove Loewner's theorem `‖a_k‖ ≤ 1` for `k ≥ 1`.
* **Bounded-turning functions** (`R`): `p = deriv f` is a Carathéodory function on `disk`, so
  `k * ‖a_k‖ ≤ 2`, hence `‖a_k‖ ≤ 1` for `k ≥ 1`.
* In all three subclasses `S*(1/2)`, `K`, `R`, `‖a_n^2 - a_{2n-1}‖ ≤ 2 < 4 ≤ (n - 1)^2` for
  `n ≥ 3`, giving the strict inequality and making equality vacuous.
-/

open Complex Metric Filter Topology
open scoped BigOperators Real

namespace OMA.P_arxiv_2601_10584_R1_H1

open OMA.S_arxiv_2601_10584 (disk coefficient)

/-! ### Section 1: Basic Taylor Coefficient Calculus -/

private lemma zero_mem_disk : (0 : ℂ) ∈ disk :=
  Metric.mem_ball_self zero_lt_one

private lemma isOpen_disk : IsOpen disk :=
  Metric.isOpen_ball

private lemma coefficient_zero (f : ℂ → ℂ) : coefficient f 0 = f 0 := by
  simp [coefficient]

private lemma coefficient_one (f : ℂ → ℂ) : coefficient f 1 = deriv f 0 := by
  simp [coefficient]

private lemma coefficient_congr_disk {f g : ℂ → ℂ} (h : Set.EqOn f g disk) (k : ℕ) :
    coefficient f k = coefficient g k := by
  simp only [coefficient]
  rw [h.iteratedDeriv_of_isOpen isOpen_disk k zero_mem_disk]

private lemma coefficient_deriv (f : ℂ → ℂ) (k : ℕ) :
    coefficient (deriv f) k = ((k + 1 : ℕ) : ℂ) * coefficient f (k + 1) := by
  simp only [coefficient]
  rw [← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

private lemma coefficient_sub_const (f : ℂ → ℂ) (c : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    coefficient (fun z => f z - c) k = coefficient f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [coefficient]
  congr 1
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have hderiv : deriv (fun z => f z - c) = deriv f := by
    ext z
    exact deriv_sub_const c
  rw [hderiv]

private lemma coefficient_const_mul (c : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    coefficient (fun z => c * f z) k = c * coefficient f k := by
  simp only [coefficient, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma contDiffAt_zero_of_analyticOnNhd {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disk)
    (k : ℕ) : ContDiffAt ℂ k f 0 :=
  (hf 0 zero_mem_disk).contDiffAt.of_le le_top

private lemma analyticOnNhd_deriv_disk {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f disk) :
    AnalyticOnNhd ℂ (deriv f) disk :=
  (hf.differentiableOn.deriv isOpen_disk).analyticOnNhd isOpen_disk

private lemma coefficient_mul {f g : ℂ → ℂ} {k : ℕ}
    (hf : ContDiffAt ℂ k f 0) (hg : ContDiffAt ℂ k g 0) :
    coefficient (fun z => f z * g z) k =
      ∑ i ∈ Finset.range (k + 1), coefficient f i * coefficient g (k - i) := by
  simp only [coefficient]
  rw [iteratedDeriv_fun_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcomb : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hchoose : (k.choose i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
  have hifac : (i.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hkifac : ((k - i).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  rw [← hcomb]
  field_simp

private lemma coefficient_id_mul {g : ℂ → ℂ} {k : ℕ} (hg : ContDiffAt ℂ (k + 1) g 0) :
    coefficient (fun z => z * g z) (k + 1) = coefficient g k := by
  rw [coefficient_mul (f := fun z : ℂ => z) contDiffAt_id hg]
  rw [Finset.sum_eq_single 1]
  · simp [coefficient, iteratedDeriv_fun_id_zero]
  · intro i _ hi1
    simp [coefficient, iteratedDeriv_fun_id_zero, hi1]
  · intro h1
    exact absurd (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ k))) h1

/-! ### Section 2: Carathéodory's Coefficient Theorem -/

private lemma circleAverage_inv_pow_mul_eq_coefficient {p : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p disk) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    Real.circleAverage (fun z => z⁻¹ ^ k * p z) 0 r = coefficient p k := by
  have hsub : closedBall (0 : ℂ) r ⊆ disk :=
    closedBall_subset_ball hr1
  have hp_diff : DifferentiableOn ℂ p (closedBall 0 r) :=
    hp.differentiableOn.mono hsub
  have hcauchy := hp_diff.circleIntegral_one_div_sub_center_pow_smul hr0 k
  rw [Real.circleAverage_eq_circleIntegral hr0.ne']
  have hcongr :
      (∮ z in C(0, r), (z - 0)⁻¹ • (z⁻¹ ^ k * p z)) =
        ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • p z := by
    refine circleIntegral.integral_congr hr0.le fun z hz => ?_
    have hz0 : z ≠ 0 := by
      have hnorm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
      exact norm_pos_iff.mp (hnorm ▸ hr0)
    simp only [sub_zero, smul_eq_mul, one_div]
    rw [← mul_assoc, pow_succ', mul_inv, inv_pow]
  rw [hcongr, hcauchy]
  simp only [coefficient, smul_eq_mul]
  have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

private lemma circleAverage_inv_pow_mul_conj_eq_zero {p : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p disk) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    Real.circleAverage (fun z => z⁻¹ ^ k * starRingEnd ℂ (p z)) 0 r = 0 := by
  have hsub : closedBall (0 : ℂ) r ⊆ disk :=
    closedBall_subset_ball hr1
  have hp_diff : DifferentiableOn ℂ p (closedBall 0 r) :=
    hp.differentiableOn.mono hsub
  let q : ℂ → ℂ := fun z => z ^ k * p z
  have hq_diff : DifferentiableOn ℂ q (closedBall 0 r) :=
    (differentiableOn_id.pow k).mul hp_diff
  have hq_dc : DiffContOnCl ℂ q (ball 0 |r|) := by
    rw [abs_of_pos hr0]
    exact (hq_diff.mono closure_ball_subset_closedBall).diffContOnCl
  have hq_avg : Real.circleAverage q 0 r = 0 := by
    rw [hq_dc.circleAverage]
    simp [q, zero_pow (by omega : k ≠ 0)]
  have hq_int : CircleIntegrable q 0 r :=
    (hq_diff.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr0.le
  have hconj_avg : Real.circleAverage (fun z => starRingEnd ℂ (q z)) 0 r = 0 := by
    have hcomm := Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm hq_int
    change Real.circleAverage (fun z => starRingEnd ℂ (q z)) 0 r =
      starRingEnd ℂ (Real.circleAverage q 0 r) at hcomm
    rw [hcomm, hq_avg, map_zero]
  have hscale :
      Real.circleAverage (fun z => starRingEnd ℂ (q z)) 0 r =
        ((r : ℂ) ^ (2 * k)) • Real.circleAverage (fun z => z⁻¹ ^ k * starRingEnd ℂ (p z)) 0 r := by
    rw [← Real.circleAverage_fun_smul]
    refine Real.circleAverage_congr_sphere fun z hz => ?_
    have hz_norm : ‖z‖ = r := by
      simpa [abs_of_pos hr0, mem_sphere_zero_iff_norm] using hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hz_norm ▸ hr0)
    have hconj_z : starRingEnd ℂ z = (r : ℂ) ^ 2 * z⁻¹ := by
      have hmul : z * starRingEnd ℂ z = (r : ℂ) ^ 2 := by
        simpa [hz_norm] using Complex.mul_conj' z
      apply mul_left_cancel₀ hz0
      rw [hmul, ← mul_assoc, mul_comm z ((r : ℂ) ^ 2), mul_assoc, mul_inv_cancel₀ hz0, mul_one]
    simp only [q, map_mul, map_pow, smul_eq_mul, hconj_z, mul_pow, ← pow_mul, mul_assoc]
  rw [hscale] at hconj_avg
  have hr_ne : (r : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr hr0.ne')
  simpa [smul_eq_mul, hr_ne] using hconj_avg

private lemma norm_circleAverage_le {g : ℂ → ℂ} {r : ℝ} :
    ‖Real.circleAverage g 0 r‖ ≤ Real.circleAverage (fun z => ‖g z‖) 0 r := by
  rw [Real.circleAverage_def, Real.circleAverage_def, norm_smul, smul_eq_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
    (inv_nonneg.mpr Real.two_pi_pos.le)

private lemma caratheodory_coeff_bound_radius {p : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p disk) (hp0 : p 0 = 1)
    (hre : ∀ z ∈ disk, (0 : ℝ) < (p z).re)
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ k * ‖coefficient p k‖ ≤ 2 := by
  have hsub : closedBall (0 : ℂ) r ⊆ disk :=
    closedBall_subset_ball hr1
  have hp_diff : DifferentiableOn ℂ p (closedBall 0 r) :=
    hp.differentiableOn.mono hsub
  have hp_cont : ContinuousOn p (sphere 0 r) :=
    hp_diff.continuousOn.mono sphere_subset_closedBall
  have hinv_cont : ContinuousOn (fun z : ℂ => z⁻¹ ^ k) (sphere 0 r) := by
    refine (continuousOn_id.inv₀ fun z hz => ?_).pow k
    have hnorm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
    exact norm_pos_iff.mp (hnorm ▸ hr0)
  have hint1 : CircleIntegrable (fun z => z⁻¹ ^ k * p z) 0 r :=
    (hinv_cont.mul hp_cont).circleIntegrable hr0.le
  have hint2 : CircleIntegrable (fun z => z⁻¹ ^ k * starRingEnd ℂ (p z)) 0 r :=
    (hinv_cont.mul (Complex.continuous_conj.comp_continuousOn hp_cont)).circleIntegrable hr0.le
  have hrepr :
      coefficient p k =
        Real.circleAverage (fun z => z⁻¹ ^ k * ((2 * (p z).re : ℝ) : ℂ)) 0 r := by
    calc coefficient p k
        = Real.circleAverage (fun z => z⁻¹ ^ k * p z) 0 r +
            Real.circleAverage (fun z => z⁻¹ ^ k * starRingEnd ℂ (p z)) 0 r := by
          rw [circleAverage_inv_pow_mul_eq_coefficient hp hr0 hr1 k,
            circleAverage_inv_pow_mul_conj_eq_zero hp hr0 hr1 hk, add_zero]
      _ = Real.circleAverage (fun z => z⁻¹ ^ k * p z + z⁻¹ ^ k * starRingEnd ℂ (p z)) 0 r :=
          (Real.circleAverage_fun_add hint1 hint2).symm
      _ = Real.circleAverage (fun z => z⁻¹ ^ k * ((2 * (p z).re : ℝ) : ℂ)) 0 r := by
          refine Real.circleAverage_congr_sphere fun z _ => ?_
          rw [← mul_add, Complex.add_conj]
  have hre_avg : Real.circleAverage (fun z => (p z).re) 0 r = 1 := by
    have hp_int : CircleIntegrable p 0 r := hp_cont.circleIntegrable hr0.le
    have hcomm := Complex.reCLM.circleAverage_comp_comm hp_int
    change Real.circleAverage (fun z => (p z).re) 0 r = (Real.circleAverage p 0 r).re at hcomm
    have hp_dc : DiffContOnCl ℂ p (ball 0 |r|) := by
      rw [abs_of_pos hr0]
      exact (hp_diff.mono closure_ball_subset_closedBall).diffContOnCl
    rw [hcomm, hp_dc.circleAverage, hp0]
    simp
  have hnorm_le : ‖coefficient p k‖ ≤ (2 / r ^ k) := by
    calc ‖coefficient p k‖
        = ‖Real.circleAverage (fun z => z⁻¹ ^ k * ((2 * (p z).re : ℝ) : ℂ)) 0 r‖ := by
          rw [hrepr]
      _ ≤ Real.circleAverage (fun z => ‖z⁻¹ ^ k * ((2 * (p z).re : ℝ) : ℂ)‖) 0 r :=
          norm_circleAverage_le
      _ = Real.circleAverage (fun z => (2 / r ^ k) • (p z).re) 0 r := by
          refine Real.circleAverage_congr_sphere fun z hz => ?_
          have hz_norm : ‖z‖ = r := by
            simpa [abs_of_pos hr0, mem_sphere_zero_iff_norm] using hz
          have hz_disk : z ∈ disk := hsub (sphere_subset_closedBall (by simpa [abs_of_pos hr0] using hz))
          have hpos : 0 < (p z).re := hre z hz_disk
          rw [norm_mul, norm_pow, norm_inv, hz_norm, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (p z).re), smul_eq_mul, inv_pow]
          ring
      _ = (2 / r ^ k) * Real.circleAverage (fun z => (p z).re) 0 r := by
          rw [Real.circleAverage_fun_smul, smul_eq_mul]
      _ = 2 / r ^ k := by
          rw [hre_avg, mul_one]
  have hrk_pos : 0 < r ^ k := pow_pos hr0 k
  calc r ^ k * ‖coefficient p k‖
      ≤ r ^ k * (2 / r ^ k) := mul_le_mul_of_nonneg_left hnorm_le hrk_pos.le
    _ = 2 := by field_simp

private lemma caratheodory_coeff_bound {p : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p disk) (hp0 : p 0 = 1)
    (hre : ∀ z ∈ disk, (0 : ℝ) < (p z).re)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖coefficient p k‖ ≤ 2 := by
  have hcont : Continuous (fun r : ℝ => r ^ k * ‖coefficient p k‖) :=
    (continuous_pow k).mul continuous_const
  have htend : Tendsto (fun r : ℝ => r ^ k * ‖coefficient p k‖)
      (𝓝[<] 1) (𝓝 (1 ^ k * ‖coefficient p k‖)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : 1 ^ k * ‖coefficient p k‖ ≤ 2 := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact caratheodory_coeff_bound_radius hp hp0 hre hk hr.1 hr.2
  simpa using hle

/-! ### Section 3: Rotated Koebe Functions -/

private lemma one_sub_mul_ne_zero_of_mem_disk {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ∈ disk) :
    1 - u * z ≠ 0 := by
  intro h
  have huz : u * z = 1 := (sub_eq_zero.mp h).symm
  have hlt : ‖u * z‖ < 1 := by
    rw [norm_mul, hu, one_mul]
    simpa [disk, Metric.mem_ball, dist_zero_right] using hz
  rw [huz, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma iteratedDeriv_koebe_base {u : ℂ} (hu : ‖u‖ = 1) (m : ℕ) :
    ∀ z ∈ disk,
      iteratedDeriv m (fun w => ((1 - u * w) ^ 2)⁻¹) z =
        ((m + 1).factorial : ℂ) * u ^ m / (1 - u * z) ^ (m + 2) := by
  induction m with
  | zero =>
    intro z _
    simp [div_eq_mul_inv]
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun w => ((1 - u * w) ^ 2)⁻¹) =ᶠ[𝓝 z]
        (fun w => ((m + 1).factorial : ℂ) * u ^ m / (1 - u * w) ^ (m + 2)) := by
      filter_upwards [isOpen_disk.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hne : 1 - u * z ≠ 0 := one_sub_mul_ne_zero_of_mem_disk hu hz
    have hpow_ne : (1 - u * z) ^ (m + 2) ≠ 0 := pow_ne_zero _ hne
    have hlin : HasDerivAt (fun w : ℂ => 1 - u * w) (-u) z := by
      simpa using ((hasDerivAt_id z).const_mul u).const_sub (1 : ℂ)
    have hpow : HasDerivAt (fun w : ℂ => (1 - u * w) ^ (m + 2))
        (((m + 2 : ℕ) : ℂ) * (1 - u * z) ^ (m + 1) * (-u)) z := by
      simpa [Function.comp_def] using (hasDerivAt_pow (m + 2) (1 - u * z)).comp z hlin
    have hinv : HasDerivAt (fun w : ℂ => ((1 - u * w) ^ (m + 2))⁻¹)
        (-(((m + 2 : ℕ) : ℂ) * (1 - u * z) ^ (m + 1) * (-u)) /
          ((1 - u * z) ^ (m + 2)) ^ 2) z :=
      hpow.inv hpow_ne
    have hfull : HasDerivAt
        (fun w : ℂ => ((m + 1).factorial : ℂ) * u ^ m * ((1 - u * w) ^ (m + 2))⁻¹)
        (((m + 1).factorial : ℂ) * u ^ m *
          (-(((m + 2 : ℕ) : ℂ) * (1 - u * z) ^ (m + 1) * (-u)) /
            ((1 - u * z) ^ (m + 2)) ^ 2)) z :=
      hinv.const_mul (((m + 1).factorial : ℂ) * u ^ m)
    have hfun_eq :
        (fun w : ℂ => ((m + 1).factorial : ℂ) * u ^ m / (1 - u * w) ^ (m + 2)) =
          (fun w : ℂ => ((m + 1).factorial : ℂ) * u ^ m * ((1 - u * w) ^ (m + 2))⁻¹) := by
      ext w
      exact div_eq_mul_inv _ _
    rw [hfun_eq, hfull.deriv, Nat.factorial_succ (m + 1), Nat.cast_mul, pow_succ]
    field_simp
    ring

private lemma coefficient_koebe {u : ℂ} (hu : ‖u‖ = 1) {k : ℕ} (hk : 1 ≤ k) :
    coefficient (fun z => z / (1 - u * z) ^ 2) k = (k : ℂ) * u ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfun : (fun z : ℂ => z / (1 - u * z) ^ 2) = fun z => z * ((1 - u * z) ^ 2)⁻¹ := by
    ext z
    exact div_eq_mul_inv _ _
  have hcd : ContDiffAt ℂ (m + 1) (fun w : ℂ => ((1 - u * w) ^ 2)⁻¹) 0 := by
    have hbase : ContDiffAt ℂ (m + 1) (fun w : ℂ => (1 - u * w) ^ 2) 0 :=
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).pow 2
    exact hbase.inv (by simp)
  rw [hfun, coefficient_id_mul hcd]
  simp only [coefficient, iteratedDeriv_koebe_base hu m 0 zero_mem_disk]
  simp only [mul_zero, sub_zero, one_pow, div_one, Nat.factorial_succ, Nat.cast_mul,
    Nat.succ_sub_one]
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

private lemma zalcman_koebe {f : ℂ → ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (heq : Set.EqOn f (fun z => z / (1 - u * z) ^ 2) disk)
    {n : ℕ} (hn : 3 ≤ n) :
    let value := ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖
    let bound : ℝ := ((n : ℝ) - 1) ^ 2
    value ≤ bound ∧
      (value = bound →
        ∃ v : ℂ, ‖v‖ = 1 ∧ Set.EqOn f (fun z => z / (1 - v * z) ^ 2) disk) := by
  have han : coefficient f n = (n : ℂ) * u ^ (n - 1) := by
    rw [coefficient_congr_disk heq n, coefficient_koebe hu (by omega)]
  have ha2n : coefficient f (2 * n - 1) = ((2 * n - 1 : ℕ) : ℂ) * u ^ (2 * n - 2) := by
    rw [coefficient_congr_disk heq (2 * n - 1), coefficient_koebe hu (by omega)]
    have hsub : 2 * n - 1 - 1 = 2 * n - 2 := by omega
    rw [hsub]
  have hval : ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖ = ((n : ℝ) - 1) ^ 2 := by
    rw [han, ha2n]
    have hpow : (u ^ (n - 1)) ^ 2 = u ^ (2 * n - 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have hcast : ((2 * n - 1 : ℕ) : ℂ) = 2 * (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have halg : ((n : ℂ) * u ^ (n - 1)) ^ 2 - ((2 * n - 1 : ℕ) : ℂ) * u ^ (2 * n - 2) =
        ((((n : ℝ) - 1) ^ 2 : ℝ) : ℂ) * u ^ (2 * n - 2) := by
      rw [mul_pow, hpow, hcast]
      push_cast
      ring
    rw [halg, norm_mul, norm_pow, hu, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg ((n : ℝ) - 1))]
  exact ⟨le_of_eq hval, fun _ => ⟨u, hu, heq⟩⟩

/-! ### Section 4: Common Strict Bound from `‖a_k‖ ≤ 1` -/

private lemma zalcman_of_coeff_le_one {f : ℂ → ℂ}
    (hcoeff : ∀ k : ℕ, 1 ≤ k → ‖coefficient f k‖ ≤ 1)
    {n : ℕ} (hn : 3 ≤ n) :
    let value := ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖
    let bound : ℝ := ((n : ℝ) - 1) ^ 2
    value ≤ bound ∧
      (value = bound →
        ∃ u : ℂ, ‖u‖ = 1 ∧ Set.EqOn f (fun z => z / (1 - u * z) ^ 2) disk) := by
  have han : ‖coefficient f n‖ ≤ 1 := hcoeff n (by omega)
  have ha2n : ‖coefficient f (2 * n - 1)‖ ≤ 1 := hcoeff (2 * n - 1) (by omega)
  have hval_le : ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖ ≤ 2 := by
    calc ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖
        ≤ ‖coefficient f n ^ 2‖ + ‖coefficient f (2 * n - 1)‖ := norm_sub_le _ _
      _ = ‖coefficient f n‖ ^ 2 + ‖coefficient f (2 * n - 1)‖ := by rw [norm_pow]
      _ ≤ 1 ^ 2 + 1 := by nlinarith [norm_nonneg (coefficient f n)]
      _ = 2 := by norm_num
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbound : (4 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
  have hlt : ‖coefficient f n ^ 2 - coefficient f (2 * n - 1)‖ < ((n : ℝ) - 1) ^ 2 := by
    linarith
  exact ⟨le_of_lt hlt, fun heq => absurd heq (ne_of_lt hlt)⟩

/-! ### Section 5: Starlike Functions of Order `1/2` (`S*(1/2)`) -/

private lemma coeff_le_one_of_starlike_half {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f disk) (hinj : Set.InjOn f disk)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hstar : ∀ z ∈ disk, z ≠ 0 → (1 / 2 : ℝ) < (z * deriv f z / f z).re) :
    ∀ k : ℕ, 1 ≤ k → ‖coefficient f k‖ ≤ 1 := by
  have hdslope : DifferentiableOn ℂ (dslope f 0) disk :=
    (Complex.differentiableOn_dslope (isOpen_disk.mem_nhds zero_mem_disk)).mpr hf.differentiableOn
  have hfz_ne : ∀ z ∈ disk, z ≠ 0 → f z ≠ 0 := by
    intro z hz hz0 hfz
    exact hz0 (hinj hz zero_mem_disk (hfz.trans hf0.symm))
  have hdslope_ne : ∀ z ∈ disk, dslope f 0 z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp [dslope_same, hdf0]
    · rw [dslope_of_ne _ hz0, slope_def_field, hf0, sub_zero, sub_zero]
      exact div_ne_zero (hfz_ne z hz hz0) hz0
  let p : ℂ → ℂ := fun z => deriv f z / dslope f 0 z
  have hp_diff : DifferentiableOn ℂ p disk :=
    (hf.differentiableOn.deriv isOpen_disk).div hdslope hdslope_ne
  have hp_an : AnalyticOnNhd ℂ p disk := hp_diff.analyticOnNhd isOpen_disk
  have hp0 : p 0 = 1 := by
    simp [p, dslope_same, hdf0]
  have hp_eq_ne : ∀ z ∈ disk, z ≠ 0 → p z = z * deriv f z / f z := by
    intro z hz hz0
    simp only [p, dslope_of_ne _ hz0, slope_def_field, hf0, sub_zero]
    rw [div_div_eq_mul_div, mul_comm]
  have heq_disk : Set.EqOn (fun z => z * deriv f z) (fun z => p z * f z) disk := by
    intro z hz
    dsimp only
    by_cases hz0 : z = 0
    · subst hz0
      simp [hf0]
    · rw [hp_eq_ne z hz hz0, div_mul_cancel₀ _ (hfz_ne z hz hz0)]
  let q : ℂ → ℂ := fun z => 2 * p z - 1
  have hq_an : AnalyticOnNhd ℂ q disk :=
    (analyticOnNhd_const.mul hp_an).sub analyticOnNhd_const
  have hq0 : q 0 = 1 := by
    simp [q, hp0]
    norm_num
  have hq_re : ∀ z ∈ disk, (0 : ℝ) < (q z).re := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp [q, hp0]
    · have hre_q : (q z).re = 2 * (z * deriv f z / f z).re - 1 := by
        simp [q, hp_eq_ne z hz hz0]
      linarith [hstar z hz hz0]
  have hp_coeff : ∀ m : ℕ, 1 ≤ m → ‖coefficient p m‖ ≤ 1 := by
    intro m hm
    have hq_le : ‖coefficient q m‖ ≤ 2 := caratheodory_coeff_bound hq_an hq0 hq_re hm
    have hq_eq : coefficient q m = 2 * coefficient p m := by
      dsimp [q]
      rw [coefficient_sub_const (fun z => 2 * p z) 1 hm, coefficient_const_mul]
    rw [hq_eq, norm_mul, norm_ofNat] at hq_le
    linarith
  have hdf_an : AnalyticOnNhd ℂ (deriv f) disk := analyticOnNhd_deriv_disk hf
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1
      simp [coefficient_one, hdf0]
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hm1 : 1 ≤ m := by omega
      have hcoeff_eq :
          coefficient (fun z => z * deriv f z) (m + 1) =
            coefficient (fun z => p z * f z) (m + 1) :=
        coefficient_congr_disk heq_disk (m + 1)
      have hlhs : coefficient (fun z => z * deriv f z) (m + 1) =
          ((m + 1 : ℕ) : ℂ) * coefficient f (m + 1) := by
        rw [coefficient_id_mul (contDiffAt_zero_of_analyticOnNhd hdf_an (m + 1)),
          coefficient_deriv]
      have hrhs : coefficient (fun z => p z * f z) (m + 1) =
          coefficient f (m + 1) +
            ∑ i ∈ Finset.range m, coefficient p (i + 1) * coefficient f (m - i) := by
        rw [coefficient_mul (contDiffAt_zero_of_analyticOnNhd hp_an (m + 1))
          (contDiffAt_zero_of_analyticOnNhd hf (m + 1))]
        rw [Finset.sum_range_succ', Nat.sub_zero, coefficient_zero, hp0, one_mul, add_comm]
        congr 1
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [Finset.sum_range_succ]
        have hzero : coefficient f (m' + 1 + 1 - (m' + 1 + 1)) = 0 := by
          simp [coefficient_zero, hf0]
        rw [hzero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : m' + 1 + 1 - (i + 1) = m' + 1 - i := by omega
        rw [hsub]
      have hdiff : ((m : ℕ) : ℂ) * coefficient f (m + 1) =
          ∑ i ∈ Finset.range m, coefficient p (i + 1) * coefficient f (m - i) := by
        have h1 : ((m + 1 : ℕ) : ℂ) * coefficient f (m + 1) =
            coefficient f (m + 1) +
              ∑ i ∈ Finset.range m, coefficient p (i + 1) * coefficient f (m - i) := by
          rw [← hlhs, hcoeff_eq, hrhs]
        push_cast at h1 ⊢
        linear_combination h1
      have hnorm : (m : ℝ) * ‖coefficient f (m + 1)‖ ≤ (m : ℝ) := by
        calc (m : ℝ) * ‖coefficient f (m + 1)‖
            = ‖((m : ℕ) : ℂ) * coefficient f (m + 1)‖ := by
              rw [norm_mul, Complex.norm_natCast]
          _ = ‖∑ i ∈ Finset.range m, coefficient p (i + 1) * coefficient f (m - i)‖ := by
              rw [hdiff]
          _ ≤ ∑ i ∈ Finset.range m, ‖coefficient p (i + 1) * coefficient f (m - i)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have him : i < m := Finset.mem_range.mp hi
              rw [norm_mul]
              have hp1 : ‖coefficient p (i + 1)‖ ≤ 1 := hp_coeff (i + 1) (by omega)
              have hf1 : ‖coefficient f (m - i)‖ ≤ 1 := ih (m - i) (by omega) (by omega)
              nlinarith [norm_nonneg (coefficient p (i + 1)), norm_nonneg (coefficient f (m - i))]
          _ = (m : ℝ) := by simp
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      nlinarith

/-! ### Section 6: Convex Univalent Functions (`K`) — Loewner's Theorem -/

private lemma sum_two_mul_sub (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 * ((m - i : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hcongr :
        ∑ i ∈ Finset.range m, (2 * ((m + 1 - (i + 1) : ℕ) : ℝ)) =
          ∑ i ∈ Finset.range m, (2 * ((m - i : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Nat.succ_sub_succ]
    rw [hcongr, ih, Nat.sub_zero]
    push_cast
    ring

private lemma coeff_le_one_of_convex {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f disk) (hdf0 : deriv f 0 = 1)
    (hconv : ∀ z ∈ disk, deriv f z ≠ 0 ∧ (0 : ℝ) < (1 + z * deriv (deriv f) z / deriv f z).re) :
    ∀ k : ℕ, 1 ≤ k → ‖coefficient f k‖ ≤ 1 := by
  have hdf_an : AnalyticOnNhd ℂ (deriv f) disk := analyticOnNhd_deriv_disk hf
  have hddf_an : AnalyticOnNhd ℂ (deriv (deriv f)) disk := analyticOnNhd_deriv_disk hdf_an
  let p : ℂ → ℂ := fun z => 1 + z * deriv (deriv f) z / deriv f z
  have hp_an : AnalyticOnNhd ℂ p disk :=
    analyticOnNhd_const.add
      ((analyticOnNhd_id.mul hddf_an).div hdf_an fun z hz => (hconv z hz).1)
  have hp0 : p 0 = 1 := by simp [p]
  have hp_re : ∀ z ∈ disk, (0 : ℝ) < (p z).re := fun z hz => (hconv z hz).2
  have hp_coeff : ∀ m : ℕ, 1 ≤ m → ‖coefficient p m‖ ≤ 2 :=
    fun m hm => caratheodory_coeff_bound hp_an hp0 hp_re hm
  have hp1_an : AnalyticOnNhd ℂ (fun z => p z - 1) disk :=
    hp_an.sub analyticOnNhd_const
  have heq_disk : Set.EqOn (fun z => z * deriv (deriv f) z) (fun z => (p z - 1) * deriv f z) disk := by
    intro z hz
    simp only [p, add_sub_cancel_left]
    rw [div_mul_cancel₀ _ (hconv z hz).1]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1
      simp [coefficient_one, hdf0]
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hm1 : 1 ≤ m := by omega
      have hcoeff_eq :
          coefficient (fun z => z * deriv (deriv f) z) m =
            coefficient (fun z => (p z - 1) * deriv f z) m :=
        coefficient_congr_disk heq_disk m
      have hlhs : coefficient (fun z => z * deriv (deriv f) z) m =
          (m : ℂ) * ((m + 1 : ℕ) : ℂ) * coefficient f (m + 1) := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [coefficient_id_mul (contDiffAt_zero_of_analyticOnNhd hddf_an (m' + 1)),
          coefficient_deriv, coefficient_deriv, mul_assoc]
      have hrhs : coefficient (fun z => (p z - 1) * deriv f z) m =
          ∑ i ∈ Finset.range m,
            coefficient p (i + 1) * (((m - i : ℕ) : ℂ) * coefficient f (m - i)) := by
        rw [coefficient_mul (contDiffAt_zero_of_analyticOnNhd hp1_an m)
          (contDiffAt_zero_of_analyticOnNhd hdf_an m)]
        rw [Finset.sum_range_succ']
        have h0 : coefficient (fun z => p z - 1) 0 = 0 := by
          simp [coefficient_zero, hp0]
        rw [h0, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i < m := Finset.mem_range.mp hi
        rw [coefficient_sub_const p 1 (by omega), coefficient_deriv]
        have hsub : m - (i + 1) + 1 = m - i := by omega
        rw [hsub]
      have hprod_eq : (m : ℂ) * ((m + 1 : ℕ) : ℂ) * coefficient f (m + 1) =
          ∑ i ∈ Finset.range m,
            coefficient p (i + 1) * (((m - i : ℕ) : ℂ) * coefficient f (m - i)) := by
        rw [← hlhs, hcoeff_eq, hrhs]
      have hnorm : (m : ℝ) * ((m : ℝ) + 1) * ‖coefficient f (m + 1)‖ ≤ (m : ℝ) * ((m : ℝ) + 1) := by
        calc (m : ℝ) * ((m : ℝ) + 1) * ‖coefficient f (m + 1)‖
            = ‖(m : ℂ) * ((m + 1 : ℕ) : ℂ) * coefficient f (m + 1)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
              push_cast
              ring
          _ = ‖∑ i ∈ Finset.range m,
                coefficient p (i + 1) * (((m - i : ℕ) : ℂ) * coefficient f (m - i))‖ := by
              rw [hprod_eq]
          _ ≤ ∑ i ∈ Finset.range m,
                ‖coefficient p (i + 1) * (((m - i : ℕ) : ℂ) * coefficient f (m - i))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range m, (2 * ((m - i : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have him : i < m := Finset.mem_range.mp hi
              rw [norm_mul, norm_mul, Complex.norm_natCast]
              have hp2 : ‖coefficient p (i + 1)‖ ≤ 2 := hp_coeff (i + 1) (by omega)
              have hf1 : ‖coefficient f (m - i)‖ ≤ 1 := ih (m - i) (by omega) (by omega)
              have hmi : (0 : ℝ) ≤ ((m - i : ℕ) : ℝ) := Nat.cast_nonneg _
              have hprod1 : ((m - i : ℕ) : ℝ) * ‖coefficient f (m - i)‖ ≤ ((m - i : ℕ) : ℝ) := by
                nlinarith [norm_nonneg (coefficient f (m - i))]
              nlinarith [norm_nonneg (coefficient p (i + 1)),
                norm_nonneg (coefficient f (m - i))]
          _ = (m : ℝ) * ((m : ℝ) + 1) := sum_two_mul_sub m
      have hpos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        positivity
      nlinarith

/-! ### Section 7: Bounded-Turning Functions (`R`) -/

private lemma coeff_le_one_of_bounded_turning {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f disk) (hdf0 : deriv f 0 = 1)
    (hbt : ∀ z ∈ disk, (0 : ℝ) < (deriv f z).re) :
    ∀ k : ℕ, 1 ≤ k → ‖coefficient f k‖ ≤ 1 := by
  have hdf_an : AnalyticOnNhd ℂ (deriv f) disk := analyticOnNhd_deriv_disk hf
  intro k hk
  by_cases hk1 : k = 1
  · subst hk1
    simp [coefficient_one, hdf0]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hm1 : 1 ≤ m := by omega
    have hcar : ‖coefficient (deriv f) m‖ ≤ 2 :=
      caratheodory_coeff_bound hdf_an hdf0 hbt hm1
    rw [coefficient_deriv, norm_mul, Complex.norm_natCast] at hcar
    have hm2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
    nlinarith [norm_nonneg (coefficient f (m + 1))]

end OMA.P_arxiv_2601_10584_R1_H1

theorem OMA.solution : OMA.R_arxiv_2601_10584_R1.H1 := by
  intro f hf hinj hf0 hdf0 hcls n hn
  rcases hcls with ⟨u, hu, heq⟩ | hstar | hconv | hbt
  · exact OMA.P_arxiv_2601_10584_R1_H1.zalcman_koebe hu heq hn
  · exact OMA.P_arxiv_2601_10584_R1_H1.zalcman_of_coeff_le_one
      (OMA.P_arxiv_2601_10584_R1_H1.coeff_le_one_of_starlike_half hf hinj hf0 hdf0 hstar) hn
  · exact OMA.P_arxiv_2601_10584_R1_H1.zalcman_of_coeff_le_one
      (OMA.P_arxiv_2601_10584_R1_H1.coeff_le_one_of_convex hf hdf0 hconv) hn
  · exact OMA.P_arxiv_2601_10584_R1_H1.zalcman_of_coeff_le_one
      (OMA.P_arxiv_2601_10584_R1_H1.coeff_le_one_of_bounded_turning hf hdf0 hbt) hn
