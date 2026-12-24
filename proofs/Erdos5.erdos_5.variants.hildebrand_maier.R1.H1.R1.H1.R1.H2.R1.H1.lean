import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_R1_H1_R1_H1_R1_H2_R1
import Mathlib


/-! Adapted from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). Extracted from the PrimeGaps modules identified below. -/

-- OAI.NumberTheory.PrimeGaps.Profiles

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

noncomputable def reciprocalBump (R : ℝ) (hR : 2 ≤ R) :
    ContDiffBump ((R + 1) / 2) where
  rIn := (R - 1) / 2
  rOut := R / 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

noncomputable def q8l (R : ℝ) (hR : 2 ≤ R) (u : ℝ) : ℝ :=
  reciprocalBump R hR u / u

theorem reciprocalBump_eq_zero_left {R : ℝ} (hR : 2 ≤ R) {u : ℝ}
    (hu : u ≤ 1 / 2) : reciprocalBump R hR u = 0 := by
  apply ContDiffBump.zero_of_le_dist
  change R / 2 ≤ dist u ((R + 1) / 2)
  rw [Real.dist_eq, abs_of_nonpos (by linarith : u - (R + 1) / 2 ≤ 0)]
  linarith

theorem reciprocalBump_eq_zero_right {R : ℝ} (hR : 2 ≤ R) {u : ℝ}
    (hu : 2 * R ≤ u) : reciprocalBump R hR u = 0 := by
  apply ContDiffBump.zero_of_le_dist
  change R / 2 ≤ dist u ((R + 1) / 2)
  rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ u - (R + 1) / 2)]
  linarith

theorem q8d {R : ℝ} (hR : 2 ≤ R) {u : ℝ}
    (hu : u ≤ 1 / 2) : q8l R hR u = 0 := by
  simp [q8l, reciprocalBump_eq_zero_left hR hu]

theorem q8l_zero_right {R : ℝ} (hR : 2 ≤ R) {u : ℝ}
    (hu : 2 * R ≤ u) : q8l R hR u = 0 := by
  simp [q8l, reciprocalBump_eq_zero_right hR hu]

theorem q8l_eq_inv {R : ℝ} (hR : 2 ≤ R) {u : ℝ}
    (hu : u ∈ Icc 1 R) : q8l R hR u = u⁻¹ := by
  have hb : reciprocalBump R hR u = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    change dist u ((R + 1) / 2) ≤ (R - 1) / 2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hu.1, hu.2]
  simp [q8l, hb]

theorem q8l_nonneg {R : ℝ} (hR : 2 ≤ R) (u : ℝ) :
    0 ≤ q8l R hR u := by
  by_cases hu : u ≤ 1 / 2
  · rw [q8d hR hu]
  · exact div_nonneg (ContDiffBump.nonneg _) (by linarith)

theorem q8h {R : ℝ} (hR : 2 ≤ R) :
    ContDiff ℝ ∞ (q8l R hR) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u = 0
  · subst u
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    exact q8d hR hx.le
  · exact (ContDiffBump.contDiffAt _).div contDiffAt_id hu

theorem q8f {R : ℝ} (hR : 2 ≤ R) :
    HasCompactSupport (q8l R hR) := by
  unfold q8l
  simp only [div_eq_mul_inv]
  exact ((reciprocalBump R hR).hasCompactSupport.mul_right (f' := fun u : ℝ => u⁻¹))

theorem q8l_integrable {R : ℝ} (hR : 2 ≤ R) :
    Integrable (q8l R hR) :=
  (q8h hR).continuous.integrable_of_hasCompactSupport
    (q8f hR)

theorem q8l_sq_integrable {R : ℝ} (hR : 2 ≤ R) :
    Integrable (fun u => q8l R hR u ^ 2) := by
  apply ((q8h hR).continuous.pow 2).integrable_of_hasCompactSupport
  simpa only [pow_two] using (q8f hR).mul_right

theorem q8l_moment_integrable {R : ℝ} (hR : 2 ≤ R) :
    Integrable (fun u => u * q8l R hR u ^ 2) := by
  apply (continuous_id.mul ((q8h hR).continuous.pow 2)).integrable_of_hasCompactSupport
  apply HasCompactSupport.mul_left
  simpa only [pow_two] using (q8f hR).mul_right

theorem q8l_mass_lower {R : ℝ} (hR : 2 ≤ R) :
    Real.log R ≤ ∫ u, q8l R hR u := by
  have h1 : (1 : ℝ) ≤ R := by linarith
  have heq : (∫ u in (1 : ℝ)..R, q8l R hR u) = Real.log R := by
    rw [intervalIntegral.integral_congr (g := fun u : ℝ => u⁻¹) (by
      intro u hu
      rw [uIcc_of_le h1] at hu
      exact q8l_eq_inv hR hu)]
    simpa using integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < R)
  rw [← heq, intervalIntegral.integral_of_le h1]
  exact setIntegral_le_integral (q8l_integrable hR)
    (Filter.Eventually.of_forall (q8l_nonneg hR))

theorem q8l_sq_mass_pos {R : ℝ} (hR : 2 ≤ R) :
    0 < ∫ u, q8l R hR u ^ 2 := by
  apply integral_pos_of_integrable_nonneg_nonzero
    ((q8h hR).continuous.pow 2) (q8l_sq_integrable hR)
      (fun u => sq_nonneg _) (x := 1)
  have h := q8l_eq_inv hR (show (1 : ℝ) ∈ Icc 1 R by constructor <;> linarith)
  simp [h]

theorem q8l_moment_upper {R : ℝ} (hR : 2 ≤ R) :
    (∫ u, u * q8l R hR u ^ 2) ≤ Real.log (4 * R) := by
  have heq : (∫ u in (1/2 : ℝ)..(2*R), u * q8l R hR u ^ 2) =
      ∫ u, u * q8l R hR u ^ 2 := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro u hu
    constructor
    · by_contra hx
      have hz := q8d hR (le_of_not_gt hx)
      exact hu (by simp [hz])
    · by_contra hx
      have hz := q8l_zero_right hR (le_of_not_ge hx)
      exact hu (by simp [hz])
  rw [← heq]
  calc
    _ ≤ ∫ u in (1/2 : ℝ)..(2*R), u⁻¹ := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (q8l_moment_integrable hR).intervalIntegrable
      · apply intervalIntegral.intervalIntegrable_inv (f := fun u : ℝ => u)
        · intro u hu
          rw [uIcc_of_le (by linarith : (1/2 : ℝ) ≤ 2*R)] at hu
          linarith [hu.1]
        · exact continuous_id.continuousOn
      · intro u hu
        have hup : 0 < u := by linarith [hu.1]
        have hb0 : 0 ≤ reciprocalBump R hR u := ContDiffBump.nonneg _
        have hb1 : reciprocalBump R hR u ≤ 1 := ContDiffBump.le_one _
        calc
          u * q8l R hR u ^ 2 = reciprocalBump R hR u ^ 2 / u := by
            dsimp [q8l]
            field_simp
          _ ≤ 1 / u := div_le_div_of_nonneg_right (by nlinarith) hup.le
          _ = _ := one_div u
    _ = _ := by
      rw [integral_inv_of_pos (by norm_num : (0 : ℝ) < 1/2) (by linarith : 0 < 2*R)]
      congr 1
      ring

theorem exists_normalized_reciprocal_profile {lambda R : ℝ}
    (hlambda : 0 < lambda) (hR : 2 ≤ R) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Ioi 0 ∧ (∀ u, 0 ≤ g u) ∧
      (∫ u, g u ^ 2) = 1 ∧ (∫ u, g u) = Real.sqrt lambda ∧
      (∫ u, u * g u ^ 2) = lambda * (∫ u, u * q8l R hR u ^ 2) /
        (∫ u, q8l R hR u) ^ 2 := by
  let A : ℝ := ∫ u, q8l R hR u
  let Q : ℝ := ∫ u, q8l R hR u ^ 2
  let B : ℝ := ∫ u, u * q8l R hR u ^ 2
  have hA : 0 < A := lt_of_lt_of_le (Real.log_pos (by linarith : 1 < R))
    (q8l_mass_lower hR)
  have hQ : 0 < Q := q8l_sq_mass_pos hR
  have hroot : 0 < Real.sqrt lambda := Real.sqrt_pos.2 hlambda
  have hroot2 := Real.sq_sqrt hlambda.le
  let a : ℝ := A / (Real.sqrt lambda * Q)
  let b : ℝ := A ^ 2 / (lambda * Q)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let g : ℝ → ℝ := fun u => a * q8l R hR (b * u)
  have hsmooth : ContDiff ℝ ∞ g :=
    contDiff_const.mul ((q8h hR).comp (contDiff_const.mul contDiff_id))
  have hcompact : HasCompactSupport g := by
    exact ((q8f hR).comp_smul hb.ne').mul_left
  have hsupp : tsupport g ⊆ Ioi 0 := by
    have hs : tsupport g ⊆ Ici ((1/2) / b) := by
      apply closure_minimal _ isClosed_Ici
      intro u hu
      by_contra hn
      have hub : b * u ≤ 1/2 := by
        have := (lt_div_iff₀ hb).mp (lt_of_not_ge hn)
        nlinarith
      exact hu (by dsimp [g]; rw [q8d hR hub, mul_zero])
    intro u hu
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (1/2)/b) (hs hu)
  have hmass1 : (∫ u, g u) = a * b⁻¹ * A := by
    dsimp only [g]
    rw [integral_const_mul, Measure.integral_comp_mul_left]
    rw [abs_of_pos (inv_pos.mpr hb)]
    simp only [smul_eq_mul, A]
    ring
  have hmass2 : (∫ u, g u ^ 2) = a ^ 2 * b⁻¹ * Q := by
    simp only [g, mul_pow]
    rw [integral_const_mul]
    change a ^ 2 * (∫ u, (fun x => q8l R hR x ^ 2) (b * u)) = _
    rw [Measure.integral_comp_mul_left (fun x => q8l R hR x ^ 2) b,
      abs_of_pos (inv_pos.mpr hb)]
    simp only [smul_eq_mul, Q]
    ring
  have hmom : (∫ u, u * g u ^ 2) = (a ^ 2 / b) * b⁻¹ * B := by
    calc
      _ = ∫ u, (a ^ 2 / b) * ((b * u) * q8l R hR (b * u) ^ 2) := by
        apply integral_congr_ae
        filter_upwards [] with u
        dsimp only [g]
        field_simp
      _ = _ := by
        rw [integral_const_mul]
        change (a ^ 2 / b) * (∫ u, (fun x => x * q8l R hR x ^ 2) (b * u)) = _
        rw [Measure.integral_comp_mul_left (fun x => x * q8l R hR x ^ 2) b,
          abs_of_pos (inv_pos.mpr hb)]
        simp only [smul_eq_mul, B]
        ring
  refine ⟨g, hsmooth, hcompact, hsupp, (fun u => mul_nonneg ha.le (q8l_nonneg hR _)), ?_, ?_, ?_⟩
  · rw [hmass2]
    dsimp only [a, b]
    field_simp
    nlinarith [hroot2]
  · rw [hmass1]
    dsimp only [a, b]
    field_simp
    nlinarith [hroot2]
  · rw [hmom]
    change (a ^ 2 / b) * b⁻¹ * B = lambda * B / A ^ 2
    dsimp only [a, b]
    field_simp
    rw [hroot2]

theorem exists_small_first_moment_profile {lambda beta : ℝ}
    (hlambda : 0 < lambda) (hbeta : 0 < beta) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Ioi 0 ∧ (∀ u, 0 ≤ g u) ∧
      (∫ u, g u ^ 2) = 1 ∧ (∫ u, g u) = Real.sqrt lambda ∧
      (∫ u, u * g u ^ 2) < beta := by
  let t : ℝ := max (Real.log 4) (2 * lambda / beta) + 1
  have htlog : Real.log 4 < t := by dsimp [t]; linarith [le_max_left (Real.log 4) (2*lambda/beta)]
  have htlarge : 2 * lambda / beta < t := by dsimp [t]; linarith [le_max_right (Real.log 4) (2*lambda/beta)]
  have htpos : 0 < t := lt_trans (Real.log_pos (by norm_num : (1 : ℝ) < 4)) htlog
  let R : ℝ := Real.exp t
  have hR : 2 ≤ R := by
    have : 4 < R := by
      dsimp [R]
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      exact Real.exp_lt_exp.mpr htlog
    linarith
  obtain ⟨g, hgs, hgc, hgp, hgn, hg2, hg1, hgB⟩ :=
    exists_normalized_reciprocal_profile hlambda hR
  refine ⟨g, hgs, hgc, hgp, hgn, hg2, hg1, ?_⟩
  rw [hgB]
  have hA : t ≤ ∫ u, q8l R hR u := by
    simpa only [R, Real.log_exp] using q8l_mass_lower hR
  have hB : (∫ u, u * q8l R hR u ^ 2) ≤ Real.log 4 + t := by
    convert q8l_moment_upper hR using 1
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by exact (Real.exp_pos t).ne' : R ≠ 0)]
    simp only [R, Real.log_exp]
  apply (div_lt_iff₀ (sq_pos_of_pos (htpos.trans_le hA))).mpr
  have hva : 2 * lambda < t * beta := (div_lt_iff₀ hbeta).mp htlarge
  have hsq : t ^ 2 ≤ (∫ u, q8l R hR u) ^ 2 := by nlinarith
  have hBt : (∫ u, u * q8l R hR u ^ 2) < 2 * t := by linarith
  nlinarith

noncomputable def q8i (g : ℝ → ℝ) (k : ℝ) (u : ℝ) : ℝ :=
  k * g (k * u) ^ 2

noncomputable def q8p (g : ℝ → ℝ) (k : ℝ) (j : ℕ) (t : Fin j → ℝ) : ℝ :=
  ∏ i, Real.sqrt k * g (k * t i)

noncomputable def q8o (p : ℝ → ℝ) (j : ℕ) (t : Fin j → ℝ) : ℝ :=
  ∏ i, p (t i)

def q8r {j : ℕ} (t : Fin j → ℝ) : ℝ := ∑ i, t i

theorem q8p_sq (g : ℝ → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (j : ℕ) (t : Fin j → ℝ) :
    q8p g k j t ^ 2 = q8o (q8i g k) j t := by
  simp only [q8p, q8o, ← Finset.prod_pow, mul_pow,
    Real.sq_sqrt hk, q8i]

theorem q8i_integral {g : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hg : (∫ u, g u ^ 2) = 1) : (∫ u, q8i g k u) = 1 := by
  unfold q8i
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun u => g u ^ 2) k,
    abs_of_pos (inv_pos.mpr hk), smul_eq_mul, hg]
  field_simp

theorem q8i_moment (g : ℝ → ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ u, u * q8i g k u) = (∫ u, u * g u ^ 2) / k := by
  calc
    _ = ∫ u, (k * u) * g (k * u) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [] with u
      dsimp [q8i]
      ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun u => u * g u ^ 2) k,
        abs_of_pos (inv_pos.mpr hk), smul_eq_mul]
      ring

theorem q8o_integral {p : ℝ → ℝ} (hp : (∫ u, p u) = 1) (j : ℕ) :
    (∫ t : Fin j → ℝ, q8o p j t) = 1 := by
  simp only [q8o, integral_fintype_prod_volume_eq_pow, hp, one_pow]

theorem q8o_nonneg {p : ℝ → ℝ} (hp : ∀ u, 0 ≤ p u)
    (j : ℕ) (t : Fin j → ℝ) : 0 ≤ q8o p j t :=
  Finset.prod_nonneg fun i _ => hp (t i)

theorem q8o_compact {p : ℝ → ℝ} (hp : HasCompactSupport p) (j : ℕ) :
    HasCompactSupport (q8o p j) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun _ => hp)
  intro t ht i _
  exact subset_closure (show t i ∈ Function.support p from
    (Finset.prod_ne_zero_iff.mp ht) i (Finset.mem_univ i))

theorem q8o_continuous {p : ℝ → ℝ} (hp : Continuous p) (j : ℕ) :
    Continuous (q8o p j) := by
  unfold q8o
  fun_prop

theorem q8g {p : ℝ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (j : ℕ) : Integrable (q8o p j) :=
  (q8o_continuous hp j).integrable_of_hasCompactSupport (q8o_compact hpc j)

theorem q8b {p : ℝ → ℝ} {j : ℕ} (hp : Continuous p)
    (hpc : HasCompactSupport p) {P : (Fin j → ℝ) → ℝ} (hP : Continuous P) :
    Integrable (fun t => P t * q8o p j t) :=
  (hP.mul (q8o_continuous hp j)).integrable_of_hasCompactSupport
    ((q8o_compact hpc j).mul_left)

theorem one_coordinate_q8o {p f : ℝ → ℝ} {j : ℕ}
    (i : Fin j) (t : Fin j → ℝ) :
    f (t i) * q8o p j t =
      ∏ l, (if l = i then f (t l) else 1) * p (t l) := by
  rw [Finset.prod_mul_distrib]
  simp [q8o]

theorem two_coordinate_q8o {p f : ℝ → ℝ} {j : ℕ}
    (i l : Fin j) (hil : i ≠ l) (t : Fin j → ℝ) :
    (f (t i) * f (t l)) * q8o p j t =
      ∏ a, (if a = i then f (t a) else if a = l then f (t a) else 1) * p (t a) := by
  have hf : (fun a : Fin j => if a = i then f (t a) else if a = l then f (t a) else 1) =
      fun a => (if a = i then f (t a) else 1) * (if a = l then f (t a) else 1) := by
    funext a
    by_cases hai : a = i
    · subst a
      simp [hil]
    · simp [hai]
  rw [Finset.prod_mul_distrib, hf, Finset.prod_mul_distrib]
  simp [q8o]

theorem one_coordinate_q8o_integral {p f : ℝ → ℝ} {j : ℕ}
    (hp : (∫ u, p u) = 1) (i : Fin j) :
    (∫ t : Fin j → ℝ, f (t i) * q8o p j t) = ∫ u, f u * p u := by
  simp only [one_coordinate_q8o]
  rw [integral_fintype_prod_volume_eq_prod
    (fun l u => (if l = i then f u else 1) * p u)]
  have hf : (fun l : Fin j => ∫ u : ℝ, (if l = i then f u else 1) * p u) =
      fun l => if l = i then ∫ u, f u * p u else 1 := by
    funext l
    split_ifs with hl
    · rfl
    · simpa only [one_mul] using hp
  rw [hf]
  simp

theorem two_coordinate_q8o_integral {p f : ℝ → ℝ} {j : ℕ}
    (hp : (∫ u, p u) = 1) (i l : Fin j) (hil : i ≠ l) :
    (∫ t : Fin j → ℝ, (f (t i) * f (t l)) * q8o p j t) =
      (∫ u, f u * p u)^2 := by
  simp only [two_coordinate_q8o i l hil]
  rw [integral_fintype_prod_volume_eq_prod
    (fun a u => (if a = i then f u else if a = l then f u else 1) * p u)]
  have hf : (fun a : Fin j => ∫ u : ℝ,
      (if a = i then f u else if a = l then f u else 1) * p u) =
      fun a => (if a = i then ∫ u, f u * p u else 1) *
        (if a = l then ∫ u, f u * p u else 1) := by
    funext a
    by_cases hai : a = i
    · subst a
      simp [hil]
    · by_cases hal : a = l
      · subst a
        simp [hil.symm]
      · simp [hai, hal, hp]
  rw [hf, Finset.prod_mul_distrib]
  simp [pow_two]

end LargePrimeGaps

end OAI

-- OAI.NumberTheory.PrimeGaps.ProfileVariance

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

theorem centered_profile_integral {p : ℝ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (hpi : (∫ u, p u) = 1) :
    (∫ u, (u - ∫ v, v * p v) * p u) = 0 := by
  simp only [sub_mul]
  have hp0 : Integrable p := hp.integrable_of_hasCompactSupport hpc
  have hp1 : Integrable (fun u => u * p u) :=
    (continuous_id.mul hp).integrable_of_hasCompactSupport hpc.mul_left
  rw [integral_sub hp1 (hp0.const_mul _), integral_const_mul, hpi]
  ring

theorem q8r_variance {p : ℝ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (hpi : (∫ u, p u) = 1) (j : ℕ) :
    (∫ t : Fin j → ℝ, (q8r t - (j : ℝ) * ∫ u, u * p u)^2 *
      q8o p j t) = (j : ℝ) * ∫ u, (u - ∫ v, v * p v)^2 * p u := by
  let m : ℝ := ∫ u, u * p u
  have hexpand (t : Fin j → ℝ) :
      (q8r t - (j : ℝ) * m)^2 * q8o p j t =
      ∑ i, ∑ l, ((t i - m) * (t l - m)) * q8o p j t := by
    have hs : q8r t - (j : ℝ) * m = ∑ i : Fin j, (t i - m) := by
      simp [q8r, Finset.sum_sub_distrib]
    rw [hs, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
  change (∫ t : Fin j → ℝ, (q8r t - (j : ℝ) * m)^2 *
    q8o p j t) = (j : ℝ) * ∫ u, (u - m)^2 * p u
  simp only [hexpand]
  have hint (i l : Fin j) : Integrable (fun t : Fin j → ℝ =>
      ((t i - m) * (t l - m)) * q8o p j t) :=
    q8b hp hpc (by fun_prop)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => hint i l))]
  simp only [integral_finsetSum _ (fun l _ => hint _ l)]
  have hterm (i l : Fin j) :
      (∫ t : Fin j → ℝ, ((t i - m) * (t l - m)) * q8o p j t) =
      if l = i then ∫ u, (u - m)^2 * p u else 0 := by
    split_ifs with hli
    · subst l
      simpa only [← pow_two] using
        (one_coordinate_q8o_integral (f := fun u => (u-m)^2) hpi i)
    · rw [two_coordinate_q8o_integral (f := fun u => u-m) hpi i l (Ne.symm hli),
        centered_profile_integral hp hpc hpi]
      norm_num
  simp only [hterm]
  simp [m]

theorem q8i_continuous {g : ℝ → ℝ} (hg : Continuous g) (k : ℝ) :
    Continuous (q8i g k) := by
  unfold q8i
  fun_prop

theorem q8i_compact {g : ℝ → ℝ} (hg : HasCompactSupport g)
    {k : ℝ} (hk : k ≠ 0) : HasCompactSupport (q8i g k) := by
  have hh : HasCompactSupport (fun u => g (k*u)^2) := by
    have hh := (hg.comp_smul hk).mul_right (f' := fun u => g (k*u))
    change HasCompactSupport (fun u => g (k*u) * g (k*u)) at hh
    simpa only [pow_two] using hh
  exact hh.mul_left

theorem q8i_variance (g : ℝ → ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ u, (u - (∫ v, v * g v^2)/k)^2 * q8i g k u) =
      (∫ u, (u - ∫ v, v * g v^2)^2 * g u^2) / k^2 := by
  let m : ℝ := ∫ u, u * g u^2
  calc
    _ = k⁻¹ * ∫ u, (k*u - m)^2 * g (k*u)^2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with u
      dsimp only [q8i]
      change (u - m / k)^2 * (k * g (k*u)^2) = _
      field_simp
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun u => (u-m)^2 * g u^2) k,
        abs_of_pos (inv_pos.mpr hk), smul_eq_mul]
      dsimp only [m]
      ring

theorem concentrated_cutoff_mass {p chi : ℝ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (hpn : ∀ u, 0 ≤ p u) (hpi : (∫ u, p u) = 1)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    {beta d : ℝ} (hd : 0 < d) (hflat : ∀ s ≤ beta, chi s = 1)
    (j : ℕ) (hmean : (j : ℝ) * (∫ u, u*p u) + d ≤ beta) :
    1 - ((j : ℝ) * ∫ u, (u - ∫ v, v*p v)^2 * p u) / d^2 ≤
      ∫ t : Fin j → ℝ, q8o p j t * chi (q8r t)^2 := by
  let m : ℝ := (j : ℝ) * (∫ u, u*p u)
  have hD := q8g hp hpc j
  have hC : Integrable (fun t : Fin j → ℝ =>
      q8o p j t * chi (q8r t)^2) := by
    simpa only [mul_comm] using
      (q8b hp hpc
        (P := fun t : Fin j → ℝ => chi (q8r t)^2) (by
          unfold q8r
          fun_prop))
  have hV : Integrable (fun t : Fin j → ℝ =>
      (q8r t - m)^2 * q8o p j t) :=
    q8b hp hpc (by unfold q8r; fun_prop)
  have hle (t : Fin j → ℝ) :
      q8o p j t - q8o p j t * chi (q8r t)^2 ≤
        ((q8r t - m)^2 * q8o p j t) / d^2 := by
    have hDn := q8o_nonneg hpn j t
    have hc0 := hchi0 (q8r t)
    have hc1 := hchi1 (q8r t)
    by_cases ht : q8r t ≤ beta
    · rw [hflat _ ht]
      simpa only [one_pow, mul_one, sub_self] using
        (div_nonneg (mul_nonneg (sq_nonneg _) hDn) (sq_nonneg d))
    · have hdm : d ≤ q8r t - m := by dsimp only [m]; linarith
      have hd2 : 0 < d^2 := sq_pos_of_pos hd
      apply (le_div_iff₀ hd2).mpr
      have hc2 : 0 ≤ chi (q8r t)^2 := sq_nonneg _
      have hv2 : d^2 ≤ (q8r t - m)^2 := by nlinarith
      calc
        _ ≤ q8o p j t * d^2 :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg hDn hc2)) hd2.le
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hv2 hDn]
  have hint := integral_mono (hD.sub hC) (hV.div_const (d^2)) hle
  dsimp only [Pi.sub_apply] at hint
  rw [integral_sub hD hC, q8o_integral hpi, integral_div] at hint
  change 1 - _ ≤ (∫ t : Fin j → ℝ,
    (q8r t - (j:ℝ)*(∫ u, u*p u))^2 * q8o p j t) / d^2 at hint
  rw [q8r_variance hp hpc hpi] at hint
  linarith

theorem cutoff_mass_le_one {p chi : ℝ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (hpn : ∀ u, 0 ≤ p u) (hpi : (∫ u, p u) = 1)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1) (j : ℕ) :
    (∫ t : Fin j → ℝ, q8o p j t * chi (q8r t)^2) ≤ 1 := by
  rw [← q8o_integral hpi j]
  apply integral_mono
  · simpa only [mul_comm] using
      (q8b hp hpc
        (P := fun t : Fin j → ℝ => chi (q8r t)^2) (by
          unfold q8r
          fun_prop))
  · exact q8g hp hpc j
  · intro t
    have hc0 := hchi0 (q8r t)
    have hc1 := hchi1 (q8r t)
    have hc2 : chi (q8r t)^2 ≤ 1 := by nlinarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc2 (q8o_nonneg hpn j t)

noncomputable def simplexCutoff (beta gamma : ℝ) (s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s-beta)/(gamma-beta))

theorem simplexCutoff_smooth (beta gamma : ℝ) : ContDiff ℝ ∞ (simplexCutoff beta gamma) := by
  unfold simplexCutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem simplexCutoff_nonneg (beta gamma s : ℝ) : 0 ≤ simplexCutoff beta gamma s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem simplexCutoff_le_one (beta gamma s : ℝ) : simplexCutoff beta gamma s ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem simplexCutoff_eq_one {beta gamma s : ℝ} (hbg : beta < gamma) (hs : s ≤ beta) :
    simplexCutoff beta gamma s = 1 := by
  unfold simplexCutoff
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hs) (sub_pos.mpr hbg).le), sub_zero]

theorem simplexCutoff_eq_zero {beta gamma s : ℝ} (hbg : beta < gamma) (hs : gamma ≤ s) :
    simplexCutoff beta gamma s = 0 := by
  unfold simplexCutoff
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hbg)).mpr (by linarith))]
  ring

noncomputable def q8q (g chi : ℝ → ℝ) (k s : ℝ) : ℝ :=
  ∫ u, g u * chi (s+u/k)

theorem q8q_continuous {g chi : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hchi : Continuous chi) (k : ℝ) :
    Continuous (q8q g chi k) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support hgc
  · exact (show Continuous (Function.uncurry fun s u : ℝ => g u * chi (s+u/k)) by
      unfold Function.uncurry
      fun_prop).continuousOn
  · intro s u _ hu
    rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]

theorem q8q_integrable {g chi : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hchi : Continuous chi) (k s : ℝ) :
    Integrable (fun u => g u * chi (s+u/k)) :=
  (hg.mul (hchi.comp (by fun_prop))).integrable_of_hasCompactSupport hgc.mul_right

theorem q8q_nonneg {g chi : ℝ → ℝ} (hg : ∀ u, 0 ≤ g u)
    (hchi : ∀ s, 0 ≤ chi s) (k s : ℝ) : 0 ≤ q8q g chi k s :=
  integral_nonneg fun u => mul_nonneg (hg u) (hchi _)

theorem q8q_le_mass {g chi : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hchi : Continuous chi)
    (hgn : ∀ u, 0 ≤ g u) (hchi1 : ∀ s, chi s ≤ 1) (k s : ℝ) :
    q8q g chi k s ≤ ∫ u, g u := by
  apply integral_mono (q8q_integrable hg hgc hchi k s)
    (hg.integrable_of_hasCompactSupport hgc)
  intro u
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hchi1 _) (hgn u)

theorem q8q_eq_mass {g chi : ℝ → ℝ} {k beta B s : ℝ} (hk : 0 < k)
    (hB : ∀ u ∈ Function.support g, u ≤ B)
    (hflat : ∀ x ≤ beta, chi x = 1) (hs : s ≤ beta-B/k) :
    q8q g chi k s = ∫ u, g u := by
  apply integral_congr_ae
  filter_upwards [] with u
  by_cases hu : g u = 0
  · simp only [hu, zero_mul]
  · rw [hflat (s+u/k) ?_, mul_one]
    have hub := hB u hu
    have hud := (div_le_div_iff_of_pos_right hk).mpr hub
    linarith

noncomputable def q8j (g chi : ℝ → ℝ) (lambda k : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  chi s - (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * q8q g chi k s

theorem q8j_continuous {g chi : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hchi : Continuous chi) (lambda k : ℝ) (j : ℕ) :
    Continuous (q8j g chi lambda k j) :=
  hchi.sub ((q8q_continuous hg hgc hchi k).const_mul _)

theorem q8j_abs_le_one {g chi : ℝ → ℝ} {lambda k : ℝ}
    (hlambda : 0 < lambda) (hk : 0 < k) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgn : ∀ u, 0 ≤ g u) (hgi : (∫ u, g u) = Real.sqrt lambda)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (j : ℕ) (hjk : (j:ℝ)+1 ≤ k) (s : ℝ) :
    |q8j g chi lambda k j s| ≤ 1 := by
  have hlr : 0 < Real.sqrt lambda := Real.sqrt_pos.mpr hlambda
  have h0 := q8q_nonneg hgn hchi0 k s
  have h1 := q8q_le_mass hg hgc hchi hgn hchi1 k s
  rw [hgi] at h1
  have ha0 : 0 ≤ Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda := by positivity
  have ha1 : Real.sqrt (((j:ℝ)+1)/k) ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by rw [one_pow]; exact (div_le_one hk).mpr hjk⟩
  have hprod : (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * q8q g chi k s ≤ 1 := calc
    _ ≤ (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * Real.sqrt lambda :=
      mul_le_mul_of_nonneg_left h1 ha0
    _ = Real.sqrt (((j:ℝ)+1)/k) := div_mul_cancel₀ _ hlr.ne'
    _ ≤ 1 := ha1
  have hprodn := mul_nonneg ha0 h0
  unfold q8j
  rw [abs_le]
  constructor <;> linarith [hchi0 s, hchi1 s]

theorem q8j_flat {g chi : ℝ → ℝ} {lambda k beta B s : ℝ}
    (hlambda : 0 < lambda) (hk : 0 < k)
    (hgi : (∫ u, g u) = Real.sqrt lambda)
    (hB : ∀ u ∈ Function.support g, u ≤ B) (hB0 : 0 ≤ B)
    (hflat : ∀ x ≤ beta, chi x = 1) (hs : s ≤ beta-B/k) (j : ℕ) :
    q8j g chi lambda k j s = 1 - Real.sqrt (((j:ℝ)+1)/k) := by
  unfold q8j
  rw [q8q_eq_mass hk hB hflat hs, hgi,
    hflat s (by linarith [div_nonneg hB0 hk.le]),
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hlambda).ne']

theorem concentrated_function_sq {p b : ℝ → ℝ} (hp : Continuous p)
    (hpc : HasCompactSupport p) (hpn : ∀ u, 0 ≤ p u) (hpi : (∫ u, p u) = 1)
    (hb : Continuous b) (hb1 : ∀ s, |b s| ≤ 1)
    {beta d eta : ℝ} (hd : 0 < d) (heta : 0 ≤ eta)
    (hflat : ∀ s ≤ beta, b s^2 ≤ eta) (j : ℕ)
    (hmean : (j : ℝ) * (∫ u, u*p u) + d ≤ beta) :
    (∫ t : Fin j → ℝ, q8o p j t * b (q8r t)^2) ≤
      eta + ((j : ℝ) * ∫ u, (u - ∫ v, v*p v)^2 * p u) / d^2 := by
  let m : ℝ := (j : ℝ) * (∫ u, u*p u)
  have hD := q8g hp hpc j
  have hC : Integrable (fun t : Fin j → ℝ =>
      q8o p j t * b (q8r t)^2) := by
    simpa only [mul_comm] using
      (q8b hp hpc
        (P := fun t : Fin j → ℝ => b (q8r t)^2) (by
          unfold q8r
          fun_prop))
  have hV : Integrable (fun t : Fin j → ℝ =>
      (q8r t - m)^2 * q8o p j t) :=
    q8b hp hpc (by unfold q8r; fun_prop)
  have hle (t : Fin j → ℝ) :
      q8o p j t * b (q8r t)^2 ≤
        eta * q8o p j t +
        ((q8r t - m)^2 * q8o p j t) / d^2 := by
    have hDn := q8o_nonneg hpn j t
    have hvn : 0 ≤ ((q8r t-m)^2 * q8o p j t) / d^2 := by positivity
    by_cases ht : q8r t ≤ beta
    · have hb2 := hflat _ ht
      nlinarith [mul_le_mul_of_nonneg_left hb2 hDn]
    · have hdm : d ≤ q8r t - m := by dsimp only [m]; linarith
      have hd2 : 0 < d^2 := sq_pos_of_pos hd
      have hv2 : d^2 ≤ (q8r t - m)^2 := by nlinarith
      have hDle : q8o p j t ≤
          ((q8r t - m)^2 * q8o p j t) / d^2 := by
        apply (le_div_iff₀ hd2).mpr
        nlinarith [mul_le_mul_of_nonneg_left hv2 hDn]
      have hb2 : b (q8r t)^2 ≤ 1 := by
        have := abs_le.mp (hb1 (q8r t))
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hb2 hDn, mul_nonneg heta hDn]
  have hint := integral_mono hC ((hD.const_mul eta).add (hV.div_const (d^2))) hle
  dsimp only [Pi.add_apply] at hint
  rw [integral_add (hD.const_mul eta) (hV.div_const (d^2)), integral_const_mul,
    q8o_integral hpi, mul_one, integral_div] at hint
  change _ ≤ eta + (∫ t : Fin j → ℝ,
    (q8r t - (j:ℝ)*(∫ u, u*p u))^2 * q8o p j t) / d^2 at hint
  rwa [q8r_variance hp hpc hpi] at hint

theorem profile_first_moment_nonneg {g : ℝ → ℝ}
    (hs : Function.support g ⊆ Ioi 0) : 0 ≤ ∫ u, u * g u^2 := by
  apply integral_nonneg
  intro u
  by_cases hu : g u = 0
  · simp only [hu, zero_pow (by decide : 2 ≠ 0), mul_zero, Pi.zero_apply, le_refl]
  · exact mul_nonneg (hs hu).le (sq_nonneg _)

theorem scaled_level_moment_bound {g : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hm : 0 ≤ ∫ u, u*g u^2) (j : ℕ) (hjk : (j:ℝ) ≤ k) :
    (j:ℝ) * (∫ u, u * q8i g k u) ≤ ∫ u, u*g u^2 := by
  rw [q8i_moment g hk]
  have : (j:ℝ) / k ≤ 1 := (div_le_one hk).mpr hjk
  have h := mul_le_mul_of_nonneg_right this hm
  simpa only [div_mul_eq_mul_div, mul_div_assoc, one_mul] using h

theorem scaled_level_variance_bound {g : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (j : ℕ) (hjk : (j:ℝ) ≤ k) :
    (j:ℝ) * (∫ u, (u-∫ v, v * q8i g k v)^2 *
      q8i g k u) ≤ (∫ u, (u-∫ v, v*g v^2)^2 * g u^2)/k := by
  rw [q8i_moment g hk, q8i_variance g hk]
  have hv : 0 ≤ ∫ u, (u-∫ v, v*g v^2)^2 * g u^2 :=
    integral_nonneg fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdiv : (j:ℝ) / k^2 ≤ 1/k := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hk) hk).mpr
    nlinarith
  have h := mul_le_mul_of_nonneg_right hdiv hv
  simpa only [div_mul_eq_mul_div, mul_div_assoc, one_mul] using h

theorem scaled_cutoff_mass_bounds {g chi : ℝ → ℝ} {k beta : ℝ}
    (hk : 0 < k) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g ⊆ Ioi 0) (hg2 : (∫ u, g u^2) = 1)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (hflat : ∀ s ≤ beta, chi s = 1) (hmu : (∫ u, u*g u^2) < beta)
    (j : ℕ) (hjk : (j:ℝ) ≤ k) :
    let d := beta - ∫ u, u*g u^2
    let v := ∫ u, (u-∫ v, v*g v^2)^2 * g u^2
    1-v/(k*d^2) ≤ (∫ t : Fin j → ℝ,
      q8o (q8i g k) j t * chi (q8r t)^2) ∧
    (∫ t : Fin j → ℝ,
      q8o (q8i g k) j t * chi (q8r t)^2) ≤ 1 := by
  dsimp only
  have hp := q8i_continuous hg k
  have hpc := q8i_compact hgc hk.ne'
  have hpn : ∀ u, 0 ≤ q8i g k u := fun u => mul_nonneg hk.le (sq_nonneg _)
  have hpi := q8i_integral hk hg2
  constructor
  · have hb := concentrated_cutoff_mass hp hpc hpn hpi hchi hchi0 hchi1
      (sub_pos.mpr hmu) hflat j (by
        have := scaled_level_moment_bound hk (profile_first_moment_nonneg hgs) j hjk
        linarith)
    have hv := scaled_level_variance_bound (g := g) hk j hjk
    have hd2 : 0 < (beta - ∫ u, u*g u^2)^2 := sq_pos_of_pos (sub_pos.mpr hmu)
    have hdiv := div_le_div_of_nonneg_right hv hd2.le
    have heq : (∫ u, (u-∫ v, v*g v^2)^2 * g u^2)/k/(beta-∫ u, u*g u^2)^2 =
      (∫ u, (u-∫ v, v*g v^2)^2 * g u^2)/(k*(beta-∫ u, u*g u^2)^2) := by rw [div_div]
    rw [heq] at hdiv
    linarith
  · exact cutoff_mass_le_one hp hpc hpn hpi hchi hchi0 hchi1 j

theorem one_sub_sqrt_level_sq {k r : ℝ} (hk : 0 < k) (hr : 0 ≤ r)
    (j : ℕ) (hupper : (j:ℝ)+1 ≤ k) (hlower : k-r ≤ (j:ℝ)+1) :
    (1-Real.sqrt (((j:ℝ)+1)/k))^2 ≤ (r/k)^2 := by
  have hx : 0 ≤ ((j:ℝ)+1)/k := by positivity
  have hx1 : ((j:ℝ)+1)/k ≤ 1 := (div_le_one hk).mpr hupper
  have hs : Real.sqrt (((j:ℝ)+1)/k)^2 = ((j:ℝ)+1)/k := Real.sq_sqrt hx
  have hs0 := Real.sqrt_nonneg (((j:ℝ)+1)/k)
  have hs1 : Real.sqrt (((j:ℝ)+1)/k) ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by simpa using hx1⟩
  have hxs : ((j:ℝ)+1)/k ≤ Real.sqrt (((j:ℝ)+1)/k) := by nlinarith
  have hl : 1-r/k ≤ ((j:ℝ)+1)/k := by
    have := (div_le_div_iff_of_pos_right hk).mpr hlower
    rw [sub_div, div_self hk.ne'] at this
    exact this
  have hrk : 0 ≤ r/k := div_nonneg hr hk.le
  nlinarith

theorem scaled_cancellation_integral_bound {g chi : ℝ → ℝ}
    {lambda k r beta B : ℝ} (hlambda : 0 < lambda) (hk : 0 < k) (hr : 0 ≤ r)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g ⊆ Ioi 0) (hgn : ∀ u, 0 ≤ g u)
    (hg2 : (∫ u, g u^2) = 1) (hg1 : (∫ u, g u) = Real.sqrt lambda)
    (hB : ∀ u ∈ Function.support g, u ≤ B) (hB0 : 0 ≤ B)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (hflat : ∀ s ≤ beta, chi s = 1) (hmu : (∫ u, u*g u^2) < beta)
    (hBk : B/k ≤ (beta - ∫ u, u*g u^2)/2)
    (j : ℕ) (hupper : (j:ℝ)+1 ≤ k) (hlower : k-r ≤ (j:ℝ)+1) :
    let d := beta - ∫ u, u*g u^2
    let v := ∫ u, (u-∫ v, v*g v^2)^2 * g u^2
    (∫ t : Fin j → ℝ, q8o (q8i g k) j t *
      q8j g chi lambda k j (q8r t)^2) ≤
      (r/k)^2 + 4*v/(k*d^2) := by
  dsimp only
  let d : ℝ := beta - ∫ u, u*g u^2
  have hd : 0 < d := sub_pos.mpr hmu
  have hp := q8i_continuous hg k
  have hpc := q8i_compact hgc hk.ne'
  have hpn : ∀ u, 0 ≤ q8i g k u := fun u => mul_nonneg hk.le (sq_nonneg _)
  have hpi := q8i_integral hk hg2
  have hb := concentrated_function_sq hp hpc hpn hpi
    (q8j_continuous hg hgc hchi lambda k j)
    (q8j_abs_le_one hlambda hk hg hgc hgn hg1 hchi hchi0 hchi1 j hupper)
    (beta := beta-B/k) (d := d/2) (div_pos hd (by norm_num)) (sq_nonneg (r/k))
    (fun s hs => by
      rw [q8j_flat hlambda hk hg1 hB hB0 hflat hs j]
      exact one_sub_sqrt_level_sq hk hr j hupper hlower) j (by
      have := scaled_level_moment_bound hk (profile_first_moment_nonneg hgs) j (by linarith)
      dsimp only [d]
      linarith)
  have hv := scaled_level_variance_bound (g := g) hk j (by linarith)
  have hdiv := div_le_div_of_nonneg_right hv (sq_nonneg (d/2))
  have heq (v : ℝ) : v/k/(d/2)^2 = 4*v/(k*d^2) := by
    field_simp
    norm_num
  rw [heq] at hdiv
  exact hb.trans (add_le_add (le_refl _) hdiv)

noncomputable def alpha (lambda : ℝ) (j : ℕ) : ℝ := lambda^j / j.factorial

theorem alpha_pos {lambda : ℝ} (hlambda : 0 < lambda) (j : ℕ) : 0 < alpha lambda j :=
  div_pos (pow_pos hlambda j) (by exact_mod_cast Nat.factorial_pos j)

theorem alpha_succ (lambda : ℝ) (j : ℕ) :
    alpha lambda (j+1) = alpha lambda j * lambda / ((j:ℝ)+1) := by
  unfold alpha
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  rw [div_mul_eq_mul_div, div_div, mul_comm (j.factorial:ℝ)]

theorem sqrt_alpha_succ_ratio {lambda k : ℝ} (hlambda : 0 < lambda) (hk : 0 < k) (j : ℕ) :
    Real.sqrt (alpha lambda j) * (Real.sqrt k / k) /
      Real.sqrt (alpha lambda (j+1)) = Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda := by
  have ha := alpha_pos hlambda j
  have ha1 := alpha_pos hlambda (j+1)
  have hlr := Real.sqrt_pos.mpr hlambda
  have hkr := Real.sqrt_pos.mpr hk
  have har := Real.sqrt_pos.mpr ha
  have ha1r := Real.sqrt_pos.mpr ha1
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hs : (Real.sqrt (((j:ℝ)+1)/k))^2 = ((j:ℝ)+1)/k :=
    Real.sq_sqrt (div_nonneg hj.le hk.le)
  have heq : (Real.sqrt (alpha lambda j) * (Real.sqrt k / k) /
      Real.sqrt (alpha lambda (j+1)))^2 =
      (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda)^2 := by
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hk.le,
      Real.sq_sqrt ha1.le, div_pow, hs, Real.sq_sqrt hlambda.le, alpha_succ]
    field_simp [ha.ne', hk.ne', hlambda.ne', hj.ne']
  have hleft : 0 ≤ Real.sqrt (alpha lambda j) * (Real.sqrt k / k) /
      Real.sqrt (alpha lambda (j+1)) := by positivity
  have hright : 0 ≤ Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda := by positivity
  nlinarith

theorem q8p_snoc (g : ℝ → ℝ) (k : ℝ) (j : ℕ) (t : Fin j → ℝ) (u : ℝ) :
    q8p g k (j+1) (Fin.snoc t u) = q8p g k j t * Real.sqrt k * g (k*u) := by
  unfold q8p
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

theorem q8r_snoc (j : ℕ) (t : Fin j → ℝ) (u : ℝ) :
    q8r (Fin.snoc t u) = q8r t + u := by
  unfold q8r
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

noncomputable def q8s (g chi : ℝ → ℝ) (lambda k r : ℝ)
    (j : ℕ) (t : Fin j → ℝ) : ℝ :=
  ((-1:ℝ)^j / (Real.sqrt r * Real.sqrt (alpha lambda j))) *
    q8p g k j t * chi (q8r t)

noncomputable def q8m {j : ℕ} (f : (Fin (j+1) → ℝ) → ℝ)
    (t : Fin j → ℝ) : ℝ := ∫ u : ℝ, f (Fin.snoc t u)

theorem q8s_delete {g chi : ℝ → ℝ} {lambda k r : ℝ}
    (hk : 0 < k) (j : ℕ) (t : Fin j → ℝ) :
    q8m (q8s g chi lambda k r (j+1)) t =
      ((-1:ℝ)^(j+1) / (Real.sqrt r * Real.sqrt (alpha lambda (j+1)))) *
      q8p g k j t * (Real.sqrt k / k) * q8q g chi k (q8r t) := by
  unfold q8m q8s
  simp only [q8p_snoc, q8r_snoc]
  let A := ((-1:ℝ)^(j+1) / (Real.sqrt r * Real.sqrt (alpha lambda (j+1)))) *
    q8p g k j t * Real.sqrt k
  have heq : (fun u => ((-1:ℝ)^(j+1) / (Real.sqrt r * Real.sqrt (alpha lambda (j+1)))) *
      (q8p g k j t * Real.sqrt k * g (k*u)) * chi (q8r t+u)) =
      fun u => A * (g (k*u) * chi (q8r t+(k*u)/k)) := by
    funext u
    dsimp only [A]
    rw [mul_div_cancel_left₀ _ hk.ne']
    ring
  rw [heq, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun u => g u * chi (q8r t+u/k)) k,
    abs_of_pos (inv_pos.mpr hk), smul_eq_mul]
  unfold q8q
  dsimp only [A]
  ring

end LargePrimeGaps

end OAI

-- OAI.NumberTheory.PrimeGaps.LevelMoments

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

theorem q8s_weighted (g chi : ℝ → ℝ) {lambda r : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (k : ℝ) (j : ℕ) (t : Fin j → ℝ) :
    Real.sqrt (alpha lambda j) * q8s g chi lambda k r j t =
      ((-1:ℝ)^j / Real.sqrt r) * q8p g k j t * chi (q8r t) := by
  have ha : Real.sqrt (alpha lambda j) ≠ 0 := (Real.sqrt_pos.mpr (alpha_pos hlambda j)).ne'
  have hr0 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  unfold q8s
  field_simp

theorem q8s_pair_weighted (g chi : ℝ → ℝ) {lambda k r : ℝ}
    (hlambda : 0 < lambda) (hk : 0 < k) (hr : 0 < r) (j : ℕ) (t : Fin j → ℝ) :
    Real.sqrt (alpha lambda j) *
      (q8s g chi lambda k r j t +
        q8m (q8s g chi lambda k r (j+1)) t) =
      ((-1:ℝ)^j / Real.sqrt r) * q8p g k j t *
        q8j g chi lambda k j (q8r t) := by
  rw [mul_add, q8s_weighted g chi hlambda hr, q8s_delete hk]
  have hr0 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have ha1 : Real.sqrt (alpha lambda (j+1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (alpha_pos hlambda (j+1))).ne'
  have hratio := sqrt_alpha_succ_ratio hlambda hk j
  unfold q8j
  rw [← hratio, pow_succ]
  field_simp
  ring

theorem sign_pow_sq (j : ℕ) : ((-1:ℝ)^j)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp

theorem q8s_sq (g chi : ℝ → ℝ) {lambda r k : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hk : 0 ≤ k) (j : ℕ) (t : Fin j → ℝ) :
    alpha lambda j * q8s g chi lambda k r j t^2 =
      (1/r) * (q8o (q8i g k) j t * chi (q8r t)^2) := by
  have h := congrArg (fun x : ℝ => x^2) (q8s_weighted g chi hlambda hr k j t)
  simp only [mul_pow, div_pow, Real.sq_sqrt (alpha_pos hlambda j).le,
    Real.sq_sqrt hr.le, q8p_sq g hk, sign_pow_sq] at h
  simpa only [mul_assoc] using h

theorem q8s_pair_sq (g chi : ℝ → ℝ) {lambda r k : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hk : 0 < k) (j : ℕ) (t : Fin j → ℝ) :
    alpha lambda j * (q8s g chi lambda k r j t +
      q8m (q8s g chi lambda k r (j+1)) t)^2 =
      (1/r) * (q8o (q8i g k) j t *
        q8j g chi lambda k j (q8r t)^2) := by
  have h := congrArg (fun x : ℝ => x^2) (q8s_pair_weighted g chi hlambda hk hr j t)
  simp only [mul_pow, div_pow, Real.sq_sqrt (alpha_pos hlambda j).le,
    Real.sq_sqrt hr.le, q8p_sq g hk.le, sign_pow_sq] at h
  simpa only [mul_assoc] using h

noncomputable def l2Mass {j : ℕ} (f : (Fin j → ℝ) → ℝ) : ℝ := ∫ t, f t^2

theorem l2Mass_nonneg {j : ℕ} (f : (Fin j → ℝ) → ℝ) : 0 ≤ l2Mass f :=
  integral_nonneg fun t => sq_nonneg (f t)

theorem q8s_l2Mass (g chi : ℝ → ℝ) {lambda r k : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hk : 0 ≤ k) (j : ℕ) :
    alpha lambda j * l2Mass (q8s g chi lambda k r j) =
      (1/r) * (∫ t : Fin j → ℝ,
        q8o (q8i g k) j t * chi (q8r t)^2) := by
  unfold l2Mass
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (q8s_sq g chi hlambda hr hk j))

theorem q8s_pair_l2Mass (g chi : ℝ → ℝ) {lambda r k : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hk : 0 < k) (j : ℕ) :
    alpha lambda j * l2Mass (fun t => q8s g chi lambda k r j t +
      q8m (q8s g chi lambda k r (j+1)) t) =
      (1/r) * (∫ t : Fin j → ℝ, q8o (q8i g k) j t *
        q8j g chi lambda k j (q8r t)^2) := by
  unfold l2Mass
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (q8s_pair_sq g chi hlambda hr hk j))

theorem q8s_delete_sq (g chi : ℝ → ℝ) {lambda r k : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hk : 0 < k) (j : ℕ) (t : Fin j → ℝ) :
    alpha lambda j * (q8m (q8s g chi lambda k r (j+1)) t)^2 =
      (1/r) * (q8o (q8i g k) j t *
        ((Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) *
          q8q g chi k (q8r t))^2) := by
  have heq : Real.sqrt (alpha lambda j) *
      q8m (q8s g chi lambda k r (j+1)) t =
      - (((-1:ℝ)^j / Real.sqrt r) * q8p g k j t *
        ((Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) *
          q8q g chi k (q8r t))) := by
    calc
      _ = Real.sqrt (alpha lambda j) * (q8s g chi lambda k r j t +
        q8m (q8s g chi lambda k r (j+1)) t) -
        Real.sqrt (alpha lambda j) * q8s g chi lambda k r j t := by ring
      _ = _ := by
        rw [q8s_pair_weighted g chi hlambda hk hr,
          q8s_weighted g chi hlambda hr]
        unfold q8j
        ring
  have h := congrArg (fun x : ℝ => x^2) heq
  rw [mul_pow, Real.sq_sqrt (alpha_pos hlambda j).le, neg_sq] at h
  have hright : (((-1:ℝ)^j / Real.sqrt r) * q8p g k j t)^2 =
      (1/r) * q8o (q8i g k) j t := by
    rw [mul_pow, div_pow, Real.sq_sqrt hr.le, q8p_sq g hk.le, sign_pow_sq]
  rw [mul_pow, hright] at h
  simpa only [mul_assoc] using h

theorem scaled_q8q_bounds {g chi : ℝ → ℝ} {lambda k : ℝ}
    (hlambda : 0 < lambda) (hk : 0 < k) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgn : ∀ u, 0 ≤ g u) (hgi : (∫ u, g u) = Real.sqrt lambda)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (j : ℕ) (hjk : (j:ℝ)+1 ≤ k) (s : ℝ) :
    0 ≤ (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * q8q g chi k s ∧
    (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * q8q g chi k s ≤ 1 := by
  have hlr : 0 < Real.sqrt lambda := Real.sqrt_pos.mpr hlambda
  have h0 := q8q_nonneg hgn hchi0 k s
  have h1 := q8q_le_mass hg hgc hchi hgn hchi1 k s
  rw [hgi] at h1
  have ha0 : 0 ≤ Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda := by positivity
  refine ⟨mul_nonneg ha0 h0, ?_⟩
  calc
    _ ≤ (Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * Real.sqrt lambda :=
      mul_le_mul_of_nonneg_left h1 ha0
    _ = Real.sqrt (((j:ℝ)+1)/k) := div_mul_cancel₀ _ hlr.ne'
    _ ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by simpa using (div_le_one hk).mpr hjk⟩

theorem q8s_delete_l2Mass_bound {g chi : ℝ → ℝ} {lambda r k : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hk : 0 < k)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgn : ∀ u, 0 ≤ g u) (hg2 : (∫ u, g u^2) = 1) (hg1 : (∫ u, g u) = Real.sqrt lambda)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (j : ℕ) (hjk : (j:ℝ)+1 ≤ k) :
    alpha lambda j * l2Mass (q8m (q8s g chi lambda k r (j+1))) ≤ 1/r := by
  have hp := q8i_continuous hg k
  have hpc := q8i_compact hgc hk.ne'
  have hpi := q8i_integral hk hg2
  have hD := q8g hp hpc j
  let P : (Fin j → ℝ) → ℝ := fun t =>
    ((Real.sqrt (((j:ℝ)+1)/k) / Real.sqrt lambda) * q8q g chi k (q8r t))^2
  have hP : Continuous P := by
    apply Continuous.pow
    apply Continuous.const_mul
    exact (q8q_continuous hg hgc hchi k).comp (by unfold q8r; fun_prop)
  have hPD : Integrable (fun t : Fin j → ℝ => q8o (q8i g k) j t * P t) := by
    simpa only [mul_comm] using q8b hp hpc hP
  have hv : (∫ t : Fin j → ℝ, q8o (q8i g k) j t * P t) ≤ 1 := by
    rw [← q8o_integral hpi j]
    apply integral_mono hPD hD
    intro t
    have hb := scaled_q8q_bounds hlambda hk hg hgc hgn hg1 hchi hchi0 hchi1 j hjk (q8r t)
    have hP1 : P t ≤ 1 := by dsimp only [P]; nlinarith
    have hpn : ∀ u, 0 ≤ q8i g k u := fun u => mul_nonneg hk.le (sq_nonneg _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hP1 (q8o_nonneg hpn j t)
  have heq : alpha lambda j * l2Mass (q8m (q8s g chi lambda k r (j+1))) =
      (1/r) * ∫ t : Fin j → ℝ, q8o (q8i g k) j t * P t := by
    unfold l2Mass
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (q8s_delete_sq g chi hlambda hr hk j))
  rw [heq]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (one_div_pos.mpr hr).le

def q8t (k r : ℕ) : Finset ℕ := Finset.Icc (k-r+1) k

noncomputable def q8k (g chi : ℝ → ℝ) (lambda : ℝ) (k r j : ℕ) :
    (Fin j → ℝ) → ℝ :=
  if j ∈ q8t k r then q8s g chi lambda k r j else 0

noncomputable def familyW (lambda : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), alpha lambda j * l2Mass (f j)

noncomputable def familyV (lambda : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : ℝ :=
  lambda * ∑ j ∈ Finset.range (k+1), alpha lambda j *
    l2Mass (fun t => f j t + q8m (f (j+1)) t)

@[simp] theorem l2Mass_zero (j : ℕ) : l2Mass (0 : (Fin j → ℝ) → ℝ) = 0 := by
  simp [l2Mass]

@[simp] theorem q8m_zero (j : ℕ) :
    q8m (0 : (Fin (j+1) → ℝ) → ℝ) = 0 := by
  funext t
  simp [q8m]

theorem q8e {g chi : ℝ → ℝ} {lambda : ℝ} {k r j : ℕ}
    (hj : j ∈ q8t k r) :
    q8k g chi lambda k r j = q8s g chi lambda k r j := if_pos hj

theorem q8c {g chi : ℝ → ℝ} {lambda : ℝ} {k r j : ℕ}
    (hj : j ∉ q8t k r) : q8k g chi lambda k r j = 0 := if_neg hj

theorem q8t_card {k r : ℕ} (hrk : r ≤ k) : (q8t k r).card = r := by
  simp only [q8t, Nat.card_Icc]
  omega

theorem q8t_subset_range (k r : ℕ) : q8t k r ⊆ Finset.range (k+1) := by
  intro j hj
  simp only [q8t, Finset.mem_Icc, Finset.mem_range] at *
  omega

theorem q8k_zero (g chi : ℝ → ℝ) (lambda : ℝ) (k r : ℕ) :
    q8k g chi lambda k r 0 = 0 := by
  apply q8c
  simp [q8t]

theorem q8k_above (g chi : ℝ → ℝ) (lambda : ℝ) (k r : ℕ)
    {j : ℕ} (hj : k < j) : q8k g chi lambda k r j = 0 := by
  apply q8c
  simp only [q8t, Finset.mem_Icc, not_and]
  exact fun _ => hj.not_ge

theorem q8k_W (g chi : ℝ → ℝ) (lambda : ℝ) (k r : ℕ) :
    familyW lambda k (q8k g chi lambda k r) =
      ∑ j ∈ q8t k r, alpha lambda j * l2Mass (q8s g chi lambda k r j) := by
  unfold familyW
  calc
    _ = ∑ j ∈ q8t k r, alpha lambda j *
      l2Mass (q8k g chi lambda k r j) := by
      symm
      apply Finset.sum_subset (q8t_subset_range k r)
      intro j _ hj
      rw [q8c hj, l2Mass_zero, mul_zero]
    _ = _ := Finset.sum_congr rfl fun j hj => by rw [q8e hj]

theorem q8k_W_bounds {g chi : ℝ → ℝ} {lambda beta : ℝ}
    {k r : ℕ} (hlambda : 0 < lambda) (hr : 0 < r) (hrk : r ≤ k)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g ⊆ Ioi 0) (hg2 : (∫ u, g u^2) = 1)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (hflat : ∀ s ≤ beta, chi s = 1) (hmu : (∫ u, u*g u^2) < beta) :
    let d := beta - ∫ u, u*g u^2
    let v := ∫ u, (u-∫ v, v*g v^2)^2 * g u^2
    1-v/((k:ℝ)*d^2) ≤ familyW lambda k (q8k g chi lambda k r) ∧
    familyW lambda k (q8k g chi lambda k r) ≤ 1 := by
  dsimp only
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (lt_of_lt_of_le hr hrk)
  rw [q8k_W]
  have heq (j : ℕ) := q8s_l2Mass g chi hlambda hr0 hk0.le j
  simp_rw [heq, ← Finset.mul_sum]
  have hcard : ((q8t k r).card:ℝ) = (r:ℝ) := by rw [q8t_card hrk]
  constructor
  · have hb := Finset.sum_le_sum (s := q8t k r) (fun j hj =>
      (scaled_cutoff_mass_bounds hk0 hg hgc hgs hg2 hchi hchi0 hchi1 hflat hmu j
        (by exact_mod_cast (Finset.mem_Icc.mp hj).2)).1)
    simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hb
    have h := mul_le_mul_of_nonneg_left hb (one_div_pos.mpr hr0).le
    simpa only [← mul_assoc, one_div_mul_cancel hr0.ne', one_mul] using h
  · have hb := Finset.sum_le_sum (s := q8t k r) (fun j hj =>
      (scaled_cutoff_mass_bounds hk0 hg hgc hgs hg2 hchi hchi0 hchi1 hflat hmu j
        (by exact_mod_cast (Finset.mem_Icc.mp hj).2)).2)
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, mul_one] at hb
    have h := mul_le_mul_of_nonneg_left hb (one_div_pos.mpr hr0).le
    simpa only [one_div_mul_cancel hr0.ne'] using h

theorem q8k_V_split (g chi : ℝ → ℝ) (lambda : ℝ) {k r : ℕ}
    (hr : 0 < r) (hrk : r ≤ k) :
    familyV lambda k (q8k g chi lambda k r) = lambda *
      (alpha lambda (k-r) * l2Mass (q8m (q8s g chi lambda k r (k-r+1))) +
       alpha lambda k * l2Mass (q8s g chi lambda k r k) +
       ∑ j ∈ Finset.Ioo (k-r) k, alpha lambda j * l2Mass (fun t =>
         q8s g chi lambda k r j t +
           q8m (q8s g chi lambda k r (j+1)) t)) := by
  have hb : k-r < k := by omega
  have hsub : Finset.Icc (k-r) k ⊆ Finset.range (k+1) := by
    intro j hj
    have := (Finset.mem_Icc.mp hj).2
    simpa only [Finset.mem_range] using Nat.lt_succ_of_le this
  let A : ℕ → ℝ := fun j => alpha lambda j * l2Mass (fun t =>
    q8k g chi lambda k r j t +
      q8m (q8k g chi lambda k r (j+1)) t)
  have hres : ∑ j ∈ Finset.range (k+1), A j = ∑ j ∈ Finset.Icc (k-r) k, A j := by
    symm
    apply Finset.sum_subset hsub
    intro j hj hn
    have h0 : j ∉ q8t k r := by
      simp only [q8t, Finset.mem_Icc, Finset.mem_range] at *
      omega
    have h1 : j+1 ∉ q8t k r := by
      simp only [q8t, Finset.mem_Icc, Finset.mem_range] at *
      omega
    simp only [A, q8c h0, q8c h1,
      q8m_zero, Pi.zero_apply, zero_add]
    change alpha lambda j * l2Mass (0 : (Fin j → ℝ) → ℝ) = 0
    rw [l2Mass_zero, mul_zero]
  have hset : Finset.Icc (k-r) k = insert (k-r) (insert k (Finset.Ioo (k-r) k)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
    omega
  have hn0 : k-r ∉ insert k (Finset.Ioo (k-r) k) := by simp; omega
  have hn1 : k ∉ Finset.Ioo (k-r) k := by simp
  have ha0 : k-r ∉ q8t k r := by simp [q8t]
  have ha1 : k-r+1 ∈ q8t k r := by simp only [q8t, Finset.mem_Icc]; omega
  have hak : k ∈ q8t k r := by simp only [q8t, Finset.mem_Icc]; omega
  have ha2 : k+1 ∉ q8t k r := by simp [q8t]
  have hbterm : A (k-r) = alpha lambda (k-r) *
      l2Mass (q8m (q8s g chi lambda k r (k-r+1))) := by
    simp only [A, q8c ha0, q8e ha1,
      Pi.zero_apply, zero_add]
  have htterm : A k = alpha lambda k * l2Mass (q8s g chi lambda k r k) := by
    simp only [A, q8e hak, q8c ha2,
      q8m_zero, Pi.zero_apply, add_zero]
  have hmid : ∑ j ∈ Finset.Ioo (k-r) k, A j =
      ∑ j ∈ Finset.Ioo (k-r) k, alpha lambda j * l2Mass (fun t =>
        q8s g chi lambda k r j t +
          q8m (q8s g chi lambda k r (j+1)) t) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : j ∈ q8t k r := by
      simp only [q8t, Finset.mem_Icc, Finset.mem_Ioo] at *
      omega
    have hj1 : j+1 ∈ q8t k r := by
      simp only [q8t, Finset.mem_Icc, Finset.mem_Ioo] at *
      omega
    simp only [A, q8e hj0, q8e hj1]
  change lambda * (∑ j ∈ Finset.range (k+1), A j) = _
  rw [hres, hset, Finset.sum_insert hn0, Finset.sum_insert hn1, hbterm, htterm, hmid]
  ring

theorem familyV_nonneg {lambda : ℝ} (hlambda : 0 < lambda) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : 0 ≤ familyV lambda k f := by
  exact mul_nonneg hlambda.le (Finset.sum_nonneg fun j _ =>
    mul_nonneg (alpha_pos hlambda j).le (l2Mass_nonneg _))

theorem q8k_V_bound {g chi : ℝ → ℝ} {lambda beta B : ℝ}
    {k r : ℕ} (hlambda : 0 < lambda) (hr : 0 < r) (hrk : r ≤ k)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g ⊆ Ioi 0) (hgn : ∀ u, 0 ≤ g u)
    (hg2 : (∫ u, g u^2) = 1) (hg1 : (∫ u, g u) = Real.sqrt lambda)
    (hB : ∀ u ∈ Function.support g, u ≤ B) (hB0 : 0 ≤ B)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (hflat : ∀ s ≤ beta, chi s = 1) (hmu : (∫ u, u*g u^2) < beta)
    (hBk : B/(k:ℝ) ≤ (beta - ∫ u, u*g u^2)/2) :
    let d := beta - ∫ u, u*g u^2
    let v := ∫ u, (u-∫ v, v*g v^2)^2 * g u^2
    familyV lambda k (q8k g chi lambda k r) ≤
      lambda * (2/(r:ℝ) + ((r:ℝ)/k)^2 + 4*v/((k:ℝ)*d^2)) := by
  dsimp only
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (lt_of_lt_of_le hr hrk)
  let E := ((r:ℝ)/k)^2 + 4*(∫ u, (u-∫ v, v*g v^2)^2 * g u^2)/
    ((k:ℝ)*(beta-∫ u, u*g u^2)^2)
  have hE : 0 ≤ E := by
    have hv : 0 ≤ ∫ u, (u-∫ v, v*g v^2)^2 * g u^2 :=
      integral_nonneg (fun u : ℝ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    dsimp only [E]
    positivity
  rw [q8k_V_split g chi lambda hr hrk]
  have hbot := q8s_delete_l2Mass_bound hlambda hr0 hk0 hg hgc hgn hg2 hg1
    hchi hchi0 hchi1 (k-r) (by exact_mod_cast (show k-r+1 ≤ k by omega))
  have htop : alpha lambda k * l2Mass (q8s g chi lambda k r k) ≤ 1/(r:ℝ) := by
    rw [q8s_l2Mass g chi hlambda hr0 hk0.le]
    have hb := (scaled_cutoff_mass_bounds hk0 hg hgc hgs hg2 hchi hchi0 hchi1 hflat hmu k le_rfl).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (one_div_pos.mpr hr0).le
  have hmidpoint (j : ℕ) (hj : j ∈ Finset.Ioo (k-r) k) :
      alpha lambda j * l2Mass (fun t => q8s g chi lambda k r j t +
        q8m (q8s g chi lambda k r (j+1)) t) ≤ (1/(r:ℝ))*E := by
    rw [q8s_pair_l2Mass g chi hlambda hr0 hk0]
    apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr hr0).le
    apply scaled_cancellation_integral_bound hlambda hk0 hr0.le hg hgc hgs hgn hg2 hg1
      hB hB0 hchi hchi0 hchi1 hflat hmu hBk j
    · exact_mod_cast (show j+1 ≤ k from (Finset.mem_Ioo.mp hj).2)
    · have h1 : k ≤ (j+1)+r := by have := (Finset.mem_Ioo.mp hj).1; omega
      have h2 : (k:ℝ) ≤ ((j+1)+r:ℕ) := by exact_mod_cast h1
      push_cast at h2
      linarith
  have hmid := Finset.sum_le_sum hmidpoint
  have hcard : ((Finset.Ioo (k-r) k).card:ℝ) ≤ (r:ℝ) := by
    exact_mod_cast (show (Finset.Ioo (k-r) k).card ≤ r by rw [Nat.card_Ioo]; omega)
  simp only [Finset.sum_const, nsmul_eq_mul] at hmid
  have hmid' : (∑ j ∈ Finset.Ioo (k-r) k, alpha lambda j * l2Mass (fun t =>
      q8s g chi lambda k r j t +
        q8m (q8s g chi lambda k r (j+1)) t)) ≤ E := by
    calc
      _ ≤ ((Finset.Ioo (k-r) k).card:ℝ) * ((1/(r:ℝ))*E) := hmid
      _ ≤ (r:ℝ)*((1/(r:ℝ))*E) := mul_le_mul_of_nonneg_right hcard (mul_nonneg (one_div_pos.mpr hr0).le hE)
      _ = E := by field_simp
  apply mul_le_mul_of_nonneg_left _ hlambda.le
  calc
    _ ≤ 1/(r:ℝ) + 1/(r:ℝ) + E := add_le_add (add_le_add hbot htop) hmid'
    _ = _ := by dsimp only [E]; ring

def SymmetricFunction {j : ℕ} (f : (Fin j → ℝ) → ℝ) : Prop :=
  ∀ (e : Equiv.Perm (Fin j)) (t : Fin j → ℝ), f (t ∘ e) = f t

def positiveSimplex (j : ℕ) (tau : ℝ) : Set (Fin j → ℝ) :=
  {t | (∀ i, 0 < t i) ∧ q8r t < tau}

theorem q8p_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (q8p g k j) := by
  unfold q8p
  fun_prop

theorem q8s_smooth {g chi : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hchi : ContDiff ℝ ∞ chi)
    (lambda k r : ℝ) (j : ℕ) : ContDiff ℝ ∞ (q8s g chi lambda k r j) := by
  unfold q8s
  exact (contDiff_const.mul (q8p_smooth hg k j)).mul
    (hchi.comp (by unfold q8r; fun_prop))

theorem q8p_compact {g : ℝ → ℝ} (hg : HasCompactSupport g)
    {k : ℝ} (hk : k ≠ 0) (j : ℕ) : HasCompactSupport (q8p g k j) := by
  apply q8o_compact (p := fun u : ℝ => Real.sqrt k * g (k*u))
  exact (hg.comp_smul hk).mul_left

theorem q8s_compact {g : ℝ → ℝ} (hg : HasCompactSupport g)
    (chi : ℝ → ℝ) (lambda r : ℝ) {k : ℝ} (hk : k ≠ 0) (j : ℕ) :
    HasCompactSupport (q8s g chi lambda k r j) := by
  exact ((q8p_compact hg hk j).mul_left).mul_right

theorem q8p_symmetric (g : ℝ → ℝ) (k : ℝ) (j : ℕ) :
    SymmetricFunction (q8p g k j) := by
  intro e t
  exact Equiv.prod_comp e (fun i => Real.sqrt k * g (k*t i))

theorem q8r_comp_perm {j : ℕ} (e : Equiv.Perm (Fin j)) (t : Fin j → ℝ) :
    q8r (t ∘ e) = q8r t := Equiv.sum_comp e t

theorem q8s_symmetric (g chi : ℝ → ℝ) (lambda k r : ℝ) (j : ℕ) :
    SymmetricFunction (q8s g chi lambda k r j) := by
  intro e t
  simp only [q8s, q8p_symmetric g k j e t, q8r_comp_perm]

theorem q8s_tsupport_subset {g chi : ℝ → ℝ} {lambda k r gamma : ℝ}
    (hchi : ∀ s, gamma ≤ s → chi s = 0) (j : ℕ) :
    tsupport (q8s g chi lambda k r j) ⊆
      {t | (∀ i, k*t i ∈ tsupport g) ∧ q8r t ≤ gamma} := by
  apply closure_minimal
  · intro t ht
    have hQ : q8p g k j t ≠ 0 := by
      intro h
      exact ht (by simp only [q8s, h, mul_zero, zero_mul])
    have hc : chi (q8r t) ≠ 0 := by
      intro h
      exact ht (by simp only [q8s, h, mul_zero])
    refine ⟨fun i => subset_closure ?_, ?_⟩
    · have h := (Finset.prod_ne_zero_iff.mp hQ) i (Finset.mem_univ i)
      exact fun he => h (by simp [he])
    · exact (lt_of_not_ge fun h => hc (hchi _ h)).le
  · have hc : IsClosed {t : Fin j → ℝ | ∀ i, k*t i ∈ tsupport g} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun i : Fin j =>
        (isClosed_tsupport g).preimage (show Continuous (fun t : Fin j → ℝ => k*t i) by fun_prop))
    have hs : IsClosed {t : Fin j → ℝ | q8r t ≤ gamma} :=
      isClosed_le (show Continuous (fun t : Fin j → ℝ => q8r t) by
        unfold q8r; fun_prop) continuous_const
    exact hc.inter hs

theorem q8s_interior_support {g chi : ℝ → ℝ} {lambda k r gamma tau : ℝ}
    (hk : 0 < k) (hgs : tsupport g ⊆ Ioi 0) (hgt : gamma < tau)
    (hchi : ∀ s, gamma ≤ s → chi s = 0) (j : ℕ) :
    tsupport (q8s g chi lambda k r j) ⊆ positiveSimplex j tau := by
  intro t ht
  obtain ⟨hc, hs⟩ := q8s_tsupport_subset hchi j ht
  refine ⟨fun i => ?_, hs.trans_lt hgt⟩
  exact (mul_pos_iff_of_pos_left hk).mp (hgs (hc i))

theorem q8k_properties {g chi : ℝ → ℝ} {lambda gamma tau : ℝ}
    {k r : ℕ} (hk : 0 < k) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Ioi 0) (hchi : ContDiff ℝ ∞ chi)
    (hgt : gamma < tau) (hchiz : ∀ s, gamma ≤ s → chi s = 0) (j : ℕ) :
    ContDiff ℝ ∞ (q8k g chi lambda k r j) ∧
    HasCompactSupport (q8k g chi lambda k r j) ∧
    tsupport (q8k g chi lambda k r j) ⊆ positiveSimplex j tau ∧
    SymmetricFunction (q8k g chi lambda k r j) := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  by_cases hj : j ∈ q8t k r
  · rw [q8e hj]
    exact ⟨q8s_smooth hg hchi _ _ _ _, q8s_compact hgc _ _ _ hk0.ne' _,
      q8s_interior_support hk0 hgs hgt hchiz _, q8s_symmetric _ _ _ _ _ _⟩
  · rw [q8c hj]
    refine ⟨contDiff_const, ?_, ?_, ?_⟩
    · exact HasCompactSupport.zero
    · simp
    · intro e t
      rfl

end LargePrimeGaps

end OAI

-- OAI.NumberTheory.PrimeGaps.OrthantIntegrals

namespace OAI

namespace LargePrimeGaps

open Filter

open Set Filter MeasureTheory

open scoped Topology ContDiff

def q8n (m : ℕ) : ℕ := (m+1)^2

theorem q8n_pos (m : ℕ) : 0 < q8n m := by
  unfold q8n
  positivity

theorem q8a (m : ℕ) : m+1 ≤ q8n m := by
  unfold q8n
  nlinarith [Nat.zero_le m]

theorem q8n_strictMono : StrictMono q8n := by
  intro m n hmn
  unfold q8n
  nlinarith

theorem tendsto_q8n : Tendsto q8n atTop atTop :=
  q8n_strictMono.tendsto_atTop

theorem tendsto_inverse_q8n :
    Tendsto (fun m : ℕ => ((q8n m:ℕ):ℝ)⁻¹) atTop (nhds 0) :=
  (tendsto_natCast_atTop_atTop.comp tendsto_q8n).inv_tendsto_atTop

theorem tendsto_inverse_active_length :
    Tendsto (fun m : ℕ => (((m+1):ℕ):ℝ)⁻¹) atTop (nhds 0) :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop

theorem rectangle_error_tendsto_zero (v d : ℝ) :
    Tendsto (fun m : ℕ => v/((q8n m:ℝ)*d^2)) atTop (nhds 0) := by
  have h := tendsto_inverse_q8n.const_mul (v/(d^2))
  simpa only [mul_zero, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm (d^2)⁻¹] using h

theorem square_ratio_eq_inverse (m : ℕ) :
    ((m+1:ℕ):ℝ)/(q8n m:ℝ) = ((m+1:ℕ):ℝ)⁻¹ := by
  have hm : ((m+1:ℕ):ℝ) ≠ 0 := by positivity
  unfold q8n
  rw [Nat.cast_pow]
  field_simp

theorem cancellation_bound_tendsto_zero (lambda v d : ℝ) :
    Tendsto (fun m : ℕ => lambda * (2/((m+1:ℕ):ℝ) +
      (((m+1:ℕ):ℝ)/(q8n m:ℝ))^2 +
      4*v/((q8n m:ℝ)*d^2))) atTop (nhds 0) := by
  have h1 := tendsto_inverse_active_length.const_mul 2
  have h2 := tendsto_inverse_active_length.pow 2
  have h3 := rectangle_error_tendsto_zero (4*v) d
  have h := ((h1.add h2).add h3).const_mul lambda
  simp only [square_ratio_eq_inverse]
  simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, div_eq_mul_inv] using h

theorem q8k_W_tendsto {g chi : ℝ → ℝ} {lambda beta : ℝ}
    (hlambda : 0 < lambda) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g ⊆ Ioi 0) (hg2 : (∫ u, g u^2) = 1)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (hflat : ∀ s ≤ beta, chi s = 1) (hmu : (∫ u, u*g u^2) < beta) :
    Tendsto (fun m => familyW lambda (q8n m)
      (q8k g chi lambda (q8n m) (m+1))) atTop (nhds 1) := by
  let d := beta - ∫ u, u*g u^2
  let v := ∫ u, (u-∫ v, v*g v^2)^2 * g u^2
  have hlo := (rectangle_error_tendsto_zero v d).const_sub 1
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro m
    exact (q8k_W_bounds hlambda (Nat.succ_pos m)
      (q8a m) hg hgc hgs hg2 hchi hchi0 hchi1 hflat hmu).1
  · intro m
    exact (q8k_W_bounds hlambda (Nat.succ_pos m)
      (q8a m) hg hgc hgs hg2 hchi hchi0 hchi1 hflat hmu).2

theorem q8k_V_tendsto {g chi : ℝ → ℝ} {lambda beta B : ℝ}
    (hlambda : 0 < lambda) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : Function.support g ⊆ Ioi 0) (hgn : ∀ u, 0 ≤ g u)
    (hg2 : (∫ u, g u^2) = 1) (hg1 : (∫ u, g u) = Real.sqrt lambda)
    (hB : ∀ u ∈ Function.support g, u ≤ B) (hB0 : 0 ≤ B)
    (hchi : Continuous chi) (hchi0 : ∀ s, 0 ≤ chi s) (hchi1 : ∀ s, chi s ≤ 1)
    (hflat : ∀ s ≤ beta, chi s = 1) (hmu : (∫ u, u*g u^2) < beta) :
    Tendsto (fun m => familyV lambda (q8n m)
      (q8k g chi lambda (q8n m) (m+1))) atTop (nhds 0) := by
  let d := beta - ∫ u, u*g u^2
  let v := ∫ u, (u-∫ v, v*g v^2)^2 * g u^2
  have hBdiv : Tendsto (fun m => B/(q8n m:ℝ)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inverse_q8n.const_mul B
  have hBk : ∀ᶠ m in atTop, B/(q8n m:ℝ) ≤ d/2 := by
    exact ((tendsto_order.mp hBdiv).2 (d/2) (by dsimp only [d]; linarith)).mono (fun _ h => h.le)
  apply squeeze_zero' (Eventually.of_forall fun m => familyV_nonneg hlambda _ _)
    _ (cancellation_bound_tendsto_zero lambda v d)
  filter_upwards [hBk] with m hm
  exact q8k_V_bound hlambda (Nat.succ_pos m)
    (q8a m) hg hgc hgs hgn hg2 hg1 hB hB0 hchi hchi0 hchi1 hflat hmu hm

def AdmissibleFamily (tau : ℝ) (k : ℕ) (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : Prop :=
  0 < k ∧
  (∀ j, j ≤ k → ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
    tsupport (f j) ⊆ positiveSimplex j tau ∧ SymmetricFunction (f j)) ∧
  (∀ j, k < j → f j = 0)

theorem exists_canceling_families {lambda tau : ℝ} (hlambda : 0 < lambda) (htau : 0 < tau) :
    ∃ f : (m j : ℕ) → (Fin j → ℝ) → ℝ,
      (∀ m, AdmissibleFamily tau (q8n m) (f m) ∧ f m 0 = 0) ∧
      Tendsto (fun m => familyW lambda (q8n m) (f m)) atTop (nhds 1) ∧
      Tendsto (fun m => familyV lambda (q8n m) (f m)) atTop (nhds 0) := by
  let beta := tau/3
  let gamma := 2*tau/3
  have hb : 0 < beta := by dsimp only [beta]; positivity
  have hbg : beta < gamma := by dsimp only [beta, gamma]; linarith
  have hgt : gamma < tau := by dsimp only [gamma]; linarith
  obtain ⟨g, hgsmooth, hgc, hgs, hgn, hg2, hg1, hmu⟩ := exists_small_first_moment_profile hlambda hb
  let chi := simplexCutoff beta gamma
  have hchi : ContDiff ℝ ∞ chi := simplexCutoff_smooth beta gamma
  have hc0 : ∀ s, 0 ≤ chi s := simplexCutoff_nonneg beta gamma
  have hc1 : ∀ s, chi s ≤ 1 := simplexCutoff_le_one beta gamma
  have hcflat : ∀ s ≤ beta, chi s = 1 := fun _ hs => simplexCutoff_eq_one hbg hs
  have hcz : ∀ s, gamma ≤ s → chi s = 0 := fun _ hs => simplexCutoff_eq_zero hbg hs
  obtain ⟨b, hbnd⟩ := hgc.bddAbove
  let B := max b 0
  have hB : ∀ u ∈ Function.support g, u ≤ B := fun u hu =>
    (hbnd (subset_closure hu)).trans (le_max_left b 0)
  have hB0 : 0 ≤ B := le_max_right b 0
  have hsupport : Function.support g ⊆ Ioi 0 := fun _ hu => hgs (subset_closure hu)
  refine ⟨fun m => q8k g chi lambda (q8n m) (m+1), ?_, ?_, ?_⟩
  · intro m
    refine ⟨⟨q8n_pos m, ?_, ?_⟩, q8k_zero _ _ _ _ _⟩
    · intro j _
      exact q8k_properties (q8n_pos m) hgsmooth hgc hgs hchi hgt hcz j
    · intro j hj
      exact q8k_above _ _ _ _ _ hj
  · exact q8k_W_tendsto hlambda hgsmooth.continuous hgc hsupport hg2
      hchi.continuous hc0 hc1 hcflat hmu
  · exact q8k_V_tendsto hlambda hgsmooth.continuous hgc hsupport hgn hg2 hg1
      hB hB0 hchi.continuous hc0 hc1 hcflat hmu

theorem exists_family_small_marked_ratio {lambda tau epsilon : ℝ}
    (hlambda : 0 < lambda) (htau : 0 < tau) (hepsilon : 0 < epsilon) :
    ∃ k : ℕ, ∃ f : (j : ℕ) → (Fin j → ℝ) → ℝ,
      AdmissibleFamily tau k f ∧ f 0 = 0 ∧
      0 < familyW lambda k f ∧ familyV lambda k f / familyW lambda k f ≤ epsilon := by
  obtain ⟨f, hf, hW, hV⟩ := exists_canceling_families hlambda htau
  have hWpos : ∀ᶠ m in atTop, 0 < familyW lambda (q8n m) (f m) :=
    (tendsto_order.mp hW).1 0 (by norm_num)
  have hratio : Tendsto (fun m => familyV lambda (q8n m) (f m) /
      familyW lambda (q8n m) (f m)) atTop (nhds 0) := by
    have hdiv := hV.div hW (by norm_num : (1:ℝ) ≠ 0)
    rw [zero_div] at hdiv
    exact hdiv
  have hsmall := (tendsto_order.mp hratio).2 epsilon hepsilon
  obtain ⟨m, hmW, hmV⟩ := (hWpos.and hsmall).exists
  exact ⟨q8n m, f m, (hf m).1, (hf m).2, hmW, hmV.le⟩

end LargePrimeGaps

end OAI

open OAI.LargePrimeGaps Filter MeasureTheory

open scoped Classical ContDiff Topology

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_R1_H1_R1_H1_R1_H2_R1.H1 := fun _ _ _ => exists_family_small_marked_ratio
