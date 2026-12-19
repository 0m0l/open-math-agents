import OMAStatements.S_mo_152746

namespace OMA.P_mo_152746

open OMA.S_mo_152746
open scoped ENNReal RealInnerProductSpace

noncomputable section

/-! ### Section 1: Explicit constants, witness points, and basic numerical bounds -/

def delta : ℝ := 53 / 500

def aPt : Point := point (Real.sin delta) (-Real.cos delta)

def bPt : Point := point (-1 + Real.sqrt 3 / 2) (Real.sqrt 3 - 1 / 2)

def pNE : Point := point (1 / 2) (Real.sqrt 3 / 2)

def pNW : Point := point (-1 / 2) (Real.sqrt 3 / 2)

def LRight : ℝ := 5 * Real.pi / 6 - delta + (Real.sqrt 3 - 1)

def LLeft : ℝ := Real.pi + delta

lemma point_zero (x y : ℝ) : point x y 0 = x := rfl

lemma point_one (x y : ℝ) : point x y 1 = y := rfl

lemma point_ext {p q : Point} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma norm_sq_point (p : Point) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma dist_sq_point (p q : Point) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_point]
  simp [PiLp.sub_apply]

lemma sqrt3_gt : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
  have h1 : (0 : ℝ) ≤ 1732 / 1000 := by norm_num
  rw [← Real.sqrt_sq h1]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sqrt3_lt : Real.sqrt 3 < (17321 : ℝ) / 10000 := by
  have h1 : (0 : ℝ) ≤ 17321 / 10000 := by norm_num
  rw [← Real.sqrt_sq h1]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma one_sub_sq_div_two_le_cos (x : ℝ) (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t - Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
      have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact ((hasDerivAt_const t (1 : ℝ)).sub (hpow.div_const 2)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        rw [(hderiv t ht0).deriv]
        linarith [Real.sin_le ht0])
  have hgx : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [g] at hgx hg0
  linarith

lemma LRight_lt_LLeft : LRight < LLeft := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsq : Real.sqrt 3 < 17321 / 10000 := sqrt3_lt
  unfold LRight LLeft delta
  linarith

lemma LRight_lt_three_half_sqrt3_add_cos : LRight < 3 * Real.sqrt 3 / 2 + Real.cos delta := by
  have hpi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsq1 : (1732 : ℝ) / 1000 < Real.sqrt 3 := sqrt3_gt
  have hsq2 : Real.sqrt 3 < (17321 : ℝ) / 10000 := sqrt3_lt
  have hcos : 1 - delta ^ 2 / 2 ≤ Real.cos delta :=
    one_sub_sq_div_two_le_cos delta (by unfold delta; norm_num)
  unfold LRight delta at *
  linarith

lemma LRight_pos : 0 < LRight := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsq1 : (1732 : ℝ) / 1000 < Real.sqrt 3 := sqrt3_gt
  unfold LRight delta
  linarith

lemma aPt_ne_bPt : aPt ≠ bPt := by
  intro h
  have h1 : aPt 1 = bPt 1 := congrArg (fun p : Point => p 1) h
  have hcos : 1 - delta ^ 2 / 2 ≤ Real.cos delta :=
    one_sub_sq_div_two_le_cos delta (by unfold delta; norm_num)
  have hsq1 : (1732 : ℝ) / 1000 < Real.sqrt 3 := sqrt3_gt
  simp only [aPt, bPt, point_one] at h1
  unfold delta at h1 hcos
  linarith

lemma deriv_proj_at_delta_neg : bPt 0 * Real.cos delta + bPt 1 * Real.sin delta < 0 := by
  have hsq2 : Real.sqrt 3 < (17321 : ℝ) / 10000 := sqrt3_lt
  have hcos : 1 - delta ^ 2 / 2 ≤ Real.cos delta :=
    one_sub_sq_div_two_le_cos delta (by unfold delta; norm_num)
  have hsin : Real.sin delta ≤ delta := Real.sin_le (by unfold delta; norm_num)
  have hb0 : bPt 0 < -1 + (17321 : ℝ) / 20000 := by
    simp only [bPt, point_zero]; linarith
  have hb0_neg : bPt 0 < 0 := by linarith
  have hb1 : bPt 1 < (17321 : ℝ) / 10000 - 1 / 2 := by
    simp only [bPt, point_one]; linarith
  have hb1_pos : 0 < bPt 1 := by
    have hsq1 := sqrt3_gt
    simp only [bPt, point_one]; linarith
  have hterm1 : bPt 0 * Real.cos delta ≤ bPt 0 * (1 - delta ^ 2 / 2) :=
    mul_le_mul_of_nonpos_left hcos hb0_neg.le
  have hterm2 : bPt 1 * Real.sin delta ≤ bPt 1 * delta :=
    mul_le_mul_of_nonneg_left hsin hb1_pos.le
  have hcoef1 : (0 : ℝ) < 1 - delta ^ 2 / 2 := by unfold delta; norm_num
  have hcoef2 : (0 : ℝ) < delta := by unfold delta; norm_num
  have hterm1' : bPt 0 * (1 - delta ^ 2 / 2) < (-1 + 17321 / 20000) * (1 - delta ^ 2 / 2) :=
    mul_lt_mul_of_pos_right hb0 hcoef1
  have hterm2' : bPt 1 * delta < (17321 / 10000 - 1 / 2) * delta :=
    mul_lt_mul_of_pos_right hb1 hcoef2
  unfold delta at hterm1 hterm2 hterm1' hterm2' ⊢
  linarith

/-! ### Section 2: General locally (1 + eps)-Lipschitz lower bound on eVariationOn -/

lemma ofReal_sub_le_eVariationOn_of_loc_lip
    {S : Set Point} {Φ : Point → ℝ} {f : ℝ → Point} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Set.Icc u v))
    (hS : ∀ t ∈ Set.Icc u v, f t ∈ S)
    (hlip : ∀ ε > 0, ∀ z ∈ S, ∃ r > 0, ∀ x ∈ S, ∀ y ∈ S,
      dist x z < r → dist y z < r → |Φ x - Φ y| ≤ (1 + ε) * dist x y) :
    ENNReal.ofReal (Φ (f v) - Φ (f u)) ≤ eVariationOn f (Set.Icc u v) := by
  by_cases hinf : eVariationOn f (Set.Icc u v) = ∞
  · rw [hinf]; exact le_top
  have hfin : eVariationOn f (Set.Icc u v) ≠ ∞ := hinf
  by_cases heq : u = v
  · subst heq; simp
  have huv_lt : u < v := lt_of_le_of_ne huv heq
  suffices hreal : Φ (f v) - Φ (f u) ≤ (eVariationOn f (Set.Icc u v)).toReal by
    calc ENNReal.ofReal (Φ (f v) - Φ (f u))
        ≤ ENNReal.ofReal (eVariationOn f (Set.Icc u v)).toReal := ENNReal.ofReal_le_ofReal hreal
      _ = eVariationOn f (Set.Icc u v) := ENNReal.ofReal_toReal hfin
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let V : ℝ := (eVariationOn f (Set.Icc u v)).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  let ε' : ℝ := ε / (V + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  have hcov : ∀ t : {t : ℝ // t ∈ Set.Icc u v},
      ∃ ρ > 0, ∀ s1 ∈ Set.Icc u v, ∀ s2 ∈ Set.Icc u v,
        s1 ∈ Metric.ball t.1 ρ → s2 ∈ Metric.ball t.1 ρ →
        |Φ (f s2) - Φ (f s1)| ≤ (1 + ε') * dist (f s2) (f s1) := by
    intro t
    obtain ⟨r, hr_pos, hr⟩ := hlip ε' hε' (f t.1) (hS t.1 t.2)
    have hct : ContinuousWithinAt f (Set.Icc u v) t.1 := hcont t.1 t.2
    rw [Metric.continuousWithinAt_iff] at hct
    obtain ⟨ρ, hρ_pos, hρ⟩ := hct r hr_pos
    refine ⟨ρ, hρ_pos, fun s1 hs1 s2 hs2 h1 h2 => ?_⟩
    exact hr (f s2) (hS s2 hs2) (f s1) (hS s1 hs1) (hρ hs2 h2) (hρ hs1 h1)
  choose ρ hρ_pos hρ using hcov
  obtain ⟨η, hη_pos, hη⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := u) (b := v))
    (c := fun t : {t : ℝ // t ∈ Set.Icc u v} => Metric.ball t.1 (ρ t))
    (fun t => Metric.isOpen_ball)
    (fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hρ_pos ⟨s, hs⟩)⟩)
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((v - u) / η)
  let N : ℕ := N0 + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_lt : (v - u) / (N : ℝ) < η := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : v - u < (N0 : ℝ) * η := (div_lt_iff₀ hη_pos).mp hN0
    have h2 : (N0 : ℝ) * η < (N : ℝ) * η := by
      have : (N0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N0
      exact mul_lt_mul_of_pos_right this hη_pos
    linarith
  let w : ℕ → ℝ := fun k => u + (min k N : ℝ) / (N : ℝ) * (v - u)
  have hw_mono : Monotone w := by
    intro i j hij
    dsimp only [w]
    have hmin : (min i N : ℝ) ≤ (min j N : ℝ) := by exact_mod_cast min_le_min_right N hij
    have hdiv : (min i N : ℝ) / (N : ℝ) ≤ (min j N : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hmin hN_pos.le
    linarith [mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr huv)]
  have hw_mem : ∀ k, w k ∈ Set.Icc u v := by
    intro k
    dsimp only [w]
    have h0 : (0 : ℝ) ≤ (min k N : ℝ) / (N : ℝ) := by positivity
    have h1 : (min k N : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast min_le_right k N
    constructor
    · nlinarith
    · nlinarith
  have hw0 : w 0 = u := by simp [w]
  have hwN : w N = v := by
    simp only [w, min_self]
    field_simp [hN_pos.ne']
    ring
  have hstep_bd : ∀ k ∈ Finset.range N,
      Φ (f (w (k + 1))) - Φ (f (w k)) ≤ (1 + ε') * dist (f (w (k + 1))) (f (w k)) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    obtain ⟨t, ht⟩ := hη (w k) (hw_mem k)
    have hw_k_ball : w k ∈ Metric.ball t.1 (ρ t) := ht (Metric.mem_ball_self hη_pos)
    have hdist_step : dist (w (k + 1)) (w k) < η := by
      rw [Real.dist_eq]
      have h1 : min ((k + 1 : ℕ) : ℝ) (N : ℝ) = ((k + 1 : ℕ) : ℝ) :=
        min_eq_left (by exact_mod_cast hkN)
      have h2 : min (k : ℝ) (N : ℝ) = (k : ℝ) :=
        min_eq_left (by exact_mod_cast hkN.le)
      have hdiff : w (k + 1) - w k = (v - u) / (N : ℝ) := by
        dsimp only [w]
        rw [h1, h2]
        push_cast
        field_simp [hN_pos.ne']
        ring
      rw [hdiff, abs_of_pos (div_pos (sub_pos.mpr huv_lt) hN_pos)]
      exact hstep_lt
    have hw_k1_ball : w (k + 1) ∈ Metric.ball t.1 (ρ t) := ht hdist_step
    exact (le_abs_self _).trans (hρ t (w k) (hw_mem k) (w (k + 1)) (hw_mem (k + 1)) hw_k_ball hw_k1_ball)
  have hsum_le : Φ (f v) - Φ (f u) ≤
      (1 + ε') * ∑ k ∈ Finset.range N, dist (f (w (k + 1))) (f (w k)) := by
    calc Φ (f v) - Φ (f u)
        = Φ (f (w N)) - Φ (f (w 0)) := by rw [hwN, hw0]
      _ = ∑ k ∈ Finset.range N, (Φ (f (w (k + 1))) - Φ (f (w k))) := by
          rw [Finset.sum_range_sub (fun k => Φ (f (w k))) N]
      _ ≤ ∑ k ∈ Finset.range N, (1 + ε') * dist (f (w (k + 1))) (f (w k)) :=
          Finset.sum_le_sum hstep_bd
      _ = (1 + ε') * ∑ k ∈ Finset.range N, dist (f (w (k + 1))) (f (w k)) := by
          rw [Finset.mul_sum]
  have hvar_sum : ∑ k ∈ Finset.range N, dist (f (w (k + 1))) (f (w k)) ≤ V := by
    have h1 : (∑ k ∈ Finset.range N, edist (f (w (k + 1))) (f (w k))) ≤
        eVariationOn f (Set.Icc u v) :=
      eVariationOn.sum_le hw_mono hw_mem
    have h2 : ENNReal.ofReal (∑ k ∈ Finset.range N, dist (f (w (k + 1))) (f (w k))) =
        ∑ k ∈ Finset.range N, edist (f (w (k + 1))) (f (w k)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => dist_nonneg)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [edist_dist]
    have h3 : ENNReal.ofReal (∑ k ∈ Finset.range N, dist (f (w (k + 1))) (f (w k))) ≤
        eVariationOn f (Set.Icc u v) := h2.symm ▸ h1
    have h4 := ENNReal.toReal_mono hfin h3
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => dist_nonneg)] at h4
  have hprod : (1 + ε') * ∑ k ∈ Finset.range N, dist (f (w (k + 1))) (f (w k)) ≤ (1 + ε') * V :=
    mul_le_mul_of_nonneg_left hvar_sum (by linarith)
  have hεV : ε' * V ≤ ε := by
    dsimp only [ε']
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < V + 1)]
    nlinarith
  linarith

/-! ### Section 3: Small-angle chord-to-arc bound and circle metric -/

lemma exists_pos_id_le_mul_sin {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, η ≤ Real.pi / 2 ∧ ∀ t ∈ Set.Icc (0 : ℝ) η, t ≤ (1 + ε) * Real.sin t := by
  have hderiv : HasDerivAt Real.sin 1 0 := by
    simpa using Real.hasDerivAt_sin 0
  rw [hasDerivAt_iff_tendsto_slope] at hderiv
  have hlim : Filter.Tendsto (fun t : ℝ => Real.sin t / t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    refine hderiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_field, Real.sin_zero, sub_zero]
  have hlt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hev := hlim.eventually (Ioi_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  refine ⟨min (r / 2) (Real.pi / 2), lt_min (half_pos hr_pos) Real.pi_div_two_pos,
    min_le_right _ _, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have ht_ball : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    calc t ≤ min (r / 2) (Real.pi / 2) := ht.2
      _ ≤ r / 2 := min_le_left _ _
      _ < r := half_lt_self hr_pos
  have hgt : (1 + ε)⁻¹ < Real.sin t / t := hr ht_ball ht_ne
  have hmul : (1 + ε)⁻¹ * t < Real.sin t := (lt_div_iff₀ ht_pos).mp hgt
  have h1 : t < (1 + ε) * Real.sin t := by
    have hpos : (0 : ℝ) < 1 + ε := by linarith
    have := mul_lt_mul_of_pos_left hmul hpos
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
  exact h1.le

def toC (p : Point) : ℂ := ⟨p 0, p 1⟩

lemma toC_sub (p q : Point) : toC (p - q) = toC p - toC q := by
  apply Complex.ext <;> simp [toC, PiLp.sub_apply]

lemma norm_toC (p : Point) : ‖toC p‖ = ‖p‖ := by
  have h1 : ‖toC p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [norm_sq_point, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [toC, sq]
  nlinarith [norm_nonneg (toC p), norm_nonneg p]

lemma dist_eq_norm_toC_sub (p q : Point) : dist p q = ‖toC p - toC q‖ := by
  rw [dist_eq_norm, ← norm_toC, toC_sub]

lemma re_mul_conj_toC (p q : Point) :
    (toC p * starRingEnd ℂ (toC q)).re = p 0 * q 0 + p 1 * q 1 := by
  simp [toC, Complex.mul_re]

lemma norm_sub_sq_eq_polar {z1 z2 : ℂ} (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) :
    ‖z1 - z2‖ ^ 2 = (‖z1‖ - ‖z2‖) ^ 2 +
      4 * ‖z1‖ * ‖z2‖ * Real.sin ((Complex.arg z1 - Complex.arg z2) / 2) ^ 2 := by
  have hre1 : z1.re = ‖z1‖ * Real.cos (Complex.arg z1) := by
    have h := Complex.cos_arg h1
    field_simp [norm_ne_zero_iff.mpr h1] at h ⊢
    linarith
  have him1 : z1.im = ‖z1‖ * Real.sin (Complex.arg z1) := by
    have h := Complex.sin_arg z1
    field_simp [norm_ne_zero_iff.mpr h1] at h ⊢
    linarith
  have hre2 : z2.re = ‖z2‖ * Real.cos (Complex.arg z2) := by
    have h := Complex.cos_arg h2
    field_simp [norm_ne_zero_iff.mpr h2] at h ⊢
    linarith
  have him2 : z2.im = ‖z2‖ * Real.sin (Complex.arg z2) := by
    have h := Complex.sin_arg z2
    field_simp [norm_ne_zero_iff.mpr h2] at h ⊢
    linarith
  have hnorm : ‖z1 - z2‖ ^ 2 = (z1.re - z2.re) ^ 2 + (z1.im - z2.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [hnorm, hre1, him1, hre2, him2]
  have hcs1 := Real.sin_sq_add_cos_sq (Complex.arg z1)
  have hcs2 := Real.sin_sq_add_cos_sq (Complex.arg z2)
  have hsub := Real.cos_sub (Complex.arg z1) (Complex.arg z2)
  have hhalf : Real.cos (Complex.arg z1 - Complex.arg z2) =
      1 - 2 * Real.sin ((Complex.arg z1 - Complex.arg z2) / 2) ^ 2 := by
    have h2 := Real.cos_two_mul ((Complex.arg z1 - Complex.arg z2) / 2)
    have h3 := Real.sin_sq_add_cos_sq ((Complex.arg z1 - Complex.arg z2) / 2)
    have h4 : 2 * ((Complex.arg z1 - Complex.arg z2) / 2) = Complex.arg z1 - Complex.arg z2 := by ring
    rw [h4] at h2
    linarith
  calc (‖z1‖ * Real.cos (Complex.arg z1) - ‖z2‖ * Real.cos (Complex.arg z2)) ^ 2 +
        (‖z1‖ * Real.sin (Complex.arg z1) - ‖z2‖ * Real.sin (Complex.arg z2)) ^ 2
      = ‖z1‖ ^ 2 * (Real.sin (Complex.arg z1) ^ 2 + Real.cos (Complex.arg z1) ^ 2) +
        ‖z2‖ ^ 2 * (Real.sin (Complex.arg z2) ^ 2 + Real.cos (Complex.arg z2) ^ 2) -
        2 * ‖z1‖ * ‖z2‖ * (Real.cos (Complex.arg z1) * Real.cos (Complex.arg z2) +
          Real.sin (Complex.arg z1) * Real.sin (Complex.arg z2)) := by ring
    _ = ‖z1‖ ^ 2 + ‖z2‖ ^ 2 - 2 * ‖z1‖ * ‖z2‖ * Real.cos (Complex.arg z1 - Complex.arg z2) := by
        rw [hcs1, hcs2, ← hsub]; ring
    _ = (‖z1‖ - ‖z2‖) ^ 2 +
        4 * ‖z1‖ * ‖z2‖ * Real.sin ((Complex.arg z1 - Complex.arg z2) / 2) ^ 2 := by
        rw [hhalf]; ring

lemma unit_circle_arg_eq_arccos {z : ℂ} (hz : ‖z‖ = 1) :
    |Complex.arg z| = Real.arccos z.re := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hre : z.re = Real.cos (Complex.arg z) := by
    have h := Complex.cos_arg hz0
    rw [hz, div_one] at h
    exact h.symm
  rw [hre, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z)]

lemma unit_circle_triangle {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |Complex.arg (u * starRingEnd ℂ w)| ≤
      |Complex.arg (u * starRingEnd ℂ v)| + |Complex.arg (v * starRingEnd ℂ w)| := by
  let α := Complex.arg (u * starRingEnd ℂ v)
  let β := Complex.arg (v * starRingEnd ℂ w)
  let γ := Complex.arg (u * starRingEnd ℂ w)
  have huv_norm : ‖u * starRingEnd ℂ v‖ = 1 := by simp [hu, hv]
  have hvw_norm : ‖v * starRingEnd ℂ w‖ = 1 := by simp [hv, hw]
  have huw_norm : ‖u * starRingEnd ℂ w‖ = 1 := by simp [hu, hw]
  have h1 : Complex.exp ((α : ℂ) * Complex.I) = u * starRingEnd ℂ v := by
    have h := Complex.norm_mul_exp_arg_mul_I (u * starRingEnd ℂ v)
    rw [huv_norm, Complex.ofReal_one, one_mul] at h
    exact h
  have h2 : Complex.exp ((β : ℂ) * Complex.I) = v * starRingEnd ℂ w := by
    have h := Complex.norm_mul_exp_arg_mul_I (v * starRingEnd ℂ w)
    rw [hvw_norm, Complex.ofReal_one, one_mul] at h
    exact h
  have h3 : Complex.exp ((γ : ℂ) * Complex.I) = u * starRingEnd ℂ w := by
    have h := Complex.norm_mul_exp_arg_mul_I (u * starRingEnd ℂ w)
    rw [huw_norm, Complex.ofReal_one, one_mul] at h
    exact h
  have hv_mul : starRingEnd ℂ v * v = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
    norm_num
  have hexp : Complex.exp (((α + β : ℝ) : ℂ) * Complex.I) = Complex.exp ((γ : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, h1, h2, h3]
    calc (u * starRingEnd ℂ v) * (v * starRingEnd ℂ w)
        = u * (starRingEnd ℂ v * v) * starRingEnd ℂ w := by ring
      _ = u * starRingEnd ℂ w := by rw [hv_mul, mul_one]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk_real : α + β = γ + (k : ℝ) * (2 * Real.pi) := by
    have hre := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at hre
    linarith
  have hγ_le : γ ≤ Real.pi := Complex.arg_le_pi _
  have hγ_gt : -Real.pi < γ := (Complex.arg_mem_Ioc _).1
  have hγ_abs : |γ| ≤ Real.pi := Complex.abs_arg_le_pi _
  change |γ| ≤ |α| + |β|
  rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
    have hsum : α + β ≤ -Real.pi := by nlinarith [Real.pi_pos]
    have habs : -α + -β ≤ |α| + |β| := add_le_add (neg_le_abs α) (neg_le_abs β)
    linarith
  · simp only [Int.cast_zero, zero_mul, add_zero] at hk_real
    rw [← hk_real]
    exact abs_add_le α β
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hkpos
    have hsum : Real.pi ≤ α + β := by nlinarith [Real.pi_pos]
    have habs : α + β ≤ |α| + |β| := add_le_add (le_abs_self α) (le_abs_self β)
    linarith

lemma radial_proj_one_lip {z1 z2 : ℂ} (h1 : 1 ≤ ‖z1‖) (h2 : 1 ≤ ‖z2‖) :
    ‖z1 / (‖z1‖ : ℂ) - z2 / (‖z2‖ : ℂ)‖ ≤ ‖z1 - z2‖ := by
  have hr1 : 0 < ‖z1‖ := lt_of_lt_of_le zero_lt_one h1
  have hr2 : 0 < ‖z2‖ := lt_of_lt_of_le zero_lt_one h2
  have hsq : ‖z1 / (‖z1‖ : ℂ) - z2 / (‖z2‖ : ℂ)‖ ^ 2 ≤ ‖z1 - z2‖ ^ 2 := by
    have hu1 : ‖z1 / (‖z1‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr1.le, div_self hr1.ne']
    have hu2 : ‖z2 / (‖z2‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr2.le, div_self hr2.ne']
    have harg1 : Complex.arg (z1 / (‖z1‖ : ℂ)) = Complex.arg z1 := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.arg_mul_real (inv_pos.mpr hr1)]
    have harg2 : Complex.arg (z2 / (‖z2‖ : ℂ)) = Complex.arg z2 := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.arg_mul_real (inv_pos.mpr hr2)]
    have hz1 : z1 ≠ 0 := norm_ne_zero_iff.mp hr1.ne'
    have hz2 : z2 ≠ 0 := norm_ne_zero_iff.mp hr2.ne'
    have hu1_ne : z1 / (‖z1‖ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [hu1]; norm_num)
    have hu2_ne : z2 / (‖z2‖ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [hu2]; norm_num)
    rw [norm_sub_sq_eq_polar hu1_ne hu2_ne, norm_sub_sq_eq_polar hz1 hz2, hu1, hu2, harg1, harg2]
    have hprod : 1 ≤ ‖z1‖ * ‖z2‖ := one_le_mul_of_one_le_of_one_le h1 h2
    have hsin2 : 0 ≤ Real.sin ((Complex.arg z1 - Complex.arg z2) / 2) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (‖z1‖ - ‖z2‖)]
  nlinarith [norm_nonneg (z1 / (‖z1‖ : ℂ) - z2 / (‖z2‖ : ℂ)), norm_nonneg (z1 - z2)]

lemma arc_lower_bound_outside_disk
    (c : Point) (u0 : ℂ) (hu0 : ‖u0‖ = 1) {f : ℝ → Point} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Set.Icc u v))
    (hout : ∀ t ∈ Set.Icc u v, 1 ≤ dist (f t) c) :
    ENNReal.ofReal
      (|Complex.arg ((toC (f v - c) / (‖toC (f v - c)‖ : ℂ)) * starRingEnd ℂ u0)| -
       |Complex.arg ((toC (f u - c) / (‖toC (f u - c)‖ : ℂ)) * starRingEnd ℂ u0)|) ≤
    eVariationOn f (Set.Icc u v) := by
  let S : Set Point := {x : Point | 1 ≤ dist x c}
  let rad : Point → ℂ := fun x => toC (x - c) / (‖toC (x - c)‖ : ℂ)
  let Φ : Point → ℝ := fun x => |Complex.arg (rad x * starRingEnd ℂ u0)|
  refine ofReal_sub_le_eVariationOn_of_loc_lip (S := S) (Φ := Φ) huv hcont hout ?_
  intro ε hε z _
  obtain ⟨η, hη_pos, hη_le, hη⟩ := exists_pos_id_le_mul_sin hε
  let r : ℝ := Real.sin η
  have hr_pos : 0 < r := Real.sin_pos_of_pos_of_lt_pi hη_pos (lt_of_le_of_lt hη_le (by linarith [Real.pi_pos]))
  refine ⟨r, hr_pos, fun x hx y hy hxz hyz => ?_⟩
  have hx_norm : 1 ≤ ‖toC (x - c)‖ := by rw [norm_toC, ← dist_eq_norm]; exact hx
  have hy_norm : 1 ≤ ‖toC (y - c)‖ := by rw [norm_toC, ← dist_eq_norm]; exact hy
  have hrx : ‖rad x‖ = 1 := by
    dsimp only [rad]
    have hpos : 0 < ‖toC (x - c)‖ := lt_of_lt_of_le zero_lt_one hx_norm
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  have hry : ‖rad y‖ = 1 := by
    dsimp only [rad]
    have hpos : 0 < ‖toC (y - c)‖ := lt_of_lt_of_le zero_lt_one hy_norm
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  have htri1 : Φ x - Φ y ≤ |Complex.arg (rad x * starRingEnd ℂ (rad y))| := by
    have h := unit_circle_triangle hrx hry hu0
    dsimp only [Φ]
    linarith
  have htri2 : Φ y - Φ x ≤ |Complex.arg (rad x * starRingEnd ℂ (rad y))| := by
    have h := unit_circle_triangle hry hrx hu0
    have hsym : |Complex.arg (rad y * starRingEnd ℂ (rad x))| =
        |Complex.arg (rad x * starRingEnd ℂ (rad y))| := by
      rw [unit_circle_arg_eq_arccos (by simp [hrx, hry]),
          unit_circle_arg_eq_arccos (by simp [hrx, hry])]
      congr 1
      have : (rad y * starRingEnd ℂ (rad x)) = starRingEnd ℂ (rad x * starRingEnd ℂ (rad y)) := by
        simp [mul_comm]
      rw [this, Complex.conj_re]
    dsimp only [Φ]
    linarith
  have hdiff_le : |Φ x - Φ y| ≤ |Complex.arg (rad x * starRingEnd ℂ (rad y))| :=
    abs_sub_le_iff.mpr ⟨htri1, htri2⟩
  let θ := |Complex.arg (rad x * starRingEnd ℂ (rad y))|
  have hθ_nonneg : 0 ≤ θ := abs_nonneg _
  have hθ_le_pi : θ ≤ Real.pi := Complex.abs_arg_le_pi _
  have hchord : ‖rad x - rad y‖ = 2 * Real.sin (θ / 2) := by
    have hre : (rad x * starRingEnd ℂ (rad y)).re = Real.cos θ := by
      have h1 := unit_circle_arg_eq_arccos (z := rad x * starRingEnd ℂ (rad y)) (by simp [hrx, hry])
      have hbd : -1 ≤ (rad x * starRingEnd ℂ (rad y)).re ∧ (rad x * starRingEnd ℂ (rad y)).re ≤ 1 := by
        have habs : |(rad x * starRingEnd ℂ (rad y)).re| ≤ ‖rad x * starRingEnd ℂ (rad y)‖ :=
          Complex.abs_re_le_norm _
        rw [norm_mul, hrx, Complex.norm_conj, hry, mul_one] at habs
        exact abs_le.mp habs
      rw [show θ = Real.arccos (rad x * starRingEnd ℂ (rad y)).re from h1]
      exact (Real.cos_arccos hbd.1 hbd.2).symm
    have hsq : ‖rad x - rad y‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      have hn : ‖rad x - rad y‖ ^ 2 =
          ‖rad x‖ ^ 2 + ‖rad y‖ ^ 2 - 2 * (rad x * starRingEnd ℂ (rad y)).re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [hn, hrx, hry, hre]
      have h2 := Real.cos_two_mul (θ / 2)
      have h3 := Real.sin_sq_add_cos_sq (θ / 2)
      have h4 : 2 * (θ / 2) = θ := by ring
      rw [h4] at h2
      linarith
    have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    nlinarith [norm_nonneg (rad x - rad y)]
  have hrad_le_dist : ‖rad x - rad y‖ ≤ dist x y := by
    have h2 : toC (x - c) - toC (y - c) = toC (x - y) := by
      rw [← toC_sub]; congr 1; abel
    calc ‖rad x - rad y‖
        ≤ ‖toC (x - c) - toC (y - c)‖ := radial_proj_one_lip hx_norm hy_norm
      _ = dist x y := by rw [h2, norm_toC, ← dist_eq_norm]
  have hdist_lt : dist x y < 2 * r := by
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ = dist x z + dist y z := by rw [dist_comm z y]
      _ < r + r := add_lt_add hxz hyz
      _ = 2 * r := by ring
  have hsin_lt : Real.sin (θ / 2) < Real.sin η := by
    have : 2 * Real.sin (θ / 2) < 2 * Real.sin η := by
      calc 2 * Real.sin (θ / 2) = ‖rad x - rad y‖ := hchord.symm
        _ ≤ dist x y := hrad_le_dist
        _ < 2 * r := hdist_lt
    linarith
  have hhalf_le : θ / 2 ≤ η := by
    by_contra hgt
    push Not at hgt
    have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hgt.le
    linarith
  have hθ_bound : θ ≤ (1 + ε) * ‖rad x - rad y‖ := by
    have h1 := hη (θ / 2) ⟨by linarith, hhalf_le⟩
    rw [hchord]
    linarith
  calc |Φ x - Φ y| ≤ θ := hdiff_le
    _ ≤ (1 + ε) * ‖rad x - rad y‖ := hθ_bound
    _ ≤ (1 + ε) * dist x y := mul_le_mul_of_nonneg_left hrad_le_dist (by linarith)

/-! ### Section 4: Rotated slit plane and smooth Eikonal involute potential -/

def rotW : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

def rotC (p : Point) : ℂ := toC p * rotW

lemma rotW_eq_exp : rotW = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]; rfl
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]; rfl

lemma norm_rotW : ‖rotW‖ = 1 := by
  rw [rotW_eq_exp]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 3)

lemma norm_rotC (p : Point) : ‖rotC p‖ = ‖p‖ := by
  rw [rotC, norm_mul, norm_toC, norm_rotW, mul_one]

lemma dist_eq_norm_rotC_sub (p q : Point) : dist p q = ‖rotC p - rotC q‖ := by
  rw [rotC, rotC, ← sub_mul, norm_mul, norm_rotW, mul_one, ← dist_eq_norm_toC_sub]

lemma continuous_rotC : Continuous rotC := by
  have h0 : Continuous (fun p : Point => p 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have h1 : Continuous (fun p : Point => p 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have htoC_eq : toC = fun p : Point => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [toC]
  have htoC : Continuous toC := by
    rw [htoC_eq]
    exact (Complex.continuous_ofReal.comp h0).add
      ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  exact htoC.mul continuous_const

def psi (r : ℝ) : ℝ := Real.sqrt (r ^ 2 - 1) - Real.arccos (1 / r)

lemma hasDerivAt_psi {r : ℝ} (hr : 1 < r) :
    HasDerivAt psi (Real.sqrt (r ^ 2 - 1) / r) r := by
  have hr_pos : 0 < r := by linarith
  have hsq_pos : 0 < r ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (r ^ 2 - 1) := Real.sqrt_pos.mpr hsq_pos
  have h1 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - 1))
      ((2 * r) / (2 * Real.sqrt (r ^ 2 - 1))) r := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hd : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * r) r :=
      (hpow.sub (hasDerivAt_const r (1 : ℝ))).congr_deriv (by ring)
    exact hd.sqrt hsq_pos.ne'
  have hinv_ne1 : (1 / r : ℝ) ≠ 1 := by
    intro h; have := (div_eq_one_iff_eq hr_pos.ne').mp h; linarith
  have hinv_nem1 : (1 / r : ℝ) ≠ -1 := by
    have : 0 < 1 / r := one_div_pos.mpr hr_pos; linarith
  have h2 : HasDerivAt (fun x : ℝ => Real.arccos (1 / x))
      (-(1 / Real.sqrt (1 - (1 / r) ^ 2)) * (-1 / r ^ 2)) r := by
    have hrec : HasDerivAt (fun x : ℝ => 1 / x) (-1 / r ^ 2) r := by
      simpa [one_div, neg_div] using hasDerivAt_inv hr_pos.ne'
    exact (Real.hasDerivAt_arccos hinv_nem1 hinv_ne1).comp r hrec
  have hrad : Real.sqrt (1 - (1 / r) ^ 2) = Real.sqrt (r ^ 2 - 1) / r := by
    have heq : 1 - (1 / r) ^ 2 = (r ^ 2 - 1) / r ^ 2 := by
      field_simp [hr_pos.ne']
    rw [heq, Real.sqrt_div hsq_pos.le, Real.sqrt_sq hr_pos.le]
  refine (h1.sub h2).congr_deriv ?_
  rw [hrad]
  have hsq_eq : Real.sqrt (r ^ 2 - 1) * Real.sqrt (r ^ 2 - 1) = r ^ 2 - 1 :=
    Real.mul_self_sqrt hsq_pos.le
  field_simp [hr_pos.ne', hsqrt_pos.ne']
  nlinarith

lemma abs_psi_sub_le {r1 r2 : ℝ} (h1 : 1 ≤ r1) (h2 : 1 ≤ r2) :
    |psi r1 - psi r2| ≤ (Real.sqrt ((max r1 r2) ^ 2 - 1) / max r1 r2) * |r1 - r2| := by
  wlog hle : r1 ≤ r2 generalizing r1 r2
  · have h := this h2 h1 (le_of_not_ge hle)
    rwa [abs_sub_comm, max_comm, abs_sub_comm r2 r1] at h
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hcont : ContinuousOn psi (Set.Icc r1 r2) := by
    unfold psi
    refine (Continuous.continuousOn (Real.continuous_sqrt.comp (by fun_prop))).sub ?_
    refine Real.continuous_arccos.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    exact continuousOn_const.div continuousOn_id (fun x hx => by linarith [hx.1])
  have hdiff : ∀ x ∈ Set.Ioo r1 r2, HasDerivAt psi (Real.sqrt (x ^ 2 - 1) / x) x :=
    fun x hx => hasDerivAt_psi (lt_of_le_of_lt h1 hx.1)
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope psi (fun x => Real.sqrt (x ^ 2 - 1) / x)
    hlt hcont hdiff
  have hξ_gt1 : 1 < ξ := lt_of_le_of_lt h1 hξ_mem.1
  have hr2_pos : 0 < r2 := by linarith
  have hξ_pos : 0 < ξ := by linarith
  have hderiv_nonneg : 0 ≤ Real.sqrt (ξ ^ 2 - 1) / ξ := by positivity
  have hderiv_le : Real.sqrt (ξ ^ 2 - 1) / ξ ≤ Real.sqrt (r2 ^ 2 - 1) / r2 := by
    have hsq : (Real.sqrt (ξ ^ 2 - 1) / ξ) ^ 2 ≤ (Real.sqrt (r2 ^ 2 - 1) / r2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
      rw [div_le_div_iff₀ (sq_pos_of_pos hξ_pos) (sq_pos_of_pos hr2_pos)]
      have hξr2 : ξ ^ 2 ≤ r2 ^ 2 := by nlinarith [hξ_mem.2]
      nlinarith
    have hnn : 0 ≤ Real.sqrt (r2 ^ 2 - 1) / r2 := by positivity
    nlinarith
  have hdiff_eq : psi r2 - psi r1 = (Real.sqrt (ξ ^ 2 - 1) / ξ) * (r2 - r1) := by
    rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  rw [max_eq_right hle, abs_sub_comm, abs_sub_comm r1 r2,
      abs_of_nonneg (by rw [hdiff_eq]; exact mul_nonneg hderiv_nonneg (by linarith)),
      abs_of_pos (sub_pos.mpr hlt), hdiff_eq]
  exact mul_le_mul_of_nonneg_right hderiv_le (by linarith)

def SlitFree : Set Point := {x : Point | 1 ≤ ‖x‖ ∧ rotC x ∈ Complex.slitPlane}

def PhiEik (x : Point) : ℝ := Complex.arg (rotC x) + psi ‖x‖

lemma eikonal_lower_bound_slit
    {f : ℝ → Point} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Set.Icc u v))
    (hS : ∀ t ∈ Set.Icc u v, f t ∈ SlitFree) :
    ENNReal.ofReal (PhiEik (f v) - PhiEik (f u)) ≤ eVariationOn f (Set.Icc u v) := by
  refine ofReal_sub_le_eVariationOn_of_loc_lip (S := SlitFree) (Φ := PhiEik) huv hcont hS ?_
  intro ε hε z hz
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨η, hη_pos, hη_le, hη⟩ := exists_pos_id_le_mul_sin hε2
  -- Radius control around rz = ‖z‖ >= 1
  let rz : ℝ := ‖z‖
  have hrz1 : 1 ≤ rz := hz.1
  have hrz_pos : 0 < rz := lt_of_lt_of_le zero_lt_one hrz1
  let Q : ℝ → ℝ := fun ρ => 1 - 1 / (rz + ρ) ^ 2 + (1 + ε / 2) ^ 2 / (rz - ρ) ^ 2
  have hQ0 : Q 0 < (1 + ε) ^ 2 := by
    dsimp only [Q]
    simp only [add_zero, sub_zero]
    have hrz_sq : 1 ≤ rz ^ 2 := by nlinarith
    have hnum : 0 ≤ (1 + ε / 2) ^ 2 - 1 := by nlinarith
    have hdiv : ((1 + ε / 2) ^ 2 - 1) / rz ^ 2 ≤ (1 + ε / 2) ^ 2 - 1 :=
      div_le_self hnum hrz_sq
    have heq : 1 - 1 / rz ^ 2 + (1 + ε / 2) ^ 2 / rz ^ 2 = 1 + ((1 + ε / 2) ^ 2 - 1) / rz ^ 2 := by
      ring
    rw [heq]
    nlinarith
  have hQ_cont : ContinuousAt Q 0 := by
    have hne : (rz + 0) ^ 2 ≠ 0 := by simp [hrz_pos.ne']
    have hne' : (rz - 0) ^ 2 ≠ 0 := by simp [hrz_pos.ne']
    exact (continuousAt_const.sub (continuousAt_const.div
      ((continuousAt_const.add continuousAt_id).pow 2) hne)).add
      (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2) hne')
  have hevQ := hQ_cont.eventually (Iio_mem_nhds hQ0)
  rw [Metric.eventually_nhds_iff] at hevQ
  obtain ⟨ρ1, hρ1_pos, hρ1⟩ := hevQ
  let ρ : ℝ := min (ρ1 / 2) (rz / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hρ1_pos) (half_pos hrz_pos)
  have hρ_lt_rz : ρ < rz := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrz_pos)
  have hQρ : Q ρ < (1 + ε) ^ 2 := by
    apply hρ1
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ1_pos)
  -- Continuity of arg ∘ rotC at z
  have harg_cont : ContinuousAt (fun x : Point => Complex.arg (rotC x)) z :=
    (Complex.continuousAt_arg hz.2).comp continuous_rotC.continuousAt
  rw [Metric.continuousAt_iff] at harg_cont
  obtain ⟨r_arg, hr_arg_pos, hr_arg⟩ := harg_cont η hη_pos
  refine ⟨min ρ r_arg, lt_min hρ_pos hr_arg_pos, fun x hx y hy hxz hyz => ?_⟩
  have hxz_ρ : dist x z < ρ := lt_of_lt_of_le hxz (min_le_left _ _)
  have hyz_ρ : dist y z < ρ := lt_of_lt_of_le hyz (min_le_left _ _)
  have hxz_arg : dist x z < r_arg := lt_of_lt_of_le hxz (min_le_right _ _)
  have hyz_arg : dist y z < r_arg := lt_of_lt_of_le hyz (min_le_right _ _)
  have hx_lo : rz - ρ ≤ ‖x‖ := by
    have h := abs_norm_sub_norm_le x z
    rw [← dist_eq_norm] at h
    linarith [(abs_le.mp h).1]
  have hx_hi : ‖x‖ ≤ rz + ρ := by
    have h := abs_norm_sub_norm_le x z
    rw [← dist_eq_norm] at h
    linarith [(abs_le.mp h).2]
  have hy_lo : rz - ρ ≤ ‖y‖ := by
    have h := abs_norm_sub_norm_le y z
    rw [← dist_eq_norm] at h
    linarith [(abs_le.mp h).1]
  have hy_hi : ‖y‖ ≤ rz + ρ := by
    have h := abs_norm_sub_norm_le y z
    rw [← dist_eq_norm] at h
    linarith [(abs_le.mp h).2]
  have hdθ_le : |Complex.arg (rotC x) - Complex.arg (rotC y)| / 2 ≤ η := by
    have hx_a : |Complex.arg (rotC x) - Complex.arg (rotC z)| < η := by
      simpa [Real.dist_eq] using hr_arg hxz_arg
    have hy_a : |Complex.arg (rotC y) - Complex.arg (rotC z)| < η := by
      simpa [Real.dist_eq] using hr_arg hyz_arg
    have htri : |Complex.arg (rotC x) - Complex.arg (rotC y)| ≤
        |Complex.arg (rotC x) - Complex.arg (rotC z)| + |Complex.arg (rotC z) - Complex.arg (rotC y)| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (Complex.arg (rotC z))] at htri
    linarith
  have hdθ_sin : |Complex.arg (rotC x) - Complex.arg (rotC y)| ≤
      2 * (1 + ε / 2) * |Real.sin ((Complex.arg (rotC x) - Complex.arg (rotC y)) / 2)| := by
    let t := |Complex.arg (rotC x) - Complex.arg (rotC y)| / 2
    have ht_mem : t ∈ Set.Icc (0 : ℝ) η := ⟨by positivity, hdθ_le⟩
    have h1 := hη t ht_mem
    have hsin_eq : Real.sin t = |Real.sin ((Complex.arg (rotC x) - Complex.arg (rotC y)) / 2)| := by
      have hsub : |(Complex.arg (rotC x) - Complex.arg (rotC y)) / 2| = t := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [← hsub]
      have habs_le : |(Complex.arg (rotC x) - Complex.arg (rotC y)) / 2| ≤ Real.pi := by
        rw [hsub]
        calc t ≤ η := hdθ_le
          _ ≤ Real.pi / 2 := hη_le
          _ ≤ Real.pi := by linarith [Real.pi_pos]
      rcases le_or_gt 0 ((Complex.arg (rotC x) - Complex.arg (rotC y)) / 2) with hnn | hng
      · rw [abs_of_nonneg hnn] at habs_le ⊢
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn habs_le)]
      · rw [abs_of_neg hng] at habs_le ⊢
        have hpos : 0 ≤ -((Complex.arg (rotC x) - Complex.arg (rotC y)) / 2) := by linarith
        have hsn : 0 ≤ Real.sin (-((Complex.arg (rotC x) - Complex.arg (rotC y)) / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hpos habs_le
        rw [Real.sin_neg] at hsn ⊢
        rw [abs_of_nonpos (by linarith)]
    rw [hsin_eq] at h1
    dsimp only [t] at h1
    linarith
  have hpsi_bd : |psi ‖x‖ - psi ‖y‖| ≤
      (Real.sqrt ((max ‖x‖ ‖y‖) ^ 2 - 1) / max ‖x‖ ‖y‖) * |‖x‖ - ‖y‖| :=
    abs_psi_sub_le hx.1 hy.1
  let A : ℝ := Real.sqrt ((max ‖x‖ ‖y‖) ^ 2 - 1) / max ‖x‖ ‖y‖
  let u1 : ℝ := |‖x‖ - ‖y‖|
  let v1 : ℝ := 2 * Real.sqrt (‖x‖ * ‖y‖) * |Real.sin ((Complex.arg (rotC x) - Complex.arg (rotC y)) / 2)|
  let B : ℝ := (1 + ε / 2) / Real.sqrt (‖x‖ * ‖y‖)
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx.1
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one hy.1
  have hxy_pos : 0 < ‖x‖ * ‖y‖ := mul_pos hx_pos hy_pos
  have hsqrt_xy_pos : 0 < Real.sqrt (‖x‖ * ‖y‖) := Real.sqrt_pos.mpr hxy_pos
  have hPhi_le : |PhiEik x - PhiEik y| ≤ A * u1 + B * v1 := by
    have htri : |PhiEik x - PhiEik y| ≤
        |Complex.arg (rotC x) - Complex.arg (rotC y)| + |psi ‖x‖ - psi ‖y‖| := by
      have : PhiEik x - PhiEik y =
          (Complex.arg (rotC x) - Complex.arg (rotC y)) + (psi ‖x‖ - psi ‖y‖) := by
        unfold PhiEik; ring
      rw [this]
      exact abs_add_le _ _
    have hBv : B * v1 =
        2 * (1 + ε / 2) * |Real.sin ((Complex.arg (rotC x) - Complex.arg (rotC y)) / 2)| := by
      dsimp only [B, v1]
      field_simp [hsqrt_xy_pos.ne']
    linarith
  have hcs : (A * u1 + B * v1) ^ 2 ≤ (A ^ 2 + B ^ 2) * (u1 ^ 2 + v1 ^ 2) := by
    have hnonneg : 0 ≤ (A * v1 - B * u1) ^ 2 := sq_nonneg _
    have hid : (A ^ 2 + B ^ 2) * (u1 ^ 2 + v1 ^ 2) - (A * u1 + B * v1) ^ 2 = (A * v1 - B * u1) ^ 2 := by
      ring
    linarith
  have huv_eq : u1 ^ 2 + v1 ^ 2 = dist x y ^ 2 := by
    rw [dist_eq_norm_rotC_sub]
    have hzx : rotC x ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_rotC]; exact hx_pos.ne')
    have hzy : rotC y ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_rotC]; exact hy_pos.ne')
    rw [norm_sub_sq_eq_polar hzx hzy, norm_rotC, norm_rotC]
    dsimp only [u1, v1]
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hxy_pos.le, sq_abs]
    ring
  have hAB_le : A ^ 2 + B ^ 2 ≤ (1 + ε) ^ 2 := by
    have hrmax_ge1 : 1 ≤ max ‖x‖ ‖y‖ := le_max_of_le_left hx.1
    have hrmax_pos : 0 < max ‖x‖ ‖y‖ := lt_of_lt_of_le zero_lt_one hrmax_ge1
    have hrmax_le : max ‖x‖ ‖y‖ ≤ rz + ρ := max_le hx_hi hy_hi
    have hA2 : A ^ 2 = 1 - 1 / (max ‖x‖ ‖y‖) ^ 2 := by
      dsimp only [A]
      rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr (one_le_pow₀ hrmax_ge1))]
      field_simp [hrmax_pos.ne']
    have hA2_le : A ^ 2 ≤ 1 - 1 / (rz + ρ) ^ 2 := by
      rw [hA2]
      have hsq : (max ‖x‖ ‖y‖) ^ 2 ≤ (rz + ρ) ^ 2 := pow_le_pow_left₀ hrmax_pos.le hrmax_le 2
      have hdiv : 1 / (rz + ρ) ^ 2 ≤ 1 / (max ‖x‖ ‖y‖) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hrmax_pos) hsq
      exact sub_le_sub_left hdiv 1
    have hB2 : B ^ 2 = (1 + ε / 2) ^ 2 / (‖x‖ * ‖y‖) := by
      dsimp only [B]
      rw [div_pow, Real.sq_sqrt hxy_pos.le]
    have hrzρ_pos : 0 < rz - ρ := sub_pos.mpr hρ_lt_rz
    have hB2_le : B ^ 2 ≤ (1 + ε / 2) ^ 2 / (rz - ρ) ^ 2 := by
      rw [hB2]
      have hmul : (rz - ρ) ^ 2 ≤ ‖x‖ * ‖y‖ := by
        rw [sq]
        exact mul_le_mul hx_lo hy_lo hrzρ_pos.le hx_pos.le
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hrzρ_pos) hmul
    calc A ^ 2 + B ^ 2 ≤ 1 - 1 / (rz + ρ) ^ 2 + (1 + ε / 2) ^ 2 / (rz - ρ) ^ 2 :=
          add_le_add hA2_le hB2_le
      _ = Q ρ := rfl
      _ ≤ (1 + ε) ^ 2 := hQρ.le
  have hsq_final : |PhiEik x - PhiEik y| ^ 2 ≤ ((1 + ε) * dist x y) ^ 2 := by
    calc |PhiEik x - PhiEik y| ^ 2
        ≤ (A * u1 + B * v1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hPhi_le 2
      _ ≤ (A ^ 2 + B ^ 2) * (u1 ^ 2 + v1 ^ 2) := hcs
      _ = (A ^ 2 + B ^ 2) * dist x y ^ 2 := by rw [huv_eq]
      _ ≤ (1 + ε) ^ 2 * dist x y ^ 2 := mul_le_mul_of_nonneg_right hAB_le (sq_nonneg _)
      _ = ((1 + ε) * dist x y) ^ 2 := by ring
  have hrt := Real.sqrt_le_sqrt hsq_final
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (mul_nonneg (by linarith) dist_nonneg)] at hrt

/-! ### Section 5: Exact evaluation of potentials at aPt, bPt, pNW -/

lemma norm_aPt : ‖aPt‖ = 1 := by
  have hsq : ‖aPt‖ ^ 2 = 1 := by
    rw [norm_sq_point]
    simp only [aPt, point_zero, point_one, neg_sq]
    exact Real.sin_sq_add_cos_sq delta
  nlinarith [norm_nonneg aPt]

lemma norm_pNW : ‖pNW‖ = 1 := by
  have hsq : ‖pNW‖ ^ 2 = 1 := by
    rw [norm_sq_point]
    simp only [pNW, point_zero, point_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg pNW]

lemma norm_bPt_sq : ‖bPt‖ ^ 2 = 5 - 2 * Real.sqrt 3 := by
  rw [norm_sq_point]
  simp only [bPt, point_zero, point_one]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma sqrt_norm_bPt_sq_sub_one : Real.sqrt (‖bPt‖ ^ 2 - 1) = Real.sqrt 3 - 1 := by
  rw [norm_bPt_sq]
  have hsq : (Real.sqrt 3 - 1) ^ 2 = 5 - 2 * Real.sqrt 3 - 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hpos : 0 ≤ Real.sqrt 3 - 1 := by linarith [sqrt3_gt]
  rw [← hsq, Real.sqrt_sq hpos]

lemma dist_pNE_bPt : dist pNE bPt = Real.sqrt 3 - 1 := by
  have hsq : dist pNE bPt ^ 2 = (Real.sqrt 3 - 1) ^ 2 := by
    rw [dist_sq_point]
    simp only [pNE, bPt, point_zero, point_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hpos : 0 ≤ Real.sqrt 3 - 1 := by linarith [sqrt3_gt]
  nlinarith [dist_nonneg (x := pNE) (y := bPt)]

lemma rotC_aPt : rotC aPt = Complex.exp (((-Real.pi / 6 + delta : ℝ) : ℂ) * Complex.I) := by
  have h1 : toC aPt = Complex.exp (((-Real.pi / 2 + delta : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [toC, aPt, point_zero, Complex.exp_ofReal_mul_I_re]
      rw [show -Real.pi / 2 + delta = delta - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    · simp only [toC, aPt, point_one, Complex.exp_ofReal_mul_I_im]
      rw [show -Real.pi / 2 + delta = delta - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
  rw [rotC, h1, rotW_eq_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma arg_rotC_aPt : Complex.arg (rotC aPt) = -Real.pi / 6 + delta := by
  rw [rotC_aPt, Complex.exp_mul_I]
  have hmem : -Real.pi / 6 + delta ∈ Set.Ioc (-Real.pi) Real.pi := by
    unfold delta
    constructor <;> linarith [Real.pi_gt_d4, Real.pi_lt_d4]
  simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.arg_cos_add_sin_mul_I hmem

lemma PhiEik_aPt : PhiEik aPt = -Real.pi / 6 + delta := by
  unfold PhiEik psi
  rw [arg_rotC_aPt, norm_aPt]
  simp [Real.arccos_one]

lemma rotC_bPt_eq :
    rotC bPt = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
      (1 + ((Real.sqrt 3 - 1 : ℝ) : ℂ) * Complex.I) := by
  have hexp : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
    apply Complex.ext
    · simp only [Complex.exp_ofReal_mul_I_re]
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    · simp only [Complex.exp_ofReal_mul_I_im]
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [rotC, hexp]
  apply Complex.ext
  · simp only [toC, bPt, rotW, point_zero, point_one, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.one_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp only [toC, bPt, rotW, point_zero, point_one, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.one_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma arg_rotC_bPt : Complex.arg (rotC bPt) = 2 * Real.pi / 3 + Real.arccos (1 / ‖bPt‖) := by
  let α := Real.arccos (1 / ‖bPt‖)
  have hb_ge1 : 1 ≤ ‖bPt‖ := by
    have hsq : 1 ≤ ‖bPt‖ ^ 2 := by rw [norm_bPt_sq]; linarith [sqrt3_lt]
    nlinarith [norm_nonneg bPt]
  have hb_pos : 0 < ‖bPt‖ := lt_of_lt_of_le zero_lt_one hb_ge1
  have hcosα : Real.cos α = 1 / ‖bPt‖ :=
    Real.cos_arccos (by have : 0 ≤ 1 / ‖bPt‖ := div_nonneg zero_le_one hb_pos.le; linarith)
      ((div_le_one hb_pos).mpr hb_ge1)
  have hsinα : Real.sin α = (Real.sqrt 3 - 1) / ‖bPt‖ := by
    have h1 : Real.sin α = Real.sqrt (1 - (1 / ‖bPt‖) ^ 2) := Real.sin_arccos (1 / ‖bPt‖)
    rw [h1]
    have heq : 1 - (1 / ‖bPt‖) ^ 2 = (‖bPt‖ ^ 2 - 1) / ‖bPt‖ ^ 2 := by
      field_simp [hb_pos.ne']
    rw [heq, Real.sqrt_div (by nlinarith), Real.sqrt_sq hb_pos.le, sqrt_norm_bPt_sq_sub_one]
  have h1i : (1 + ((Real.sqrt 3 - 1 : ℝ) : ℂ) * Complex.I) =
      (‖bPt‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, hcosα, mul_zero, zero_mul, sub_zero, add_zero]
      field_simp [hb_pos.ne']
    · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, hsinα, mul_one, mul_zero, zero_mul, zero_add, add_zero]
      field_simp [hb_pos.ne']
  have hrot : rotC bPt = (‖bPt‖ : ℂ) *
      (Complex.cos ((2 * Real.pi / 3 + α : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi / 3 + α : ℝ) : ℂ) * Complex.I) := by
    rw [rotC_bPt_eq, h1i]
    have hexp_eq : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
        ((‖bPt‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) =
        (‖bPt‖ : ℂ) * Complex.exp (((2 * Real.pi / 3 + α : ℝ) : ℂ) * Complex.I) := by
      rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hexp_eq, Complex.exp_mul_I]
  have hα_lt : α < Real.pi / 3 := by
    have hcos_gt : Real.cos (Real.pi / 3) < 1 / ‖bPt‖ := by
      rw [Real.cos_pi_div_three, lt_div_iff₀ hb_pos]
      have hsq : ‖bPt‖ ^ 2 < 4 := by rw [norm_bPt_sq]; linarith [sqrt3_gt]
      nlinarith
    have h1 := Real.arccos_lt_arccos (by linarith [Real.cos_pi_div_three]) hcos_gt
      ((div_le_one hb_pos).mpr hb_ge1)
    rwa [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
  have hmem : 2 * Real.pi / 3 + α ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hα_nn : 0 ≤ α := Real.arccos_nonneg _
    constructor <;> linarith [Real.pi_pos]
  rw [hrot]
  exact Complex.arg_mul_cos_add_sin_mul_I hb_pos hmem

lemma PhiEik_bPt : PhiEik bPt = 2 * Real.pi / 3 + (Real.sqrt 3 - 1) := by
  unfold PhiEik psi
  rw [arg_rotC_bPt, sqrt_norm_bPt_sq_sub_one]
  ring

lemma PhiEik_bPt_sub_aPt : PhiEik bPt - PhiEik aPt = LRight := by
  rw [PhiEik_bPt, PhiEik_aPt]
  unfold LRight
  ring

lemma arg_aPt_to_pNW :
    |Complex.arg ((toC (pNW - center 0 0) / (‖toC (pNW - center 0 0)‖ : ℂ)) *
      starRingEnd ℂ (toC aPt))| = 5 * Real.pi / 6 + delta := by
  have hc0 : center 0 0 = point 0 0 := by simp [center]
  have hsub : pNW - center 0 0 = pNW := by
    apply point_ext <;> simp [hc0, pNW, point, PiLp.sub_apply]
  rw [hsub, norm_toC, norm_pNW, Complex.ofReal_one, div_one]
  rw [unit_circle_arg_eq_arccos (by simp [norm_toC, norm_pNW, norm_aPt])]
  rw [re_mul_conj_toC]
  have hdot : pNW 0 * aPt 0 + pNW 1 * aPt 1 = Real.cos (5 * Real.pi / 6 + delta) := by
    simp only [pNW, aPt, point_zero, point_one]
    rw [Real.cos_add]
    have hc : Real.cos (5 * Real.pi / 6) = -Real.sqrt 3 / 2 := by
      rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
      ring
    have hs : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
      rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
    rw [hc, hs]
    ring
  rw [hdot, Real.arccos_cos]
  · unfold delta; linarith [Real.pi_pos]
  · unfold delta; linarith [Real.pi_gt_d4]

lemma arg_pNW_to_bPt :
    |Complex.arg ((toC (bPt - center (-1) 1) / (‖toC (bPt - center (-1) 1)‖ : ℂ)) *
      starRingEnd ℂ (toC (pNW - center (-1) 1)))| = Real.pi / 6 := by
  have hc1 : center (-1) 1 = point (-1) (Real.sqrt 3) := by
    apply point_ext
    · simp [center, point]; ring
    · simp [center, point]
  have hb1 : bPt - center (-1) 1 = point (Real.sqrt 3 / 2) (-1 / 2) := by
    apply point_ext
    · simp [hc1, bPt, point, PiLp.sub_apply]
    · simp [hc1, bPt, point, PiLp.sub_apply]; ring
  have hp1 : pNW - center (-1) 1 = point (1 / 2) (-Real.sqrt 3 / 2) := by
    apply point_ext
    · simp [hc1, pNW, point, PiLp.sub_apply]; ring
    · simp [hc1, pNW, point, PiLp.sub_apply]; ring
  have hnb1 : ‖toC (bPt - center (-1) 1)‖ = 1 := by
    rw [norm_toC, hb1]
    have hsq : ‖point (Real.sqrt 3 / 2) (-1 / 2)‖ ^ 2 = 1 := by
      rw [norm_sq_point]; simp only [point_zero, point_one]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [norm_nonneg (point (Real.sqrt 3 / 2) (-1 / 2))]
  have hnp1 : ‖toC (pNW - center (-1) 1)‖ = 1 := by
    rw [norm_toC, hp1]
    have hsq : ‖point (1 / 2) (-Real.sqrt 3 / 2)‖ ^ 2 = 1 := by
      rw [norm_sq_point]; simp only [point_zero, point_one]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [norm_nonneg (point (1 / 2) (-Real.sqrt 3 / 2))]
  rw [hnb1, Complex.ofReal_one, div_one]
  rw [unit_circle_arg_eq_arccos (by simp [hnb1, hnp1])]
  rw [re_mul_conj_toC, hb1, hp1]
  simp only [point_zero, point_one]
  have hdot : Real.sqrt 3 / 2 * (1 / 2) + -1 / 2 * (-Real.sqrt 3 / 2) = Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]; ring
  rw [hdot, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-! ### Section 6: Global lower bound for ANY AllowedPath aPt bPt g -/

lemma not_slitPlane_imp_eq_pNW_or_ge_three {x : Point} (hfree : Free x)
    (hns : rotC x ∉ Complex.slitPlane) :
    x = pNW ∨ 3 ≤ ‖x‖ := by
  have hx1 : 1 ≤ ‖x‖ := by
    have h := hfree 0 0
    have hc0 : center 0 0 = 0 := by
      apply point_ext <;> simp [center, point]
    rwa [hc0, dist_zero_right] at h
  have hre_le : (rotC x).re ≤ 0 ∧ (rotC x).im = 0 := by
    rw [Complex.mem_slitPlane_iff] at hns
    push Not at hns
    exact hns
  have hrot_eq : rotC x = (-(‖x‖) : ℂ) := by
    have hnorm : ‖rotC x‖ = ‖x‖ := norm_rotC x
    have habs : |(rotC x).re| = ‖x‖ := by
      rw [← hnorm, Complex.norm_def, Complex.normSq_apply, hre_le.2, mul_zero, add_zero, ← sq,
        Real.sqrt_sq_eq_abs]
    have hre_eq : (rotC x).re = -‖x‖ := by
      rw [abs_of_nonpos hre_le.1] at habs
      linarith
    apply Complex.ext
    · simp [hre_eq]
    · simp [hre_le.2]
  have hmulW : rotW * starRingEnd ℂ rotW = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rotW]
    norm_num
  have htoC : toC x = (-(‖x‖) : ℂ) * starRingEnd ℂ rotW := by
    calc toC x = toC x * (rotW * starRingEnd ℂ rotW) := by rw [hmulW, mul_one]
      _ = rotC x * starRingEnd ℂ rotW := by rw [← mul_assoc]; rfl
      _ = (-(‖x‖) : ℂ) * starRingEnd ℂ rotW := by rw [hrot_eq]
  have hx0 : x 0 = -‖x‖ / 2 := by
    have h := congrArg Complex.re htoC
    simp [toC, rotW, Complex.mul_re] at h
    linarith
  have hx1_coord : x 1 = ‖x‖ * Real.sqrt 3 / 2 := by
    have h := congrArg Complex.im htoC
    simp [toC, rotW, Complex.mul_im] at h
    linarith
  have hd1 : 1 ≤ dist x (center (-1) 1) := hfree (-1) 1
  have hc1 : center (-1) 1 = point (-1) (Real.sqrt 3) := by
    apply point_ext
    · simp [center, point]; ring
    · simp [center, point]
  have hd1_sq : dist x (center (-1) 1) ^ 2 = (‖x‖ - 2) ^ 2 := by
    rw [dist_sq_point, hc1, hx0, hx1_coord]
    simp only [point_zero, point_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsq_ge : 1 ≤ (‖x‖ - 2) ^ 2 := by
    rw [← hd1_sq]
    nlinarith
  have hcases : ‖x‖ ≤ 1 ∨ 3 ≤ ‖x‖ := by
    by_contra h
    push Not at h
    nlinarith
  rcases hcases with hle1 | hge3
  · left
    have heq1 : ‖x‖ = 1 := le_antisymm hle1 hx1
    apply point_ext
    · rw [hx0, heq1]; simp [pNW, point]
    · rw [hx1_coord, heq1]; simp [pNW, point]
  · right; exact hge3

lemma pathLength_gt_LRight_of_hits_slit {g : ℝ → Point} (hg : AllowedPath aPt bPt g)
    {t0 : ℝ} (ht0 : t0 ∈ interval) (hns : rotC (g t0) ∉ Complex.slitPlane) :
    ENNReal.ofReal LRight < pathLength g := by
  rcases hg with ⟨hcont, hg0, hg1, hfree⟩
  rcases not_slitPlane_imp_eq_pNW_or_ge_three (hfree t0 ht0) hns with hpNW | hge3
  · -- Hits pNW: split variation at t0 and apply great-circle bounds around center 0 0 and center (-1) 1
    have hsplit : eVariationOn g (Set.Icc 0 t0) + eVariationOn g (Set.Icc t0 1) = pathLength g := by
      have h := eVariationOn.Icc_add_Icc g (s := Set.univ) ht0.1 ht0.2 trivial
      simpa [pathLength, interval] using h
    have hc0_out : ∀ t ∈ Set.Icc 0 t0, 1 ≤ dist (g t) (center 0 0) :=
      fun t ht => hfree t ⟨ht.1, ht.2.trans ht0.2⟩ 0 0
    have h1 := arc_lower_bound_outside_disk (center 0 0) (toC aPt)
      (by rw [norm_toC, norm_aPt]) ht0.1
      (hcont.mono (Set.Icc_subset_Icc_right ht0.2)) hc0_out
    have ha_zero : |Complex.arg ((toC (g 0 - center 0 0) / (‖toC (g 0 - center 0 0)‖ : ℂ)) *
        starRingEnd ℂ (toC aPt))| = 0 := by
      have hc0 : center 0 0 = 0 := by apply point_ext <;> simp [center, point]
      rw [hg0, hc0, sub_zero, norm_toC, norm_aPt, Complex.ofReal_one, div_one,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_toC, norm_aPt]
      simp
    rw [hpNW, ha_zero, sub_zero, arg_aPt_to_pNW] at h1
    have hc1_out : ∀ t ∈ Set.Icc t0 1, 1 ≤ dist (g t) (center (-1) 1) :=
      fun t ht => hfree t ⟨ht0.1.trans ht.1, ht.2⟩ (-1) 1
    have hnp1 : ‖toC (pNW - center (-1) 1)‖ = 1 := by
      have hc1 : center (-1) 1 = point (-1) (Real.sqrt 3) := by
        apply point_ext
        · simp [center, point]; ring
        · simp [center, point]
      have hp1 : pNW - center (-1) 1 = point (1 / 2) (-Real.sqrt 3 / 2) := by
        apply point_ext
        · simp [hc1, pNW, point, PiLp.sub_apply]; ring
        · simp [hc1, pNW, point, PiLp.sub_apply]; ring
      rw [norm_toC, hp1]
      have hsq : ‖point (1 / 2) (-Real.sqrt 3 / 2)‖ ^ 2 = 1 := by
        rw [norm_sq_point]; simp only [point_zero, point_one]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith [norm_nonneg (point (1 / 2) (-Real.sqrt 3 / 2))]
    have h2 := arc_lower_bound_outside_disk (center (-1) 1) (toC (pNW - center (-1) 1))
      hnp1 ht0.2 (hcont.mono (Set.Icc_subset_Icc_left ht0.1)) hc1_out
    have hpNW_zero : |Complex.arg ((toC (g t0 - center (-1) 1) / (‖toC (g t0 - center (-1) 1)‖ : ℂ)) *
        starRingEnd ℂ (toC (pNW - center (-1) 1)))| = 0 := by
      rw [hpNW, hnp1, Complex.ofReal_one, div_one, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnp1]
      simp
    rw [hg1, hpNW_zero, sub_zero, arg_pNW_to_bPt] at h2
    have hsum : ENNReal.ofReal LLeft ≤ pathLength g := by
      rw [← hsplit]
      have hLL : LLeft = (5 * Real.pi / 6 + delta) + Real.pi / 6 := by unfold LLeft; ring
      rw [hLL, ENNReal.ofReal_add (by unfold delta; linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      exact add_le_add h1 h2
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by linarith [LRight_pos, LRight_lt_LLeft]) |>.mpr LRight_lt_LLeft) hsum
  · -- Hits ray at norm >= 3: simple y-coordinate difference beats LRight
    have hre_le : (rotC (g t0)).re ≤ 0 ∧ (rotC (g t0)).im = 0 := by
      rw [Complex.mem_slitPlane_iff] at hns; push Not at hns; exact hns
    have hnorm : ‖rotC (g t0)‖ = ‖g t0‖ := norm_rotC (g t0)
    have hrot_eq : rotC (g t0) = (-(‖g t0‖) : ℂ) := by
      have habs : |(rotC (g t0)).re| = ‖g t0‖ := by
        rw [← hnorm, Complex.norm_def, Complex.normSq_apply, hre_le.2, mul_zero, add_zero, ← sq,
          Real.sqrt_sq_eq_abs]
      have hre_eq : (rotC (g t0)).re = -‖g t0‖ := by rw [abs_of_nonpos hre_le.1] at habs; linarith
      apply Complex.ext <;> simp [hre_eq, hre_le.2]
    have hmulW : rotW * starRingEnd ℂ rotW = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rotW]; norm_num
    have htoC : toC (g t0) = (-(‖g t0‖) : ℂ) * starRingEnd ℂ rotW := by
      calc toC (g t0) = toC (g t0) * (rotW * starRingEnd ℂ rotW) := by rw [hmulW, mul_one]
        _ = rotC (g t0) * starRingEnd ℂ rotW := by rw [← mul_assoc]; rfl
        _ = (-(‖g t0‖) : ℂ) * starRingEnd ℂ rotW := by rw [hrot_eq]
    have hy : (g t0) 1 = ‖g t0‖ * Real.sqrt 3 / 2 := by
      have h := congrArg Complex.im htoC
      simp [toC, rotW, Complex.mul_im] at h
      linarith
    have hdist_ge : 3 * Real.sqrt 3 / 2 + Real.cos delta ≤ dist (g t0) aPt := by
      have h1 : (g t0) 1 - aPt 1 ≤ dist (g t0) aPt := by
        have hsq : ((g t0) 1 - aPt 1) ^ 2 ≤ dist (g t0) aPt ^ 2 := by
          rw [dist_sq_point]; nlinarith [sq_nonneg ((g t0) 0 - aPt 0)]
        nlinarith [dist_nonneg (x := g t0) (y := aPt)]
      have h2 : 3 * Real.sqrt 3 / 2 + Real.cos delta ≤ (g t0) 1 - aPt 1 := by
        rw [hy]
        simp only [aPt, point_one]
        nlinarith [sqrt3_gt]
      linarith
    have hed : edist (g t0) (g 0) ≤ pathLength g :=
      eVariationOn.edist_le g ht0 ⟨le_rfl, zero_le_one⟩
    rw [hg0, edist_dist] at hed
    have hlt : LRight < dist (g t0) aPt := lt_of_lt_of_le LRight_lt_three_half_sqrt3_add_cos hdist_ge
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (lt_trans LRight_pos hlt)).mpr hlt) hed

lemma lower_bound_all_paths {g : ℝ → Point} (hg : AllowedPath aPt bPt g) :
    ENNReal.ofReal LRight ≤ pathLength g := by
  by_cases hslit : ∀ t ∈ interval, rotC (g t) ∈ Complex.slitPlane
  · rcases hg with ⟨hcont, hg0, hg1, hfree⟩
    have hS : ∀ t ∈ interval, g t ∈ SlitFree := by
      intro t ht
      refine ⟨?_, hslit t ht⟩
      have h := hfree t ht 0 0
      have hc0 : center 0 0 = 0 := by apply point_ext <;> simp [center, point]
      rwa [hc0, dist_zero_right] at h
    have hbd := eikonal_lower_bound_slit zero_le_one hcont hS
    rwa [hg0, hg1, PhiEik_bPt_sub_aPt] at hbd
  · push Not at hslit
    obtain ⟨t0, ht0, hns⟩ := hslit
    exact (pathLength_gt_LRight_of_hits_slit hg ht0 hns).le

/-! ### Section 7: Explicit optimal path f0 and proof of Shortest aPt bPt f0 -/

def optArc (t : ℝ) : Point :=
  let θ := (-Real.pi / 2 + delta) + 2 * t * (5 * Real.pi / 6 - delta)
  point (Real.cos θ) (Real.sin θ)

def optSeg (t : ℝ) : Point :=
  (2 - 2 * t) • pNE + (2 * t - 1) • bPt

def optPath (t : ℝ) : Point :=
  if t ≤ 1 / 2 then optArc t else optSeg t

lemma optArc_half : optArc (1 / 2) = pNE := by
  apply point_ext
  · simp only [optArc, pNE, point_zero]
    rw [show -Real.pi / 2 + delta + 2 * (1 / 2) * (5 * Real.pi / 6 - delta) = Real.pi / 3 by ring,
      Real.cos_pi_div_three]
  · simp only [optArc, pNE, point_one]
    rw [show -Real.pi / 2 + delta + 2 * (1 / 2) * (5 * Real.pi / 6 - delta) = Real.pi / 3 by ring,
      Real.sin_pi_div_three]

lemma optSeg_half : optSeg (1 / 2) = pNE := by
  apply point_ext
  · simp only [optSeg, pNE, bPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_zero]; ring
  · simp only [optSeg, pNE, bPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_one]; ring

lemma optPath_zero : optPath 0 = aPt := by
  simp only [optPath, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, optArc]
  apply point_ext
  · simp only [aPt, point_zero]
    rw [show -Real.pi / 2 + delta + 2 * 0 * (5 * Real.pi / 6 - delta) = delta - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
  · simp only [aPt, point_one]
    rw [show -Real.pi / 2 + delta + 2 * 0 * (5 * Real.pi / 6 - delta) = delta - Real.pi / 2 by ring,
      Real.sin_sub_pi_div_two]

lemma optPath_one : optPath 1 = bPt := by
  simp only [optPath, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, optSeg]
  apply point_ext
  · simp only [pNE, bPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_zero]; ring
  · simp only [pNE, bPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_one]; ring

lemma continuous_optArc : Continuous optArc := by
  have hθ : Continuous (fun t : ℝ => (-Real.pi / 2 + delta) + 2 * t * (5 * Real.pi / 6 - delta)) := by
    fun_prop
  have hpi : Continuous (fun t : ℝ => ![Real.cos ((-Real.pi / 2 + delta) + 2 * t * (5 * Real.pi / 6 - delta)),
      Real.sin ((-Real.pi / 2 + delta) + 2 * t * (5 * Real.pi / 6 - delta))]) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact Real.continuous_cos.comp hθ
    · exact Real.continuous_sin.comp hθ
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hpi

lemma continuous_optSeg : Continuous optSeg := by
  unfold optSeg
  fun_prop

lemma continuous_optPath : Continuous optPath := by
  refine continuous_if_le continuous_id continuous_const continuous_optArc.continuousOn
    continuous_optSeg.continuousOn ?_
  intro t ht
  rw [ht, optArc_half, optSeg_half]

lemma lattice_dist_ge_two {i j : ℤ} (hij : ¬(i = 0 ∧ j = 0)) :
    2 ≤ dist (center 0 0) (center i j) := by
  have hsq : 4 ≤ dist (center 0 0) (center i j) ^ 2 := by
    rw [dist_sq_point]
    simp only [center, point_zero, point_one, Int.cast_zero, mul_zero, add_zero, zero_sub, neg_sq]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hint : (1 : ℤ) ≤ i ^ 2 + i * j + j ^ 2 := by
      have h4 : 4 * (i ^ 2 + i * j + j ^ 2) = (2 * i + j) ^ 2 + 3 * j ^ 2 := by ring
      by_contra hle
      push Not at hle
      have h0 : (2 * i + j) ^ 2 + 3 * j ^ 2 ≤ 0 := by omega
      have hj0 : j = 0 := by nlinarith
      subst hj0
      have hi0 : i = 0 := by nlinarith
      exact hij ⟨hi0, rfl⟩
    have hreal : (1 : ℝ) ≤ (i : ℝ) ^ 2 + (i : ℝ) * (j : ℝ) + (j : ℝ) ^ 2 := by
      exact_mod_cast hint
    nlinarith
  nlinarith [dist_nonneg (x := center 0 0) (y := center i j)]

lemma optArc_free (t : ℝ) : Free (optArc t) := by
  intro i j
  have hnorm : dist (optArc t) (center 0 0) = 1 := by
    have hsq : dist (optArc t) (center 0 0) ^ 2 = 1 := by
      rw [dist_sq_point]
      simp only [optArc, center, point_zero, point_one, Int.cast_zero, mul_zero, add_zero, sub_zero]
      exact Real.cos_sq_add_sin_sq _
    nlinarith [dist_nonneg (x := optArc t) (y := center 0 0)]
  by_cases hij : i = 0 ∧ j = 0
  · rw [hij.1, hij.2, hnorm]
  · have h2 := lattice_dist_ge_two hij
    have htri := dist_triangle (center 0 0) (optArc t) (center i j)
    rw [dist_comm (center 0 0) (optArc t), hnorm] at htri
    linarith

lemma optSeg_free {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) : Free (optSeg t) := by
  let s : ℝ := 2 * t - 1
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  have hx0 : optSeg t 0 = 1 / 2 + s * (-3 / 2 + Real.sqrt 3 / 2) := by
    simp only [optSeg, pNE, bPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_zero]
    dsimp only [s]; ring
  have hx1 : optSeg t 1 = Real.sqrt 3 / 2 + s * (Real.sqrt 3 / 2 - 1 / 2) := by
    simp only [optSeg, pNE, bPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_one]
    dsimp only [s]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro i j
  by_cases h00 : i = 0 ∧ j = 0
  · rw [h00.1, h00.2]
    have hsq : 1 ≤ dist (optSeg t) (center 0 0) ^ 2 := by
      rw [dist_sq_point, hx0, hx1]
      simp only [center, point_zero, point_one, Int.cast_zero, mul_zero, add_zero, sub_zero]
      have hid : (1 / 2 + s * (-3 / 2 + Real.sqrt 3 / 2)) ^ 2 +
          (Real.sqrt 3 / 2 + s * (Real.sqrt 3 / 2 - 1 / 2)) ^ 2 =
          1 + s ^ 2 * (4 - 2 * Real.sqrt 3) := by nlinarith
      rw [hid]
      nlinarith [sq_nonneg s, sqrt3_lt]
    nlinarith [dist_nonneg (x := optSeg t) (y := center 0 0)]
  by_cases hm11 : i = -1 ∧ j = 1
  · rw [hm11.1, hm11.2]
    have hsq : 1 ≤ dist (optSeg t) (center (-1) 1) ^ 2 := by
      rw [dist_sq_point, hx0, hx1]
      simp only [center, point_zero, point_one, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
      have hid : (1 / 2 + s * (-3 / 2 + Real.sqrt 3 / 2) - (-2 + 1)) ^ 2 +
          (Real.sqrt 3 / 2 + s * (Real.sqrt 3 / 2 - 1 / 2) - Real.sqrt 3) ^ 2 =
          1 + (1 - s) * (2 * (Real.sqrt 3 - 1)) + (1 - s) ^ 2 * (4 - 2 * Real.sqrt 3) := by
        nlinarith
      rw [hid]
      nlinarith [sq_nonneg (1 - s), sqrt3_gt, sqrt3_lt]
    nlinarith [dist_nonneg (x := optSeg t) (y := center (-1) 1)]
  by_cases h01 : i = 0 ∧ j = 1
  · rw [h01.1, h01.2]
    have hsq : 1 ≤ dist (optSeg t) (center 0 1) ^ 2 := by
      rw [dist_sq_point, hx0, hx1]
      simp only [center, point_zero, point_one, Int.cast_zero, Int.cast_one, mul_zero, zero_add, mul_one]
      have hid : (1 / 2 + s * (-3 / 2 + Real.sqrt 3 / 2) - 1) ^ 2 +
          (Real.sqrt 3 / 2 + s * (Real.sqrt 3 / 2 - 1 / 2) - Real.sqrt 3) ^ 2 =
          1 + s ^ 2 * (4 - 2 * Real.sqrt 3) := by nlinarith
      rw [hid]
      nlinarith [sq_nonneg s, sqrt3_lt]
    nlinarith [dist_nonneg (x := optSeg t) (y := center 0 1)]
  -- For all other lattice centers, use anchor m = (0, 1)
  let m : Point := point 0 1
  have hdist_m : dist (optSeg t) m ≤ 3 / 5 := by
    have hsq : dist (optSeg t) m ^ 2 ≤ (3 / 5) ^ 2 := by
      have h1 : dist pNE m ^ 2 ≤ (3 / 5) ^ 2 := by
        rw [dist_sq_point]; simp only [pNE, m, point_zero, point_one]
        nlinarith [sqrt3_gt, sqrt3_lt]
      have h2 : dist bPt m ^ 2 ≤ (3 / 5) ^ 2 := by
        rw [dist_sq_point]; simp only [bPt, m, point_zero, point_one]
        nlinarith [sqrt3_gt, sqrt3_lt]
      have hconv : dist (optSeg t) m ≤ (1 - s) * dist pNE m + s * dist bPt m := by
        have heq : optSeg t - m = (1 - s) • (pNE - m) + s • (bPt - m) := by
          apply point_ext
          · simp only [optSeg, pNE, bPt, m, point, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul]; dsimp only [s]; ring
          · simp only [optSeg, pNE, bPt, m, point, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul]; dsimp only [s]; ring
        rw [dist_eq_norm, heq]
        calc ‖(1 - s) • (pNE - m) + s • (bPt - m)‖
            ≤ ‖(1 - s) • (pNE - m)‖ + ‖s • (bPt - m)‖ := norm_add_le _ _
          _ = (1 - s) * dist pNE m + s * dist bPt m := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0,
              dist_eq_norm, dist_eq_norm]
      have h1' : dist pNE m ≤ 3 / 5 := by nlinarith [dist_nonneg (x := pNE) (y := m)]
      have h2' : dist bPt m ≤ 3 / 5 := by nlinarith [dist_nonneg (x := bPt) (y := m)]
      have h3 : dist (optSeg t) m ≤ 3 / 5 := by nlinarith
      nlinarith [dist_nonneg (x := optSeg t) (y := m)]
    nlinarith [dist_nonneg (x := optSeg t) (y := m)]
  have hcenter_m : 2 ≤ dist (center i j) m := by
    have hsq : 4 ≤ dist (center i j) m ^ 2 := by
      rw [dist_sq_point]
      simp only [center, m, point_zero, point_one, sub_zero]
      have hj_cases : j ≤ -1 ∨ j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
      rcases hj_cases with hjneg | rfl | rfl | hjge2
      · have hjr : (j : ℝ) ≤ -1 := by exact_mod_cast hjneg
        have h1 : Real.sqrt 3 * (j : ℝ) - 1 ≤ -2 := by nlinarith [sqrt3_gt]
        nlinarith [sq_nonneg (2 * (i : ℝ) + (j : ℝ))]
      · have hi0 : i ≠ 0 := fun h => h00 ⟨h, rfl⟩
        have hi_sq : (1 : ℤ) ≤ i ^ 2 := by
          rcases lt_or_gt_of_ne hi0 with h | h <;> nlinarith
        have hi_sq_r : (1 : ℝ) ≤ (i : ℝ) ^ 2 := by exact_mod_cast hi_sq
        simp only [Int.cast_zero, add_zero, mul_zero, zero_sub, neg_sq]
        nlinarith
      · have hi_cases : i ≤ -2 ∨ 1 ≤ i := by
          by_contra h
          push Not at h
          have : i = -1 ∨ i = 0 := by omega
          rcases this with rfl | rfl
          · exact hm11 ⟨rfl, rfl⟩
          · exact h01 ⟨rfl, rfl⟩
        have hsq2 : (9 : ℝ) ≤ (2 * (i : ℝ) + 1) ^ 2 := by
          rcases hi_cases with hle | hge
          · have : (i : ℝ) ≤ -2 := by exact_mod_cast hle
            nlinarith
          · have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hge
            nlinarith
        simp only [Int.cast_one, mul_one]
        nlinarith [sq_nonneg (Real.sqrt 3 - 1)]
      · have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjge2
        have h1 : 2 ≤ Real.sqrt 3 * (j : ℝ) - 1 := by nlinarith [sqrt3_gt]
        nlinarith [sq_nonneg (2 * (i : ℝ) + (j : ℝ))]
    nlinarith [dist_nonneg (x := center i j) (y := m)]
  have htri := dist_triangle (center i j) (optSeg t) m
  rw [dist_comm (center i j) (optSeg t)] at htri
  linarith

lemma optPath_allowed : AllowedPath aPt bPt optPath := by
  refine ⟨continuous_optPath.continuousOn, optPath_zero, optPath_one, ?_⟩
  intro t ht
  unfold optPath
  split_ifs with h
  · exact optArc_free t
  · exact optSeg_free (le_of_not_ge h) ht.2

lemma optPath_length_le : pathLength optPath ≤ ENNReal.ofReal LRight := by
  have hsplit : eVariationOn optPath (Set.Icc 0 (1 / 2)) +
      eVariationOn optPath (Set.Icc (1 / 2) 1) = pathLength optPath := by
    have h := eVariationOn.Icc_add_Icc optPath (s := Set.univ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) trivial
    simpa [pathLength, interval] using h
  have h1_eq : eVariationOn optPath (Set.Icc 0 (1 / 2)) = eVariationOn optArc (Set.Icc 0 (1 / 2)) := by
    refine eVariationOn.eq_of_edist_zero_on fun t ht => ?_
    have h : optPath t = optArc t := if_pos ht.2
    rw [h, edist_self]
  have h2_eq : eVariationOn optPath (Set.Icc (1 / 2) 1) = eVariationOn optSeg (Set.Icc (1 / 2) 1) := by
    refine eVariationOn.eq_of_edist_zero_on fun t ht => ?_
    by_cases h : t ≤ 1 / 2
    · have hteq : t = 1 / 2 := le_antisymm h ht.1
      rw [hteq]
      have h1 : optPath (1 / 2) = optArc (1 / 2) := if_pos le_rfl
      rw [h1, optArc_half, optSeg_half, edist_self]
    · have h1 : optPath t = optSeg t := if_neg h
      rw [h1, edist_self]
  let C1 : NNReal := ⟨2 * (5 * Real.pi / 6 - delta), by unfold delta; linarith [Real.pi_gt_d4]⟩
  have hlip1 : LipschitzOnWith C1 optArc (Set.Icc 0 (1 / 2)) := by
    intro t1 _ t2 _
    rw [edist_dist, edist_dist]
    have hdist_arc : dist (optArc t1) (optArc t2) ≤ (C1 : ℝ) * dist t1 t2 := by
      let θ1 := (-Real.pi / 2 + delta) + 2 * t1 * (5 * Real.pi / 6 - delta)
      let θ2 := (-Real.pi / 2 + delta) + 2 * t2 * (5 * Real.pi / 6 - delta)
      have hsq : dist (optArc t1) (optArc t2) ^ 2 ≤ (θ1 - θ2) ^ 2 := by
        rw [dist_sq_point]
        simp only [optArc, point_zero, point_one]
        have heq : (Real.cos θ1 - Real.cos θ2) ^ 2 + (Real.sin θ1 - Real.sin θ2) ^ 2 =
            4 * Real.sin ((θ1 - θ2) / 2) ^ 2 := by
          have hcs1 := Real.sin_sq_add_cos_sq θ1
          have hcs2 := Real.sin_sq_add_cos_sq θ2
          have hsub := Real.cos_sub θ1 θ2
          have h2 := Real.cos_two_mul ((θ1 - θ2) / 2)
          have h3 := Real.sin_sq_add_cos_sq ((θ1 - θ2) / 2)
          have h4 : 2 * ((θ1 - θ2) / 2) = θ1 - θ2 := by ring
          rw [h4] at h2
          nlinarith
        rw [heq]
        have hsin := Real.abs_sin_le_abs (x := (θ1 - θ2) / 2)
        have hsin_sq : Real.sin ((θ1 - θ2) / 2) ^ 2 ≤ ((θ1 - θ2) / 2) ^ 2 := by
          rw [← sq_abs, ← sq_abs ((θ1 - θ2) / 2)]
          nlinarith [abs_nonneg (Real.sin ((θ1 - θ2) / 2))]
        linarith
      have hle : dist (optArc t1) (optArc t2) ≤ |θ1 - θ2| := by
        rw [← sq_abs (θ1 - θ2)] at hsq
        nlinarith [dist_nonneg (x := optArc t1) (y := optArc t2), abs_nonneg (θ1 - θ2)]
      have hθ_eq : |θ1 - θ2| = (C1 : ℝ) * dist t1 t2 := by
        have hdiff : θ1 - θ2 = (C1 : ℝ) * (t1 - t2) := by
          change θ1 - θ2 = (2 * (5 * Real.pi / 6 - delta)) * (t1 - t2)
          dsimp only [θ1, θ2]; ring
        rw [hdiff, abs_mul, abs_of_nonneg (NNReal.coe_nonneg C1), Real.dist_eq]
      linarith
    calc ENNReal.ofReal (dist (optArc t1) (optArc t2))
        ≤ ENNReal.ofReal ((C1 : ℝ) * dist t1 t2) := ENNReal.ofReal_le_ofReal hdist_arc
      _ = (C1 : ℝ≥0∞) * ENNReal.ofReal (dist t1 t2) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C1), ENNReal.ofReal_coe_nnreal]
  have hvar1 : eVariationOn optArc (Set.Icc 0 (1 / 2)) ≤ ENNReal.ofReal (5 * Real.pi / 6 - delta) := by
    have h := hlip1.comp_eVariationOn_le (g := id) (Set.mapsTo_id _)
    rw [eVariationOn_id_Icc] at h
    have heq : (C1 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 - 0) = ENNReal.ofReal (5 * Real.pi / 6 - delta) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C1)]
      congr 1
      change (2 * (5 * Real.pi / 6 - delta)) * (1 / 2 - 0) = 5 * Real.pi / 6 - delta
      ring
    exact h.trans (le_of_eq heq)
  let C2 : NNReal := ⟨2 * (Real.sqrt 3 - 1), by linarith [sqrt3_gt]⟩
  have hlip2 : LipschitzOnWith C2 optSeg (Set.Icc (1 / 2) 1) := by
    intro t1 _ t2 _
    rw [edist_dist, edist_dist]
    have hdist_seg : dist (optSeg t1) (optSeg t2) ≤ (C2 : ℝ) * dist t1 t2 := by
      have heq : optSeg t1 - optSeg t2 = (2 * (t1 - t2)) • (bPt - pNE) := by
        apply point_ext
        · simp only [optSeg, pNE, bPt, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, point_zero]; ring
        · simp only [optSeg, pNE, bPt, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, point_one]; ring
      rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2),
        ← dist_eq_norm, dist_comm bPt pNE, dist_pNE_bPt, Real.dist_eq]
      change 2 * |t1 - t2| * (Real.sqrt 3 - 1) ≤ (2 * (Real.sqrt 3 - 1)) * |t1 - t2|
      exact le_of_eq (by ring)
    calc ENNReal.ofReal (dist (optSeg t1) (optSeg t2))
        ≤ ENNReal.ofReal ((C2 : ℝ) * dist t1 t2) := ENNReal.ofReal_le_ofReal hdist_seg
      _ = (C2 : ℝ≥0∞) * ENNReal.ofReal (dist t1 t2) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C2), ENNReal.ofReal_coe_nnreal]
  have hvar2 : eVariationOn optSeg (Set.Icc (1 / 2) 1) ≤ ENNReal.ofReal (Real.sqrt 3 - 1) := by
    have h := hlip2.comp_eVariationOn_le (g := id) (Set.mapsTo_id _)
    rw [eVariationOn_id_Icc] at h
    have heq : (C2 : ℝ≥0∞) * ENNReal.ofReal (1 - 1 / 2) = ENNReal.ofReal (Real.sqrt 3 - 1) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C2)]
      congr 1
      change (2 * (Real.sqrt 3 - 1)) * (1 - 1 / 2) = Real.sqrt 3 - 1
      ring
    exact h.trans (le_of_eq heq)
  rw [← hsplit, h1_eq, h2_eq]
  have hLR : ENNReal.ofReal LRight =
      ENNReal.ofReal (5 * Real.pi / 6 - delta) + ENNReal.ofReal (Real.sqrt 3 - 1) := by
    rw [← ENNReal.ofReal_add (by unfold delta; linarith [Real.pi_gt_d4]) (by linarith [sqrt3_gt])]
    rfl
  rw [hLR]
  exact add_le_add hvar1 hvar2

lemma optPath_shortest : Shortest aPt bPt optPath := by
  refine ⟨optPath_allowed, lt_of_le_of_lt optPath_length_le ENNReal.ofReal_lt_top, ?_⟩
  intro g hg
  exact optPath_length_le.trans (lower_bound_all_paths hg)

/-! ### Section 8: Reversal ray and final proof of OMA.solution -/

lemma exists_reversing_angle :
    ∃ θ0 : ℝ, delta < θ0 ∧ θ0 < Real.pi / 3 ∧
      ∀ r : ℝ, 1 ≤ r →
        projection aPt bPt (point (r * Real.sin θ0) (-r * Real.cos θ0)) < 0 := by
  let g : ℝ → ℝ := fun θ => projection aPt bPt (point (Real.sin θ) (-Real.cos θ))
  have hg0 : g delta = 0 := by
    unfold g projection aPt
    simp only [point_zero, point_one]
    ring
  have hg_deriv : HasDerivAt g (bPt 0 * Real.cos delta + bPt 1 * Real.sin delta) delta := by
    have hsin := Real.hasDerivAt_sin delta
    have hcos := Real.hasDerivAt_cos delta
    have ha := (hasDerivAt_const delta (bPt 0 - aPt 0)).mul (hsin.sub (hasDerivAt_const delta (aPt 0)))
    have hb := (hasDerivAt_const delta (bPt 1 - aPt 1)).mul ((hcos.neg).sub (hasDerivAt_const delta (aPt 1)))
    refine (ha.add hb).congr_deriv ?_
    simp only [aPt, point_zero, point_one]
    ring
  -- Also check radial derivative at delta is strictly negative
  let hrad : ℝ → ℝ := fun θ => (bPt 0 - aPt 0) * Real.sin θ + (bPt 1 - aPt 1) * (-Real.cos θ)
  have hrad_neg : hrad delta < 0 := by
    dsimp only [hrad]
    have hsin_nn : 0 ≤ Real.sin delta :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by unfold delta; norm_num) (by unfold delta; linarith [Real.pi_gt_d4])
    have hcos_pos : 0 < Real.cos delta := by
      have h := one_sub_sq_div_two_le_cos delta (by unfold delta; norm_num)
      unfold delta at h ⊢; linarith
    have hb0_neg : bPt 0 < 0 := by simp only [bPt, point_zero]; linarith [sqrt3_lt]
    have hb1_pos : 0 < bPt 1 := by simp only [bPt, point_one]; linarith [sqrt3_gt]
    simp only [aPt, point_zero, point_one]
    have hcs := Real.sin_sq_add_cos_sq delta
    nlinarith
  have hrad_cont : ContinuousAt hrad delta := by
    dsimp only [hrad]; fun_prop
  -- From hg_deriv and deriv_proj_at_delta_neg, g θ < 0 for θ > delta close to delta
  have hslope := hasDerivAt_iff_tendsto_slope.mp hg_deriv
  have hev1 := hslope.eventually (Iio_mem_nhds deriv_proj_at_delta_neg)
  have hev2 := hrad_cont.eventually (Iio_mem_nhds hrad_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
  rw [Metric.eventually_nhds_iff] at hev2
  obtain ⟨r1, hr1_pos, hr1⟩ := hev1
  obtain ⟨r2, hr2_pos, hr2⟩ := hev2
  let step : ℝ := min (min (r1 / 2) (r2 / 2)) ((Real.pi / 3 - delta) / 2)
  have hstep_pos : 0 < step := by
    refine lt_min (lt_min (half_pos hr1_pos) (half_pos hr2_pos)) ?_
    unfold delta; linarith [Real.pi_gt_d4]
  let θ0 : ℝ := delta + step
  have hθ0_gt : delta < θ0 := by dsimp only [θ0]; linarith
  have hθ0_lt : θ0 < Real.pi / 3 := by
    have hle : step ≤ (Real.pi / 3 - delta) / 2 := min_le_right _ _
    dsimp only [θ0]; unfold delta at *; linarith [Real.pi_gt_d4]
  have hg_neg : g θ0 < 0 := by
    have hdist1 : dist θ0 delta < r1 := by
      rw [Real.dist_eq]; dsimp only [θ0]
      rw [add_sub_cancel_left, abs_of_pos hstep_pos]
      exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr1_pos)
    have hlt := hr1 hdist1 (ne_of_gt hθ0_gt)
    rw [slope_def_field, hg0, sub_zero] at hlt
    have hpos : 0 < θ0 - delta := sub_pos.mpr hθ0_gt
    exact (div_neg_iff.mp hlt).resolve_left (fun h => by linarith) |>.1
  have hrad0_neg : hrad θ0 < 0 := by
    have hdist2 : dist θ0 delta < r2 := by
      rw [Real.dist_eq]; dsimp only [θ0]
      rw [add_sub_cancel_left, abs_of_pos hstep_pos]
      exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hr2_pos)
    exact hr2 hdist2
  refine ⟨θ0, hθ0_gt, hθ0_lt, fun r hr => ?_⟩
  have hid : projection aPt bPt (point (r * Real.sin θ0) (-r * Real.cos θ0)) =
      g θ0 + (r - 1) * hrad θ0 := by
    dsimp only [g, hrad]
    unfold projection
    simp only [point_zero, point_one]
    ring
  rw [hid]
  nlinarith

lemma eq_ray_of_arg_rotC {x : Point} {θ0 : ℝ}
    (harg : Complex.arg (rotC x) = -Real.pi / 6 + θ0) :
    x = point (‖x‖ * Real.sin θ0) (-‖x‖ * Real.cos θ0) := by
  have h1 : rotC x = (‖x‖ : ℂ) * Complex.exp (((-Real.pi / 6 + θ0 : ℝ) : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (rotC x)
    rw [norm_rotC, harg] at h
    exact h.symm
  have hinvW : rotW * Complex.exp (((-Real.pi / 3 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [rotW_eq_exp, ← Complex.exp_add]
    have : ((Real.pi / 3 : ℝ) : ℂ) * Complex.I + ((-Real.pi / 3 : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero]
  have htoC : toC x = (‖x‖ : ℂ) * Complex.exp (((-Real.pi / 2 + θ0 : ℝ) : ℂ) * Complex.I) := by
    calc toC x = toC x * (rotW * Complex.exp (((-Real.pi / 3 : ℝ) : ℂ) * Complex.I)) := by
          rw [hinvW, mul_one]
      _ = rotC x * Complex.exp (((-Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by rw [← mul_assoc]; rfl
      _ = (‖x‖ : ℂ) * (Complex.exp (((-Real.pi / 6 + θ0 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-Real.pi / 3 : ℝ) : ℂ) * Complex.I)) := by rw [h1, mul_assoc]
      _ = (‖x‖ : ℂ) * Complex.exp (((-Real.pi / 2 + θ0 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  apply point_ext
  · have hre := congrArg Complex.re htoC
    simp only [toC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at hre
    rw [point_zero, hre, show -Real.pi / 2 + θ0 = θ0 - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  · have him := congrArg Complex.im htoC
    simp only [toC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at him
    rw [point_one, him, show -Real.pi / 2 + θ0 = θ0 - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
    ring

theorem main_solution : type_of% @OMA.S_mo_152746.main := by
  refine ⟨aPt, bPt, aPt_ne_bPt, ⟨optPath, optPath_shortest⟩, ?_⟩
  obtain ⟨θ0, hθ0_gt, hθ0_lt, hray_neg⟩ := exists_reversing_angle
  intro f hf
  rcases hf with ⟨hallow, _, hmin⟩
  have hlen_le : pathLength f ≤ ENNReal.ofReal LRight :=
    (hmin optPath optPath_allowed).trans optPath_length_le
  have hslit : ∀ t ∈ interval, rotC (f t) ∈ Complex.slitPlane := by
    intro t ht
    by_contra hns
    have hgt := pathLength_gt_LRight_of_hits_slit hallow ht hns
    exact not_lt_of_ge hlen_le hgt
  rcases hallow with ⟨hcont, hf0, hf1, hfree⟩
  have harg_cont : ContinuousOn (fun t => Complex.arg (rotC (f t))) (Set.Icc 0 1) := by
    intro t ht
    have h1 : ContinuousAt Complex.arg (rotC (f t)) := Complex.continuousAt_arg (hslit t ht)
    have h2 : ContinuousWithinAt (fun s => rotC (f s)) (Set.Icc 0 1) t :=
      ContinuousAt.comp_continuousWithinAt (f := f) (g := rotC)
        continuous_rotC.continuousAt (hcont t ht)
    exact ContinuousAt.comp_continuousWithinAt (f := fun s => rotC (f s)) (g := Complex.arg) h1 h2
  have hmem_target : -Real.pi / 6 + θ0 ∈
      Set.Icc (Complex.arg (rotC (f 0))) (Complex.arg (rotC (f 1))) := by
    rw [hf0, hf1, arg_rotC_aPt, arg_rotC_bPt]
    have harc_nn : 0 ≤ Real.arccos (1 / ‖bPt‖) := Real.arccos_nonneg _
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨tHit, htHit_mem, htHit_arg⟩ := intermediate_value_Icc zero_le_one harg_cont hmem_target
  have htHit_pos : 0 < tHit := by
    rcases eq_or_lt_of_le htHit_mem.1 with h0 | hpos
    · exfalso
      dsimp only at htHit_arg
      rw [← h0, hf0, arg_rotC_aPt] at htHit_arg
      linarith
    · exact hpos
  have hnorm_ge1 : 1 ≤ ‖f tHit‖ := by
    have h := hfree tHit htHit_mem 0 0
    have hc0 : center 0 0 = 0 := by apply point_ext <;> simp [center, point]
    rwa [hc0, dist_zero_right] at h
  have hpt_eq := eq_ray_of_arg_rotC htHit_arg
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, tHit, htHit_mem, htHit_pos, ?_⟩
  rw [hf0, hpt_eq]
  have hproj0 : projection aPt bPt aPt = 0 := by unfold projection; ring
  rw [hproj0]
  exact hray_neg ‖f tHit‖ hnorm_ge1

end

end OMA.P_mo_152746

theorem OMA.solution : type_of% @OMA.S_mo_152746.main :=
  OMA.P_mo_152746.main_solution
