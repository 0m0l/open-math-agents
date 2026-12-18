import OMAStatements.S_mo_208155

/-!
# Semiconcavity from a distributional upper Hessian bound

We prove that a convex function `f : EuclideanSpace ℝ (Fin n) → ℝ` satisfying the
distributional inequality `D^2 f ≤ λ I` against squared-norm test fields `ψ_i ψ_j`
is `λ`-concave, meaning `x ↦ f x - (λ / 2) ‖x‖^2` is concave on all of `ℝ^n`.

The proof first establishes continuity of `f` from global convexity, then convolves `f`
with normalized smooth nonnegative compactly supported mollifiers `η_ε = φ_ε^2`.
Differentiating under the integral sign shows that for any `v ∈ ℝ^n`, the second
directional derivative of `(f * η_ε)(x) - (λ / 2) ‖x‖^2` along `v` is at most `0`,
whence each mollified difference is concave by the mean value theorem. Passing `ε → 0⁺`
yields concavity of `f(x) - (λ / 2) ‖x‖^2`.
-/

namespace OMA.P_mo_208155

open MeasureTheory Filter OMA.S_mo_208155
open scoped ContDiff Topology

lemma piLp_single_ofLp {n : ℕ} (i k : Fin n) :
    ((PiLp.single 2 i (1 : ℝ) : Space n)).ofLp k = if k = i then 1 else 0 := by
  simp [PiLp.single_apply]

lemma convexOn_univ_continuous {n : ℕ} {f : Space n → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let e : Fin n → Space n := fun i => PiLp.single 2 i 1
  let M : ℝ := |f x₀| + ∑ i : Fin n, (|f (x₀ + e i)| + |f (x₀ - e i)|)
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have h_le_M : ∀ z : Space n, ‖z‖ ≤ r → f (x₀ + z) ≤ M := by
    intro z hz
    have hzi_le : ∀ i : Fin n, |z i| ≤ r := fun i =>
      (PiLp.norm_apply_le z i).trans (by simpa [Real.norm_eq_abs] using hz)
    let s : ℝ := ∑ i : Fin n, |z i|
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hs_le : s ≤ (n : ℝ) * r := by
      calc s = ∑ i : Fin n, |z i| := rfl
        _ ≤ ∑ _i : Fin n, r := Finset.sum_le_sum fun i _ => hzi_le i
        _ = (n : ℝ) * r := by simp
    have hs_lt : s < 1 := by
      have hnr : (n : ℝ) * r < 1 := by
        dsimp [r]
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      linarith
    let sgn : Fin n → ℝ := fun i => if 0 ≤ z i then 1 else -1
    let p : Option (Fin n) → Space n
      | none => x₀
      | some i => x₀ + sgn i • e i
    let w : Option (Fin n) → ℝ
      | none => 1 - s
      | some i => |z i|
    have hw_nn : ∀ j ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w j := by
      rintro (j | j) _
      · dsimp [w]; linarith
      · exact abs_nonneg _
    have hw_sum : ∑ j : Option (Fin n), w j = 1 := by
      rw [Fintype.sum_option]
      dsimp [w, s]
      ring
    have hp_mem : ∀ j ∈ (Finset.univ : Finset (Option (Fin n))), p j ∈ (Set.univ : Set (Space n)) :=
      fun _ _ => Set.mem_univ _
    have h_pt : ∑ j : Option (Fin n), w j • p j = x₀ + z := by
      rw [Fintype.sum_option]
      dsimp [w, p]
      have h_split : ∑ i : Fin n, |z i| • (x₀ + sgn i • e i) =
          (∑ i : Fin n, |z i|) • x₀ + ∑ i : Fin n, (|z i| * sgn i) • e i := by
        simp only [smul_add, Finset.sum_add_distrib, Finset.sum_smul, smul_smul]
      rw [h_split, ← add_assoc, ← add_smul]
      have h_one : (1 - s) + ∑ i : Fin n, |z i| = 1 := by dsimp [s]; ring
      rw [h_one, one_smul]
      congr 1
      ext k
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, e,
        piLp_single_ofLp]
      rw [Finset.sum_eq_single k (fun i _ hik => by simp [hik.symm])
        (fun hk => absurd (Finset.mem_univ k) hk)]
      simp only [↓reduceIte, mul_one]
      dsimp [sgn]
      split_ifs with hk
      · rw [abs_of_nonneg hk, mul_one]
      · rw [abs_of_neg (lt_of_not_ge hk)]; ring
    have h_conv := hf.map_sum_le hw_nn hw_sum hp_mem
    rw [h_pt] at h_conv
    have hf_le_M : ∀ j : Option (Fin n), f (p j) ≤ M := by
      rintro (j | i)
      · exact (le_abs_self _).trans (le_add_of_le_of_nonneg le_rfl
          (Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))
      · dsimp [p, sgn]
        have hi_le : max (f (x₀ + e i)) (f (x₀ - e i)) ≤ M := by
          have h1 : f (x₀ + e i) ≤ |f (x₀ + e i)| + |f (x₀ - e i)| :=
            (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
          have h2 : f (x₀ - e i) ≤ |f (x₀ + e i)| + |f (x₀ - e i)| :=
            (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
          have hsum := Finset.single_le_sum
            (f := fun k : Fin n => |f (x₀ + e k)| + |f (x₀ - e k)|)
            (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
          exact (max_le h1 h2).trans (hsum.trans (le_add_of_nonneg_left (abs_nonneg _)))
        split_ifs
        · simpa [one_smul] using (le_max_left _ _).trans hi_le
        · simpa [neg_one_smul, sub_eq_add_neg] using (le_max_right _ _).trans hi_le
    calc f (x₀ + z) ≤ ∑ j : Option (Fin n), w j * f (p j) := h_conv
      _ ≤ ∑ j : Option (Fin n), w j * M :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf_le_M j) (hw_nn j (Finset.mem_univ j))
      _ = (∑ j : Option (Fin n), w j) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hw_sum, one_mul]
  have hM_ge : f x₀ ≤ M := (le_abs_self _).trans
    (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := M - f x₀ + 1
  have hC_pos : 0 < C := by dsimp [C]; linarith
  refine ⟨min (r / 2) (r * ε / (2 * C)), lt_min (by positivity) (by positivity), fun {y} hy => ?_⟩
  rw [Real.dist_eq, abs_lt]
  rw [dist_eq_norm] at hy
  have hy_r2 : ‖y - x₀‖ < r / 2 := hy.trans_le (min_le_left _ _)
  have hy_eps : ‖y - x₀‖ < r * ε / (2 * C) := hy.trans_le (min_le_right _ _)
  by_cases hy0 : y = x₀
  · subst hy0; simp [hε]
  · have hδ_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy0)
    let t : ℝ := 2 * ‖y - x₀‖ / r
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < 1 := by dsimp [t]; rw [div_lt_one hr_pos]; linarith
    let u : Space n := (r / (2 * ‖y - x₀‖)) • (y - x₀)
    have hu_norm : ‖u‖ = r / 2 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    have hu_le : ‖u‖ ≤ r := by linarith
    have hnu_le : ‖-u‖ ≤ r := by rw [norm_neg]; exact hu_le
    have h1 : f y - f x₀ ≤ t * (M - f x₀) := by
      have hy_eq : y = (1 - t) • x₀ + t • (x₀ + u) := by
        dsimp [t, u]
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
        have ht_inv : (2 * ‖y - x₀‖ / r) * (r / (2 * ‖y - x₀‖)) = 1 := by field_simp
        rw [ht_inv, one_smul, add_sub_cancel]
      have hconv1 := @hf.2 x₀ (Set.mem_univ x₀) (x₀ + u) (Set.mem_univ (x₀ + u))
        (1 - t) t (by linarith) ht_pos.le (by ring)
      rw [← hy_eq] at hconv1
      simp only [smul_eq_mul] at hconv1
      have hfu := h_le_M u hu_le
      nlinarith
    have h2 : f x₀ - f y ≤ t * (M - f x₀) := by
      have hx_eq : x₀ = (1 / (1 + t)) • y + (t / (1 + t)) • (x₀ + (-u)) := by
        have h_pos1 : 0 < 1 + t := by linarith
        dsimp [u]
        have hc : t * (r / (2 * ‖y - x₀‖)) = 1 := by dsimp [t]; field_simp
        have h_id : (1 / (1 + t)) • (y - x₀) +
            (t / (1 + t)) • (-(r / (2 * ‖y - x₀‖)) • (y - x₀)) = 0 := by
          rw [neg_smul, smul_neg, smul_smul, ← neg_smul, ← add_smul]
          have hcoeff : 1 / (1 + t) + -(t / (1 + t) * (r / (2 * ‖y - x₀‖))) = 0 := by
            rw [div_mul_eq_mul_div, hc, add_neg_cancel]
          rw [hcoeff, zero_smul]
        calc x₀ = (1 / (1 + t) + t / (1 + t)) • x₀ := by
              have : 1 / (1 + t) + t / (1 + t) = 1 := by field_simp
              rw [this, one_smul]
          _ = (1 / (1 + t)) • x₀ + (t / (1 + t)) • x₀ +
                ((1 / (1 + t)) • (y - x₀) +
                  (t / (1 + t)) • (-(r / (2 * ‖y - x₀‖)) • (y - x₀))) := by
              rw [add_smul, h_id, add_zero]
          _ = (1 / (1 + t)) • (x₀ + (y - x₀)) +
                (t / (1 + t)) • (x₀ + -(r / (2 * ‖y - x₀‖)) • (y - x₀)) := by
              simp only [smul_add]; abel
          _ = (1 / (1 + t)) • y + (t / (1 + t)) • (x₀ + (-u)) := by
              rw [add_sub_cancel]; congr 3; exact neg_smul _ _
      have hconv2 := @hf.2 y (Set.mem_univ y) (x₀ + (-u)) (Set.mem_univ (x₀ + (-u)))
        (1 / (1 + t)) (t / (1 + t)) (by positivity) (by positivity) (by field_simp)
      rw [← hx_eq] at hconv2
      simp only [smul_eq_mul] at hconv2
      have hfnu := h_le_M (-u) hnu_le
      have hmult : (1 + t) * f x₀ ≤ f y + t * M := by
        have := mul_le_mul_of_nonneg_left hconv2 (by linarith : 0 ≤ 1 + t)
        have h11 : (1 + t) * (1 / (1 + t) * f y + t / (1 + t) * f (x₀ + -u)) =
            f y + t * f (x₀ + -u) := by field_simp
        rw [h11] at this
        nlinarith
      linarith
    have htC : t * (M - f x₀) < ε := by
      have hle : M - f x₀ ≤ C := by dsimp [C]; linarith
      have ht_bound : t * C < ε := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hr_pos]
        have := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp hy_eps
        nlinarith
      have : t * (M - f x₀) ≤ t * C := mul_le_mul_of_nonneg_left hle ht_pos.le
      linarith
    constructor <;> linarith

noncomputable def mBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def mRaw {n : ℕ} (ε : ℝ) (z : Space n) : ℝ :=
  mBump (inner ℝ z z / ε ^ 2)

noncomputable def mConst {n : ℕ} (ε : ℝ) : ℝ :=
  ∫ z : Space n, (mRaw ε z) ^ 2

noncomputable def mPhi {n : ℕ} (ε : ℝ) (z : Space n) : ℝ :=
  (Real.sqrt (mConst (n := n) ε))⁻¹ * mRaw ε z

noncomputable def mEta {n : ℕ} (ε : ℝ) (z : Space n) : ℝ :=
  mPhi ε z * mPhi ε z

lemma mRaw_contDiff {n : ℕ} (ε : ℝ) : ContDiff ℝ ∞ (mRaw ε : Space n → ℝ) :=
  mBump.contDiff.comp ((contDiff_id.inner ℝ contDiff_id).div_const (ε ^ 2))

lemma mRaw_eq_zero_of_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) {z : Space n} (hz : ε ≤ ‖z‖) :
    mRaw ε z = 0 := by
  by_contra hne
  have h_supp : Function.support mBump = Metric.ball (0 : ℝ) 1 := mBump.support_eq
  have h_ball : inner ℝ z z / ε ^ 2 ∈ Metric.ball (0 : ℝ) 1 := h_supp ▸ hne
  rw [Metric.mem_ball, dist_zero_right, real_inner_self_eq_norm_sq,
    Real.norm_of_nonneg (by positivity), div_lt_one (sq_pos_of_pos hε)] at h_ball
  nlinarith [norm_nonneg z]

lemma mRaw_tsupport_subset {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (mRaw ε : Space n → ℝ) ⊆ Metric.closedBall 0 ε := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hz (mRaw_eq_zero_of_le hε (le_of_not_ge hlt))

lemma mRaw_compactSupport {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (mRaw ε : Space n → ℝ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    (subset_tsupport _ |>.trans (mRaw_tsupport_subset hε))

lemma mConst_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) : 0 < mConst (n := n) ε := by
  have hb_sq_compact : HasCompactSupport (fun z : Space n => (mRaw ε z) ^ 2) :=
    (mRaw_compactSupport hε).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hb_sq_int : Integrable (fun z : Space n => (mRaw ε z) ^ 2) :=
    ((mRaw_contDiff ε).continuous.pow 2).integrable_of_hasCompactSupport hb_sq_compact
  have h_ball_eq : Set.EqOn (fun z : Space n => (mRaw ε z) ^ 2) (fun _ => (1 : ℝ))
      (Metric.ball 0 (ε / 2)) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h_mem : inner ℝ z z / ε ^ 2 ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right, real_inner_self_eq_norm_sq,
        Real.norm_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos hε)]
      nlinarith [norm_nonneg z]
    have h_one : mRaw ε z = 1 := mBump.one_of_mem_closedBall h_mem
    simp [h_one]
  have h_int_ball : ∫ z in Metric.ball (0 : Space n) (ε / 2), (mRaw ε z) ^ 2 =
      volume.real (Metric.ball (0 : Space n) (ε / 2)) := by
    rw [setIntegral_congr_fun measurableSet_ball h_ball_eq, setIntegral_const, smul_eq_mul, mul_one]
  have h_le : ∫ z in Metric.ball (0 : Space n) (ε / 2), (mRaw ε z) ^ 2 ≤ mConst (n := n) ε :=
    setIntegral_le_integral hb_sq_int (Eventually.of_forall fun _ => sq_nonneg _)
  have h_vol_pos : 0 < volume.real (Metric.ball (0 : Space n) (ε / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space n) (by linarith)).ne'
      (MeasureTheory.measure_ball_lt_top).ne
  linarith

lemma mPhi_contDiff {n : ℕ} (ε : ℝ) : ContDiff ℝ ∞ (mPhi ε : Space n → ℝ) :=
  (contDiff_const (c := (Real.sqrt (mConst (n := n) ε))⁻¹)).mul (mRaw_contDiff ε)

lemma mPhi_tsupport_subset {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (mPhi ε : Space n → ℝ) ⊆ Metric.closedBall 0 ε := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  refine (mRaw_tsupport_subset hε) (subset_closure ?_)
  intro h0
  exact hz (by simp [mPhi, h0])

lemma mPhi_compactSupport {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (mPhi ε : Space n → ℝ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    (subset_tsupport _ |>.trans (mPhi_tsupport_subset hε))

lemma mEta_contDiff {n : ℕ} (ε : ℝ) : ContDiff ℝ ∞ (mEta ε : Space n → ℝ) :=
  (mPhi_contDiff ε).mul (mPhi_contDiff ε)

lemma mEta_eq_zero_of_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) {z : Space n} (hz : ε ≤ ‖z‖) :
    mEta ε z = 0 := by
  simp [mEta, mPhi, mRaw_eq_zero_of_le hε hz]

lemma mEta_eq {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (mEta ε : Space n → ℝ) = fun z => (mConst (n := n) ε)⁻¹ * (mRaw ε z) ^ 2 := by
  ext z
  dsimp [mEta, mPhi]
  rw [show ((Real.sqrt (mConst (n := n) ε))⁻¹ * mRaw ε z) *
        ((Real.sqrt (mConst (n := n) ε))⁻¹ * mRaw ε z) =
      ((Real.sqrt (mConst (n := n) ε))⁻¹ * (Real.sqrt (mConst (n := n) ε))⁻¹) *
        (mRaw ε z) ^ 2 by ring]
  rw [← mul_inv, Real.mul_self_sqrt (mConst_pos hε).le]

lemma mEta_nonneg {n : ℕ} (ε : ℝ) (z : Space n) : 0 ≤ mEta ε z :=
  mul_self_nonneg _

lemma mEta_integrable {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (mEta ε : Space n → ℝ) := by
  rw [mEta_eq hε]
  have hb_sq_compact : HasCompactSupport (fun z : Space n => (mRaw ε z) ^ 2) :=
    (mRaw_compactSupport hε).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  exact (((mRaw_contDiff ε).continuous.pow 2).integrable_of_hasCompactSupport
    hb_sq_compact).const_mul _

lemma mEta_integral_eq_one {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ z : Space n, mEta ε z = 1 := by
  rw [mEta_eq hε, integral_const_mul]
  change (mConst (n := n) ε)⁻¹ * mConst (n := n) ε = 1
  exact inv_mul_cancel₀ (mConst_pos hε).ne'

lemma hasDerivAt_real_of_hasFDerivAt {g : ℝ → ℝ} {L : ℝ →L[ℝ] ℝ} {t : ℝ}
    (h : HasFDerivAt g L t) : HasDerivAt g (L 1) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ht := hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt
  simpa [slope, vsub_eq_sub, smul_eq_mul] using ht

lemma concaveOn_of_mollified {n : ℕ} {f : Space n → ℝ} (hf_cont : Continuous f)
    {lam : ℝ} (_hlam : 0 < lam)
    (h_dist : ∀ ψ : Fin n → Space n → ℝ,
      (∀ i, ContDiff ℝ 2 (ψ i)) →
      (∀ i, HasCompactSupport (ψ i)) →
      (∑ i, ∑ j, ∫ x, f x * coordinateDeriv i (coordinateDeriv j (fun y => ψ i y * ψ j y)) x) ≤
        lam * ∑ i, ∫ x, (ψ i x) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ConcaveOn ℝ Set.univ (fun x => (∫ y, f y * mEta ε (x - y)) - (lam / 2) * ‖x‖ ^ 2) := by
  let φ : Space n → ℝ := mPhi ε
  let η : Space n → ℝ := mEta ε
  have hφ_cd : ContDiff ℝ ∞ φ := mPhi_contDiff ε
  have hφ_supp : tsupport φ ⊆ Metric.closedBall 0 ε := mPhi_tsupport_subset hε
  have hη_cd : ContDiff ℝ ∞ η := mEta_contDiff ε
  have hη_supp : ∀ z : Space n, ε ≤ ‖z‖ → η z = 0 := fun z hz => mEta_eq_zero_of_le hε hz
  let fε : Space n → ℝ := fun x => ∫ y, f y * η (x - y)
  let DF : Space n → Space n →L[ℝ] ℝ := fun x => ∫ y, f y • fderiv ℝ η (x - y)
  have hDF : ∀ x₀ : Space n, HasFDerivAt fε (DF x₀) x₀ := by
    intro x₀
    let K : Set (Space n) := Metric.closedBall x₀ (ε + 1)
    have hK_comp : IsCompact K := isCompact_closedBall x₀ (ε + 1)
    let g_deriv : Space n × Space n → Space n →L[ℝ] ℝ := fun p => f p.2 • fderiv ℝ η (p.1 - p.2)
    have hg_cont : Continuous g_deriv :=
      (hf_cont.comp continuous_snd).smul
        ((hη_cd.continuous_fderiv (by simp)).comp (continuous_fst.sub continuous_snd))
    obtain ⟨M, hM_bound⟩ := (isCompact_closedBall x₀ 1 |>.prod hK_comp).exists_bound_of_continuousOn
      hg_cont.continuousOn
    let bound : Space n → ℝ := K.indicator (fun _ => M)
    have h_bound_int : Integrable bound :=
      (integrableOn_const (hs := hK_comp.measure_lt_top.ne)).integrable_indicator measurableSet_closedBall
    have h_int_F : ∀ x ∈ Metric.ball x₀ 1, Integrable (fun y => f y * η (x - y)) := by
      intro x hx
      refine (hf_cont.mul (hη_cd.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => ?_
      by_contra hyK
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hyK
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hxy : ε ≤ ‖x - y‖ := by
        have htri := norm_sub_le_norm_sub_add_norm_sub x₀ x y
        rw [norm_sub_rev x₀ y, norm_sub_rev x₀ x] at htri
        linarith
      exact hy (by simp [hη_supp _ hxy])
    have h_int_F' : Integrable (fun y => f y • fderiv ℝ η (x₀ - y)) := by
      refine (hf_cont.smul ((hη_cd.continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => ?_
      by_contra hyK
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hyK
      have hxy : ε < ‖x₀ - y‖ := by linarith
      have h_zero : η =ᶠ[𝓝 (x₀ - y)] fun _ => (0 : ℝ) :=
        Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hxy)
          fun z hz => hη_supp z hz.le
      have hfd0 : fderiv ℝ η (x₀ - y) = 0 := by rw [h_zero.fderiv_eq]; simp
      exact hy (by simp [hfd0])
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y => f y * η (x - y))
      (F' := fun x y => f y • fderiv ℝ η (x - y))
      (bound := bound)
      (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Filter.Eventually.mono (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx =>
        (h_int_F x hx).aestronglyMeasurable)
      (h_int_F x₀ (Metric.mem_ball_self zero_lt_one))
      h_int_F'.aestronglyMeasurable
      (Eventually.of_forall fun y x hx => ?_)
      h_bound_int
      (Eventually.of_forall fun y x _ => ?_)
    · by_cases hyK : y ∈ K
      · dsimp [bound]
        rw [Set.indicator_of_mem hyK]
        exact hM_bound (x, y) ⟨Metric.ball_subset_closedBall hx, hyK⟩
      · have hyK' : y ∉ K := hyK
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hyK
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have hxy : ε < ‖x - y‖ := by
          have htri := norm_sub_le_norm_sub_add_norm_sub x₀ x y
          rw [norm_sub_rev x₀ y, norm_sub_rev x₀ x] at htri
          linarith
        have h_zero : η =ᶠ[𝓝 (x - y)] fun _ => (0 : ℝ) :=
          Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hxy)
            fun z hz => hη_supp z hz.le
        have hfd0 : fderiv ℝ η (x - y) = 0 := by rw [h_zero.fderiv_eq]; simp
        dsimp [bound]
        rw [Set.indicator_of_notMem hyK', hfd0, smul_zero, norm_zero]
    · have hη_fderiv : HasFDerivAt η (fderiv ℝ η (x - y)) (x - y) :=
        (hη_cd.differentiable (by simp) (x - y)).hasFDerivAt
      have h_sub : HasFDerivAt (fun x' => x' - y) (ContinuousLinearMap.id ℝ (Space n)) x :=
        (hasFDerivAt_id x).sub_const y
      have h_comp := hη_fderiv.comp x h_sub
      simpa [ContinuousLinearMap.comp_id] using h_comp.const_mul (f y)
  have hDF_apply : ∀ x v : Space n, DF x v = ∫ y, f y * fderiv ℝ η (x - y) v := by
    intro x v
    dsimp [DF]
    have h_int_F' : Integrable (fun y => f y • fderiv ℝ η (x - y)) := by
      refine (hf_cont.smul ((hη_cd.continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (ε + 1)) fun y hy => ?_
      by_contra hyK
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hyK
      have hxy : ε < ‖x - y‖ := by linarith
      have h_zero : η =ᶠ[𝓝 (x - y)] fun _ => (0 : ℝ) :=
        Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hxy)
          fun z hz => hη_supp z hz.le
      have hfd0 : fderiv ℝ η (x - y) = 0 := by rw [h_zero.fderiv_eq]; simp
      exact hy (by simp [hfd0])
    rw [ContinuousLinearMap.integral_apply h_int_F' v]
    rfl
  let D2F : Space n → Space n → Space n →L[ℝ] ℝ :=
    fun v x => ∫ y, f y • fderiv ℝ (fun z => fderiv ℝ η z v) (x - y)
  have hD2F : ∀ v x₀ : Space n, HasFDerivAt (fun x => DF x v) (D2F v x₀) x₀ := by
    intro v x₀
    have h_eq : (fun x => DF x v) = fun x => ∫ y, f y * fderiv ℝ η (x - y) v :=
      funext fun x => hDF_apply x v
    rw [h_eq]
    let g1 : Space n → ℝ := fun z => fderiv ℝ η z v
    have hg1_cd : ContDiff ℝ ∞ g1 :=
      (hη_cd.fderiv_right (by simp)).clm_apply contDiff_const
    have hg1_supp : ∀ z : Space n, ε < ‖z‖ → g1 z = 0 := by
      intro z hz
      have h_zero : η =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
          fun w hw => hη_supp w hw.le
      have hfd0 : fderiv ℝ η z = 0 := by rw [h_zero.fderiv_eq]; simp
      simp [g1, hfd0]
    let K : Set (Space n) := Metric.closedBall x₀ (ε + 1)
    have hK_comp : IsCompact K := isCompact_closedBall x₀ (ε + 1)
    let g_deriv : Space n × Space n → Space n →L[ℝ] ℝ :=
      fun p => f p.2 • fderiv ℝ g1 (p.1 - p.2)
    have hg_cont : Continuous g_deriv :=
      (hf_cont.comp continuous_snd).smul
        ((hg1_cd.continuous_fderiv (by simp)).comp (continuous_fst.sub continuous_snd))
    obtain ⟨M, hM_bound⟩ := (isCompact_closedBall x₀ 1 |>.prod hK_comp).exists_bound_of_continuousOn
      hg_cont.continuousOn
    let bound : Space n → ℝ := K.indicator (fun _ => M)
    have h_bound_int : Integrable bound :=
      (integrableOn_const (hs := hK_comp.measure_lt_top.ne)).integrable_indicator measurableSet_closedBall
    have h_int_G : ∀ x ∈ Metric.ball x₀ 1, Integrable (fun y => f y * g1 (x - y)) := by
      intro x hx
      refine (hf_cont.mul (hg1_cd.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => ?_
      by_contra hyK
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hyK
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hxy : ε < ‖x - y‖ := by
        have htri := norm_sub_le_norm_sub_add_norm_sub x₀ x y
        rw [norm_sub_rev x₀ y, norm_sub_rev x₀ x] at htri
        linarith
      exact hy (by simp [hg1_supp _ hxy])
    have h_int_G' : Integrable (fun y => f y • fderiv ℝ g1 (x₀ - y)) := by
      refine (hf_cont.smul ((hg1_cd.continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => ?_
      by_contra hyK
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hyK
      have hxy : ε < ‖x₀ - y‖ := by linarith
      have h_zero : g1 =ᶠ[𝓝 (x₀ - y)] fun _ => (0 : ℝ) :=
        Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hxy)
          fun z hz => hg1_supp z hz
      have hfd0 : fderiv ℝ g1 (x₀ - y) = 0 := by rw [h_zero.fderiv_eq]; simp
      exact hy (by simp [hfd0])
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y => f y * g1 (x - y))
      (F' := fun x y => f y • fderiv ℝ g1 (x - y))
      (bound := bound)
      (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Filter.Eventually.mono (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx =>
        (h_int_G x hx).aestronglyMeasurable)
      (h_int_G x₀ (Metric.mem_ball_self zero_lt_one))
      h_int_G'.aestronglyMeasurable
      (Eventually.of_forall fun y x hx => ?_)
      h_bound_int
      (Eventually.of_forall fun y x _ => ?_)
    · by_cases hyK : y ∈ K
      · dsimp [bound]
        rw [Set.indicator_of_mem hyK]
        exact hM_bound (x, y) ⟨Metric.ball_subset_closedBall hx, hyK⟩
      · have hyK' : y ∉ K := hyK
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hyK
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have hxy : ε < ‖x - y‖ := by
          have htri := norm_sub_le_norm_sub_add_norm_sub x₀ x y
          rw [norm_sub_rev x₀ y, norm_sub_rev x₀ x] at htri
          linarith
        have h_zero : g1 =ᶠ[𝓝 (x - y)] fun _ => (0 : ℝ) :=
          Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hxy)
            fun z hz => hg1_supp z hz
        have hfd0 : fderiv ℝ g1 (x - y) = 0 := by rw [h_zero.fderiv_eq]; simp
        dsimp [bound]
        rw [Set.indicator_of_notMem hyK', hfd0, smul_zero, norm_zero]
    · have hg1_fderiv : HasFDerivAt g1 (fderiv ℝ g1 (x - y)) (x - y) :=
        (hg1_cd.differentiable (by simp) (x - y)).hasFDerivAt
      have h_sub : HasFDerivAt (fun x' => x' - y) (ContinuousLinearMap.id ℝ (Space n)) x :=
        (hasFDerivAt_id x).sub_const y
      have h_comp := hg1_fderiv.comp x h_sub
      simpa [ContinuousLinearMap.comp_id] using h_comp.const_mul (f y)
  have h_hess_le : ∀ x v : Space n, D2F v x v ≤ lam * ‖v‖ ^ 2 := by
    intro x v
    let e : Fin n → Space n := fun i => PiLp.single 2 i 1
    let ψ : Fin n → Space n → ℝ := fun i y => v i * φ (x - y)
    have hψ_cd : ∀ i, ContDiff ℝ 2 (ψ i) := fun i =>
      (contDiff_const (c := v i)).mul
        ((hφ_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp
          (contDiff_const.sub contDiff_id))
    have hψ_supp : ∀ i, HasCompactSupport (ψ i) := by
      intro i
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) fun y hy => ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hφy : φ (x - y) ≠ 0 := fun h0 => hy (by simp [ψ, h0])
      have hmem := hφ_supp (subset_closure hφy)
      rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev] at hmem
      exact hmem
    have h_test := h_dist ψ hψ_cd hψ_supp
    have h_basis : v = ∑ i : Fin n, v i • e i := by
      ext k
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, e,
        piLp_single_ofLp]
      rw [Finset.sum_eq_single k (fun i _ hik => by simp [hik.symm])
        (fun hk => absurd (Finset.mem_univ k) hk)]
      simp only [↓reduceIte, mul_one]
    have h_rhs : lam * ∑ i, ∫ y, (ψ i y) ^ 2 = lam * ‖v‖ ^ 2 := by
      have hφ_sq_int : ∫ y, (φ (x - y)) ^ 2 = 1 := by
        have h_sub : ∫ y, (φ (x - y)) ^ 2 = ∫ z, (φ z) ^ 2 :=
          MeasureTheory.integral_sub_left_eq_self (fun z => (φ z) ^ 2) volume x
        rw [h_sub]
        have h_eq : (fun z => (φ z) ^ 2) = fun z => η z := by
          ext z; dsimp [φ, η, mPhi, mEta]; ring
        rw [h_eq]
        exact mEta_integral_eq_one hε
      have h_int_i : ∀ i : Fin n, ∫ y, (ψ i y) ^ 2 = (v i) ^ 2 := by
        intro i
        have h_eq : (fun y => (ψ i y) ^ 2) = fun y => (v i) ^ 2 * (φ (x - y)) ^ 2 := by
          ext y; dsimp [ψ]; ring
        rw [h_eq, integral_const_mul, hφ_sq_int, mul_one]
      simp_rw [h_int_i]
      have h_norm_sq : ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [h_norm_sq]
    have h_coord_id : ∀ (i j : Fin n) (y : Space n),
        coordinateDeriv i (coordinateDeriv j (fun y' => ψ i y' * ψ j y')) y =
          (v i * v j) * fderiv ℝ (fun z => fderiv ℝ η z (e j)) (x - y) (e i) := by
      intro i j y
      have h_eq_fn : (fun y' => ψ i y' * ψ j y') = fun y' => (v i * v j) * η (x - y') := by
        ext y'; dsimp [ψ, φ, η, mPhi, mEta]; ring
      rw [h_eq_fn]
      have h_sub_at : ∀ w : Space n,
          HasFDerivAt (fun z : Space n => x - z) (-ContinuousLinearMap.id ℝ (Space n)) w := by
        intro w
        simpa [sub_eq_add_neg] using (hasFDerivAt_id w).neg.const_add x
      have h_inner_fn : coordinateDeriv j (fun y' => (v i * v j) * η (x - y')) =
          fun y' => -(v i * v j) * fderiv ℝ η (x - y') (e j) := by
        ext y'
        dsimp [coordinateDeriv]
        have h_comp : HasFDerivAt (fun w : Space n => (v i * v j) * η (x - w))
            ((v i * v j) • ((fderiv ℝ η (x - y')).comp (-ContinuousLinearMap.id ℝ (Space n)))) y' :=
          ((hη_cd.differentiable (by simp) (x - y')).hasFDerivAt.comp y'
            (h_sub_at y')).const_mul (v i * v j)
        rw [h_comp.fderiv]
        simp [e, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, smul_eq_mul, neg_mul]
      rw [h_inner_fn]
      dsimp [coordinateDeriv]
      have h_g_cd : ContDiff ℝ ∞ (fun z => fderiv ℝ η z (e j)) :=
        (hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have h_g_diff : DifferentiableAt ℝ (fun z => fderiv ℝ η z (e j)) (x - y) :=
        h_g_cd.differentiable (by simp) (x - y)
      have h_comp : HasFDerivAt (fun w : Space n => -(v i * v j) * fderiv ℝ η (x - w) (e j))
          ((-(v i * v j)) • ((fderiv ℝ (fun z => fderiv ℝ η z (e j)) (x - y)).comp
            (-ContinuousLinearMap.id ℝ (Space n)))) y :=
        (h_g_diff.hasFDerivAt.comp y (h_sub_at y)).const_mul (-(v i * v j))
      rw [h_comp.fderiv]
      simp [e, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, smul_eq_mul]
    have h_lhs : D2F v x v =
        ∑ i, ∑ j, ∫ y, f y * coordinateDeriv i (coordinateDeriv j (fun y' => ψ i y' * ψ j y')) y := by
      have h_int_D2 : Integrable (fun y => f y • fderiv ℝ (fun z => fderiv ℝ η z v) (x - y)) := by
        have hg1_cd : ContDiff ℝ ∞ (fun z => fderiv ℝ η z v) :=
          (hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        refine (hf_cont.smul ((hg1_cd.continuous_fderiv (by simp)).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (ε + 1)) fun y hy => ?_
        by_contra hyK
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hyK
        have h_zero : (fun z => fderiv ℝ η z v) =ᶠ[𝓝 (x - y)] fun _ => (0 : ℝ) := by
          refine Filter.Eventually.mono (Metric.ball_mem_nhds (x - y) one_pos) fun w hw => ?_
          rw [dist_eq_norm] at hw
          have hw_gt : ε < ‖w‖ := by
            have htri := norm_sub_le_norm_sub_add_norm_sub (x - y) w 0
            simp only [sub_zero] at htri
            linarith [norm_sub_rev (x - y) w]
          have hw0 : η =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
            Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hw_gt)
              fun u hu => hη_supp u hu.le
          have hfd0 : fderiv ℝ η w = 0 := by rw [hw0.fderiv_eq]; simp
          simp [hfd0]
        have hfd2 : fderiv ℝ (fun z => fderiv ℝ η z v) (x - y) = 0 := by
          rw [h_zero.fderiv_eq]; simp
        exact hy (by simp [hfd2])
      dsimp [D2F]
      rw [ContinuousLinearMap.integral_apply h_int_D2 v]
      have h_expand_y : ∀ y : Space n,
          f y * fderiv ℝ (fun z => fderiv ℝ η z v) (x - y) v =
            ∑ i, ∑ j, f y * coordinateDeriv i (coordinateDeriv j (fun y' => ψ i y' * ψ j y')) y := by
        intro y
        have h_fn : (fun z => fderiv ℝ η z v) = ∑ j : Fin n, fun z => v j * fderiv ℝ η z (e j) := by
          ext z
          rw [Finset.sum_apply]
          conv_lhs => rw [h_basis]
          simp [map_sum, map_smul, smul_eq_mul]
        rw [h_fn]
        have h_cd_j : ∀ j : Fin n, ContDiff ℝ ∞ (fun z => fderiv ℝ η z (e j)) :=
          fun j => (hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        have h_diff_j : ∀ j : Fin n, DifferentiableAt ℝ (fun z => v j * fderiv ℝ η z (e j)) (x - y) :=
          fun j => ((h_cd_j j).differentiable (by simp) (x - y)).const_mul (v j)
        rw [fderiv_sum (fun j _ => h_diff_j j)]
        simp only [sum_apply]
        have h_term : ∀ j : Fin n,
            fderiv ℝ (fun z => v j * fderiv ℝ η z (e j)) (x - y) v =
              ∑ i : Fin n, (v i * v j) * fderiv ℝ (fun z => fderiv ℝ η z (e j)) (x - y) (e i) := by
          intro j
          have hd_j : DifferentiableAt ℝ (fun z => fderiv ℝ η z (e j)) (x - y) :=
            (h_cd_j j).differentiable (by simp) (x - y)
          rw [(hd_j.hasFDerivAt.const_mul (v j)).fderiv]
          simp only [smul_apply, smul_eq_mul]
          have hv_map : fderiv ℝ (fun z => fderiv ℝ η z (e j)) (x - y) v =
              ∑ i : Fin n, v i * fderiv ℝ (fun z => fderiv ℝ η z (e j)) (x - y) (e i) := by
            conv_lhs => rw [h_basis]
            simp [map_sum, map_smul, smul_eq_mul]
          rw [hv_map, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        simp_rw [h_term]
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h_coord_id i j y]
      have h_int_ij : ∀ i j : Fin n,
          Integrable (fun y => f y * coordinateDeriv i (coordinateDeriv j (fun y' => ψ i y' * ψ j y')) y) := by
        intro i j
        have h_eq : (fun y => f y * coordinateDeriv i (coordinateDeriv j (fun y' => ψ i y' * ψ j y')) y) =
            fun y => (v i * v j) * (f y * fderiv ℝ (fun z => fderiv ℝ η z (e j)) (x - y) (e i)) := by
          ext y; rw [h_coord_id i j y]; ring
        rw [h_eq]
        refine Integrable.const_mul ?_ _
        have h_cd_j : ContDiff ℝ ∞ (fun z => fderiv ℝ η z (e j)) :=
          (hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        refine (hf_cont.mul ((h_cd_j.continuous_fderiv (by simp)).comp
          (continuous_const.sub continuous_id) |>.clm_apply continuous_const)).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (ε + 1)) fun y hy => ?_
        by_contra hyK
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hyK
        have h_zero : (fun z => fderiv ℝ η z (e j)) =ᶠ[𝓝 (x - y)] fun _ => (0 : ℝ) := by
          refine Filter.Eventually.mono (Metric.ball_mem_nhds (x - y) one_pos) fun w hw => ?_
          rw [dist_eq_norm] at hw
          have hw_gt : ε < ‖w‖ := by
            have htri := norm_sub_le_norm_sub_add_norm_sub (x - y) w 0
            simp only [sub_zero] at htri
            linarith [norm_sub_rev (x - y) w]
          have hw0 : η =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
            Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hw_gt)
              fun u hu => hη_supp u hu.le
          have hfd0 : fderiv ℝ η w = 0 := by rw [hw0.fderiv_eq]; simp
          simp [hfd0]
        have hfd2 : fderiv ℝ (fun z => fderiv ℝ η z (e j)) (x - y) = 0 := by
          rw [h_zero.fderiv_eq]; simp
        exact hy (by simp [hfd2])
      change ∫ y, f y * fderiv ℝ (fun z => fderiv ℝ η z v) (x - y) v = _
      simp_rw [h_expand_y]
      rw [MeasureTheory.integral_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ => h_int_ij i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact MeasureTheory.integral_finsetSum _ fun j _ => h_int_ij i j
    linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let v : Space n := y - x
  let γ : ℝ → ℝ := fun t => fε (x + t • v) - (lam / 2) * ‖x + t • v‖ ^ 2
  let γ' : ℝ → ℝ := fun t => DF (x + t • v) v - lam * inner ℝ (x + t • v) v
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (γ' t) t := by
    intro t
    have h_line_fd : HasFDerivAt (fun s : ℝ => x + s • v)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) t := by
      simpa using ((hasFDerivAt_id t).smul_const v).const_add x
    have hf_d : HasDerivAt (fun s : ℝ => fε (x + s • v)) (DF (x + t • v) v) t := by
      have h_comp := (hDF (x + t • v)).comp t h_line_fd
      simp only [Function.comp_def] at h_comp
      simpa [ContinuousLinearMap.comp_apply] using h_comp.hasDerivAt
    have hq_d : HasDerivAt (fun s : ℝ => (lam / 2) * ‖x + s • v‖ ^ 2)
        (lam * inner ℝ (x + t • v) v) t := by
      have h_poly : (fun s : ℝ => (lam / 2) * ‖x + s • v‖ ^ 2) =
          fun s : ℝ => (lam / 2) * (inner ℝ x x + 2 * inner ℝ x v * s + inner ℝ v v * s ^ 2) := by
        ext s
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm v x]
        ring
      rw [h_poly]
      have hd2 : HasDerivAt
          (fun s : ℝ => (lam / 2) * (inner ℝ x x + 2 * inner ℝ x v * s + inner ℝ v v * s ^ 2))
          ((lam / 2) * (0 + 2 * inner ℝ x v * 1 + inner ℝ v v * (↑2 * t ^ (2 - 1)))) t :=
        (((hasDerivAt_const t (inner ℝ x x)).add
          ((hasDerivAt_id t).const_mul (2 * inner ℝ x v))).add
          (((hasDerivAt_pow 2 t).const_mul (inner ℝ v v)))).const_mul (lam / 2)
      have h_val : (lam / 2) * (0 + 2 * inner ℝ x v * 1 + inner ℝ v v * (↑2 * t ^ (2 - 1))) =
          lam * inner ℝ (x + t • v) v := by
        rw [inner_add_left, real_inner_smul_left]
        norm_num
        ring
      exact h_val ▸ hd2
    exact hf_d.sub hq_d
  have hγ'_deriv : ∀ t : ℝ, HasDerivAt γ' (D2F v (x + t • v) v - lam * ‖v‖ ^ 2) t := by
    intro t
    have h_line_fd : HasFDerivAt (fun s : ℝ => x + s • v)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) t := by
      simpa using ((hasFDerivAt_id t).smul_const v).const_add x
    have hDF_d : HasDerivAt (fun s : ℝ => DF (x + s • v) v) (D2F v (x + t • v) v) t := by
      have h_comp := (hD2F v (x + t • v)).comp t h_line_fd
      simp only [Function.comp_def] at h_comp
      simpa [ContinuousLinearMap.comp_apply] using h_comp.hasDerivAt
    have hin_d : HasDerivAt (fun s : ℝ => lam * inner ℝ (x + s • v) v) (lam * ‖v‖ ^ 2) t := by
      have h_aff : (fun s : ℝ => lam * inner ℝ (x + s • v) v) =
          fun s : ℝ => lam * (inner ℝ x v + inner ℝ v v * s) := by
        ext s
        rw [inner_add_left, real_inner_smul_left]
        ring
      rw [h_aff]
      have hd : HasDerivAt (fun s : ℝ => lam * (inner ℝ x v + inner ℝ v v * s))
          (lam * (0 + inner ℝ v v * 1)) t :=
        ((hasDerivAt_const t (inner ℝ x v)).add ((hasDerivAt_id t).const_mul (inner ℝ v v))).const_mul lam
      have h_val : lam * (0 + inner ℝ v v * 1) = lam * ‖v‖ ^ 2 := by
        rw [zero_add, mul_one, real_inner_self_eq_norm_sq]
      exact h_val ▸ hd
    exact hDF_d.sub hin_d
  have hγ'_anti : Antitone γ' := by
    refine antitone_of_hasDerivAt_nonpos hγ'_deriv fun t => ?_
    change D2F v (x + t • v) v - lam * ‖v‖ ^ 2 ≤ (0 : ℝ)
    linarith [h_hess_le (x + t • v) v]
  obtain ⟨c₁, hc₁, h_mvt1⟩ := exists_hasDerivAt_eq_slope γ γ' (show (0 : ℝ) < b from hb_pos)
    (fun t _ => (hγ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => hγ_deriv t)
  obtain ⟨c₂, hc₂, h_mvt2⟩ := exists_hasDerivAt_eq_slope γ γ' (show b < 1 from by linarith)
    (fun t _ => (hγ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => hγ_deriv t)
  have h_slope_le : (γ 1 - γ b) / (1 - b) ≤ (γ b - γ 0) / (b - 0) := by
    rw [← h_mvt1, ← h_mvt2]
    exact hγ'_anti (hc₁.2.le.trans hc₂.1.le)
  have h_ineq : a * γ 0 + b * γ 1 ≤ γ b := by
    have h1 := (div_le_div_iff₀ (show (0 : ℝ) < 1 - b by linarith) (show (0 : ℝ) < b - 0 by linarith)).mp h_slope_le
    have hab' : a = 1 - b := by linarith
    rw [hab']
    nlinarith
  have h0_eq : x + (0 : ℝ) • v = x := by simp
  have h1_eq : x + (1 : ℝ) • v = y := by dsimp [v]; simp
  have h1_eq' : x + v = y := by dsimp [v]; simp
  have hb_eq : x + b • v = a • x + b • y := by
    dsimp [v]
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    module
  simpa [γ, fε, η, h0_eq, h1_eq, h1_eq', hb_eq] using h_ineq

end OMA.P_mo_208155

open MeasureTheory Filter OMA.P_mo_208155 OMA.S_mo_208155
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_208155.main := by
  intro n f lam hf_conv hlam h_dist
  by_cases hn : n = 0
  · subst hn
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
    have hyx : y = x := Subsingleton.elim y x
    subst hyx
    simp only [← add_smul, hab, one_smul, le_refl]
  have hf_cont : Continuous f := convexOn_univ_continuous hf_conv
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by positivity
  have h_conc : ∀ k : ℕ, ConcaveOn ℝ Set.univ
      (fun x => (∫ y, f y * mEta (ε k) (x - y)) - (lam / 2) * ‖x‖ ^ 2) :=
    fun k => concaveOn_of_mollified hf_cont hlam h_dist (hε_pos k)
  have h_tendsto : ∀ z : Space n,
      Filter.Tendsto (fun k : ℕ => ∫ y, f y * mEta (ε k) (z - y)) Filter.atTop (𝓝 (f z)) := by
    intro z
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨r, hr_pos, hr_cont⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (δ / 2) (by linarith)
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hr_pos
    refine ⟨K, fun k hk => ?_⟩
    have hη_int_one : ∫ w : Space n, mEta (ε k) w = 1 := mEta_integral_eq_one (hε_pos k)
    have hη_nn : ∀ w : Space n, 0 ≤ mEta (ε k) w := mEta_nonneg (ε k)
    have hη_int : Integrable (mEta (ε k) : Space n → ℝ) := mEta_integrable (hε_pos k)
    have h_diff_int : Integrable (fun w : Space n => (f (z - w) - f z) * mEta (ε k) w) := by
      have h_cont_f : Continuous (fun w => f (z - w) - f z) :=
        (hf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const
      refine (h_cont_f.mul (mEta_contDiff (ε k)).continuous).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (ε k)) fun w hw => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      exact hw (by simp [mEta_eq_zero_of_le (hε_pos k) (le_of_not_ge hlt)])
    have h_eq_int : (∫ y, f y * mEta (ε k) (z - y)) - f z =
        ∫ w, (f (z - w) - f z) * mEta (ε k) w := by
      have h_cov : ∫ y, f y * mEta (ε k) (z - y) = ∫ w, f (z - w) * mEta (ε k) w := by
        simpa [sub_sub_cancel] using
          (MeasureTheory.integral_sub_left_eq_self (fun w => f (z - w) * mEta (ε k) w) volume z)
      have h_fz : f z = ∫ w : Space n, f z * mEta (ε k) w := by
        rw [integral_const_mul, hη_int_one, mul_one]
      have h_zw_int : Integrable (fun w : Space n => f (z - w) * mEta (ε k) w) := by
        have h_eq2 : (fun w : Space n => f (z - w) * mEta (ε k) w) =
            fun w : Space n => (f (z - w) - f z) * mEta (ε k) w + f z * mEta (ε k) w := by
          ext w; ring
        rw [h_eq2]
        exact h_diff_int.add (hη_int.const_mul (f z))
      calc (∫ y, f y * mEta (ε k) (z - y)) - f z
          = (∫ w, f (z - w) * mEta (ε k) w) - ∫ w : Space n, f z * mEta (ε k) w :=
              congrArg₂ (· - ·) h_cov h_fz
        _ = ∫ w, (f (z - w) * mEta (ε k) w - f z * mEta (ε k) w) :=
              (integral_sub h_zw_int (hη_int.const_mul (f z))).symm
        _ = ∫ w, (f (z - w) - f z) * mEta (ε k) w :=
              integral_congr_ae (Eventually.of_forall fun w => by ring)
    have hε_lt_r : ε k < r := by
      have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
      exact hk1.trans_lt hK
    have h_norm_le : ‖(∫ y, f y * mEta (ε k) (z - y)) - f z‖ ≤ δ / 2 := by
      rw [h_eq_int]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h_pt_le : ∀ w : Space n, ‖(f (z - w) - f z) * mEta (ε k) w‖ ≤ (δ / 2) * mEta (ε k) w := by
        intro w
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nn w)]
        by_cases hw : ε k ≤ ‖w‖
        · simp [mEta_eq_zero_of_le (hε_pos k) hw]
        · have hw_lt : ‖w‖ < r := (lt_of_not_ge hw).trans hε_lt_r
          have hfz : |f (z - w) - f z| < δ / 2 := by
            have := hr_cont (x := z - w) (by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hw_lt)
            simpa [Real.dist_eq] using this
          exact mul_le_mul_of_nonneg_right hfz.le (hη_nn w)
      have h_int_le := integral_mono h_diff_int.norm (hη_int.const_mul (δ / 2)) h_pt_le
      rw [integral_const_mul, hη_int_one, mul_one] at h_int_le
      exact h_int_le
    have h_abs : |(∫ y, f y * mEta (ε k) (z - y)) - f z| ≤ δ / 2 := by
      simpa [Real.norm_eq_abs] using h_norm_le
    rw [Real.dist_eq]
    linarith [abs_le.mp h_abs]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h_lhs : Filter.Tendsto (fun k : ℕ =>
      a * ((∫ y, f y * mEta (ε k) (x - y)) - (lam / 2) * ‖x‖ ^ 2) +
        b * ((∫ y', f y' * mEta (ε k) (y - y')) - (lam / 2) * ‖y‖ ^ 2))
      Filter.atTop (𝓝 (a * (f x - (lam / 2) * ‖x‖ ^ 2) + b * (f y - (lam / 2) * ‖y‖ ^ 2))) :=
    ((h_tendsto x).sub_const _ |>.const_mul a).add (((h_tendsto y).sub_const _ |>.const_mul b))
  have h_rhs : Filter.Tendsto (fun k : ℕ =>
      (∫ y', f y' * mEta (ε k) ((a • x + b • y) - y')) - (lam / 2) * ‖a • x + b • y‖ ^ 2)
      Filter.atTop (𝓝 (f (a • x + b • y) - (lam / 2) * ‖a • x + b • y‖ ^ 2)) :=
    (h_tendsto (a • x + b • y)).sub_const _
  exact le_of_tendsto_of_tendsto' h_lhs h_rhs fun k =>
    (h_conc k).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
