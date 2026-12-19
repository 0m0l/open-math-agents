import OMAStatements.S_mo_223745

-- Credit: @longvvy

open MeasureTheory
open scoped ContDiff

open OMA.S_mo_223745

private noncomputable def kernel (t : ℝ) (x y : Plane) : ℝ :=
  Real.exp (-(‖x - y‖ ^ 2) / (4 * t))

private noncomputable def flow (f : Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  ∫ y, kernel t x y * f y

private lemma kernel_le_one {t : ℝ} (ht : 0 < t) (x y : Plane) :
    kernel t x y ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

private lemma flow_integrable {f : Plane → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) (t : ℝ) (x : Plane) :
    Integrable (fun y => kernel t x y * f y) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold kernel
    fun_prop
  · exact hs.mul_left

private lemma continuous_flow {f : Plane → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) {t : ℝ} (ht : 0 < t) :
    Continuous (flow f t) := by
  unfold flow
  refine continuous_of_dominated (bound := f)
    (fun x => (flow_integrable hc hs t x).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => ?_)
    (hc.integrable_of_hasCompactSupport hs) (Filter.Eventually.of_forall fun y => ?_)
  · have hk : 0 ≤ kernel t x y := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (hn y))]
    exact mul_le_of_le_one_left (hn y) (kernel_le_one ht x y)
  · unfold kernel
    fun_prop

private lemma flow_bounds {f : Plane → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) {t : ℝ} (ht : 0 < t) (x : Plane) :
    0 ≤ flow f t x ∧ flow f t x ≤ ∫ y, f y := by
  exact ⟨integral_nonneg (fun y => mul_nonneg (Real.exp_pos _).le (hn y)),
    integral_mono (flow_integrable hc hs t x) (hc.integrable_of_hasCompactSupport hs)
      (fun y => mul_le_of_le_one_left (hn y) (kernel_le_one ht x y))⟩

private noncomputable def bump (p : Plane) : ContDiffBump p :=
  ⟨1, 2, by norm_num, by norm_num⟩

private lemma bump_eq_translate (p x : Plane) : bump p x = bump 0 (x - p) := by
  simp only [ContDiffBump.apply, bump, sub_zero]

private lemma bump_dist {p x : Plane} (h : bump p x ≠ 0) : dist x p < 2 := by
  by_contra! hn
  exact h ((bump p).zero_of_le_dist hn)

private lemma bump_one (p : Plane) : bump p p = 1 :=
  (bump p).one_of_mem_closedBall (by simp [bump])

private lemma bump_disjoint {p q : Plane} (hpq : 4 ≤ dist p q) (x : Plane) :
    bump p x * bump q x = 0 := by
  by_contra h
  have hp := bump_dist (left_ne_zero_of_mul h)
  have hq := bump_dist (right_ne_zero_of_mul h)
  have htri := dist_triangle p x q
  rw [dist_comm p x] at htri
  linarith

private lemma integral_bump (p : Plane) :
    (∫ x, bump p x) = ∫ x, bump 0 x := by
  simp_rw [bump_eq_translate p]
  exact integral_sub_right_eq_self (fun x => bump 0 x) p

private noncomputable def pairing (p : Plane) (f : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (bump 0 x - bump p x) * flow f t x

private lemma pairing_bound (p : Plane) {f : Plane → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y) {t : ℝ} (ht : 0 < t) :
    -(∫ x, bump 0 x) * (∫ y, f y) ≤ pairing p f t := by
  have hflow := continuous_flow hc hs hn ht
  have hp : Integrable (fun x => -(bump p x * (∫ y, f y))) :=
    (((bump p).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (bump p).hasCompactSupport.mul_right).neg
  rw [← integral_bump p, neg_mul, ← integral_mul_const, ← integral_neg]
  apply integral_mono hp
    ((((bump 0).continuous.sub (bump p).continuous).mul hflow).integrable_of_hasCompactSupport
      ((bump 0).hasCompactSupport.sub (bump p).hasCompactSupport).mul_right)
  intro x
  have ⟨h0, h1⟩ := flow_bounds hc hs hn ht x
  change -(bump p x * (∫ y, f y)) ≤ (bump 0 x - bump p x) * flow f t x
  nlinarith [mul_nonneg ((bump 0).nonneg' x) h0,
    mul_nonneg ((bump p).nonneg' x) (sub_nonneg.mpr h1)]

private lemma pairing_add (p : Plane) {f g : Plane → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfn : ∀ y, 0 ≤ f y)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgn : ∀ y, 0 ≤ g y)
    (c : ℝ) {t : ℝ} (ht : 0 < t) :
    pairing p (fun y => 2 * f y + c * g y) t = 2 * pairing p f t + c * pairing p g t := by
  have hi (v : Plane → ℝ) (hv : Continuous v) :
      Integrable (fun x => (bump 0 x - bump p x) * v x) :=
    (((bump 0).continuous.sub (bump p).continuous).mul hv).integrable_of_hasCompactSupport
      ((bump 0).hasCompactSupport.sub (bump p).hasCompactSupport).mul_right
  have he (x : Plane) :
      flow (fun y => 2 * f y + c * g y) t x = 2 * flow f t x + c * flow g t x := by
    unfold flow
    simp_rw [mul_add, mul_left_comm (kernel t x _)]
    rw [integral_add ((flow_integrable hf hfc t x).const_mul 2)
      ((flow_integrable hg hgc t x).const_mul c), integral_const_mul, integral_const_mul]
  unfold pairing
  simp_rw [he, mul_add, mul_left_comm (bump 0 _ - bump p _)]
  rw [integral_add ((hi _ (continuous_flow hf hfc hfn ht)).const_mul 2)
    ((hi _ (continuous_flow hg hgc hgn ht)).const_mul c), integral_const_mul, integral_const_mul]

private lemma negative_pairing (p : Plane) (hp : ‖p‖ = 10) :
    pairing p (bump (p + p)) 1 < 0 := by
  let q := p + p
  let f : Plane → ℝ := bump q
  have hf := (bump q).continuous
  have hfc := (bump q).hasCompactSupport
  have hfn := (bump q).nonneg'
  have hflow := continuous_flow hf hfc hfn zero_lt_one
  have hq : ‖q‖ = 20 := by
    change ‖p + p‖ = 20
    rw [← two_smul ℝ, norm_smul, hp]
    norm_num
  have hdist {x y : Plane} (hx : dist x 0 < 2) (hy : dist y q < 2) :
      ‖x + p - y‖ < ‖x - y‖ := by
    rw [dist_zero_right] at hx
    rw [dist_eq_norm] at hy
    have hu' := norm_add_le x (-(p + (y - q)))
    rw [norm_neg, show x + -(p + (y - q)) = x + p - y by dsimp [q]; abel] at hu'
    have hu'' := norm_add_le p (y - q)
    have hl := norm_add_le (y - q) (x - y)
    have hl' := norm_sub_le x ((y - q) + (x - y))
    rw [show x - ((y - q) + (x - y)) = q by abel, hq] at hl'
    linarith
  have inner (x : Plane) (hx : dist x 0 < 2) :
      flow f 1 x < flow f 1 (x + p) := by
    let g := fun y => (kernel 1 (x + p) y - kernel 1 x y) * f y
    have hg : Continuous g := by unfold g kernel; fun_prop
    have hgi : Integrable g :=
      hg.integrable_of_hasCompactSupport hfc.mul_left
    have hkernel (y : Plane) (hy : dist y q < 2) :
        kernel 1 x y < kernel 1 (x + p) y := by
      apply Real.exp_lt_exp.mpr
      have h := hdist hx hy
      nlinarith [norm_nonneg (x + p - y)]
    have hg0 : 0 ≤ g := by
      intro y
      by_cases h : f y = 0
      · simp [g, h]
      exact mul_nonneg (sub_nonneg.mpr (hkernel y (bump_dist h)).le) (hfn y)
    have hgq : g q ≠ 0 := by
      have h := hkernel q (by simp)
      change (kernel 1 (x + p) q - kernel 1 x q) * bump q q ≠ 0
      rw [bump_one, mul_one]
      exact (sub_pos.mpr h).ne'
    have hpos := integral_pos_of_integrable_nonneg_nonzero hg hgi hg0 hgq
    simp_rw [g, sub_mul] at hpos
    rw [integral_sub (flow_integrable hf hfc 1 (x + p))
      (flow_integrable hf hfc 1 x)] at hpos
    exact sub_pos.mp hpos
  let g := fun x => bump 0 x * (flow f 1 (x + p) - flow f 1 x)
  have hg : Continuous g := (bump 0).continuous.mul
    ((hflow.comp (continuous_id.add continuous_const)).sub hflow)
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport (bump 0).hasCompactSupport.mul_right
  have hg0 : 0 ≤ g := by
    intro x
    by_cases h : bump 0 x = 0
    · simp [g, h]
    exact mul_nonneg (bump 0).nonneg (sub_pos.mpr (inner x (bump_dist h))).le
  have hg0' : g 0 ≠ 0 := by
    change bump 0 0 * (flow f 1 (0 + p) - flow f 1 0) ≠ 0
    rw [bump_one, one_mul]
    exact (sub_pos.mpr (inner 0 (by simp))).ne'
  have hpos := integral_pos_of_integrable_nonneg_nonzero hg hgi hg0 hg0'
  have hi (r : Plane) : Integrable (fun x => bump r x * flow f 1 x) :=
    ((bump r).continuous.mul hflow).integrable_of_hasCompactSupport
    (bump r).hasCompactSupport.mul_right
  have heq : (∫ x, bump 0 x * flow f 1 (x + p)) = ∫ x, bump p x * flow f 1 x := by
    simpa only [bump_eq_translate p, add_sub_cancel_right] using
      (integral_add_right_eq_self (fun x => bump p x * flow f 1 x) p)
  simp_rw [g, mul_sub] at hpos
  have hshift : Integrable (fun x => bump 0 x * flow f 1 (x + p)) :=
    ((bump 0).continuous.mul (hflow.comp (continuous_id.add continuous_const)))
      |>.integrable_of_hasCompactSupport (bump 0).hasCompactSupport.mul_right
  rw [integral_sub hshift (hi 0), heq] at hpos
  change pairing p f 1 < 0
  unfold pairing
  simp_rw [sub_mul]
  rw [integral_sub (hi 0) (hi p)]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_223745.main := by
  obtain ⟨e, he⟩ := exists_norm_eq Plane (show (0 : ℝ) ≤ 10 by norm_num)
  let p : Plane := e
  let q := p + p
  have hp : ‖p‖ = 10 := he
  have hq : ‖q‖ = 20 := by
    change ‖p + p‖ = 20
    rw [← two_smul ℝ, norm_smul, hp]
    norm_num
  have h0p : 4 ≤ dist 0 p := by rw [dist_comm, dist_zero_right, hp]; norm_num
  have h0q : 4 ≤ dist 0 q := by rw [dist_comm, dist_zero_right, hq]; norm_num
  have hpq : 4 ≤ dist p q := by
    rw [dist_comm, dist_eq_norm, show q - p = p by dsimp [q]; abel, hp]
    norm_num
  have hneg : pairing p (bump q) 1 < 0 := negative_pairing p hp
  let c := (|2 * pairing p (bump 0) 1| + 1) / (-pairing p (bump q) 1)
  have hc : 0 ≤ c := div_nonneg (by positivity) (neg_pos.mpr hneg).le
  have hscale : c * (-pairing p (bump q) 1) = |2 * pairing p (bump 0) 1| + 1 :=
    div_mul_cancel₀ _ (by linarith)
  let u : Plane → ℝ := fun x => 2 * bump 0 x + c * bump q x
  let a : Plane → ℝ := fun x => bump 0 x - bump p x
  have hud : ContDiff ℝ ∞ u := ((contDiff_const.mul (bump 0).contDiff).add
    (contDiff_const.mul (bump q).contDiff))
  have huc : HasCompactSupport u :=
    (bump 0).hasCompactSupport.mul_left.add (bump q).hasCompactSupport.mul_left
  have hun (x : Plane) : 0 ≤ u x :=
    add_nonneg (mul_nonneg (by norm_num) (bump 0).nonneg) (mul_nonneg hc (bump q).nonneg)
  have had : ContDiff ℝ ∞ a := (bump 0).contDiff.sub (bump p).contDiff
  have hac : HasCompactSupport a := (bump 0).hasCompactSupport.sub (bump p).hasCompactSupport
  have ib (r : Plane) : Integrable (bump r : Plane → ℝ) :=
    (bump r).continuous.integrable_of_hasCompactSupport (bump r).hasCompactSupport
  have hmean : (∫ x, a x) = 0 := by
    unfold a
    rw [integral_sub (ib 0) (ib p), integral_bump p, sub_self]
  have hm (r : Plane) : (∫ x, bump r x ^ 2) = ∫ x, bump 0 x ^ 2 := by
    simp_rw [bump_eq_translate r]
    exact integral_sub_right_eq_self (fun x => bump 0 x ^ 2) r
  have isq (r : Plane) : Integrable (fun x => bump r x ^ 2) := by
    rw [show (fun x => bump r x ^ 2) = fun x => bump r x * bump r x by
      funext x; exact pow_two _]
    exact ((bump r).continuous.mul (bump r).continuous)
      |>.integrable_of_hasCompactSupport (bump r).hasCompactSupport.mul_right
  have hsq : (∫ x, a x ^ 2) = 2 * ∫ x, bump 0 x ^ 2 := by
    have heq (x : Plane) : a x ^ 2 = bump 0 x ^ 2 + bump p x ^ 2 := by
      dsimp [a]
      nlinarith [bump_disjoint h0p x]
    simp_rw [heq, integral_add (isq 0) (isq p), hm p]
    ring
  have hspos : 0 < ∫ x, a x ^ 2 := by
    rw [hsq]
    exact mul_pos (by norm_num) (integral_pos_of_integrable_nonneg_nonzero
      ((bump 0).continuous.pow 2) (isq 0) (fun _ => sq_nonneg _) (x := 0) (by simp [bump_one]))
  have hmatch : (∫ x, a x * u x) = ∫ x, a x ^ 2 := by
    have heq (x : Plane) : a x * u x = 2 * bump 0 x ^ 2 := by
      dsimp [a, u]
      linear_combination c * bump_disjoint h0q x - 2 * bump_disjoint h0p x -
        c * bump_disjoint hpq x
    rw [hsq]
    simp_rw [heq, integral_const_mul]
  have hp1 : pairing p u 1 < 0 := by
    change pairing p (fun x => 2 * bump 0 x + c * bump q x) 1 < 0
    rw [pairing_add p (bump 0).continuous (bump 0).hasCompactSupport (bump 0).nonneg'
      (bump q).continuous (bump q).hasCompactSupport (bump q).nonneg' c zero_lt_one]
    nlinarith [le_abs_self (2 * pairing p (bump 0) 1)]
  have result (t : ℝ) :
      (∫ x, a x * heatSol u x t) = (1 / (4 * Real.pi * t)) * pairing p u t := by
    simp only [a, heatSol, pairing, flow, kernel]
    simp_rw [mul_left_comm (bump 0 _ - bump p _)]
    rw [integral_const_mul]
  have hp1' : (1 / (4 * Real.pi * 1)) * pairing p u 1 < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hp1
  let B := (∫ x, bump 0 x) * (∫ y, u y)
  let D := -((1 / (4 * Real.pi * 1)) * pairing p u 1)
  have hB : 0 ≤ B := mul_nonneg (integral_nonneg (bump 0).nonneg') (integral_nonneg hun)
  have hD : 0 < D := neg_pos.mpr hp1'
  let t := 2 + B / (4 * Real.pi * D)
  have ht : 1 < t := by
    dsimp [t]
    linarith [div_nonneg hB (show 0 ≤ 4 * Real.pi * D by positivity)]
  have ht0 : 0 < t := by linarith
  have hlarge : B < D * (4 * Real.pi * t) := by
    have heq := div_mul_cancel₀ B (show 4 * Real.pi * D ≠ 0 by positivity)
    change B < D * (4 * Real.pi * (2 + B / (4 * Real.pi * D)))
    nlinarith [show 0 < 8 * Real.pi * D by positivity,
      show B / (4 * Real.pi * D) * (4 * Real.pi * D) = B from heq]
  have hlo : -B ≤ pairing p u t := by
    simpa only [B, ← neg_mul] using pairing_bound p hud.continuous huc hun ht0
  refine ⟨u, a, hud, huc, hun, had, hac, hmean, hspos, hmatch, 1, t,
    zero_lt_one, ht, ?_, ?_⟩
  · rwa [result]
  · rw [result, result]
    rw [show (1 / (4 * Real.pi * 1)) * pairing p u 1 = -D from (neg_neg _).symm,
      one_div, mul_comm (4 * Real.pi * t)⁻¹, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    linarith
