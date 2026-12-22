import OMAReductions.R_DeGiorgi_DeGiorgi_four_R1_H2_R1

-- Step DeGiorgi.DeGiorgi_four.R1.H2.R1.H1
-- Credit: @ywb10150011

/-!
# Stability of pointwise limits of monotone Allen–Cahn translates

For a weight k, write A(k,f,x,r) for the integral of k(z) f(x + rz).
With η(z) = (1 - ‖z‖²)₊ and ψ = η², integration by parts gives

    d/dr A(η,f,x,r) = (r / 4) A(ψ,Δf,x,r).

Two uses of this identity supply the needed compactness.
* For positive f with |Δf| ≤ Kf, compare logarithms at two scales and
  then compare overlapping balls. This gives bounds in both directions.
* Compare averages at nearby centers by translating the weight. Its
  Lipschitz estimate costs 1/r, canceled by r in the identity above.
  The resulting interior gradient estimate applied to translation
  differences also bounds the Hessian without assuming a third derivative.

We pass to the limit twice in the derivatives. For stability, take positive
finite differences with steps tending to zero and normalize at the origin
before taking a subsequence. The comparison estimate preserves positivity
even if the original translates converge to a constant.
-/

namespace Layer
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped InnerProductSpace Topology ContDiff ENNReal NNReal Laplacian

section

/-! Compact radial weights in four dimensions.  The square has a continuous
first derivative even at the edge of its support. -/

abbrev E := EuclideanSpace ℝ (Fin 4)

def η (z : E) : ℝ := max (1 - ‖z‖ ^ 2) 0

def ψ (z : E) : ℝ := η z ^ 2

lemma ηnn (z : E) : 0 ≤ η z := le_max_right _ _

lemma ηle (z : E) : η z ≤ 1 :=
  max_le (sub_le_self _ (sq_nonneg _)) zero_le_one

lemma ηzero {z : E} (hz : 1 ≤ ‖z‖) : η z = 0 :=
  max_eq_right (by nlinarith)

lemma ηhalf {z : E} (hz : ‖z‖ ≤ 1 / 2) : 1 / 2 ≤ η z := by
  apply le_max_of_le_left
  nlinarith [norm_nonneg z]

lemma ψle (z : E) : ψ z ≤ η z := by
  unfold ψ
  nlinarith [ηnn z, ηle z]

lemma ηcont : Continuous η := by unfold η; fun_prop

lemma ψcont : Continuous ψ := ηcont.pow 2

lemma dpos (t : ℝ) :
    HasDerivAt (fun s : ℝ => (max s 0) ^ 2) (2 * max t 0) t := by
  have hp (s : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
    simpa using! (hasDerivAt_id' s).pow 2
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [gt_mem_nhds h] with u hu
      simp [max_eq_right (le_of_lt hu)]
  · simp only [max_self, mul_zero]
    have hl : HasDerivWithinAt (fun s : ℝ => (max s 0) ^ 2) 0 (Iic 0) 0 := by
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        (fun u hu => by simp [max_eq_right (show u ≤ 0 from hu)]) self_mem_Iic
    have hr : HasDerivWithinAt (fun s : ℝ => (max s 0) ^ 2) 0 (Ici 0) 0 := by
      have hc := hp 0
      rw [mul_zero] at hc
      exact hc.hasDerivWithinAt.congr_of_mem
        (fun u hu => by rw [max_eq_left (show 0 ≤ u from hu)]) self_mem_Ici
    exact (hl.union hr).hasDerivAt (by simp)
  · rw [max_eq_left h.le]
    exact (hp t).congr_of_eventuallyEq <| by
      filter_upwards [lt_mem_nhds h] with u hu
      rw [max_eq_left (le_of_lt hu)]

end

section

lemma dψ (z : E) :
    HasFDerivAt (𝕜 := ℝ) ψ ((2 * η z) • (-(2 • innerSL ℝ z))) z := by
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub (1 : ℝ))
  exact (dpos _).comp_hasFDerivAt z h

lemma dψ_apply (z v : E) :
    fderiv ℝ ψ z v = -4 * η z * ⟪v, z⟫_ℝ := by
  rw [(dψ z).fderiv]
  simp [two_smul, real_inner_comm z v]
  ring

lemma ηMin (z : E) : η z = 1 - (min ‖z‖ 1) ^ 2 := by
  rcases le_total ‖z‖ 1 with h | h
  · rw [min_eq_left h, η, max_eq_left]
    nlinarith [norm_nonneg z]
  · rw [min_eq_right h, ηzero h]
    norm_num

lemma ηLip (z w : E) : |η z - η w| ≤ 2 * ‖z - w‖ := by
  have h : |min ‖z‖ 1 - min ‖w‖ 1| ≤ ‖z - w‖ := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · exact abs_norm_sub_norm_le z w
    · simp
  rw [ηMin, ηMin, show ∀ a b : ℝ, 1 - a ^ 2 - (1 - b ^ 2) = (a + b) * -(a - b) from
    fun a b => by ring, abs_mul, abs_neg]
  have hs : |min ‖z‖ 1 + min ‖w‖ 1| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [min_le_right ‖z‖ (1 : ℝ), min_le_right ‖w‖ (1 : ℝ)]
  exact mul_le_mul hs h (abs_nonneg _) (by norm_num)

lemma ψLip (z w : E) : |ψ z - ψ w| ≤ 4 * ‖z - w‖ := by
  rw [ψ, ψ, sq_sub_sq, abs_mul]
  have hh : |η z + η w| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (ηnn z) (ηnn w))]
    linarith [ηle z, ηle w]
  calc
    _ ≤ 2 * (2 * ‖z - w‖) := mul_le_mul hh (ηLip z w) (abs_nonneg _) (by norm_num)
    _ = _ := by ring

end

section

def inside := closedBall (0 : E) 1

lemma mem_inside (z : E) : z ∈ inside ↔ ‖z‖ ≤ 1 := by
  simp [inside]

lemma inside_compact : IsCompact inside := isCompact_closedBall _ _

lemma ηsupp : HasCompactSupport η := by
  apply inside_compact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ inside_compact.isClosed
  intro z hz
  rw [mem_inside]
  exact le_of_not_gt (fun h => hz (ηzero h.le))

lemma ψsupp : HasCompactSupport ψ := by
  rw [show ψ = η * η by funext z; exact sq (η z)]
  exact ηsupp.mul_right

def mass := ∫ z, η z

lemma mass_pos : 0 < mass :=
  ηcont.integral_pos_of_hasCompactSupport_nonneg_nonzero ηsupp ηnn
    (show η 0 ≠ 0 by simp [η])

def avg (k f : E → ℝ) (x : E) (r : ℝ) := ∫ z, k z * f (x + r • z)

lemma avg_zero (f : E → ℝ) (x : E) : avg η f x 0 = mass * f x := by
  simp [avg, mass, integral_mul_const]

lemma cpt_mul {k g : E → ℝ} (ck : Continuous k) (sk : HasCompactSupport k)
    (cg : Continuous g) : Integrable (fun z => k z * g z) volume :=
  (ck.mul cg).integrable_of_hasCompactSupport (sk.mul_right)

lemma int_avg {k f : E → ℝ} (ck : Continuous k) (sk : HasCompactSupport k)
    (cf : Continuous f) (x : E) (r : ℝ) :
    Integrable (fun z => k z * f (x + r • z)) volume :=
  cpt_mul ck sk (cf.comp (by fun_prop : Continuous (fun z : E => x + r • z)))

end

section

lemma d_avg {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) (r : ℝ) :
    HasDerivAt (avg η f x) (∫ z, η z * fderiv ℝ f (x + r • z) z) r := by
  let g (t : ℝ) (z : E) := fderiv ℝ f (x + t • z) z
  have cdf := hf.continuous_fderiv (by norm_num)
  have cg : Continuous (fun p : ℝ × E => g p.1 p.2) := by
    unfold g
    exact (cdf.comp (by fun_prop : Continuous (fun p : ℝ × E => x + p.1 • p.2))).clm_apply
      continuous_snd
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall r 1).prod inside_compact).exists_bound_of_continuousOn cg.continuousOn
  let F (t : ℝ) (z : E) := η z * f (x + t • z)
  let G (t : ℝ) (z : E) := η z * g t z
  have cint (t : ℝ) : Integrable (F t) volume := int_avg ηcont ηsupp hf.continuous x t
  have cgint : Integrable (G r) volume :=
    cpt_mul ηcont ηsupp (cg.comp (continuous_const.prodMk continuous_id))
  have cdom : Integrable (fun z => η z * M) volume :=
    cpt_mul ηcont ηsupp continuous_const
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (closedBall_mem_nhds r zero_lt_one)
    (Eventually.of_forall (fun t => (cint t).aestronglyMeasurable)) (cint r)
    cgint.aestronglyMeasurable ?_ cdom ?_).2
  · apply Eventually.of_forall
    intro z t ht
    by_cases h : z ∈ inside
    · simp only [G, norm_mul, Real.norm_eq_abs, abs_of_nonneg (ηnn z)]
      exact mul_le_mul_of_nonneg_left (hM (t, z) ⟨ht, h⟩) (ηnn z)
    · have he := ηzero (not_le.mp (mt (mem_inside z).mpr h)).le
      simp [G, he]
  · apply Eventually.of_forall
    intro z t _
    have hu : HasDerivAt (fun s : ℝ => x + s • z) z t := by
      simpa using ((hasDerivAt_id' t).smul_const z).const_add x
    exact (((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hu).const_mul (η z))

end

section

def H (f : E → ℝ) (z v : E) := fderiv ℝ (fderiv ℝ f) z v v

def frame := EuclideanSpace.basisFun (Fin 4) ℝ

lemma trace (f : E → ℝ) (z : E) : Δ f z = ∑ i, H f z (frame i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f frame]
  simp [iteratedFDeriv_two_apply, H]

lemma df_one {f : E → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (fderiv ℝ f) :=
  hf.fderiv_right (by norm_num)

lemma h_cont {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v : E) :
    Continuous (fun z => H f z v) :=
  (((df_one hf).continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const

lemma lap_cont {f : E → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  rw [show Δ f = fun z => ∑ i, H f z (frame i) from funext (trace f)]
  exact continuous_finsetSum _ (fun i _ => h_cont hf _)

def part (f : E → ℝ) (x v : E) (r : ℝ) (z : E) := fderiv ℝ f (x + r • z) v

lemma dpart {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) (r : ℝ) (z : E) :
    DifferentiableAt ℝ (part f x v r) z ∧
      fderiv ℝ (part f x v r) z v = r * H f (x + r • z) v := by
  have ha := ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul r).const_add x
  have hb := ((df_one hf).differentiable_one _).hasFDerivAt.comp z ha
  have hc := hb.clm_apply (hasFDerivAt_const v z (𝕜 := ℝ))
  refine ⟨hc.differentiableAt, ?_⟩
  unfold part
  simpa [H] using congrArg (fun L : E →L[ℝ] ℝ => L v) hc.fderiv

end

section

lemma flux {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) (r : ℝ) :
    r * (∫ z, ψ z * H f (x + r • z) v) =
      4 * ∫ z, η z * (⟪v,z⟫_ℝ * part f x v r z) := by
  let g := part f x v r
  have cg : Continuous g := (show Differentiable ℝ g from fun z => (dpart hf x v r z).1).continuous
  have a (z : E) : ψ z * fderiv ℝ g z v = r * (ψ z * H f (x + r • z) v) := by
    rw [show fderiv ℝ g z v = _ from (dpart hf x v r z).2]
    ring
  have b (z : E) : fderiv ℝ ψ z v * g z = -4 * (η z * (⟪v,z⟫_ℝ * g z)) := by
    rw [dψ_apply]
    ring
  have ih : Integrable (fun z => ψ z * fderiv ℝ g z v) volume := by
    simp_rw [a]
    exact (int_avg ψcont ψsupp (h_cont hf v) x r).const_mul _
  have il : Integrable (fun z => fderiv ℝ ψ z v * g z) volume := by
    simp_rw [b]
    exact (cpt_mul ηcont ηsupp ((continuous_const.inner continuous_id).mul cg)).const_mul _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable il ih
    (cpt_mul ψcont ψsupp cg) (fun z _ => (dψ z).differentiableAt)
    (fun z _ => (dpart hf x v r z).1)
  simp_rw [a, b, integral_const_mul] at h
  rw [h]
  simp [g]

lemma expand (L : E →L[ℝ] ℝ) (z : E) : ∑ i, ⟪frame i,z⟫_ℝ * L (frame i) = L z := by
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L (frame.sum_repr' z)

end

section

/-- Radial variation of the average, computed without differentiating Δf. -/
lemma radial_scale {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) (r : ℝ) :
    HasDerivAt (avg η f x) (r * avg ψ (Δ f) x r / 4) r := by
  apply (d_avg hf x r).congr_deriv
  have hA (i : Fin 4) : Integrable
      (fun z => ψ z * H f (x + r • z) (frame i)) volume :=
    int_avg ψcont ψsupp (h_cont hf _) x r
  have hB (i : Fin 4) : Integrable
      (fun z => η z * (⟪frame i,z⟫_ℝ * part f x (frame i) r z)) volume := by
    have c : Continuous (part f x (frame i) r) :=
      (show Differentiable ℝ _ from fun z => (dpart hf x _ r z).1).continuous
    exact cpt_mul ηcont ηsupp ((continuous_const.inner continuous_id).mul c)
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => flux hf x (frame i) r)
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    ← integral_finsetSum _ (fun i _ => hA i), ← integral_finsetSum _ (fun i _ => hB i)] at eq
  simp_rw [← Finset.mul_sum, ← trace, part, expand] at eq
  rw [avg, eq]
  ring

end

section

/-! A comparison estimate for positive solutions with bounded potential. -/

lemma avg_pos {f : E → ℝ} (cf : Continuous f) (pf : ∀ x, 0 < f x) (x : E) (r : ℝ) :
    0 < avg η f x r := by
  have c : Continuous (fun z => f (x + r • z)) := by fun_prop
  exact (ηcont.mul c).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (ηsupp.mul_right (f' := fun z => f (x + r • z)))
    (fun z => mul_nonneg (ηnn z) (pf _).le) (x := 0) (by simp [η, (pf x).ne'])

lemma potential_avg {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {K : ℝ} (hp : ∀ z, |Δ f z| ≤ K * f z) (x : E) (r : ℝ) :
    |avg ψ (Δ f) x r| ≤ K * avg η f x r := by
  unfold avg
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono (int_avg ψcont ψsupp (lap_cont hf) x r).abs
    ((int_avg ηcont ηsupp hf.continuous x r).const_mul K) ?_
  intro z
  change |ψ z * Δ f (x + r • z)| ≤ K * (η z * f (x + r • z))
  rw [abs_mul, abs_of_nonneg (show 0 ≤ ψ z from sq_nonneg _), mul_left_comm K]
  exact mul_le_mul (ψle z) (hp _) (abs_nonneg _) (ηnn z)

lemma between {g g' : ℝ → ℝ} {R C : ℝ} (hr : 0 < R)
    (hd : ∀ t, HasDerivAt g (g' t) t) (hb : ∀ t ∈ Ioo 0 R, |g' t| ≤ C) :
    |g R - g 0| ≤ C * R := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g g' hr
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
    (fun t _ => hd t)
  have h := hb t ht
  rw [he, sub_zero, abs_div, abs_of_pos hr] at h
  exact (div_le_iff₀ hr).mp h

end

section

def weight (K R : ℝ) := Real.exp (R * K * R)

lemma compare_avg {f : E → ℝ} (hf : ContDiff ℝ 2 f) (pf : ∀ x, 0 < f x)
    {K : ℝ} (hk : 0 ≤ K) (hp : ∀ z, |Δ f z| ≤ K * f z) (x : E) {R : ℝ} (hr : 0 < R) :
    mass * f x ≤ weight K R * avg η f x R ∧
      avg η f x R ≤ weight K R * (mass * f x) := by
  have hpos := avg_pos hf.continuous pf x
  have h := between (C := R * K) hr
    (fun t => (radial_scale hf x t).log (hpos t).ne') (by
      intro t ht
      rw [abs_div, abs_div, abs_mul, abs_of_pos ht.1, abs_of_pos (hpos t),
        div_le_iff₀ (hpos t), div_le_iff₀ (by norm_num : 0 < |(4 : ℝ)|)]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc
        _ ≤ R * (K * avg η f x t) :=
          mul_le_mul ht.2.le (potential_avg hf hp x t) (abs_nonneg _) hr.le
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hr.le hk) (hpos t).le])
  have h0 := hpos 0
  rw [avg_zero] at h0 h
  have pp : 0 < weight K R := Real.exp_pos _
  constructor
  · apply (Real.log_le_log_iff h0 (mul_pos pp (hpos R))).mp
    rw [Real.log_mul pp.ne' (hpos R).ne', weight, Real.log_exp]
    linarith [(abs_le.mp h).1]
  · apply (Real.log_le_log_iff (hpos R) (mul_pos pp h0)).mp
    rw [Real.log_mul pp.ne' h0.ne', weight, Real.log_exp]
    linarith [(abs_le.mp h).2]

end

section

lemma avg_wider (x y : E) {S : ℝ} (hs : 0 < S) {f : E → ℝ}
    (cf : Continuous f) (pf : ∀ z, 0 < f z) (hxy : ‖x - y‖ + 1 ≤ S / 2) :
    avg η f x 1 ≤ (2 * S ^ Module.finrank ℝ E) * avg η f y S := by
  let F (z : E) := η z * f (y + S • z)
  let G (z : E) := F (S⁻¹ • ((x - y) + z))
  have ig : Integrable G volume :=
    ((int_avg ηcont ηsupp cf y S).comp_smul (inv_ne_zero hs.ne')).comp_add_left (x - y)
  have eg : (∫ z, G z) = S ^ Module.finrank ℝ E * avg η f y S := by
    unfold G
    rw [integral_add_left_eq_self (fun z : E => F (S⁻¹ • z)) (x - y),
      Measure.integral_comp_inv_smul_of_nonneg volume F hs.le]
    rfl
  rw [mul_assoc, ← eg, ← integral_const_mul]
  refine integral_mono (int_avg ηcont ηsupp cf x 1) (ig.const_mul 2) ?_
  intro z
  change η z * f (x + (1 : ℝ) • z) ≤ 2 * G z
  simp only [G, F, one_smul, smul_inv_smul₀ hs.ne', ← add_assoc, add_sub_cancel]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pf _).le
  by_cases hz : ‖z‖ ≤ 1
  · have h : ‖S⁻¹ • ((x - y) + z)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs]
      linarith [norm_add_le (x - y) z]
    linarith [ηhalf h, ηle z]
  · rw [ηzero (not_le.mp hz).le]
    exact mul_nonneg (by norm_num) (ηnn _)

end

section

lemma compare_positive {K R : ℝ} (hk : 0 ≤ K) (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ, ContDiff ℝ 2 f → (∀ z, 0 < f z) →
      (∀ z, |Δ f z| ≤ K * f z) → ∀ x y, ‖x - y‖ ≤ R → f x ≤ C * f y := by
  let S := 2 * (R + 1)
  have hs : 0 < S := by unfold S; positivity
  have h1 : 0 < weight K 1 := Real.exp_pos _
  have h2 : 0 < weight K S := Real.exp_pos _
  refine ⟨weight K 1 * (2 * S ^ Module.finrank ℝ E) * weight K S, by positivity, ?_⟩
  intro f hf pf hp x y hxy
  apply le_of_mul_le_mul_left _ mass_pos
  calc
    mass * f x ≤ weight K 1 * avg η f x 1 :=
      (compare_avg hf pf hk hp x zero_lt_one).1
    _ ≤ weight K 1 * ((2 * S ^ Module.finrank ℝ E) * avg η f y S) :=
      mul_le_mul_of_nonneg_left (avg_wider x y hs hf.continuous pf (by unfold S; linarith)) h1.le
    _ ≤ weight K 1 * ((2 * S ^ Module.finrank ℝ E) * (weight K S * (mass * f y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (compare_avg hf pf hk hp y hs).2 (by positivity)) h1.le
    _ = _ := by ring

end

section

/-! Interior estimates by comparing averages at nearby centers. -/

def χ := inside.indicator (fun _ => (1 : ℝ))

lemma χint : Integrable χ volume :=
  (integrable_indicator_iff inside_compact.measurableSet).mpr
    (integrableOn_const inside_compact.measure_lt_top.ne)

lemma χnn (z : E) : 0 ≤ χ z := indicator_nonneg (fun _ _ => zero_le_one) _

lemma χone {z : E} (h : ‖z‖ ≤ 1) : χ z = 1 :=
  indicator_of_mem ((mem_inside z).mpr h) _

def vol := ∫ z, χ z

lemma vol_nn : 0 ≤ vol := integral_nonneg χnn

def kernel (k : E → ℝ) : Prop :=
  Continuous k ∧ HasCompactSupport k ∧ (∀ z, 1 ≤ ‖z‖ → k z = 0) ∧
    ∀ z w, |k z - k w| ≤ 4 * ‖z - w‖

lemma kη : kernel η := by
  refine ⟨ηcont, ηsupp, fun _ h => ηzero h, fun z w => ?_⟩
  exact (ηLip z w).trans (by gcongr; norm_num)

lemma kψ : kernel ψ :=
  ⟨ψcont, ψsupp, fun z h => by simp [ψ, ηzero h], ψLip⟩

lemma in_ball {x z : E} {R r : ℝ} (hr : 0 < r) (ht : r ≤ 1)
    (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ 1) : ‖x + r • z‖ ≤ R + 1 := by
  refine (norm_add_le _ _).trans (add_le_add hx ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_one₀ ht (norm_nonneg _) hz

end

section

lemma kernel_step {k f : E → ℝ} (hk : kernel k) {M R : ℝ}
    (hm : 0 ≤ M) (hf : ∀ z, ‖z‖ ≤ R + 1 → |f z| ≤ M)
    {x y : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    {r : ℝ} (hr : 0 < r) (ht : r ≤ 1) (d z : E) (he : y + r • (d + z) = x + r • z) :
    |k z * f (x + r • z) - k (d + z) * f (y + r • (d + z))| ≤
      (4 * ‖d‖ * M) * (χ z + χ (d + z)) := by
  rw [he, ← sub_mul, abs_mul]
  have h1 : |k z - k (d + z)| ≤ 4 * ‖d‖ := by
    simpa only [show z - (d + z) = -d by abel, norm_neg] using hk.2.2.2 z (d + z)
  have aux (ha : |f (x + r • z)| ≤ M) (hh : 1 ≤ χ z + χ (d + z)) :
      |k z - k (d + z)| * |f (x + r • z)| ≤ (4 * ‖d‖ * M) * (χ z + χ (d + z)) :=
    (mul_le_mul h1 ha (abs_nonneg _) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hh)
  by_cases h : ‖z‖ ≤ 1
  · apply aux (hf _ (in_ball hr ht hx h))
    simpa [χone h] using χnn (d + z)
  by_cases h' : ‖d + z‖ ≤ 1
  · apply aux (by rw [← he]; exact hf _ (in_ball hr ht hy h'))
    simpa [χone h'] using χnn z
  rw [hk.2.2.1 z (le_of_not_ge h), hk.2.2.1 _ (le_of_not_ge h'), sub_zero, abs_zero, zero_mul]
  exact mul_nonneg (by positivity) (add_nonneg (χnn _) (χnn _))

end

section

/-- Translate by (x-y)/r inside the integral. Only the union of two unit balls
contributes, even when this translation is large. -/
lemma avg_diff {k f : E → ℝ} (hk : kernel k) (cf : Continuous f) {M R : ℝ}
    (hm : 0 ≤ M) (hf : ∀ z, ‖z‖ ≤ R + 1 → |f z| ≤ M)
    {x y : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) {r : ℝ} (hr : 0 < r) (ht : r ≤ 1) :
    r * |avg k f x r - avg k f y r| ≤ 8 * vol * M * ‖x - y‖ := by
  let d := r⁻¹ • (x - y)
  have he (z : E) : y + r • (d + z) = x + r • z := by
    rw [smul_add, show r • d = x - y by exact smul_inv_smul₀ hr.ne' _]
    abel
  have hi := int_avg hk.1 hk.2.1 cf x r
  have hj := (int_avg hk.1 hk.2.1 cf y r).comp_add_left d
  have hl := (χint.add (χint.comp_add_left d)).const_mul (4 * ‖d‖ * M)
  unfold avg
  rw [← integral_add_left_eq_self (fun z : E => k z * f (y + r • z)) d,
    ← integral_sub hi hj]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hr.le).trans ?_
  have hest := integral_mono (hi.sub hj).abs hl
    (fun z => kernel_step hk hm hf hx hy hr ht d z (he z))
  refine (mul_le_mul_of_nonneg_left hest hr.le).trans ?_
  simp only [Pi.add_apply, integral_const_mul, integral_add χint (χint.comp_add_left d),
    integral_add_left_eq_self, d, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  unfold vol
  apply le_of_eq
  field_simp
  ring

end

section

def gradC := 16 * vol / mass

lemma grad_nn : 0 ≤ gradC := div_nonneg (mul_nonneg (by norm_num) vol_nn) mass_pos.le

lemma interior_lip {f : E → ℝ} (hf : ContDiff ℝ 2 f) {R M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ z, ‖z‖ ≤ R + 1 → |f z| ≤ M)
    (hl : ∀ z, ‖z‖ ≤ R + 1 → |Δ f z| ≤ M)
    {x y : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖f x - f y‖ ≤ gradC * M * ‖x - y‖ := by
  let A := 8 * vol * M * ‖x - y‖
  have aux : 0 ≤ A := by have := vol_nn; unfold A; positivity
  have h := between (C := A) zero_lt_one
    (fun t => (radial_scale hf x t).sub (radial_scale hf y t)) (by
      intro t ht
      have hψ := avg_diff kψ (lap_cont hf) hm hl hx hy ht.1 ht.2.le
      rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos ht.1, abs_of_pos
        (show (0 : ℝ) < 4 by norm_num)]
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
        (hψ.trans (le_mul_of_one_le_right aux (by norm_num))))
  have he := avg_diff kη hf.continuous hm hb hx hy zero_lt_one le_rfl
  simp only [Pi.sub_apply, avg_zero, ← mul_sub, mul_one] at h
  rw [one_mul] at he
  rw [Real.norm_eq_abs, gradC, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ mass_pos, mul_comm _ mass, ← abs_of_pos mass_pos, ← abs_mul]
  have ht : |mass * (f x - f y)| ≤ A + A := by
    apply abs_le.mpr
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    have h' : |avg η f x 1 - avg η f y 1| ≤ A := he
    obtain ⟨h₃,h₄⟩ := abs_le.mp h'
    constructor <;> linarith
  exact ht.trans (by unfold A; apply le_of_eq; ring)

lemma grad_bound {f : E → ℝ} (hf : ContDiff ℝ 2 f) {R M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ z, ‖z‖ ≤ R + 2 → |f z| ≤ M)
    (hl : ∀ z, ‖z‖ ≤ R + 2 → |Δ f z| ≤ M)
    {x : E} (hx : ‖x‖ ≤ R) :
    ‖fderiv ℝ f x‖ ≤ gradC * M := by
  apply norm_fderiv_le_of_lip' ℝ (mul_nonneg grad_nn hm)
  have h : ‖x‖ < R + 1 := by linarith
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
  rw [show R + 2 = R + 1 + 1 by ring] at hb hl
  exact interior_lip hf hm hb hl (le_of_lt hy) h.le

lemma lap_translate (f : E → ℝ) (a x : E) :
    Δ (fun z => f (z + a)) x = Δ f (x + a) := by
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ frame,
    iteratedFDeriv_comp_add_right]

lemma translate {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : E) :
    ContDiff ℝ 2 (fun z => f (z + a)) :=
  hf.comp (contDiff_id.add contDiff_const)

end

section

lemma gradient_mvt {g : E → ℝ} (hg : Differentiable ℝ g) {R M : ℝ}
    (hb : ∀ z, ‖z‖ ≤ R + 3 → ‖fderiv ℝ g z‖ ≤ M)
    {a : E} (ha : ‖a‖ ≤ 1) {z : E} (hz : ‖z‖ ≤ R + 2) :
    |g (z + a) - g z| ≤ M * ‖a‖ := by
  have h : ‖z + a‖ ≤ R + 3 := by linarith [norm_add_le z a]
  have h1 : z ∈ closedBall (0 : E) (R + 3) := by simp; linarith
  have h2 : z + a ∈ closedBall (0 : E) (R + 3) := by simpa
  simpa only [add_sub_cancel_left, Real.norm_eq_abs] using
    (convex_closedBall (0 : E) (R + 3)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hg x) (fun x hx => hb x (by simpa using hx)) h1 h2

/-- Apply the gradient estimate to f(· + a) - f. Both that difference and
its Laplacian are bounded by M‖a‖ on the smaller ball. -/
lemma hess_bound {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hd : Differentiable ℝ (Δ f))
    {R M : ℝ} (hm : 0 ≤ M) (hb : ∀ z, ‖z‖ ≤ R + 3 → ‖fderiv ℝ f z‖ ≤ M)
    (hl : ∀ z, ‖z‖ ≤ R + 3 → ‖fderiv ℝ (Δ f) z‖ ≤ M)
    {x : E} (hx : ‖x‖ ≤ R) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ gradC * M := by
  apply norm_fderiv_le_of_lip' ℝ (mul_nonneg grad_nn hm)
  filter_upwards [closedBall_mem_nhds x zero_lt_one] with y hy
  let a := y - x
  have ha : ‖a‖ ≤ 1 := by simpa [a, mem_closedBall, dist_eq_norm] using hy
  have hta := translate hf a
  have h := grad_bound (f := (fun z => f (z + a)) - f) (hta.sub hf) (mul_nonneg hm (norm_nonneg a))
    (fun z hz => gradient_mvt (hf.differentiable (by norm_num)) hb ha hz)
    (fun z hz => by
      rw [hta.contDiffAt.laplacian_sub hf.contDiffAt, lap_translate]
      exact gradient_mvt hd hl ha hz) hx
  rw [fderiv_sub (hta.differentiable (by norm_num) x) (hf.differentiable (by norm_num) x),
    fderiv_comp_add_right, show x + a = y by unfold a; abel, ← mul_assoc] at h
  exact h

end

section

/-! Local uniform convergence and differentiation. We track the limit
also when the evaluation point moves. -/

structure Local {Y : Type} [NormedAddCommGroup Y] (F : ℕ → E → Y) (f : E → Y) : Prop where
  ct : Continuous f
  lim : ∀ x : E, Tendsto (fun p : ℕ × E => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))

variable {Y : Type} [NormedAddCommGroup Y] {F : ℕ → E → Y} {f : E → Y}

lemma Local.at_point (h : Local F f) (x : E) :
    Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
  (h.lim x).comp (tendsto_id.prodMk tendsto_const_nhds)

lemma Local.subseq (h : Local F f) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    Local (fun n => F (σ n)) f := by
  refine ⟨h.ct, fun x => ?_⟩
  exact (h.lim x).comp ((hs.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd)

lemma Local.lu (h : Local F f) : TendstoLocallyUniformly F f atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr (fun x => ?_)
  exact (((h.ct.tendsto x).comp tendsto_snd).prodMk_nhds (h.lim x)).mono_right
    (nhds_le_uniformity _)

lemma Local.on_ball (h : Local F f) (R : ℝ) :
    TendstoUniformlyOn F f atTop (closedBall (0 : E) R) :=
  tendstoLocallyUniformly_iff_forall_isCompact.mp h.lu _ (isCompact_closedBall _ _)

def LC {Z : Type} [NormedAddCommGroup Z] (A : ℕ → E → Z) : Prop :=
  ∀ R : ℝ, UniformCauchySeqOn A atTop (closedBall (0 : E) R)

lemma Local.lc (h : Local F f) : LC F :=
  fun R => (h.on_ball R).uniformCauchySeqOn

lemma local_of_lc [CompleteSpace Y] (h : LC F) (hc : ∀ n, Continuous (F n)) :
    ∃ g, Local F g := by
  have ex (x : E) : ∃ y, Tendsto (fun n => F n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete ((h ‖x‖).cauchySeq (by simp))
  choose g hg using ex
  have hu (R : ℝ) := (h R).tendstoUniformlyOn_of_tendsto (f := g) (fun x _ => hg x)
  have hl : TendstoLocallyUniformly F g atTop := by
    rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε x
    refine ⟨closedBall (0 : E) (‖x‖ + 1), ?_, Metric.tendstoUniformlyOn_iff.mp
      (hu (‖x‖ + 1)) ε hε⟩
    exact closedBall_mem_nhds_of_mem (by simp)
  have cg := hl.continuous (Eventually.of_forall hc).frequently
  refine ⟨g, cg, fun x => ?_⟩
  apply tendsto_of_tendsto_of_dist ((cg.tendsto x).comp tendsto_snd)
  exact tendsto_uniformity_iff_dist_tendsto_zero.mp
    (tendstoLocallyUniformly_iff_forall_tendsto.mp hl x)

end

section

lemma lc_estimate {Y Z W : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedAddCommGroup W] {A : ℕ → E → Y} {B : ℕ → E → Z} {G : ℕ → E → W}
    (ha : LC A) (hb : LC B) (s : ℝ)
    (est : ∀ (m n : ℕ) (R M : ℝ), 0 ≤ M →
      (∀ z, ‖z‖ ≤ R + s → ‖A m z - A n z‖ ≤ M) →
      (∀ z, ‖z‖ ≤ R + s → ‖B m z - B n z‖ ≤ M) →
      ∀ x, ‖x‖ ≤ R → ‖G m x - G n x‖ ≤ gradC * M) : LC G := by
  intro R
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have h0 := grad_nn
  let δ := ε / (gradC + 1)
  have hd : 0 < δ := div_pos hε (by linarith)
  have he : gradC * δ < ε := by
    have : (gradC + 1) * δ = ε := mul_div_cancel₀ ε (by linarith)
    linarith
  obtain ⟨i, hi⟩ := Metric.uniformCauchySeqOn_iff.mp (ha (R + s)) δ hd
  obtain ⟨j, hj⟩ := Metric.uniformCauchySeqOn_iff.mp (hb (R + s)) δ hd
  refine ⟨max i j, ?_⟩
  intro m hm n hn x hx
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (est m n R δ hd.le ?_ ?_ x (by simpa using hx)) he
  · intro z hz
    rw [← dist_eq_norm]
    exact (hi _ hm₁ _ hn₁ z (by simpa using hz)).le
  · intro z hz
    rw [← dist_eq_norm]
    exact (hj _ hm₂ _ hn₂ z (by simpa using hz)).le

lemma lc_grad {F : ℕ → E → ℝ} (hf : ∀ n, ContDiff ℝ 2 (F n)) (a : LC F)
    (b : LC (fun n => Δ (F n))) : LC (fun n => fderiv ℝ (F n)) := by
  refine lc_estimate a b 2 ?_
  intro m n R M hm h1 h2 x hx
  have h := grad_bound (f := F m - F n) ((hf m).sub (hf n)) hm
    (fun z hz => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using h1 z hz)
    (fun z hz => by
      rw [(hf m).contDiffAt.laplacian_sub (hf n).contDiffAt]
      simpa only [Real.norm_eq_abs] using h2 z hz) hx
  rwa [fderiv_sub ((hf m).differentiable (by norm_num) x)
    ((hf n).differentiable (by norm_num) x)] at h

end

section

lemma lc_hess {F : ℕ → E → ℝ} (hf : ∀ n, ContDiff ℝ 2 (F n))
    (hd : ∀ n, Differentiable ℝ (Δ (F n))) (a : LC (fun n => fderiv ℝ (F n)))
    (b : LC (fun n => fderiv ℝ (Δ (F n)))) :
    LC (fun n => fderiv ℝ (fderiv ℝ (F n))) := by
  refine lc_estimate a b 3 ?_
  intro m n R M hm h1 h2 x hx
  have hdf (k : ℕ) := (hf k).differentiable (by norm_num)
  have he : Δ (F m - F n) = Δ (F m) - Δ (F n) :=
    funext fun _ => (hf m).contDiffAt.laplacian_sub (hf n).contDiffAt
  have eq : fderiv ℝ (F m - F n) = fderiv ℝ (F m) - fderiv ℝ (F n) :=
    funext fun z => fderiv_sub (hdf m z) (hdf n z)
  have h := hess_bound (f := F m - F n) ((hf m).sub (hf n))
    (by rw [he]; exact (hd m).sub (hd n)) hm (by rw [eq]; exact h1)
    (fun z hz => by rw [he, fderiv_sub (hd m z) (hd n z)]; exact h2 z hz) hx
  rwa [eq, fderiv_sub ((df_one (hf m)).differentiable_one x)
    ((df_one (hf n)).differentiable_one x)] at h

lemma derivative_limit {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : ℕ → E → Y} {f : E → Y} (hf : ∀ n, ContDiff ℝ 1 (F n))
    (a : Local F f) (b : LC (fun n => fderiv ℝ (F n))) :
    ContDiff ℝ 1 f ∧ Local (fun n => fderiv ℝ (F n)) (fderiv ℝ f) := by
  obtain ⟨g,hg⟩ := local_of_lc b (fun n => (hf n).continuous_fderiv one_ne_zero)
  have hd (x : E) : HasFDerivAt f (g x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hg.lu.tendstoLocallyUniformlyOn
      (fun n z _ => ((hf n).differentiable_one z).hasFDerivAt)
      (fun z _ => a.at_point z) (mem_univ _)
  have eq : fderiv ℝ f = g := funext fun z => (hd z).fderiv
  rw [eq]
  refine ⟨?_, hg⟩
  rw [contDiff_one_iff_fderiv, eq]
  exact ⟨fun z => (hd z).differentiableAt, hg.ct⟩

end

section

structure First (U : ℕ → E → ℝ) (u : E → ℝ) : Prop where
  reg : ∀ n, ContDiff ℝ 1 (U n)
  reglim : ContDiff ℝ 1 u
  base : Local U u
  der : Local (fun n => fderiv ℝ (U n)) (fderiv ℝ u)

variable {U V : ℕ → E → ℝ} {u v : E → ℝ}

lemma first_of_lap (hf : ∀ n, ContDiff ℝ 2 (U n)) (a : Local U u)
    (b : Local (fun n => Δ (U n)) v) : First U u := by
  have h (n) : ContDiff ℝ 1 (U n) := (hf n).of_le (by norm_num)
  obtain ⟨hc,hd⟩ := derivative_limit h a (lc_grad hf a.lc b.lc)
  exact ⟨h,hc,a,hd⟩

lemma First.subseq (a : First U u) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    First (fun n => U (σ n)) u :=
  ⟨fun n => a.reg (σ n), a.reglim, a.base.subseq hs, a.der.subseq hs⟩

/-- Once the functions and the right hand sides converge locally in C¹,
the Hessian estimate gives local C² convergence and identifies the trace. -/
lemma compact_limit (hf : ∀ n, ContDiff ℝ 2 (U n)) (a : First U u)
    (b : First (fun n => Δ (U n)) v) :
    ContDiff ℝ 2 u ∧ ∀ x, Δ u x = v x := by
  have hess := lc_hess hf (fun n => (b.reg n).differentiable_one) a.der.lc b.der.lc
  obtain ⟨hd, hdd⟩ := derivative_limit (fun n => df_one (hf n)) a.der hess
  constructor
  · exact (contDiff_succ_iff_fderiv (n := 1)).mpr
      ⟨a.reglim.differentiable_one, by simp, hd⟩
  intro x
  refine tendsto_nhds_unique (f := fun n => Δ (U n) x) ?_ (b.base.at_point x)
  simp_rw [trace]
  apply tendsto_finsetSum
  intro i _
  have he := ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (frame i)).continuous.tendsto _).comp
    (hdd.at_point x)
  exact ((ContinuousLinearMap.apply ℝ ℝ (frame i)).continuous.tendsto _).comp he

end

section

variable {U V : ℕ → E → ℝ} {u v : E → ℝ}

lemma First.const (c : ℝ) : First (fun _ _ => c) (fun _ => c) :=
  ⟨fun _ => contDiff_const, contDiff_const,
    ⟨continuous_const, fun _ => tendsto_const_nhds⟩,
    ⟨contDiff_const.continuous_fderiv (show (1 : ℕ∞ω) ≠ 0 from one_ne_zero),
      fun _ => by simp⟩⟩

lemma First.add (a : First U u) (b : First V v) :
    First (fun n x => U n x + V n x) (fun x => u x + v x) := by
  have hc := a.reglim.add b.reglim
  refine ⟨fun n => (a.reg n).add (b.reg n), hc,
    ⟨hc.continuous, fun x => (a.base.lim x).add (b.base.lim x)⟩,
    ⟨hc.continuous_fderiv one_ne_zero, fun x => ?_⟩⟩
  simp_rw [fderiv_fun_add ((a.reg _).differentiable_one _) ((b.reg _).differentiable_one _),
    fderiv_fun_add (a.reglim.differentiable_one _) (b.reglim.differentiable_one _)]
  exact (a.der.lim x).add (b.der.lim x)

lemma First.sub (a : First U u) (b : First V v) :
    First (fun n x => U n x - V n x) (fun x => u x - v x) := by
  have hc := a.reglim.sub b.reglim
  refine ⟨fun n => (a.reg n).sub (b.reg n), hc,
    ⟨hc.continuous, fun x => (a.base.lim x).sub (b.base.lim x)⟩,
    ⟨hc.continuous_fderiv one_ne_zero, fun x => ?_⟩⟩
  simp_rw [fderiv_fun_sub ((a.reg _).differentiable_one _) ((b.reg _).differentiable_one _),
    fderiv_fun_sub (a.reglim.differentiable_one _) (b.reglim.differentiable_one _)]
  exact (a.der.lim x).sub (b.der.lim x)

lemma First.mul (a : First U u) (b : First V v) :
    First (fun n x => U n x * V n x) (fun x => u x * v x) := by
  have hc := a.reglim.mul b.reglim
  refine ⟨fun n => (a.reg n).mul (b.reg n), hc,
    ⟨hc.continuous, fun x => (a.base.lim x).mul (b.base.lim x)⟩,
    ⟨hc.continuous_fderiv one_ne_zero, fun x => ?_⟩⟩
  simp_rw [fderiv_fun_mul ((a.reg _).differentiable_one _) ((b.reg _).differentiable_one _),
    fderiv_fun_mul (a.reglim.differentiable_one _) (b.reglim.differentiable_one _)]
  exact ((a.base.lim x).smul (b.der.lim x)).add ((b.base.lim x).smul (a.der.lim x))

end

section

/-! Sequential compactness by extraction on a countable dense set. -/

def boundedOnBalls (U : ℕ → E → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ n z, ‖z‖ ≤ R → |U n z| ≤ M

variable {U : ℕ → E → ℝ} {u : E → ℝ}

lemma equi_of_lap (hf : ∀ n, ContDiff ℝ 2 (U n)) (hu : boundedOnBalls U)
    (hl : boundedOnBalls (fun n => Δ (U n))) : Equicontinuous U := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  let R := ‖x‖ + 1
  have hx : ‖x‖ < R := by unfold R; linarith
  have hr : 0 ≤ R + 1 := by linarith [norm_nonneg x]
  obtain ⟨M,hm,a⟩ := hu (R + 1) hr
  obtain ⟨L,hl',b⟩ := hl (R + 1) hr
  have hs : Continuous (fun y : E => gradC * (M + L) * ‖x - y‖) := by fun_prop
  have he : gradC * (M + L) * ‖x - x‖ < ε := by simpa
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx),
    hs.continuousAt.eventually (gt_mem_nhds he)] with y hy hxy
  intro n
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (interior_lip (hf n) (add_nonneg hm hl')
    (fun z hz => (a n z hz).trans (le_add_of_nonneg_right hl'))
    (fun z hz => (b n z hz).trans (le_add_of_nonneg_left hm)) hx.le (le_of_lt hy)) hxy

lemma local_of_equi (he : Equicontinuous U)
    (ht : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (u x))) : Local U u := by
  refine ⟨(tendsto_pi_nhds.mpr ht).continuous_of_equicontinuous he, fun x => ?_⟩
  apply tendsto_of_tendsto_of_dist ((ht x).comp tendsto_fst)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_snd.eventually
    (Metric.equicontinuousAt_iff_right.mp (he x) ε hε)] with p hp
  simpa only [Function.comp_apply, Real.dist_eq, sub_zero, abs_abs] using hp p.1

end

section

lemma extract {U : ℕ → E → ℝ} (hu : boundedOnBalls U) (he : Equicontinuous U) :
    ∃ (σ : ℕ → ℕ) (u : E → ℝ), StrictMono σ ∧ Local (fun n => U (σ n)) u := by
  let d := TopologicalSpace.denseSeq E
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq E
  have hb (i : ℕ) : ∃ M : ℝ, ∀ n, U n (d i) ∈ Icc (-M) M := by
    obtain ⟨M,_,h⟩ := hu _ (norm_nonneg (d i))
    exact ⟨M, fun n => abs_le.mp (h n _ le_rfl)⟩
  choose M hm using hb
  have hcomp := isCompact_univ_pi (fun i => isCompact_Icc (a := -M i) (b := M i))
  obtain ⟨b,_,σ,hσ,ht⟩ := hcomp.tendsto_subseq (x := fun n i => U n (d i))
    (fun n i _ => hm i n)
  have hc (x : E) : CauchySeq (fun n => U (σ n) x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have h3 : 0 < ε / 3 := by linarith
    obtain ⟨δ,hδ,h⟩ := Metric.equicontinuousAt_iff.mp (he x) _ h3
    obtain ⟨i,hi⟩ := hd.exists_dist_lt x hδ
    have hi' := h (d i) (by rwa [dist_comm])
    have ht' : Tendsto (fun n => U (σ n) (d i)) atTop (𝓝 (b i)) :=
      tendsto_pi_nhds.mp ht i
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht'.cauchySeq _ h3
    refine ⟨N, fun m h1 n h2 => ?_⟩
    refine lt_of_le_of_lt (dist_triangle4 _ (U (σ m) (d i)) (U (σ n) (d i)) _) ?_
    rw [dist_comm (U (σ n) (d i)) (U (σ n) x)]
    linarith [hi' (σ m), hi' (σ n), hN m h1 n h2]
  choose u hu' using fun x => cauchySeq_tendsto_of_complete (hc x)
  exact ⟨σ, u, hσ, local_of_equi (he.comp σ) hu'⟩

end

section

/-! The cubic and its secant coefficient. -/

def cube (t : ℝ) := t * t * t - t

def coeff (a b : ℝ) := a * a + a * b + b * b - 1

lemma coeff_diag (a : ℝ) : coeff a a = 3 * a ^ 2 - 1 := by unfold coeff; ring

lemma cube_sub (a b : ℝ) : cube b - cube a = coeff a b * (b - a) := by
  unfold cube coeff
  ring

lemma coeff_bound {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |coeff a b| ≤ 3 * B ^ 2 + 1 := by
  have hb0 := (abs_nonneg a).trans ha
  have hh {x y : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) : |x * y| ≤ B ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hx hy (abs_nonneg _) hb0
  unfold coeff
  refine (abs_sub _ _).trans ?_
  rw [abs_one]
  have h := abs_add_le (a * a + a * b) (b * b)
  linarith [abs_add_le (a * a) (a * b), hh ha ha, hh ha hb, hh hb hb]

structure Allen (u : E → ℝ) (B : ℝ) : Prop where
  reg : ContDiff ℝ 2 u
  bd : ∀ x, |u x| ≤ B
  eqn : ∀ x, Δ u x = cube (u x)

lemma Allen.move {u : E → ℝ} {B : ℝ} (h : Allen u B) (a : E) :
    Allen (fun x => u (x + a)) B :=
  ⟨translate h.reg a, fun x => h.bd (x + a), fun x => (lap_translate u a x).trans (h.eqn _)⟩

lemma allen_equi {U : ℕ → E → ℝ} {B : ℝ} (h : ∀ n, Allen (U n) B) : Equicontinuous U := by
  have h0 := (abs_nonneg _).trans ((h 0).bd 0)
  refine equi_of_lap (fun n => (h n).reg)
    (fun _ _ => ⟨B, h0, fun n x _ => (h n).bd x⟩) ?_
  intro R _
  refine ⟨B ^ 3 + B, by positivity, ?_⟩
  intro n z _
  dsimp only
  rw [(h n).eqn z, show cube (U n z) = U n z ^ 3 - U n z by unfold cube; ring]
  refine (abs_sub _ _).trans (add_le_add ?_ ((h n).bd z))
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((h n).bd z) _

end

section

lemma allen_limit {U : ℕ → E → ℝ} {v : E → ℝ} {B : ℝ} (hu : ∀ n, Allen (U n) B)
    (ht : ∀ x, Tendsto (fun n => U n x) atTop (𝓝 (v x))) :
    First U v ∧ Allen v B := by
  have a := local_of_equi (allen_equi hu) ht
  have he : (fun n => Δ (U n)) = fun n x => cube (U n x) :=
    funext fun n => funext (hu n).eqn
  have b : Local (fun n => Δ (U n)) (fun x => cube (v x)) := by
    rw [he]
    refine ⟨?_, fun x => ?_⟩
    · exact ((a.ct.mul a.ct).mul a.ct).sub a.ct
    · have h := a.lim x
      exact ((h.mul h).mul h).sub h
  have hf := first_of_lap (fun n => (hu n).reg) a b
  have hg : First (fun n => Δ (U n)) (fun x => cube (v x)) := by
    rw [he]
    exact ((hf.mul hf).mul hf).sub hf
  obtain ⟨h1,h2⟩ := compact_limit (fun n => (hu n).reg) hf hg
  exact ⟨hf,h1,fun x => le_of_tendsto' (ht x).abs (fun n => (hu n).bd x),h2⟩

def normalized (u v : E → ℝ) : E → ℝ := (v 0 - u 0)⁻¹ • (v - u)

lemma normed_solution {u v : E → ℝ} {B : ℝ} (hu : Allen u B) (hv : Allen v B)
    (h : ∀ x, u x < v x) :
    ContDiff ℝ 2 (normalized u v) ∧ (∀ x, 0 < normalized u v x) ∧ normalized u v 0 = 1 ∧
    ∀ x, Δ (normalized u v) x = coeff (u x) (v x) * normalized u v x := by
  have h0 : 0 < v 0 - u 0 := sub_pos.mpr (h 0)
  have hd : ContDiff ℝ 2 (v - u) := hv.reg.sub hu.reg
  unfold normalized
  refine ⟨contDiff_const.smul hd, ?_, ?_, ?_⟩
  · intro x
    exact mul_pos (inv_pos.mpr h0) (sub_pos.mpr (h x))
  · exact inv_mul_cancel₀ h0.ne'
  · intro x
    rw [laplacian_smul _ hd.contDiffAt, hv.reg.contDiffAt.laplacian_sub hu.reg.contDiffAt,
      hv.eqn, hu.eqn, cube_sub]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

end

section

lemma positive_compact {W : ℕ → E → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (hc : ∀ n, ContDiff ℝ 2 (W n)) (hp : ∀ n z, 0 < W n z)
    (ho : ∀ n, W n 0 = 1) (hb : ∀ n z, |Δ (W n) z| ≤ K * W n z) :
    ∃ (σ : ℕ → ℕ) (w : E → ℝ),
      StrictMono σ ∧ Local (fun n => W (σ n)) w ∧ ∀ x, 0 < w x := by
  have hw : boundedOnBalls W := by
    intro R hr
    obtain ⟨C,hc',h⟩ := compare_positive hk hr
    refine ⟨C,hc'.le,fun n z hz => ?_⟩
    have e := h (W n) (hc n) (hp n) (hb n) z 0 (by simpa)
    rwa [abs_of_pos (hp n z), ← mul_one C, ← ho n]
  have hd : boundedOnBalls (fun n => Δ (W n)) := by
    intro R hr
    obtain ⟨M,hm,h⟩ := hw R hr
    refine ⟨K * M, mul_nonneg hk hm, fun n z hz => ?_⟩
    exact (hb n z).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h n z hz)) hk)
  obtain ⟨σ,w,hs,hl⟩ := extract hw (equi_of_lap hc hw hd)
  refine ⟨σ,w,hs,hl,fun x => ?_⟩
  obtain ⟨C,hc',h⟩ := compare_positive hk (norm_nonneg x)
  have hx : 1 ≤ C * w x := by
    refine ge_of_tendsto' ((hl.at_point x).const_mul C) ?_
    intro n
    rw [← ho (σ n)]
    exact h _ (hc _) (hp _) (hb _) 0 x (by simp)
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hx) hc'.le

end

section

lemma linear_limit {U V W : ℕ → E → ℝ} {v w : E → ℝ}
    (a : First U v) (b : First V v) (c : Local W w) (hc : ∀ n, ContDiff ℝ 2 (W n))
    (he : ∀ n z, Δ (W n) z = coeff (U n z) (V n z) * W n z) :
    ContDiff ℝ 2 w ∧ ∀ x, Δ w x + (1 - 3 * v x ^ 2) * w x = 0 := by
  have hp : First (fun n z => coeff (U n z) (V n z)) (fun z => coeff (v z) (v z)) :=
    (((a.mul a).add (a.mul b)).add (b.mul b)).sub (First.const 1)
  have h : (fun n => Δ (W n)) = fun n z => coeff (U n z) (V n z) * W n z :=
    funext fun n => funext (he n)
  have hl : Local (fun n => Δ (W n)) (fun z => coeff (v z) (v z) * w z) := by
    rw [h]
    exact ⟨hp.base.ct.mul c.ct, fun x => (hp.base.lim x).mul (c.lim x)⟩
  have first := first_of_lap hc c hl
  have hel : First (fun n => Δ (W n)) (fun z => coeff (v z) (v z) * w z) := by
    rw [h]
    exact hp.mul first
  obtain ⟨hr,heq⟩ := compact_limit hc first hel
  refine ⟨hr, fun x => ?_⟩
  rw [heq, coeff_diag]
  ring

lemma stable_limit {U V : ℕ → E → ℝ} {v : E → ℝ} {B : ℝ}
    (hu : ∀ n, Allen (U n) B) (hv : ∀ n, Allen (V n) B)
    (inc : ∀ n z, U n z < V n z) (a : First U v) (b : First V v) :
    ∃ w : E → ℝ, ContDiff ℝ 2 w ∧ (∀ x, 0 < w x) ∧
      ∀ x, Δ w x + (1 - 3 * v x ^ 2) * w x = 0 := by
  let W (n : ℕ) := normalized (U n) (V n)
  have hw (n) := normed_solution (hu n) (hv n) (inc n)
  have hd (n) : ContDiff ℝ 2 (W n) := (hw n).1
  have hp (n z) : 0 < W n z := (hw n).2.1 z
  have he (n z) : Δ (W n) z = coeff (U n z) (V n z) * W n z := (hw n).2.2.2 z
  have hh (n z) : |Δ (W n) z| ≤ (3 * B ^ 2 + 1) * W n z := by
    rw [he, abs_mul, abs_of_pos (hp n z)]
    exact mul_le_mul_of_nonneg_right (coeff_bound ((hu n).bd z) ((hv n).bd z)) (hp n z).le
  obtain ⟨σ,w,hs,hlim,hpos⟩ := positive_compact (by positivity) hd hp
    (fun n => (hw n).2.2.1) hh
  obtain ⟨hr,hg⟩ := linear_limit (a.subseq hs) (b.subseq hs) hlim
    (fun n => hd (σ n)) (fun n => he (σ n))
  exact ⟨w,hr,hpos,hg⟩

end

section

/-- No assumption on the sequence a is needed. Equicontinuity makes the
two sequences of translates, at spacings 1/(n+1), have the same limit. -/
lemma translated_limit {u v : E → ℝ} {B : ℝ} (hu : Allen u B) (e : E)
    (hm : ∀ x, StrictMono (fun t : ℝ => u (x + t • e))) (a : ℕ → ℝ)
    (ht : ∀ x, Tendsto (fun n => u (x + a n • e)) atTop (𝓝 (v x))) :
    Allen v B ∧ ∃ w : E → ℝ, ContDiff ℝ 2 w ∧ (∀ x, 0 < w x) ∧
      ∀ x, Δ w x + (1 - 3 * v x ^ 2) * w x = 0 := by
  let U (n : ℕ) (x : E) := u (x + a n • e)
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let V (n : ℕ) (x : E) := U n (x + δ n • e)
  have hU (n) : Allen (U n) B := hu.move _
  have hV (n) : Allen (V n) B := (hU n).move _
  have inc (n : ℕ) (x : E) : U n x < V n x := by
    have hd : 0 < δ n := by unfold δ; positivity
    have h := hm x (show a n < δ n + a n by linarith)
    simpa only [add_smul, ← add_assoc] using h
  obtain ⟨hu',hv⟩ := allen_limit hU ht
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' (x : E) : Tendsto (fun n => V n x) atTop (𝓝 (v x)) := by
    have h : Tendsto (fun n => x + δ n • e) atTop (𝓝 x) := by
      simpa using (hδ.smul_const e).const_add x
    exact (hu'.base.lim x).comp (tendsto_id.prodMk h)
  exact ⟨hv, stable_limit hU hV inc hu' (allen_limit hV ht').1⟩

end

end
end Layer

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_four_R1_H2_R1.H1 := by
  intro u v hu hmono a ht
  obtain ⟨hc, ⟨B, hb⟩, he⟩ := hu
  have h : Layer.Allen u B := by
    refine ⟨hc, hb, fun x => ?_⟩
    unfold Layer.cube
    linear_combination he x
  obtain ⟨hv, hw⟩ := Layer.translated_limit h (EuclideanSpace.single 0 1)
    (OMA.R_DeGiorgi_DeGiorgi_four_R1_H2_R1.vertical hmono) a ht
  refine ⟨⟨hv.reg, ⟨B, hv.bd⟩, fun x => ?_⟩, hw⟩
  rw [hv.eqn, Layer.cube]
  ring
