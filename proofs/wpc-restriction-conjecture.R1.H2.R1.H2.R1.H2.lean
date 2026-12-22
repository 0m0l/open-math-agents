import OMAReductions.R_wpc_restriction_conjecture_R1_H2_R1_H2_R1

-- Credit: @longvvy

/-!
# The Stein–Tomas endpoint for the sphere

Start with the Fourier integral of a complex power of
`1 - ‖x‖²` on the unit ball. Integration by parts gives a radial differential
equation and two identities lowering the power. A finite number of these
steps continues the kernel across the whole strip. Our normalization fixes
its value at the origin, so monotonicity of the radial energy gives a bound
uniform in the frequency and the imaginary part of the parameter.

At zero the kernel is a nonzero multiple of the spherical Fourier integral.
On the right boundary it is a weighted ball integral. On each translate of
the lattice 2πℤⁿ, orthogonality on the cube controls the latter. We apply
the three-lines theorem to finite sums, use duality, then integrate over
the translates to obtain the estimate on ℝⁿ.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace SteinTomas

/- Radial Fourier kernels and descent in the dimension parameter. -/
structure Radial (c : ℝ) (b : ℂ) (f g : ℝ → ℂ) : Prop where
  fst : ∀ t, HasDerivAt f (g t) t
  snd : ∀ t, ∃ h : ℂ, HasDerivAt g h t ∧ t * h + b * g t + c * t * f t = 0
  zero : g 0 = 0

def down (c : ℝ) (b w : ℂ) (p : (ℝ → ℂ) × (ℝ → ℂ)) :
    (ℝ → ℂ) × (ℝ → ℂ) :=
  (fun t => w * ((b - 1) * p.1 t + t * p.2 t), fun t => w * (-c * (t : ℂ) * p.1 t))

lemma Radial.downward {c : ℝ} {b : ℂ} {p : (ℝ → ℂ) × (ℝ → ℂ)}
    (h : Radial c b p.1 p.2) (w : ℂ) :
    Radial c (b-2) (down c b w p).1 (down c b w p).2 := by
  constructor
  · intro t
    obtain ⟨v, hv, e⟩ := h.snd t
    have hi : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    convert ((((h.fst t).const_mul (b-1)).add (hi.mul hv)).const_mul w) using 1 <;> try rfl
    change w * (-↑c * (t : ℂ) * p.1 t) = _
    linear_combination -w * e
  · intro t
    have hi : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    refine ⟨_, (((hi.const_mul (-(c : ℂ))).mul (h.fst t)).const_mul w), ?_⟩
    dsimp [down]
    ring
  · simp [down]

lemma energySign {t c : ℝ} {b f g v : ℂ} (ht : 0 < t) (hb : 0 ≤ b.re)
    (e : t * v + b * g + c * t * f = 0) :
    c * (2 * ⟪f, g⟫_ℝ) + 2 * ⟪g, v⟫_ℝ ≤ 0 := by
  have e' := congrArg Complex.re (congrArg (fun x : ℂ => x * conj g) e)
  change c * (2 * (g * conj f).re) + 2 * (v * conj g).re ≤ 0
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, Complex.zero_re] at e' ⊢
  apply nonpos_of_mul_nonpos_right _ ht
  linear_combination 2 * e' + 2 * (neg_nonpos.mpr (mul_nonneg hb (add_nonneg (sq_nonneg g.re) (sq_nonneg g.im))))

lemma Radial.bound {c : ℝ} {b : ℂ} {f g : ℝ → ℂ}
    (h : Radial c b f g) (hc : 0 ≤ c) (hb : 0 ≤ b.re) : ‖f 1‖ ≤ ‖f 0‖ := by
  let E := fun t => c * ‖f t‖ ^ 2 + ‖g t‖ ^ 2
  have hE (t : ℝ) : DifferentiableAt ℝ E t := by
    obtain ⟨_,hv,_⟩ := h.snd t
    exact (((h.fst t).norm_sq.const_mul c).add hv.norm_sq).differentiableAt
  have mono : AntitoneOn E (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t _ =>
      (hE t).continuousAt.continuousWithinAt) (fun t _ => (hE t).differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    obtain ⟨v,hv,e⟩ := h.snd t
    rw [show deriv E t = _ from (((h.fst t).norm_sq.const_mul c).add hv.norm_sq).deriv]
    exact energySign ht hb e
  have le (t : ℝ) (ht : 0 ≤ t) := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  rcases hc.eq_or_lt with eq | pos
  · have hf : f 1 = f 0 := by
      refine constant_of_derivWithin_zero (a := (0:ℝ)) (b := 1) (f := f)
        (fun t _ => (h.fst t).differentiableAt.differentiableWithinAt) ?_ 1 (by simp)
      intro t ht
      rw [(h.fst t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t (Ico_subset_Icc_self ht))]
      have z := le t ht.1
      simp only [E, ← eq, h.zero, zero_mul, zero_add, norm_zero] at z
      exact norm_le_zero_iff.mp (le_of_sq_le_sq z le_rfl)
    rw [hf]
  · have z := le 1 zero_le_one
    simp only [E, h.zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at z
    exact le_of_sq_le_sq (le_of_mul_le_mul_left ((le_add_of_nonneg_right
      (sq_nonneg _)).trans z) pos) (norm_nonneg _)

/- Differentiation at the boundary and integration by parts. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def cut (z : ℂ) (x : ℝ) := (↑(max x 0) : ℂ) ^ z

lemma cut_out {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : x ≤ 0) : cut z x = 0 := by
  simpa [cut, max_eq_right hx] using Complex.zero_cpow (ne_of_apply_ne Complex.re hz.ne' : z ≠ 0)

lemma cut_cont {z : ℂ} (hz : 0 < z.re) : Continuous (cut z) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : ContinuousAt (fun t : ℝ => (↑(max t 0) : ℂ)) x := by fun_prop
  rcases le_or_gt x 0 with hx | hx
  · have h0 := Complex.continuousAt_cpow_zero_of_re_pos hz
    have eq : (0,z) = ((↑(max x 0) : ℂ), z) := by simp [max_eq_right hx]
    rw [eq] at h0
    have h' := h.prodMk (continuousAt_const (y := z))
    exact (show ContinuousAt (fun p : ℂ × ℂ => p.1 ^ p.2)
      ((fun t : ℝ => ((↑(max t 0) : ℂ),z)) x) from h0).comp (f := fun t : ℝ => ((↑(max t 0) : ℂ),z)) h'
  · exact h.cpow continuousAt_const (by simp [Complex.ofReal_mem_slitPlane, hx])

lemma cut_deriv {z : ℂ} (hz : 0 < z.re) (x : ℝ) :
    HasDerivAt (cut (z+1)) ((z+1) * cut z x) x := by
  have hz1 : 0 < (z+1).re := by simp; linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [cut_out hz hx.le, mul_zero]
    exact (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq
      ((gt_mem_nhds hx).mono fun y hy => cut_out hz1 (le_of_lt hy))
  · rw [cut_out hz le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (cut z) (𝓝[≠] 0) (𝓝 0) := by
      simpa [cut_out hz le_rfl] using ((cut_cont hz).tendsto 0).mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [zero_add, cut_out hz1 le_rfl, sub_zero, Complex.real_smul]
    rcases le_or_gt y 0 with h | h
    · simp [cut_out hz h, cut_out hz1 h]
    · have ne : (y : ℂ) ≠ 0 := by exact_mod_cast h.ne'
      simp only [cut, max_eq_left h.le, Complex.cpow_add _ _ ne,
        Complex.cpow_one, Complex.ofReal_inv]
      field_simp
  · have h := hasDerivAt_ofReal_cpow_const hx.ne'
      (ne_of_apply_ne Complex.re hz1.ne' : z+1 ≠ 0)
    simp only [add_sub_cancel_right] at h
    rw [show cut z x = (x:ℂ)^z by simp [cut, max_eq_left hx.le]]
    exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => by
      simp [cut, max_eq_left (le_of_lt hy : (0:ℝ) ≤ y)])

def weight (z : ℂ) (x : V n) := cut z (1-‖x‖^2)
def wave (u : V n) (t : ℝ) (x : V n) := Complex.exp (Complex.I * t * ⟪u,x⟫_ℝ)

lemma weight_cont {z : ℂ} (hz : 0 < z.re) : Continuous (weight (n:=n) z) :=
  (cut_cont hz).comp (by fun_prop : Continuous (fun x : V n => 1-‖x‖^2))

lemma wave_cont (u : V n) (t : ℝ) : Continuous (wave u t) := by unfold wave; fun_prop

lemma weight_out {z : ℂ} (hz : 0 < z.re) {x : V n} (hx : x ∉ ball 0 1) :
    weight z x = 0 := by
  simp only [mem_ball, dist_zero_right, not_lt] at hx
  exact cut_out hz (by nlinarith)

lemma line_weight {z : ℂ} (hz : 0 < z.re) (x v : V n) :
    HasLineDerivAt ℝ (weight (z+1)) (-2 * (z+1) * weight z x * ⟪x,v⟫_ℝ) x v := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have a := ((h.norm_sq).const_sub 1)
  have b := (cut_deriv hz _).scomp (0:ℝ) a
  unfold HasLineDerivAt weight
  simp only [zero_smul, add_zero, one_smul, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat] at b
  convert b using 1 <;> first | rfl | ring

lemma line_wave (u x v : V n) (t : ℝ) :
    HasLineDerivAt ℝ (wave u t) (Complex.I*t*⟪u,v⟫_ℝ * wave u t x) x v := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have a := (((hasDerivAt_const (0:ℝ) u).inner ℝ h).ofReal_comp.const_mul (Complex.I*t)).cexp
  simp only [zero_smul, add_zero, one_smul, inner_zero_left, add_zero] at a
  rw [mul_comm]
  exact a

lemma wt_int {z : ℂ} (hz : 0 < z.re) {f : V n → ℂ} (hf : Continuous f) :
    Integrable (fun x => weight z x * f x) := by
  apply ((weight_cont hz).mul hf).integrable_of_hasCompactSupport
  exact HasCompactSupport.intro (isCompact_closedBall (0 : V n) 1)
    (fun x hx => by simp [weight_out hz (x := x) (fun h => hx (ball_subset_closedBall h))])

lemma parts {z : ℂ} (hz : 0 < z.re) {v : V n} {f g : V n → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hd : ∀ x, HasLineDerivAt ℝ f (g x) x v) :
    (∫ x, weight (z+1) x * g x) =
      2 * (z+1) * ∫ x, weight z x * ((⟪x,v⟫_ℝ : ℂ) * f x) := by
  have hz1 : 0 < (z+1).re := by simp; linarith
  have h := (wt_int hz (show Continuous (fun x : V n => (⟪x,v⟫_ℝ : ℂ) * f x)
    from (by fun_prop))).const_mul (-2 * (z+1))
  have hi : Integrable (fun x => -2 * (z+1) * weight z x * ⟪x,v⟫_ℝ * f x) :=
    h.congr (Eventually.of_forall fun x => by dsimp; ring)
  refine (integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) hi (wt_int hz1 hg) (wt_int hz1 hf)
    (fun x _ => line_weight hz x v) (fun x _ => hd x)).trans ?_
  rw [← integral_const_mul, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  change -(-2 * (z+1) * weight z x * ⟪x,v⟫_ℝ * f x) = _
  ring

def base (z : ℂ) (u : V n) (t : ℝ) := ∫ x, weight z x * wave u t x
def moment (z : ℂ) (u : V n) (t : ℝ) :=
  ∫ x, weight z x * (Complex.I * ⟪u,x⟫_ℝ * wave u t x)

@[simp] lemma wave_norm (u : V n) (t : ℝ) (x : V n) : ‖wave u t x‖ = 1 := by
  simp [wave, Complex.norm_exp]

lemma base_deriv {z : ℂ} (hz : 0 < z.re) (u : V n) (t : ℝ) :
    HasDerivAt (base z u) (moment z u t) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => weight z x * wave u t x)
    (F' := fun t x => weight z x * (Complex.I * ⟪u,x⟫_ℝ * wave u t x))
    (bound := fun x => ‖weight z x * (Complex.I * ⟪u,x⟫_ℝ)‖)
    univ_mem (Eventually.of_forall fun s => (wt_int hz (wave_cont u s)).aestronglyMeasurable)
    (wt_int hz (wave_cont u t)) (wt_int hz (by unfold wave; fun_prop)).aestronglyMeasurable
    ?_ (wt_int hz (by fun_prop)).norm ?_).2
  · exact Eventually.of_forall fun x s _ => by simp
  · refine Eventually.of_forall fun x s _ => ?_
    have hi : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := by
      simpa using (hasDerivAt_id' s).ofReal_comp
    unfold wave
    convert (((hi.const_mul Complex.I).mul_const (⟪u,x⟫_ℝ : ℂ)).cexp.const_mul
      (weight z x)) using 1 <;> first | rfl | ring

lemma moment_step {z : ℂ} (hz : 0 < z.re) (u : V n) (t : ℝ) :
    2 * (z+1) * moment z u t = -↑(‖u‖^2 : ℝ) * (t:ℂ) * base (z+1) u t := by
  have h := parts hz (wave_cont u t)
    (continuous_const.mul (wave_cont u t)) (fun x => line_wave u x u t)
  simp only [Pi.mul_apply] at h
  rw [show (fun x => weight (z+1) x * (Complex.I * t * ⟪u,u⟫_ℝ * wave u t x)) =
      fun x => Complex.I * t * ⟪u,u⟫_ℝ * (weight (z+1) x * wave u t x) by
        funext x; ring, integral_const_mul, real_inner_self_eq_norm_sq] at h
  unfold moment base
  rw [show (fun x => weight z x * (Complex.I * ⟪u,x⟫_ℝ * wave u t x)) =
      fun x => Complex.I * (weight z x * (↑⟪x,u⟫_ℝ * wave u t x)) by
        funext x; rw [real_inner_comm u x]; ring, integral_const_mul]
  linear_combination -Complex.I * h + (t * (↑(‖u‖^2 : ℝ) : ℂ) *
    (∫ x, weight (z+1) x * wave u t x)) * Complex.I_sq

/- Sum the directional identities over an orthonormal basis. -/
lemma weight_succ {z : ℂ} (hz : 0 < z.re) (x : V n) :
    weight (z+1) x = weight z x * (1-(↑(‖x‖^2 : ℝ) : ℂ)) := by
  by_cases h : x ∈ ball 0 1
  · simp only [mem_ball, dist_zero_right] at h
    have p : 0 < 1-‖x‖^2 := by nlinarith [norm_nonneg x]
    simp only [weight, cut, max_eq_left p.le, Complex.cpow_add _ _
      (show (↑(1-‖x‖^2 : ℝ) : ℂ) ≠ 0 by exact_mod_cast p.ne'), Complex.cpow_one]
    push_cast
    rfl
  · simp [weight_out hz h, weight_out (z:=z+1) (by simp; linarith) h]

lemma base_step {z : ℂ} (hz : 0 < z.re) (u : V n) (t : ℝ) :
    2 * (z+1) * base z u t =
      (n + 2*(z+1)) * base (z+1) u t + t * moment (z+1) u t := by
  have hz1 : 0 < (z+1).re := by simp; linarith
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let f := fun i x => (⟪e i,x⟫_ℝ : ℂ) * wave u t x
  let g := fun i x => wave u t x + (⟪e i,x⟫_ℝ : ℂ) *
    (Complex.I*t*⟪u,e i⟫_ℝ * wave u t x)
  have hf (i) : Continuous (f i) := by unfold f wave; fun_prop
  have hg (i) : Continuous (g i) := by unfold g wave; fun_prop
  have hd (i) (x : V n) : HasLineDerivAt ℝ (f i) (g i x) x (e i) := by
    have h := ((hasDerivAt_id' (0:ℝ)).smul_const (e i)).const_add x
    have a := ((hasDerivAt_const (0:ℝ) (e i)).inner ℝ h).ofReal_comp
    simp only [zero_smul, add_zero, one_smul, inner_zero_left, real_inner_self_eq_norm_sq,
      e.orthonormal.1 i, one_pow, Complex.ofReal_one] at a
    have b := a.mul (show HasDerivAt _ _ _ from line_wave u x (e i) t)
    simp only [one_mul, zero_smul, add_zero] at b
    exact b
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => parts hz (hf i) (hg i) (hd i))
  rw [← integral_finsetSum _ (fun i _ => wt_int hz1 (hg i)), ← Finset.mul_sum,
    ← integral_finsetSum _ (fun i _ => wt_int hz
      (show Continuous (fun x : V n => (⟪x,e i⟫_ℝ : ℂ) * f i x) by fun_prop))] at h
  have hL (x : V n) : ∑ i, weight (z+1) x * g i x =
      (n:ℂ) * (weight (z+1) x * wave u t x) +
      t * (weight (z+1) x * (Complex.I * ⟪u,x⟫_ℝ * wave u t x)) := by
    simp only [g, mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [← e.sum_inner_mul_inner u x, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hR (x : V n) : ∑ i, weight z x * ((⟪x,e i⟫_ℝ : ℂ) * f i x) =
      weight z x * wave u t x - weight (z+1) x * wave u t x := by
    rw [weight_succ hz, ← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner x x,
      Complex.ofReal_sum]
    calc _ = weight z x * (∑ i, (↑(⟪x,e i⟫_ℝ * ⟪e i,x⟫_ℝ) : ℂ)) * wave u t x := by
               simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul, f]
               apply Finset.sum_congr rfl
               intro i _
               ring
         _ = _ := by ring
  simp only [hL, hR] at h
  rw [integral_add ((wt_int hz1 (wave_cont u t)).const_mul _) ((wt_int hz1
      (by unfold wave; fun_prop)).const_mul _), integral_const_mul, integral_const_mul,
      integral_sub (wt_int hz (wave_cont u t)) (wt_int hz1 (wave_cont u t))] at h
  unfold base moment
  linear_combination -h

lemma base_radial {z : ℂ} (hz : 0 < z.re) (u : V n) :
    Radial (‖u‖^2) (n+1+2*z) (base z u) (moment z u) := by
  have hz1 : 0 < (z+1).re := by simp; linarith
  have ne : z+1 ≠ 0 := ne_of_apply_ne Complex.re hz1.ne'
  have eq : moment z u = fun t : ℝ => -↑(‖u‖^2 : ℝ) * (t:ℂ) * base (z+1) u t / (2*(z+1)) := by
    funext t
    rw [← moment_step hz, mul_comm]
    exact (mul_div_cancel_right₀ _ (by simp [ne])).symm
  constructor
  · exact base_deriv hz u
  · intro t
    have hi : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    rw [eq]
    refine ⟨_, ((hi.const_mul (-(↑(‖u‖^2 : ℝ) : ℂ))).mul
      (base_deriv hz1 u t)).div_const _, ?_⟩
    field_simp
    linear_combination (↑(‖u‖^2 : ℝ) : ℂ) * t * base_step hz u t
  · simp [eq]

/- Restriction to the open ball also gives the boundary values on Re z = 0. -/
abbrev D (n : ℕ) := ball (0 : V n) 1
def r (x : V n) := max (1-‖x‖^2) 0

lemma rpos {x : V n} (hx : x ∈ D n) : 0 < r x := by
  simp only [D, mem_ball, dist_zero_right] at hx
  exact lt_max_of_lt_left (by nlinarith [norm_nonneg x])

lemma rle (x : V n) : r x ≤ 1 :=
  max_le (by linarith [sq_nonneg ‖x‖]) zero_le_one

lemma wt_le {z : ℂ} (hz : 0 ≤ z.re) {x : V n} (hx : x ∈ D n) : ‖weight z x‖ ≤ 1 := by
  change ‖(↑(r x) : ℂ)^z‖ ≤ 1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (rpos hx)]
  exact Real.rpow_le_one (rpos hx).le (rle x) hz

lemma wt_log_le {z : ℂ} (hz : 1 ≤ z.re) {x : V n} (hx : x ∈ D n) :
    ‖weight z x * Complex.log ↑(r x)‖ ≤ 1 := by
  have h := rpos hx
  change ‖(↑(r x) : ℂ)^z * _‖ ≤ 1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h, ← Complex.ofReal_log h.le,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos h.le (rle x))]
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at a
  calc
    _ ≤ r x ^ (1:ℝ) * (r x)⁻¹ :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_ge h (rle x) hz) (by linarith)
        (neg_nonneg.mpr (Real.log_nonpos h.le (rle x))) (by positivity)
    _ = 1 := by rw [Real.rpow_one, mul_inv_cancel₀ h.ne']

lemma wt_meas (z : ℂ) : AEStronglyMeasurable (weight (n:=n) z) (volume.restrict (D n)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_ball
  intro x hx
  have a : Continuous (fun x : V n => (↑(r x) : ℂ)) := by unfold r; fun_prop
  exact (a.continuousAt.cpow continuousAt_const
    (Complex.ofReal_mem_slitPlane.mpr (rpos hx))).continuousWithinAt

lemma intD {f : V n → ℂ} (hf : Continuous f) : Integrable f (volume.restrict (D n)) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

def B (f : V n → ℂ) (z : ℂ) := ∫ x in D n, weight z x * f x

lemma Bcont {f : V n → ℂ} (hf : Continuous f) (z : ℂ) :
    ContinuousWithinAt (B f) {z : ℂ | 0 ≤ z.re} z := by
  refine continuousWithinAt_of_dominated
    (F := fun z x => weight z x * f x)
    (Eventually.of_forall fun z => (wt_meas z).mul hf.aestronglyMeasurable)
    ?_ (intD hf).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (wt_le hw hx))
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have ne : (↑(r x) : ℂ) ≠ 0 := by exact_mod_cast (rpos hx).ne'
    exact ((continuousAt_id.const_cpow (Or.inl ne)).mul continuousAt_const).continuousWithinAt

lemma Bdiff {f : V n → ℂ} (hf : Continuous f) {z : ℂ} (hz : 1 < z.re) :
    DifferentiableAt ℂ (B f) z := by
  have m : Measurable (fun x : V n => Complex.log ↑(r x)) := by unfold r; fun_prop
  have nh : {w : ℂ | 1 < w.re} ∈ 𝓝 z := Complex.continuous_re.continuousAt
    (lt_mem_nhds hz)
  have bz : Integrable (fun x => weight z x * f x) (volume.restrict (D n)) := by
    exact ((wt_int (by linarith : 0 < z.re) hf).restrict)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => weight z x * f x)
    (F' := fun z x => weight z x * Complex.log ↑(r x) * f x)
    nh (Eventually.of_forall fun w => (wt_meas w).mul hf.aestronglyMeasurable)
    bz (((wt_meas z).mul m.aestronglyMeasurable).mul hf.aestronglyMeasurable)
    ?_ (intD hf).norm ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    intro w hw
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (wt_log_le (le_of_lt hw) hx))
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    intro w _
    have ne : (↑(r x) : ℂ) ≠ 0 := by exact_mod_cast (rpos hx).ne'
    have h := ((hasDerivAt_id' w).const_cpow (Or.inl ne)).mul_const (f x)
    rw [mul_one] at h
    exact h

def vwave (u : V n) (t : ℝ) (x : V n) := Complex.I * ⟪u,x⟫_ℝ * wave u t x
lemma vcont (u : V n) (t : ℝ) : Continuous (vwave u t) := by unfold vwave wave; fun_prop

def pair (z : ℂ) (u : V n) :=
  ((fun t => B (wave u t) z), (fun t => B (vwave u t) z))

lemma pair_eq {z : ℂ} (hz : 0 < z.re) (u : V n) :
    pair z u = (base z u, moment z u) := by
  apply Prod.ext <;> funext t <;>
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [weight_out hz hx])

lemma pair_down {z : ℂ} (hz : 0 ≤ z.re) (u : V n) (w : ℂ) :
    down (‖u‖^2) (n+1+2*(z+1)) w (pair (z+1) u) = (w * (2*(z+1))) • pair z u := by
  suffices h : down (‖u‖^2) (n+1+2*(z+1)) 1 (pair (z+1) u) =
      (2*(z+1)) • pair z u by
    rw [mul_smul, ← h]
    apply Prod.ext <;> funext t <;> simp [down]
  let a := fun s : ℝ => z + s
  have L : Tendsto a (𝓝[>] 0) (𝓝 z) := by
    have t : Continuous a := by unfold a; fun_prop
    simpa [a] using (t.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have P : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < (a s).re := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [a] using add_pos_of_nonneg_of_pos hz (show 0 < s from hs)
  have L1 := L.add_const 1
  have L0 : Tendsto a (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.re}] z) :=
    tendsto_inf.mpr ⟨L, tendsto_principal.mpr (P.mono fun s hs => le_of_lt hs)⟩
  have L2 : Tendsto (fun s => a s+1) (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.re}] (z+1)) :=
    tendsto_inf.mpr ⟨L1, tendsto_principal.mpr (P.mono fun s hs => by
      change 0 ≤ (a s + 1).re; simp; linarith)⟩
  apply Prod.ext <;> funext t
  · have h := (tendsto_const_nhds (x:=(1:ℂ))).mul
      ((((tendsto_const_nhds (x:=(n:ℂ)+1)).add (L1.const_mul 2)).sub_const 1 |>.mul
      ((Bcont (wave_cont u t) _).tendsto.comp L2)).add
        (((Bcont (vcont u t) _).tendsto.comp L2).const_mul (t:ℂ)))
    refine tendsto_nhds_unique_of_eventuallyEq h
      ((L1.const_mul 2).mul ((Bcont (wave_cont u t) _).tendsto.comp L0)) ?_
    filter_upwards [P] with s hs
    have hs1 := (show 0 < (a s + 1).re by simp; linarith)
    change 1 * ((_ + _ - 1) * (pair (a s+1) u).1 t + _ * (pair (a s+1) u).2 t) =
      _ * (pair (a s) u).1 t
    rw [pair_eq hs1, pair_eq hs]
    dsimp
    linear_combination -base_step hs u t
  · have h := (tendsto_const_nhds (x:=(1:ℂ))).mul
      (((Bcont (wave_cont u t) _).tendsto.comp L2).const_mul (-(↑(‖u‖^2 : ℝ) : ℂ) * t))
    refine tendsto_nhds_unique_of_eventuallyEq h
      ((L1.const_mul 2).mul ((Bcont (vcont u t) _).tendsto.comp L0)) ?_
    filter_upwards [P] with s hs
    have hs1 := (show 0 < (a s + 1).re by simp; linarith)
    change 1 * (_ * (pair (a s+1) u).1 t) = _ * (pair (a s) u).2 t
    rw [pair_eq hs1, pair_eq hs, one_mul]
    exact (moment_step hs u t).symm

/- Polar coordinates for the precise surface measure in the statement. -/
abbrev surf (n : ℕ) := (volume : Measure (V n)).toSphere.map Subtype.val

lemma polar_aux (f : V n → ℂ) (x : sphere (0 : V n) 1) :
    (∫ t : Ioi (0:ℝ), (D n).indicator f ((t:ℝ) • (x:V n)) ∂Measure.volumeIoiPow (n-1)) =
    ∫ t in (0:ℝ)..1, t^(n-1) • f (t • (x:V n)) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun t : ℝ =>
      (t^(n-1)).toNNReal • (D n).indicator f (t • (x:V n))),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    show Ioo (0:ℝ) 1 = Ioi 0 ∩ Iio 1 from rfl, ← setIntegral_indicator measurableSet_Iio]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hp : 0 < t := ht
    have hx : ‖(x:V n)‖ = 1 := by simp
    have h : t • (x:V n) ∈ D n ↔ t < 1 := by
      simp [D, norm_smul, hx, abs_of_pos hp]
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hp.le _)]
    by_cases ht' : t < 1 <;> simp [Set.indicator, h, ht']
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

lemma polar [NeZero n] {f : V n → ℂ} (hf : Continuous f) :
    (∫ x in D n, f x) = ∫ x, (∫ t in (0:ℝ)..1, t^(n-1) • f (t • x)) ∂surf n := by
  let μ : Measure (V n) := volume
  let e := homeomorphUnitSphereProd (V n)
  let F := (D n).indicator f
  have he : MeasurePreserving e (μ.comap Subtype.val)
      (μ.toSphere.prod (Measure.volumeIoiPow (n-1))) := by
    simpa [V, finrank_euclideanSpace] using μ.measurePreserving_homeomorphUnitSphereProd
  let G := F ∘ Subtype.val ∘ e.symm
  have eq : G ∘ e = F ∘ Subtype.val := by ext1; simp [G]
  have hi : Integrable G (μ.toSphere.prod (Measure.volumeIoiPow (n-1))) := by
    rw [← he.integrable_comp_emb e.measurableEmbedding, eq, ← integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton _).compl]
    exact ((integrable_indicator_iff measurableSet_ball).mpr (intD hf)).integrableOn
  rw [← integral_indicator measurableSet_ball,
    show (∫ x, F x ∂μ) = ∫ x, G x ∂μ.toSphere.prod (Measure.volumeIoiPow (n-1)) by
      rw [← he.integral_comp e.measurableEmbedding, ← show
          (∫ x : ({0}ᶜ : Set (V n)), F ↑x ∂μ.comap Subtype.val) = ∫ x, F x ∂μ by
        rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]]
      exact integral_congr_ae (Eventually.of_forall fun x => (congrFun eq x).symm),
    integral_prod G hi]
  have E (x : sphere (0 : V n) 1) :
      (∫ y, G (x,y) ∂Measure.volumeIoiPow (n-1)) =
        ∫ t in (0:ℝ)..1, t^(n-1) • f (t • (x:V n)) := by
    simpa [G, e, F] using polar_aux f x
  unfold surf
  rw [MeasurableEmbedding.integral_map (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet)]
  exact integral_congr_ae (Eventually.of_forall E)

lemma sphere_eq [NeZero n] (u : V n) :
    (n:ℂ) * (pair 0 u).1 1 + (pair 0 u).2 1 = ∫ x, wave u 1 x ∂surf n := by
  let f := fun x => (n:ℂ) * wave u 1 x + vwave u 1 x
  have hf : Continuous f := by unfold f vwave wave; fun_prop
  have a : (n:ℂ) * (pair 0 u).1 1 + (pair 0 u).2 1 = ∫ x in D n, f x := by
    unfold f
    rw [integral_add ((intD (wave_cont u 1)).const_mul _) (intD (vcont u 1)), integral_const_mul]
    simp [pair, B, weight, cut]
  rw [a, polar hf]
  apply integral_congr_ae
  filter_upwards with x
  have hn : 0 < n := NeZero.pos n
  have dh (t : ℝ) : HasDerivAt (fun s : ℝ => (s:ℂ)^n * wave u s x)
      (t^(n-1) • f (t • x)) t := by
    have hi : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    have h := (hi.pow n).mul (((hi.const_mul Complex.I).mul_const (⟪u,x⟫_ℝ : ℂ)).cexp)
    convert h using 1 <;> try rfl
    simp only [Pi.pow_apply, f, vwave, wave, Complex.real_smul, real_inner_smul_right,
      Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_pow, mul_one, mul_assoc]
    rw [show (t:ℂ) ^ n = (t:ℂ)^(n-1) * t by rw [← pow_succ, Nat.sub_add_cancel hn]]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dh t)
    ((show Continuous (fun t : ℝ => t^(n-1) • f (t • x)) by fun_prop).intervalIntegrable _ _)]
  simp [zero_pow hn.ne']

/- Each lowering is normalized to keep the value at the origin unchanged. -/
def den (n : ℕ) (z : ℂ) := (n:ℂ) + 2*(z+1)
def descend (u : V n) : ℕ → ℂ → (ℝ → ℂ) × (ℝ → ℂ)
  | 0, z => pair z u
  | k+1, z => down (‖u‖^2) (n+1+2*(z+1)) (den n z)⁻¹ (descend u k (z+1))

def amp (n : ℕ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | k+1, z => amp n k (z+1) * ((den n z)⁻¹ * (2*(z+1)))

lemma dn {z : ℂ} (h : 0 ≤ (n:ℝ)+1+2*z.re) : den n z ≠ 0 := by
  have a : 0 < (den n z).re := by simp [den]; linarith
  exact ne_of_apply_ne Complex.re a.ne'

lemma desc_prop (u : V n) (k : ℕ) (z : ℂ) (h : 0 ≤ (n:ℝ)+1+2*z.re)
    (hk : 1 < z.re + k) :
    Radial (‖u‖^2) (n+1+2*z) (descend u k z).1 (descend u k z).2 ∧
    ‖(descend u k z).1 0‖ ≤ volume.real (D n) ∧
    DifferentiableAt ℂ (fun s => (descend u k s).1 1) z ∧
    DifferentiableAt ℂ (fun s => (descend u k s).2 1) z := by
  induction k generalizing z with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hk
    simp only [descend]
    refine ⟨?_, ?_, Bdiff (wave_cont u 1) hk, Bdiff (vcont u 1) hk⟩
    · rw [pair_eq (by linarith : 0 < z.re)]
      exact base_radial (by linarith) _
    · change ‖∫ x in D n, weight z x * wave u 0 x‖ ≤ _
      simpa using norm_setIntegral_le_of_norm_le_const
        (f := fun x => weight z x * wave u 0 x) (C:=1)
        (show volume (D n) < ∞ from measure_ball_lt_top) (fun x hx => by
          simpa [norm_mul] using wt_le (show 0 ≤ z.re by linarith) hx)
  | succ k ih =>
    push_cast at hk
    obtain ⟨a,b,c,d⟩ := ih (z+1) (by simp; linarith) (by simp; linarith)
    simp only [descend]
    have ne := dn h
    refine ⟨?_, ?_, ?_⟩
    · convert a.downward (den n z)⁻¹ using 1
      ring
    · simpa [down, show (n:ℂ)+1+2*(z+1)-1 = den n z by unfold den; ring,
        ← mul_assoc, ne] using b
    · have f : DifferentiableAt ℂ (fun s : ℂ => (descend u k (s+1)).1 1) z :=
        c.comp (f := fun s : ℂ => s+1) z (by fun_prop)
      have g : DifferentiableAt ℂ (fun s : ℂ => (descend u k (s+1)).2 1) z :=
        d.comp (f := fun s : ℂ => s+1) z (by fun_prop)
      have i : DifferentiableAt ℂ (fun s => (den n s)⁻¹) z :=
        (show DifferentiableAt ℂ (den n) z by unfold den; fun_prop).inv ne
      dsimp only [down]
      constructor <;> fun_prop

lemma desc_eq (u : V n) (k : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    descend u k z = amp n k z • pair z u := by
  induction k generalizing z with
  | zero => simp [descend, amp]
  | succ k ih =>
    rw [descend, amp, ih (by simp; linarith), mul_smul, ← pair_down hz]
    apply Prod.ext <;> funext t <;> simp [down] <;> ring

lemma amp_prop (n k : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    amp n k z ≠ 0 ∧ ‖amp n k z‖ ≤ 1 := by
  induction k generalizing z with
  | zero => simp [amp]
  | succ k ih =>
    have h : 0 < (z+1).re := by simp; linarith
    obtain ⟨ne,le⟩ := ih h.le
    have nd := dn (show 0 ≤ (n:ℝ)+1+2*z.re by positivity)
    rw [amp]
    refine ⟨mul_ne_zero ne (mul_ne_zero (inv_ne_zero nd)
      (mul_ne_zero two_ne_zero (ne_of_apply_ne Complex.re h.ne'))), ?_⟩
    rw [norm_mul]
    refine mul_le_one₀ le (norm_nonneg _) ?_
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr nd), mul_one]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm, Complex.normSq_apply, den, Complex.add_re, Complex.add_im,
      Complex.natCast_re, Complex.natCast_im, zero_add]
    have hp : 0 ≤ (2*(z+1)).re := by simp; linarith
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp]

def K (u : V n) (z : ℂ) := (descend u (n+3) (z-1)).1 1
def factor (n : ℕ) := amp n (n+2) 0 * (n:ℂ)⁻¹

lemma K_prop (u : V n) (z : ℂ) (hz : 0 ≤ (n:ℝ)-1+2*z.re) :
    DifferentiableAt ℂ (K u) z ∧ ‖K u z‖ ≤ volume.real (D n) := by
  obtain ⟨a,b,c,_⟩ := desc_prop u (n+3) (z-1) (by simp; linarith)
    (by simp; linarith [Nat.cast_nonneg (α:=ℝ) n])
  exact ⟨c.comp (f := fun z : ℂ => z-1) z (by fun_prop),
    (a.bound (sq_nonneg _) (by simp; linarith)).trans b⟩

lemma K_zero [NeZero n] (u : V n) :
    K u 0 = factor n * ∫ x, wave u 1 x ∂surf n := by
  unfold K factor
  rw [descend, sub_add_cancel, desc_eq u _ (show 0 ≤ (0:ℂ).re from le_rfl), ← sphere_eq]
  simp [down, den]
  ring

lemma K_one (u : V n) {z : ℂ} (hz : z.re = 1) :
    K u z = amp n (n+3) (z-1) * B (wave u 1) (z-1) := by
  rw [K, desc_eq _ _ (by simp [hz])]
  rfl

/- Orthogonality on the cube and estimates for the associated finite sums. -/
abbrev J (n : ℕ) := Fin n → ℤ
def grid (i : J n) : V n := WithLp.toLp 2 fun a => (i a:ℝ) * (2*π)
def Q (n : ℕ) (R : ℝ) : Set (V n) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi (fun _ => Icc (-R) R))

lemma Qcompact (n : ℕ) (R : ℝ) : IsCompact (Q n R) := by
  have h : IsCompact (Set.univ.pi (fun _ : Fin n => Icc (-R) R)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isCompact_preimage.mpr h

lemma DQ : D n ⊆ Q n 1 := by
  intro x hx i _
  have h : |x i| ≤ 1 :=
    (PiLp.norm_apply_le x i).trans ((mem_ball_zero_iff.mp hx).le)
  exact abs_le.mp h

def osc (k : ℤ) (t : ℝ) := Complex.exp ((k:ℂ) * (2*π*Complex.I) * t)

lemma osc_zero (k : ℤ) (hk : k ≠ 0) :
    (∫ t in Icc (-1:ℝ) 1, osc k t) = 0 := by
  let c : ℂ := (k:ℂ) * (2*π*Complex.I)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (by exact_mod_cast hk)
      (mul_ne_zero (by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity)) Complex.I_ne_zero)
  have hd (t : ℝ) : HasDerivAt (osc k) (c * osc k t) t := by
    have hi : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    rw [mul_comm]
    simpa only [mul_one] using! (hi.const_mul c).cexp
  rw [← mul_right_inj' hc, ← integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((show Continuous (fun t => c * osc k t) by unfold osc; fun_prop).intervalIntegrable _ _)]
  simp [osc, Complex.exp_neg, Complex.exp_int_mul_two_pi_mul_I]

lemma grid_orth {i j : J n} (hne : i ≠ j) :
    (∫ x in Q n 1, wave (grid i - grid j) 1 x) = 0 := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have he : MeasurePreserving e := PiLp.volume_preserving_toLp _
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding]
  have eq (x : Fin n → ℝ) :
      wave (grid i - grid j) 1 (e x) = ∏ a, osc (i a - j a) (x a) := by
    unfold wave osc
    rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum, ← Complex.exp_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    change Complex.I * ↑(1:ℝ) * ↑(⟪(i a:ℝ) * (2*π) - (j a:ℝ) * (2*π), x a⟫_ℝ) = _
    rw [RCLike.inner_apply]
    push_cast
    simp
    ring
  simp_rw [eq]
  change (∫ x : Fin n → ℝ, ∏ a, osc (i a - j a) (x a)
    ∂(Measure.pi (fun _ => volume)).restrict (Set.univ.pi (fun _ => Icc (-1) 1))) = 0
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun a => osc (i a - j a))]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  exact Finset.prod_eq_zero (Finset.mem_univ a) (osc_zero _ (sub_ne_zero.mpr ha))

def poly (s : Finset (J n)) (a : J n → ℂ) (x : V n) :=
  ∑ i ∈ s, a i * wave (grid i) 1 x

def form (s : Finset (J n)) (a b : J n → ℂ) (L : V n → ℂ) :=
  ∑ i ∈ s, ∑ j ∈ s, a i * b j * L (grid i - grid j)

lemma poly_cont (s : Finset (J n)) (a : J n → ℂ) : Continuous (poly s a) := by
  unfold poly wave
  fun_prop

lemma wave_sub (u v x : V n) : wave (u-v) 1 x = wave u 1 x * conj (wave v 1 x) := by
  simp only [wave, inner_sub_left, Complex.ofReal_sub, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  ring

lemma form_mix (s : Finset (J n)) (a d : J n → ℂ) {μ : Measure (V n)}
    {h : V n → ℂ} (hh : Integrable h μ) (b : ℂ) {L : V n → ℂ}
    (e : ∀ u, L u = b * ∫ x, h x * wave u 1 x ∂μ) :
    form s a d L =
    b * ∫ x, h x * (poly s a x * conj (poly s (fun i => conj (d i)) x)) ∂μ := by
  have hi (i j : J n) : Integrable (fun x => a i * d j *
      (h x * wave (grid i - grid j) 1 x)) μ := by
    apply Integrable.const_mul
    exact hh.mul_bdd (wave_cont _ _).aestronglyMeasurable
      (Eventually.of_forall fun x => (wave_norm _ _ x).le)
  unfold form
  have ex (i j : J n) : a i * d j * L (grid i - grid j) =
      b * ∫ x, a i * d j * (h x * wave (grid i - grid j) 1 x) ∂μ := by
    rw [e, integral_const_mul, mul_left_comm]
  have aux (i) := (integral_finsetSum s (fun j _ => hi i j)).symm
  simp_rw [ex, ← Finset.mul_sum, aux]
  congr 1
  rw [← integral_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hi i j))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [wave_sub, starRingEnd_self_apply, poly,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma form_eq (s : Finset (J n)) (a : J n → ℂ) {μ : Measure (V n)}
    {h : V n → ℂ} (hh : Integrable h μ) (b : ℂ) {L : V n → ℂ}
    (e : ∀ u, L u = b * ∫ x, h x * wave u 1 x ∂μ) :
    form s a (fun i => conj (a i)) L =
    b * ∫ x, h x * (↑(‖poly s a x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
  rw [form_mix s a _ hh b e]
  simp only [starRingEnd_self_apply, Complex.mul_conj, Complex.sq_norm]

lemma poly_sq (s : Finset (J n)) (a : J n → ℂ) :
    (∫ x in Q n 1, ‖poly s a x‖^2) = volume.real (Q n 1) * ∑ i ∈ s, ‖a i‖^2 := by
  have : IsFiniteMeasure (volume.restrict (Q n 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (Qcompact n 1).measure_lt_top⟩
  let L := fun u : V n => ∫ x in Q n 1, wave u 1 x
  have h := form_eq s a (μ:=volume.restrict (Q n 1)) (integrable_const (1:ℂ)) 1
    (L:=L) (fun u => by simp [L])
  simp only [one_mul, integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  rw [← h, form, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [L, wave, Complex.mul_conj, Complex.sq_norm, Measure.real]
    ring
  · intro j _ hj
    rw [show L (grid i - grid j) = 0 from grid_orth hj.symm, mul_zero]

lemma form_bound (s : Finset (J n)) (a b : J n → ℂ) {z : ℂ}
    (hz : 0 ≤ (n:ℝ)-1+2*z.re) :
    ‖form s a b (fun u => K u z)‖ ≤
      (∑ i ∈ s, ‖a i‖) * (∑ j ∈ s, ‖b j‖) * volume.real (D n) := by
  unfold form
  rw [Finset.sum_mul, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (K_prop _ _ hz).2 (by positivity)

lemma form_right (s : Finset (J n)) (a b : J n → ℂ) {z : ℂ}
    (hz : z.re = 1) :
    ‖form s a b (fun u => K u z)‖ ≤
      volume.real (Q n 1) * (∑ i ∈ s, ‖a i‖^2) + volume.real (Q n 1) * ∑ i ∈ s, ‖b i‖^2 := by
  have h : 0 ≤ (z-1).re := by simp [hz]
  have : IsFiniteMeasure (volume.restrict (D n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi : Integrable (weight (z-1)) (volume.restrict (D n)) :=
    Integrable.of_bound (wt_meas _) 1 ((ae_restrict_mem measurableSet_ball).mono
      fun _ hx => wt_le h hx)
  let d := fun i => conj (b i)
  have e : (∑ i ∈ s, ‖b i‖^2) = ∑ i ∈ s, ‖d i‖^2 := by simp [d]
  have hb (c : J n → ℂ) : IntegrableOn (fun x => ‖poly s c x‖ ^ 2) (Q n 1) :=
    ((poly_cont s c).norm.pow 2).continuousOn.integrableOn_compact (Qcompact _ _)
  rw [form_mix s a b hi _ (fun u => K_one u hz), norm_mul, e, ← poly_sq, ← poly_sq,
    ← integral_add (hb a) (hb d)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (amp_prop _ _ h).2).trans ?_
  have hi' := (hb a).add (hb d)
  refine le_trans ?_ (setIntegral_mono_set hi'
    (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Eventually.of_forall fun _ hx => DQ hx))
  refine norm_integral_le_of_norm_le (hi'.mono_set DQ) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  apply (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (wt_le h hx)).trans
  change ‖poly s a x‖ * ‖poly s d x‖ ≤ ‖poly s a x‖^2 + ‖poly s d x‖^2
  nlinarith [sq_nonneg (‖poly s a x‖ - ‖poly s d x‖)]

/- The complex powers in the two slots use the same exponent. -/
def edge (n : ℕ) : ℝ := (1-(n:ℝ))/2
def exponent (n : ℕ) : ℝ := 2*((n:ℝ)+1)/(n-1)
def power (p : ℝ) (z : ℂ) : ℂ := p-1-((p:ℂ)/2-1)*z
def co (p t : ℝ) (b z : ℂ) : ℂ :=
  if 0 < t then b * (t:ℂ) ^ power p z else 0

lemma ep (hn : 3 ≤ n) : 2 < exponent n := by
  have a : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [exponent, lt_div_iff₀ (by linarith)]
  linarith

lemma power_re (p : ℝ) (z : ℂ) : (power p z).re = p-1-(p/2-1)*z.re := by
  simp [power]

lemma power_left (hn : 3 ≤ n) {z : ℂ} (h : z.re = edge n) :
    (power (exponent n) z).re = exponent n := by
  have a : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [power_re, h, edge, exponent]
  have ne : (n:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

lemma power_right (p : ℝ) {z : ℂ} (h : z.re = 1) : (power p z).re = p/2 := by
  rw [power_re, h]
  ring

lemma co_diff (p t : ℝ) (b z : ℂ) : DifferentiableAt ℂ (co p t b) z := by
  unfold co
  by_cases h : 0 < t
  · have ht : (t:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [if_pos h]
    unfold power
    fun_prop (disch := exact Or.inl ht)
  · simp only [if_neg h]
    fun_prop

lemma co_norm {p t : ℝ} {b z : ℂ} (hb : ‖b‖ ≤ 1) (ht : 0 ≤ t) :
    ‖co p t b z‖ ≤ t ^ (power p z).re := by
  unfold co
  split
  next h =>
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h]
    exact mul_le_of_le_one_left (by positivity) hb
  next => rw [norm_zero]; positivity

lemma co_real {p t : ℝ} {b z : ℂ} (ht : 0 < t) (hz : z.im = 0) :
    co p t b z = b * ↑(t ^ (power p z).re : ℝ) := by
  have h : ((power p z).re : ℂ) = power p z := by
    apply Complex.ext <;> simp [power, hz]
  rw [co, if_pos ht, Complex.ofReal_cpow ht.le, h]

lemma co_conj {p t : ℝ} {b z : ℂ} (hz : z.im = 0) :
    co p t (conj b) z = conj (co p t b z) := by
  by_cases h : 0 < t
  · rw [co_real h hz, co_real h hz, map_mul, Complex.conj_ofReal]
  · simp [co, h]

def A (s : Finset (J n)) (t : J n → ℝ) (b : J n → ℂ) (z : ℂ) :=
  form s (fun i => co (exponent n) (t i) (b i) z)
    (fun i => co (exponent n) (t i) (conj (b i)) z) (fun u => K u z)

def U (n : ℕ) := volume.real (D n) ^ (1 - (0-edge n)/(1-edge n)) *
  (volume.real (Q n 1) + volume.real (Q n 1)) ^ ((0-edge n)/(1-edge n))

open Complex.HadamardThreeLines in
lemma interp (hn : 3 ≤ n) (s : Finset (J n)) {t : J n → ℝ} {b : J n → ℂ}
    (ht : ∀ i, 0 ≤ t i) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hs : ∑ i ∈ s, t i ^ exponent n = 1) : ‖A s t b 0‖ ≤ U n := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have he : edge n < 0 := by unfold edge; linarith
  have he1 := he.trans zero_lt_one
  have inS (z : ℂ) (h : edge n ≤ z.re) : 0 ≤ (n:ℝ)-1+2*z.re := by
    unfold edge at h; linarith
  have hd (z : ℂ) (h : edge n ≤ z.re) : DifferentiableAt ℂ (A s t b) z := by
    unfold A form
    exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      ((co_diff _ _ _ _).mul (co_diff _ _ _ _)).mul (K_prop _ z (inS z h)).1
  refine norm_le_interp_of_mem_verticalClosedStrip'
    (a:=volume.real (D n)) (b:=volume.real (Q n 1)+volume.real (Q n 1))
    he1 ⟨he.le,zero_le_one⟩ ⟨fun z hz => (hd z hz.1.le).differentiableWithinAt, ?_⟩ ?_ ?_ ?_
  · rw [verticalStrip, Complex.closure_preimage_re, closure_Ioo he1.ne]
    exact fun z hz => (hd z hz.1).continuousAt.continuousWithinAt
  · refine ⟨(s.card:ℝ)*s.card*volume.real (D n), ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have hp := ep hn
    have le (c : J n → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
        (∑ i ∈ s, ‖co (exponent n) (t i) (c i) z‖) ≤ s.card := by
      suffices a : (∑ i ∈ s, ‖co (exponent n) (t i) (c i) z‖) ≤ ∑ _i ∈ s, (1:ℝ) by simpa using a
      apply Finset.sum_le_sum
      intro i hi
      have li : t i ^ exponent n ≤ 1 := (Finset.single_le_sum
        (f:=fun j => t j ^ exponent n) (fun j _ => Real.rpow_nonneg (ht j) _) hi).trans hs.le
      have li' : t i ≤ 1 := by
        by_contra! h
        exact (Real.one_lt_rpow h (by linarith : 0 < exponent n)).not_ge li
      apply (co_norm (hc i) (ht i)).trans
      apply Real.rpow_le_one (ht i) li'
      rw [power_re]
      nlinarith [show z.re ≤ 1 from hz.2]
    exact (form_bound s _ _ (inS z hz.1)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (le b hb)
        (le (fun i => conj (b i)) (by simpa using hb)) (by positivity) (by positivity))
        measureReal_nonneg)
  · intro z hz
    have ez : z.re = edge n := hz
    have le (c : J n → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
        (∑ i ∈ s, ‖co (exponent n) (t i) (c i) z‖) ≤ 1 := by
      refine le_trans (Finset.sum_le_sum fun i _ => co_norm (hc i) (ht i)) ?_
      rw [power_left hn ez, hs]
    refine (form_bound s _ _ (inS z ez.ge)).trans ?_
    exact mul_le_of_le_one_left measureReal_nonneg
      (mul_le_one₀ (le b hb) (by positivity) (le (fun i => conj (b i)) (by simpa using hb)))
  · intro z hz
    have ez : z.re = 1 := hz
    have le (c : J n → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
        (∑ i ∈ s, ‖co (exponent n) (t i) (c i) z‖^2) ≤ 1 := by
      refine le_trans ?_ hs.le
      apply Finset.sum_le_sum
      intro i _
      apply (pow_le_pow_left₀ (norm_nonneg _) (co_norm (hc i) (ht i)) 2).trans
      rw [power_right _ ez, ← Real.rpow_mul_natCast (ht i)]
      norm_num
    refine (form_right s _ _ ez).trans ?_
    exact add_le_add (mul_le_of_le_one_right measureReal_nonneg (le b hb))
      (mul_le_of_le_one_right measureReal_nonneg (le (fun i => conj (b i)) (by simpa using hb)))

/- Duality on finite subsets of a lattice translate. -/
def extn (g : V n → ℂ) (x : V n) := ∫ y, wave x 1 y * g y ∂surf n

def Cst (n : ℕ) := (surf n).real univ + U n / ‖factor n‖

lemma test_bound [NeZero n] (hn : 3 ≤ n) (s : Finset (J n)) {t : J n → ℝ} {b : J n → ℂ}
    (ht : ∀ i, 0 ≤ t i) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hs : ∑ i ∈ s, t i ^ exponent n = 1)
    {g : V n → ℂ} (hgm : AEStronglyMeasurable g (surf n))
    (hg : ∀ᵐ y ∂surf n, ‖g y‖ ≤ 1) :
    ‖∑ i ∈ s, co (exponent n) (t i) (b i) 0 * extn g (grid i)‖ ≤ Cst n := by
  let a := fun i => co (exponent n) (t i) (b i) 0
  have eq : A s t b 0 = factor n * ↑(∫ x, ‖poly s a x‖ ^ 2 ∂surf n) := by
    unfold A
    simp_rw [co_conj (show (0:ℂ).im = 0 from rfl)]
    rw [form_eq s a (μ:=surf n) (integrable_const 1) (factor n) (fun u => by
      simp only [one_mul]; exact K_zero u)]
    simp only [one_mul, integral_complex_ofReal]
  have hp : 0 < ‖factor n‖ := norm_pos_iff.mpr
    (mul_ne_zero (amp_prop n (n+2) (z:=0) le_rfl).1
      (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))))
  have hi : (∫ x, ‖poly s a x‖^2 ∂surf n) ≤ U n / ‖factor n‖ := by
    have h := interp hn s ht hb hs
    rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
    rw [le_div_iff₀ hp, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans h
  have gi : Integrable g (surf n) := Integrable.of_bound hgm 1 hg
  have e : (∑ i ∈ s, a i * extn g (grid i)) = ∫ y, poly s a y * g y ∂surf n := by
    simp only [extn, ← integral_const_mul]
    rw [← integral_finsetSum s (fun i _ => (gi.bdd_mul
      (wave_cont (grid i) 1).aestronglyMeasurable (Eventually.of_forall fun y =>
        (wave_norm _ _ y).le)).const_mul (a i))]
    simp [poly, Finset.sum_mul, mul_assoc]
  have ih : Integrable (fun x => ‖poly s a x‖^2) (surf n) := by
    refine Integrable.of_bound ((poly_cont s a).norm.pow 2).aestronglyMeasurable
      ((∑ i ∈ s, ‖a i‖)^2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sum_le _ _).trans (by simp)
  change ‖∑ i ∈ s, a i * extn g (grid i)‖ ≤ _
  rw [e]
  have id : Integrable (fun x => 1 + ‖poly s a x‖^2) (surf n) := (integrable_const _).add ih
  apply le_trans (norm_integral_le_of_norm_le id _)
  · rw [integral_add (integrable_const _) ih, integral_const, smul_eq_mul, mul_one]
    exact add_le_add le_rfl hi
  · filter_upwards [hg] with y hy
    rw [norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) hy).trans
    nlinarith [sq_nonneg (‖poly s a y‖-1)]

def phase (a : ℂ) := conj a / (‖a‖:ℂ)

lemma phase_norm (a : ℂ) : ‖phase a‖ ≤ 1 := by
  rw [phase, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  by_cases h : ‖a‖ = 0
  · simp [h]
  · exact (div_self h).le

lemma dual_id (a : ℂ) {R p : ℝ} (hR : 0 < R) (hp : 2 < p) :
    co p (‖a‖/R) (phase a) 0 * a = ↑(R * (‖a‖/R)^p) := by
  by_cases h : a = 0
  · simp [h, Real.zero_rpow (show p ≠ 0 by linarith)]
  have ha := norm_pos_iff.mpr h
  have ht := div_pos ha hR
  have hpw : (power p 0).re = p-1 := by simp [power_re]
  have pa : phase a * a = (‖a‖:ℂ) := by
    rw [phase, div_mul_eq_mul_div, mul_comm (conj a), Complex.mul_conj, ← Complex.sq_norm,
      Complex.ofReal_pow]
    field_simp
  rw [co_real ht rfl, hpw, mul_right_comm, pa, ← Complex.ofReal_mul]
  congr 1
  calc _ = R * ((‖a‖/R)^(p-1) * (‖a‖/R)) := by field_simp
       _ = _ := by rw [← Real.rpow_add_one ht.ne', sub_add_cancel]

lemma discrete [NeZero n] (hn : 3 ≤ n) (s : Finset (J n))
    {g : V n → ℂ} (hgm : AEStronglyMeasurable g (surf n))
    (hg : ∀ᵐ y ∂surf n, ‖g y‖ ≤ 1) :
    ∑ i ∈ s, ‖extn g (grid i)‖ ^ exponent n ≤ |Cst n| ^ exponent n := by
  let f := fun i => extn g (grid i)
  let p := exponent n
  let S := ∑ i ∈ s, ‖f i‖ ^ p
  have hp : 2 < p := ep hn
  have hp' : 0 < p := by linarith
  change S ≤ |Cst n| ^ p
  rcases le_or_gt S 0 with hS | hS
  · exact hS.trans (by positivity)
  let R := S ^ (1/p)
  have hR : 0 < R := by unfold R; positivity
  have er : R ^ p = S := by
    rw [show R = S ^ (1/p) from rfl, ← Real.rpow_mul hS.le,
      one_div, inv_mul_cancel₀ hp'.ne', Real.rpow_one]
  let t := fun i => ‖f i‖/R
  have ht (i) : 0 ≤ t i := div_nonneg (norm_nonneg _) hR.le
  have hs : ∑ i ∈ s, t i ^ p = 1 := by
    simp only [t, Real.div_rpow (norm_nonneg _) hR.le, ← Finset.sum_div, er]
    exact div_self hS.ne'
  have h := test_bound hn s ht (fun i => phase_norm (f i)) hs hgm hg
  change ‖∑ i ∈ s, co p (‖f i‖/R) (phase (f i)) 0 * f i‖ ≤ Cst n at h
  simp_rw [dual_id _ hR hp, ← Complex.ofReal_sum, ← Finset.mul_sum] at h
  rw [show (∑ i ∈ s, (‖f i‖/R)^p) = 1 from hs, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR] at h
  exact er.ge.trans (Real.rpow_le_rpow hR.le (h.trans (le_abs_self _)) hp'.le)

lemma shifted [NeZero n] (hn : 3 ≤ n)
    {g : V n → ℂ} (hgm : AEStronglyMeasurable g (surf n))
    (hg : ∀ᵐ y ∂surf n, ‖g y‖ ≤ 1) (x : V n) :
    (∑' i : J n, ‖extn g (grid i + x)‖ₑ ^ exponent n) ≤
      ENNReal.ofReal (|Cst n| ^ exponent n) := by
  let h := fun y => wave x 1 y * g y
  have hm : AEStronglyMeasurable h (surf n) := (wave_cont _ _).aestronglyMeasurable.mul hgm
  have hl : ∀ᵐ y ∂surf n, ‖h y‖ ≤ 1 := by simpa [h, norm_mul] using hg
  have e (i : J n) : extn g (grid i + x) = extn h (grid i) := by
    simp [extn, h, wave, inner_add_left, mul_add, Complex.exp_add, mul_assoc]
  have hp := ep hn
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  simp_rw [e, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (show 0 ≤ exponent n by linarith)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal (discrete hn s hm hl)

/- Integrate over translates of the grid. A covering suffices. -/
lemma cover (n : ℕ) :
    (⋃ i : J n, (fun x => x - grid i) ⁻¹' Q n (2*π)) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨fun a => ⌊x a / (2*π)⌋, ?_⟩
  intro a _
  have hp : 0 < 2*π := by positivity
  have hl := (le_div_iff₀ hp).mp (Int.floor_le (x a / (2*π)))
  have hu := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x a / (2*π)))
  change x a - ↑⌊x a / (2*π)⌋ * (2*π) ∈ Icc (-(2*π)) (2*π)
  constructor <;> linarith

lemma transfer {F : V n → ℝ≥0∞} (hF : Measurable F) {A : ℝ≥0∞}
    (h : ∀ x, (∑' i : J n, F (grid i+x)) ≤ A) :
    (∫⁻ x, F x) ≤ A * volume (Q n (2*π)) := by
  let q := Q n (2*π)
  let s := fun i : J n => (fun x => x - grid i) ⁻¹' q
  have mq : MeasurableSet q := (Qcompact _ _).measurableSet
  have aux (i) : (∫⁻ x in s i, F x) = ∫⁻ x in q, F (grid i+x) := by
    rw [← lintegral_indicator (show MeasurableSet (s i) from mq.preimage (measurable_id.sub_const (grid i))),
      ← lintegral_add_left_eq_self _ (grid i), ← lintegral_indicator mq]
    apply lintegral_congr
    intro x
    have E : grid i + x ∈ s i ↔ x ∈ q := by
      change grid i + x - grid i ∈ q ↔ _
      rw [add_sub_cancel_left]
    by_cases hx : x ∈ q
    · rw [indicator_of_mem (E.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (mt E.mp hx), indicator_of_notMem hx]
  have m (i : J n) : AEMeasurable (fun x => F (grid i+x)) (volume.restrict q) :=
    (hF.comp (measurable_const.add measurable_id)).aemeasurable
  have v := lintegral_iUnion_le (μ:=volume) s F
  rw [show ⋃ i, s i = univ from cover n, Measure.restrict_univ] at v
  simp_rw [aux] at v
  rw [← lintegral_tsum m] at v
  exact v.trans ((lintegral_mono h).trans (by rw [lintegral_const, Measure.restrict_apply_univ]))

lemma extn_cont {g : V n → ℂ} (hgm : AEStronglyMeasurable g (surf n))
    (hg : ∀ᵐ y ∂surf n, ‖g y‖ ≤ 1) : Continuous (extn g) := by
  apply continuous_of_dominated (F:=fun x y => wave x 1 y * g y) _
    _ (integrable_const (1:ℝ))
  · exact Eventually.of_forall fun y => by unfold wave; fun_prop
  · exact fun x => (wave_cont x 1).aestronglyMeasurable.mul hgm
  · exact fun x => by simpa [norm_mul] using hg

end SteinTomas

open SteinTomas in
theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  have hp : 0 < exponent n := by linarith [ep hn]
  let Z := ENNReal.ofReal (|Cst n| ^ exponent n) * volume (Q n (2*π))
  have hZ : Z ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Qcompact _ _).measure_lt_top.ne
  have hZ' : Z ^ (1 / exponent n) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hZ
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt hZ'
  refine ⟨N+1, by omega, fun g hm hg => ?_⟩
  have m : Measurable (fun x => ‖extn g x‖ₑ ^ exponent n) :=
    (extn_cont hm hg).measurable.enorm.pow_const _
  have h : (∫⁻ x, ‖extn g x‖ₑ ^ exponent n) ≤ Z := transfer m (shifted hn hm hg)
  suffices eLpNorm (extn g) (ENNReal.ofReal (exponent n)) volume ≤ ((N+1 : ℕ) : ℝ≥0∞) by
    unfold extn at this
    simpa only [wave, Complex.ofReal_one, mul_one, surf, exponent] using this
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  exact (ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / exponent n)).trans
    (hN.le.trans (by exact_mod_cast Nat.le_succ N))

end
