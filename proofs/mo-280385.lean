import OMAStatements.S_mo_280385

/-!
# Closed approximation with sectional curvature bounded below
Source: https://mathoverflow.net/questions/280385/approximating-manifolds-with-boundary-by-closed-ones
Credit: @Cameron-Lyons

Take N = n+1 and K = min (k-1) 0. Here is the geometric
realization of the coordinate and metric statements proved below.

Fix η > 0. Take a smooth function f equal to signed distance near
the boundary, negative on the inside. This is obtained by cutting
off in a normal collar. Use the convention II(v,v) = g(∇ᵥν,v)
for outward normal ν. Local convexity gives II ≥ 0 (apply the
second derivative test to tangent geodesics in a local extension).
In g' = exp(2af)g the form becomes exp(af)(II + a g_tan) on the
boundary, since νf = 1 there. Thus make it strictly convex with
arbitrarily small a > 0. Smooth convergence on the compact domain
ensures sec(g') ≥ k-1/2. Length ratios lie between exp(±a‖f‖∞),
so the distance error is at most d(exp(a‖f‖∞)-1). Take it ≤ η.

Extend g' smoothly across the boundary by smooth chart extensions
and a partition of unity, keeping it positive in a neighborhood.
Use normal distance s for this NEW metric and adjoin 0 ≤ s ≤ w
to obtain Y. By compactness choose 0 < w ≤ min η (1/2) so that
sec ≥ k-1 there and the tangential Hessian of s is positive by
strict convexity. The normal row and column vanish. In coordinates
ds² + g_s we have ∂g_s/∂s = 2 Hess(s) on the parallel slices.
Projection from the exterior to s = 0 therefore decreases lengths
weakly. Together with the identity on X it is a length-decreasing
retraction (apply in collar charts to absolutely continuous paths).
Thus the original region is isometric for g' to its image in Y
with the intrinsic length distance. Take h = s outside and zero
inside. This verifies the metric and range conditions of collar.

The compact length space (X,g') has constant-speed minimizing
paths. These verify the first segment condition. Normal lines
verify the second. For the last condition take straight coordinate
segments in a small convex coordinate box, using signed normal
coordinates at the seam and at the outer edge. Their speeds are
bounded by a fixed constant times coordinate displacement. Their
heights are monotone because the positive part of an affine
function of one variable is monotone. In the interior h = 0.
For empty boundary simply take Y = X with h = 0 and any such w.

Shell is the level |z|² + bend(w,h) = w² in the product with a
Euclidean plane. Near the seam the same expression uses smooth
signed s, since the profile is identically zero for s ≤ 0. Extend
slightly past w. The level cannot go beyond w, and the squared
gradient there and everywhere on the level is q > 0. Thus by the
regular value theorem this is a smooth boundaryless manifold of
dimension n+1. It lies in the product with the closed disk of
radius w. For an orthonormal two-frame its horizontal projection
has squared area in [0,1] by contraction. Product curvature gives
A ≥ (k-1) area, including rank-deficient projections where A = 0.
Use H = Hess(s), D = ds ⊗ ds on horizontal projections, V the
vertical Gram form on the frame. Take H = D = 0 away from the
collar inside X. These forms are positive semidefinite and the
level Hessian on the frame is b H + c D + 2 V, with b,c the
first two derivatives. The Gauss equation gives precisely the
expression in levelGeometry, hence sec ≥ K.

For clarity on the metric identification, an arc controlled as
in test is continuous in the product and has product length at
most v(1)-v(0) by summing on partitions. On a smooth embedded
submanifold product arc length equals induced arc length. Indeed
in a sufficiently small chart both chord distances are between
1-ε and 1+ε times the norm of coordinate differences in the
tangent metric at the chart center, by smoothness and the local
graph representation. One may work in the extension past w,
since product distances in Y dominate those in the extension
and are bounded by induced lengths. Refine partitions and let ε
decrease to zero. Conversely a piecewise smooth path on the level
is controlled by its cumulative length. Thus test is exactly the
1-Lipschitz condition for the induced intrinsic distance. Distance
from a point is one such test, so the LUB is exactly that distance.
The proof constructs the metric and compact topology directly.

Finally take η = 1/(i+1) and choose the collar anew at each i.
The verified bound (3+π)η goes to zero. No uniform collar radius,
upper curvature bound or positive injectivity radius is required.
-/

namespace OMA.S_mo_280385

open Set Filter Function Metric Topology GromovHausdorff
open scoped Classical ContDiff Real

noncomputable section

/-! ## The smooth profile and the radius -/

section

variable {w : ℝ}

lemma factorPos (hw : 0 < w) : 0 < w^2 / expNegInvGlue w :=
  div_pos (sq_pos_of_pos hw) (expNegInvGlue.pos_of_pos hw)

lemma bendMono (hw : 0 < w) : Monotone (bend w) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (expNegInvGlue.monotone h) (factorPos hw).le

lemma bendSmooth (w : ℝ) : ContDiff ℝ ∞ (bend w) :=
  contDiff_const.mul expNegInvGlue.contDiff

lemma bendOff (w : ℝ) (t : ℝ) (ht : t ≤ 0) : bend w t = 0 := by
  rw [bend, expNegInvGlue.zero_of_nonpos ht, mul_zero]

lemma bendEnd (hw : 0 < w) : bend w w = w^2 := by
  exact div_mul_cancel₀ _ (expNegInvGlue.pos_of_pos hw).ne'

lemma bendAbove (hw : 0 < w) (t : ℝ) (ht : w < t) : w^2 < bend w t := by
  calc
    _ = bend w w := (bendEnd hw).symm
    _ < _ := by
      apply mul_lt_mul_of_pos_left _ (factorPos hw)
      rw [expNegInvGlue, if_neg (not_le.mpr hw), expNegInvGlue, if_neg (not_le.mpr (hw.trans ht))]
      exact Real.exp_lt_exp.mpr (neg_lt_neg ((inv_lt_inv₀ (hw.trans ht) hw).mpr ht))

lemma radiusSquare (hw : 0 < w) {t : ℝ} (ht : t ≤ w) :
    radius w t ^ 2 + bend w t = w^2 := by
  have hu : bend w t ≤ w^2 := (bendMono hw ht).trans_eq (bendEnd hw)
  rw [radius, Real.sq_sqrt (sub_nonneg.mpr hu)]
  ring

lemma radiusBound (hw : 0 < w) (t : ℝ) : radius w t ≤ w := by
  have h : 0 ≤ bend w t := mul_nonneg (factorPos hw).le (expNegInvGlue.nonneg t)
  exact (Real.sqrt_le_iff.mpr ⟨hw.le, sub_le_self _ h⟩)

lemma radiusZero (hw : 0 < w) : radius w 0 = w := by
  rw [radius, bendOff w 0 le_rfl, sub_zero, Real.sqrt_sq hw.le]

lemma radiusAnti (hw : 0 < w) : Antitone (radius w) :=
  fun _ _ h => Real.sqrt_le_sqrt (sub_le_sub_left (bendMono hw h) _)

lemma radiusContinuous (w : ℝ) : Continuous (radius w) :=
  (continuous_const.sub (bendSmooth w).continuous).sqrt

end

/-! ## Convexity all the way to the seam -/

section

open Polynomial

lemma bendFirst (w t : ℝ) :
    deriv (bend w) t = w^2 / expNegInvGlue w * ((t⁻¹)^2 * expNegInvGlue t) := by
  have hi := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  have h : HasDerivAt expNegInvGlue ((t⁻¹)^2 * expNegInvGlue t) t := by simpa using hi
  exact (h.const_mul (w^2 / expNegInvGlue w)).deriv

lemma bendSecond (w t : ℝ) :
    deriv (deriv (bend w)) t =
    w^2 / expNegInvGlue w * ((t⁻¹)^2 * ((t⁻¹)^2 - 2*t⁻¹) * expNegInvGlue t) := by
  have hi := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X^2) t
  have hh : deriv (bend w) = fun x => w^2 / expNegInvGlue w * ((x⁻¹)^2 * expNegInvGlue x) :=
    funext (bendFirst w)
  rw [hh]
  have h : HasDerivAt (fun x => (x⁻¹)^2 * expNegInvGlue x)
      ((t⁻¹)^2 * ((t⁻¹)^2 - 2*t⁻¹) * expNegInvGlue t) t := by
    simpa [derivative_X_pow, one_add_one_eq_two] using hi
  exact (h.const_mul (w^2 / expNegInvGlue w)).deriv

lemma slopeNonneg {w : ℝ} (hw : 0 < w) (t : ℝ) : 0 ≤ deriv (bend w) t := by
  rw [bendFirst]
  exact mul_nonneg (factorPos hw).le (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))

lemma slopePositive {w t : ℝ} (hw : 0 < w) (ht : 0 < t) : 0 < deriv (bend w) t := by
  rw [bendFirst]
  exact mul_pos (factorPos hw) (mul_pos (by positivity) (expNegInvGlue.pos_of_pos ht))

lemma convexBend {w t : ℝ} (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) w) (hw' : w ≤ 1/2) :
    0 ≤ deriv (deriv (bend w)) t := by
  rw [bendSecond]
  have h : 0 ≤ (t⁻¹)^2 - 2*t⁻¹ := by
    rcases ht.1.eq_or_lt with h0|h0
    · simp [← h0]
    have hi : 2 ≤ t⁻¹ := (le_inv_comm₀ (by norm_num) h0).mpr (by linarith [ht.2])
    nlinarith
  exact mul_nonneg (factorPos hw).le
    (mul_nonneg (mul_nonneg (sq_nonneg _) h) (expNegInvGlue.nonneg t))

end

/-! ## The regular level and its Gauss lower bound -/

lemma detNonneg {H : Form} (h : psd H) : 0 ≤ determinant H := by
  rcases H with ⟨a,b,c⟩
  simp only [psd, determinant] at *
  have ha : 0 ≤ a := by simpa using h 1 0
  have hc : 0 ≤ c := by simpa using h 0 1
  rcases ha.eq_or_lt with he|he
  · subst a
    have hh : (c+2) * b^2 ≤ 0 := by nlinarith [h (-(c+1)) b]
    have hb := nonpos_of_mul_nonpos_right hh (show 0 < c+2 by linarith)
    linarith
  · apply nonneg_of_mul_nonneg_right _ he
    nlinarith [h b (-a)]

lemma sumPSD {H D V : Form} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hh : psd H) (hd : psd D) (hv : psd V) :
    psd (b • H + c • D + (2:ℝ) • V) := by
  intro x y
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  have ht := add_nonneg (add_nonneg (mul_nonneg hb (hh x y)) (mul_nonneg hc (hd x y)))
      (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (hv x y))
  exact ht.trans_eq (by ring)

lemma levelGood (k : ℝ) {w : ℝ} (hw : 0 < w) (hb : w ≤ 1/2) : levelGeometry k w := by
  refine ⟨bendSmooth _, bendOff _, bendEnd hw, bendAbove hw, ?_⟩
  intro t ht
  have hgrad : 0 < 4 * radius w t ^ 2 + deriv (bend w) t ^ 2 := by
    rcases ht.1.eq_or_lt with h0|h0
    · rw [← h0, radiusZero hw]
      positivity
    · exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos (slopePositive hw h0))
  refine ⟨radiusSquare hw ht.2, hgrad, ?_⟩
  intro A a H D V ha ha' hA hh hd hv
  have hdet := detNonneg (sumPSD (slopeNonneg hw t) (convexBend hw ht hb) hh hd hv)
  refine le_add_of_le_of_nonneg (le_trans ?_ hA) (div_nonneg hdet hgrad.le)
  rcases le_total 0 (k-1) with hk|hk
  · exact (min_le_right _ _).trans (mul_nonneg hk ha)
  · exact (min_le_left _ _).trans (by nlinarith)

/-! ## Polar coordinates and rotation cost -/

section

variable {Y : Type} {h : Y → ℝ} {w : ℝ}

def phase (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

lemma normPhase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phaseDist (t s : ℝ) : dist (phase t) (phase s) ≤ |t-s| := by
  have hh : phase t - phase s = (Complex.exp (Complex.I * ↑(t-s)) - 1) * phase s := by
    rw [sub_mul, one_mul]
    apply congrArg (· - phase s)
    unfold phase
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [dist_eq_norm, hh, norm_mul, normPhase, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def polar (h : Y → ℝ) (w : ℝ) (x : Y) (θ : ℝ) : Shell h w :=
  ⟨x, (radius w (h x) : ℂ) * phase θ, by
    rw [norm_mul, normPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ radius w (h x) from Real.sqrt_nonneg _)]⟩

lemma shellExt {p q : Shell h w} (ha : p.base = q.base) (hb : p.point = q.point) :
    p = q := by
  cases p
  cases q
  simp_all

lemma polarArg (p : Shell h w) : polar h w p.base p.point.arg = p := by
  refine shellExt rfl ?_
  change ↑(radius w (h p.base)) * Complex.exp _ = p.point
  rw [← p.equation, Complex.norm_mul_exp_arg_mul_I]

lemma angleDist (hw : 0 < w) (x : Y) (a b : ℝ) :
    dist (polar h w x a).point (polar h w x b).point ≤ w * |a-b| := by
  dsimp only [polar]
  rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ radius w (h x) from Real.sqrt_nonneg _)]
  exact mul_le_mul (radiusBound hw _) (phaseDist a b) dist_nonneg hw.le

lemma radialDist (x z : Y) (a : ℝ) :
    dist (polar h w x a).point (polar h w z a).point =
      |radius w (h x) - radius w (h z)| := by
  dsimp only [polar]
  rw [dist_eq_norm, ← sub_mul, norm_mul, normPhase, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

end

/-! ## Controlled lifts of monotone paths -/

section

variable {Y : Type} {h : Y → ℝ} {w : ℝ}
variable [MetricSpace Y]

lemma chordUpper (p q : Shell h w) :
    chord p q ≤ dist p.base q.base + dist p.point q.point := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [mul_nonneg (dist_nonneg (x := p.base) (y := q.base))
    (dist_nonneg (x := p.point) (y := q.point))]

lemma turn (hw : 0 < w) {f : Shell h w → ℝ} (hf : test f) (x : Y) (θ φ : ℝ) :
    |f (polar h w x θ) - f (polar h w x φ)| ≤ w * |θ - φ| := by
  let a := fun t : ℝ => θ + t * (φ-θ)
  let g := fun t => polar h w x (a t)
  let v := fun t : ℝ => w * |θ-φ| * t
  have hc : ContinuousOn v interval := (continuous_const.mul continuous_id).continuousOn
  have hh : ∀ s ∈ interval, ∀ t ∈ interval, s ≤ t → chord (g s) (g t) ≤ v t - v s := by
    intro s _ t _ hst
    refine (chordUpper _ _).trans ?_
    have hz : dist (g s).base (g t).base = 0 := dist_self x
    rw [hz, zero_add]
    refine (angleDist hw x (a s) (a t)).trans ?_
    have ha : a s - a t = (θ-φ) * (t-s) := by dsimp [a]; ring
    rw [ha,abs_mul,abs_of_nonneg (sub_nonneg.mpr hst)]
    simp only [v]
    exact le_of_eq (by ring)
  simpa [g,a,v] using hf g v hc hh

lemma across (hw : 0 < w) (hc : Continuous h) {f : Shell h w → ℝ} (hf : test f)
    {x y : Y} {L : ℝ} (hs : segment h x y L) (θ : ℝ) :
    |f (polar h w x θ) - f (polar h w y θ)| ≤ L + |radius w (h x) - radius w (h y)| := by
  obtain ⟨g,hx,hy,hg,hmon,hspeed⟩ := hs
  let r := fun t => radius w (h (g t))
  let v := fun t => L*t + |r 0 - r t|
  have hr : ContinuousOn r interval :=
    ((radiusContinuous w).comp hc).comp_continuousOn hg
  have hv : ContinuousOn v interval := (continuousOn_const.mul continuousOn_id).add
    (continuousOn_const.sub hr).abs
  let z := fun t => polar h w (g t) θ
  have hh : ∀ a ∈ interval, ∀ b ∈ interval, a ≤ b → chord (z a) (z b) ≤ v b - v a := by
    intro a ha b hb hab
    refine (chordUpper _ _).trans ?_
    change dist (g a) (g b) + dist (polar h w (g a) θ).point (polar h w (g b) θ).point ≤ _
    rw [radialDist]
    change dist (g a) (g b) + |r a - r b| ≤ L*b + |r 0 - r b| - (L*a + |r 0 - r a|)
    have h0 : (0:ℝ) ∈ interval := ⟨le_rfl,zero_le_one⟩
    have hvel := hspeed a ha b hb hab
    rcases hmon with hm|hm
    · have ha' : r a ≤ r 0 := radiusAnti hw (hm h0 ha ha.1)
      have hb' : r b ≤ r a := radiusAnti hw (hm ha hb hab)
      rw [abs_of_nonneg (sub_nonneg.mpr hb'),abs_of_nonneg (sub_nonneg.mpr (hb'.trans ha')),
          abs_of_nonneg (sub_nonneg.mpr ha')]
      linarith
    · have ha' : r 0 ≤ r a := radiusAnti hw (hm h0 ha ha.1)
      have hb' : r a ≤ r b := radiusAnti hw (hm ha hb hab)
      rw [abs_of_nonpos (sub_nonpos.mpr hb'),abs_of_nonpos (sub_nonpos.mpr (ha'.trans hb')),
          abs_of_nonpos (sub_nonpos.mpr ha')]
      linarith
  simpa [z,v,r,hx,hy] using hf z v hv hh

end

/-! ## Intrinsic distance by real tests -/

section

variable {Y : Type} {h : Y → ℝ} {w : ℝ}
variable [MetricSpace Y]

def values (p q : Shell h w) := {a : ℝ | ∃ f, test f ∧ a = |f p - f q|}

lemma metricTest {Z : Type} [MetricSpace Z] (proj : Shell h w → Z)
    (hh : ∀ p q, dist (proj p) (proj q) ≤ chord p q) (z : Z) :
    test (fun p => dist (proj p) z) := by
  intro g v _ hlen
  exact (abs_dist_sub_le _ _ _).trans ((hh _ _).trans
    (hlen 0 ⟨le_rfl,zero_le_one⟩ 1 ⟨zero_le_one,le_rfl⟩ zero_le_one))

lemma baseValue (p q : Shell h w) : dist p.base q.base ∈ values p q := by
  refine ⟨fun a => dist a.base q.base,metricTest Shell.base ?_ q.base,by simp⟩
  exact fun a b => Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma pointValue (p q : Shell h w) : dist p.point q.point ∈ values p q := by
  refine ⟨fun a => dist a.point q.point,metricTest Shell.point ?_ q.point,by simp⟩
  exact fun a b => Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

lemma metricFromTests (hb : ∀ p q : Shell h w, BddAbove (values p q)) :
    ∃ (_ : MetricSpace (Shell h w)), intrinsic h w := by
  let d := fun p q : Shell h w => sSup (values p q)
  have hl : ∀ p q, IsLUB (values p q) (d p q) :=
    fun p q => isLUB_csSup ⟨_,baseValue _ _⟩ (hb p q)
  have hsym : ∀ p q, d p q ≤ d q p := by
    intro p q
    apply (hl p q).2
    rintro a ⟨f,hf,rfl⟩
    exact (hl q p).1 ⟨f,hf,abs_sub_comm _ _⟩
  have hself : ∀ p, d p p = 0 := by
    intro p
    refine le_antisymm ((hl p p).2 ?_) (dist_nonneg.trans ((hl p p).1 (baseValue _ _)))
    rintro a ⟨f,hf,rfl⟩
    simp
  have htri : ∀ p q z, d p z ≤ d p q + d q z := by
    intro p q z
    apply (hl p z).2
    rintro a ⟨f,hf,rfl⟩
    exact (abs_sub_le _ (f q) _).trans
      (add_le_add ((hl p q).1 ⟨f,hf,rfl⟩) ((hl q z).1 ⟨f,hf,rfl⟩))
  have hsep : ∀ {p q}, d p q = 0 → p = q := by
    intro p q hpq
    exact shellExt (dist_le_zero.mp (((hl p q).1 (baseValue _ _)).trans_eq hpq))
      (dist_le_zero.mp (((hl p q).1 (pointValue _ _)).trans_eq hpq))
  let mm : MetricSpace (Shell h w) := {
    dist := d
    dist_self := hself
    dist_comm := fun p q => le_antisymm (hsym p q) (hsym q p)
    dist_triangle := htri
    eq_of_dist_eq_zero := hsep }
  exact ⟨mm,hl⟩

end

/-! ## Projection and a distance-preserving section -/

section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {e : X → Y}
    {h : Y → ℝ} {w η : ℝ}

lemma coreLength (hw : 0 < w) (c : collar e h η w) {f : Shell h w → ℝ} (hf : test f)
    (x z : X) :
    |f (polar h w (e x) 0) - f (polar h w (e z) 0)| ≤ dist (e x) (e z) := by
  simpa [c.2.2.1 x, c.2.2.1 z] using across hw c.1 hf (c.2.2.2.2.1 x z) 0

lemma reachCore (hw : 0 < w) (c : collar e h η w) (p : Shell h w) :
    ∃ x : X, ∀ f : Shell h w → ℝ, test f →
      |f p - f (polar h w (e x) 0)| ≤ (2 + π)*w := by
  obtain ⟨x,hx⟩ := c.2.2.2.2.2.1 p.base
  refine ⟨x,fun f hf => ?_⟩
  have ha := across hw c.1 hf hx 0
  have ht := turn hw hf p.base p.point.arg 0
  rw [polarArg, sub_zero] at ht
  have harg := mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi p.point) hw.le
  rw [c.2.2.1 x, radiusZero hw, abs_of_nonpos (sub_nonpos.mpr (radiusBound hw _))] at ha
  have hr : 0 ≤ radius w (h p.base) := Real.sqrt_nonneg _
  exact (abs_sub_le _ (f (polar h w p.base 0)) _).trans (by linarith)

lemma collarMetric (hw : 0 < w) (c : collar e h η w) :
    ∃ (_ : MetricSpace (Shell h w)), intrinsic h w := by
  apply metricFromTests
  intro p q
  obtain ⟨x,hx⟩ := reachCore hw c p
  obtain ⟨z,hz⟩ := reachCore hw c q
  refine ⟨(2+π)*w + (dist (e x) (e z) + (2+π)*w), ?_⟩
  rintro b ⟨f,hf,rfl⟩
  have hq := hz f hf
  rw [abs_sub_comm] at hq
  exact (abs_sub_le _ (f (polar h w (e x) 0)) _).trans
    (add_le_add (hx f hf) ((abs_sub_le _ (f (polar h w (e z) 0)) _).trans
      (add_le_add (coreLength hw c hf x z) hq)))

lemma coreDist [MetricSpace (Shell h w)] (hw : 0 < w) (c : collar e h η w)
    (hi : intrinsic h w) (x z : X) :
    dist (polar h w (e x) 0) (polar h w (e z) 0) = dist (e x) (e z) := by
  refine le_antisymm ((hi _ _).2 ?_) ((hi _ _).1 (baseValue _ _))
  rintro b ⟨f,hf,rfl⟩
  exact coreLength hw c hf x z

end

/-! ## Continuity of the parametrization and compactness -/

section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {e : X → Y}
    {h : Y → ℝ} {w η : ℝ}
variable [MetricSpace (Shell h w)]

lemma polarEstimate (hw : 0 < w) (hc : Continuous h) (hi : intrinsic h w)
    {y z : Y} {L : ℝ} (hs : segment h y z L) (θ φ : ℝ) :
    dist (polar h w y θ) (polar h w z φ) ≤
      L + |radius w (h y) - radius w (h z)| + w * |θ-φ| := by
  apply (hi _ _).2
  rintro b ⟨f,hf,rfl⟩
  exact (abs_sub_le _ (f (polar h w z θ)) _).trans
    (add_le_add (across hw hc hf hs θ) (turn hw hf z θ φ))

lemma polarContinuous (hw : 0 < w) (c : collar e h η w) (hi : intrinsic h w) :
    Continuous (fun p : Y × ℝ => polar h w p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,t⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hseg : ∀ᶠ p : Y × ℝ in 𝓝 (x,t), segment h x p.1 (ε/4) :=
    (continuous_fst.tendsto (x,t)).eventually (c.2.2.2.2.2.2 x (ε/4) (by positivity))
  have hrad : Continuous (fun p : Y × ℝ => radius w (h p.1)) :=
    (radiusContinuous w).comp (c.1.comp continuous_fst)
  have h₁ := Metric.tendsto_nhds.mp (hrad.tendsto (x,t)) (ε/4) (by positivity)
  have h₂ := Metric.tendsto_nhds.mp (continuous_snd.tendsto (x,t)) (ε/4/w) (by positivity)
  filter_upwards [hseg,h₁,h₂] with p hp hq hu
  rw [Real.dist_eq,abs_sub_comm] at hq hu
  have ht : w * |t - p.2| < ε/4 := (lt_div_iff₀' hw).mp hu
  rw [dist_comm]
  exact (polarEstimate hw c.1 hi hp t p.2).trans_lt (by linarith)

lemma shellCompact [CompactSpace Y] (hw : 0 < w) (c : collar e h η w)
    (hi : intrinsic h w) : CompactSpace (Shell h w) := by
  let S : Set (Y × ℝ) := univ ×ˢ Icc (-π) π
  let f := fun p : Y × ℝ => polar h w p.1 p.2
  have hc : IsCompact S := isCompact_univ.prod isCompact_Icc
  have hs : f '' S = univ := by
    apply eq_univ_of_forall
    intro p
    exact ⟨(p.base,p.point.arg), ⟨mem_univ _,(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩,
      polarArg p⟩
  constructor
  rw [← hs]
  exact hc.image (polarContinuous hw c hi)

end

/-! ## A quantitative Gromov-Hausdorff bound -/

section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {e : X → Y}
    {h : Y → ℝ} {w η : ℝ}
variable [CompactSpace X] [Nonempty X] [MetricSpace (Shell h w)]
    [Nonempty (Shell h w)] [CompactSpace (Shell h w)]

lemma distanceEstimate (hw : 0 < w) (hwη : w ≤ η) (c : collar e h η w)
    (hi : intrinsic h w) : ghDist X (Shell h w) ≤ (3 + π)*η := by
  let s := fun x : (univ : Set X) => polar h w (e x.1) 0
  have hh : ∀ p : Shell h w, ∃ x, dist p (s x) ≤ (2+π)*w := by
    intro p
    obtain ⟨x,hx⟩ := reachCore hw c p
    refine ⟨⟨x,mem_univ x⟩, (hi _ _).2 ?_⟩
    rintro a ⟨f,hf,rfl⟩
    exact hx f hf
  have hδ : ∀ x y : (univ : Set X), |dist x.val y.val - dist (s x) (s y)| ≤ η := by
    intro x y
    unfold s
    rw [coreDist hw c hi]
    exact c.2.2.2.1 _ _
  have hd : ∀ x : X, ∃ z ∈ (univ : Set X), dist x z ≤ 0 :=
    fun x => ⟨x,mem_univ _,(dist_self _).le⟩
  apply (ghDist_le_of_approx_subsets s hd hh hδ).trans
  linarith [mul_le_mul_of_nonneg_left hwη (show 0 ≤ 2 + π by positivity)]

end

end

end OMA.S_mo_280385

open OMA.S_mo_280385

theorem OMA.solution : type_of% @OMA.S_mo_280385.main := by
  intro k η w hw hw' hwη
  refine ⟨levelGood k hw hw', ?_⟩
  intro X Y _ _ hX _ _ e h c
  obtain ⟨mm,hi⟩ := collarMetric hw c
  have hne : Nonempty (Shell h w) := ⟨polar h w (e (Classical.choice hX)) 0⟩
  have hco := shellCompact hw c hi
  exact ⟨mm,hne,hco,hi,distanceEstimate hw hwη c hi⟩
