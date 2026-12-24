import OMAStatements.S_mo_346563

/-!
# An ellipse and a clipped square with equal area and perimeter

Source: https://mathoverflow.net/questions/346563
Credit: @Cameron-Lyons

The claimed minimality of ellipses fails for eight contacts.

* The square clipped by |x|+|y| ≤ 46/25 has inradius 1 and squared
  circumradius 1066/625. The eight centers would lie in an annulus
  with two centers at angular distance at most π/4. Keeping the two
  radii in the cosine rule makes the bound strict even at this ratio.
* Each ellipse with axes a,1 for √3 ≤ a ≤ 4 admits eight contacts.
  The difference of the two outward normals separates any two copies.
  Thus only scalar gap inequalities are needed, even for the diagonal
  and vertical pair where the margin is small.
* Compare area-normalized lengths of the two shapes. For the upper
  bound use an explicit change of parameter that dominates arc length.
  For the lower bound project each half of the boundary onto the major
  axis. Lipschitz comparison proves continuity between the endpoints.
  The intermediate value theorem and scaling give both equalities.

Acknowledgments. The annulus idea is due to @davidNbreslauer. The
eight contact directions and the strategy of comparing to a polygon
come from @k-irona's desk notes on a pentagon. The clipped square,
bounds and formal proof here use only the statement module.
-/

open Set OMA.S_mo_346563
namespace EightContacts
noncomputable section

/-! ## Eight centers in a thin annulus -/

section
open Real

lemma coord_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- The eight cyclic gaps cannot all exceed one eighth of a turn. -/
lemma close_two (v : Fin 8 → ℂ) :
    ∃ i j : Fin 8, i ≠ j ∧ 707/1000 ≤ cos ((v i).arg - (v j).arg) := by
  let f (i : Fin 8) := (v i).arg
  let e := Tuple.sort f
  let t := f ∘ e
  have ht : Monotone t := Tuple.monotone_sort f
  have aux (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ π/4) : 707/1000 ≤ cos x := by
    apply le_trans _ (cos_le_cos_of_nonneg_of_le_pi hx (by linarith [pi_pos]) hy)
    rw [cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  by_contra! h
  have gap (i j : Fin 8) (hij : i < j) : π/4 < t j - t i := by
    by_contra! hle
    exact (h (e j) (e i) (e.injective.ne (ne_of_gt hij))).not_ge
      (aux _ (sub_nonneg.mpr (ht hij.le)) hle)
  have endgap : π/4 < t 0 - t 7 + 2*π := by
    by_contra! hle
    have hl : -π < t 0 := Complex.neg_pi_lt_arg _
    have hu : t 7 ≤ π := Complex.arg_le_pi _
    have hh := aux _ (by linarith : 0 ≤ t 0 - t 7 + 2*π) hle
    rw [cos_add_two_pi] at hh
    exact (h (e 0) (e 7) (e.injective.ne (by decide))).not_ge hh
  linarith [gap 0 1 (by decide), gap 1 2 (by decide), gap 2 3 (by decide),
    gap 3 4 (by decide), gap 4 5 (by decide), gap 5 6 (by decide), gap 6 7 (by decide)]

lemma cosine_rule (z w : ℂ) : ‖z-w‖^2 =
    ‖z‖^2 + ‖w‖^2 - 2 * ‖z‖ * ‖w‖ * cos (z.arg - w.arg) := by
  rw [coord_sq, Complex.sub_re, Complex.sub_im, Real.cos_sub]
  have hs := coord_sq z
  have ht := coord_sq w
  calc
    _ = ‖z‖^2 + ‖w‖^2 - 2 * (z.re*w.re + z.im*w.im) := by rw [hs, ht]; ring
    _ = _ := by
      rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z,
        ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]
      ring

lemma distance_bound {r s t : ℝ} (hr : r^2 ≤ 4*(1066/625)) (hs : 2 ≤ s)
    (hsr : s ≤ r) (ht : 707/1000 ≤ t) :
    r^2 + s^2 - 2*r*s*t < 4 := by
  have hu : r ≤ 3 := by nlinarith
  have h₁ := mul_nonneg (sub_nonneg.mpr hsr) (show 0 ≤ s - (414/1000)*r by linarith)
  have rs : 0 ≤ r*s := mul_nonneg (by linarith) (by linarith)
  have h₂ := mul_nonneg rs (sub_nonneg.mpr ht)
  linarith

lemma annulus (v : Fin 8 → ℂ) (lo : ∀ i, 2 ≤ ‖v i‖)
    (hi : ∀ i, ‖v i‖ ^ 2 ≤ 4 * (1066/625))
    (sep : ∀ i j, i ≠ j → 2 ≤ ‖v i - v j‖) : False := by
  obtain ⟨i,j,hij,hc⟩ := close_two v
  have hs : 4 ≤ ‖v i - v j‖ ^ 2 := by nlinarith [sep i j hij]
  rw [cosine_rule] at hs
  rcases le_total ‖v i‖ ‖v j‖ with h|h
  · linarith [distance_bound (hi j) (lo i) h hc]
  · exact (distance_bound (hi i) (lo j) h hc).not_ge hs

end

/-! ## The clipped square -/

section
open Metric

/-- Cut a right isosceles triangle with legs 4/25 off each corner. -/
def box : Set ℂ := {z | |z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧ |z.re| + |z.im| ≤ 46/25}

lemma box_inner : closedBall (0 : ℂ) 1 ⊆ box := by
  intro z hz
  rw [mem_closedBall, dist_zero_right] at hz
  refine ⟨(Complex.abs_re_le_norm z).trans hz, (Complex.abs_im_le_norm z).trans hz, ?_⟩
  have h : |z.re|^2 + |z.im|^2 ≤ 1 := by
    rw [sq_abs, sq_abs, ← coord_sq]
    nlinarith [norm_nonneg z]
  nlinarith [sq_nonneg (|z.re|-|z.im|)]

lemma box_outer {z : ℂ} (hz : z ∈ box) : ‖z‖^2 ≤ 1066/625 := by
  rcases hz with ⟨hx,hy,hs⟩
  rw [coord_sq, ← sq_abs z.re, ← sq_abs z.im]
  have hn := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  by_cases h : |z.re| + |z.im| ≤ 1
  · nlinarith [mul_nonneg (abs_nonneg z.re) (abs_nonneg z.im),
      abs_nonneg z.re, abs_nonneg z.im]
  · nlinarith [mul_nonneg (show 0 ≤ 46/25-(|z.re|+|z.im|) by linarith)
      (show 0 ≤ |z.re|+|z.im| - 4/25 by linarith)]

lemma box_closed : IsClosed box := by
  exact (isClosed_le Complex.continuous_re.abs continuous_const).inter
    ((isClosed_le Complex.continuous_im.abs continuous_const).inter
      (isClosed_le (Complex.continuous_re.abs.add Complex.continuous_im.abs) continuous_const))

lemma box_region : IsConvexRegion box := by
  refine ⟨(isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset box_closed ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_closedBall, dist_zero_right]
    nlinarith [box_outer hz]
  · rintro x ⟨hx,hy,hs⟩ y ⟨hu,hv,ht⟩ a b ha hb hab
    have comb (s t : ℝ) : |a*s+b*t| ≤ a*|s|+b*|t| := by
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*s) (b*t)
    simp only [box, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    refine ⟨(comb _ _).trans ?_, (comb _ _).trans ?_, (add_le_add (comb _ _) (comb _ _)).trans ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_left ht hb]
  · have h : ball (0 : ℂ) 1 ⊆ interior box :=
      interior_maximal (ball_subset_closedBall.trans box_inner) isOpen_ball
    exact ⟨0, h (mem_ball_self (by norm_num))⟩

lemma inner_copy {u : ℂ} (hu : ‖u‖ = 1) (v : ℂ) :
    ball v 1 ⊆ interior (copy box u v) := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  apply interior_maximal _ isOpen_ball
  intro z hz
  refine ⟨(z-v)/u, box_inner ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_div, hu, div_one, ← dist_eq_norm]
    exact (mem_ball.mp hz).le
  · dsimp only
    rw [mul_div_cancel₀ _ hn, sub_add_cancel]

lemma centers_apart {C D : Set ℂ} {v w : ℂ}
    (hv : ball v 1 ⊆ interior C) (hw : ball w 1 ⊆ interior D)
    (hd : Disjoint (interior C) (interior D)) : 2 ≤ ‖v-w‖ := by
  by_contra! h
  have mid (v w : ℂ) (h : ‖v-w‖ < 2) : (v+w)/2 ∈ ball v 1 := by
    rw [mem_ball, dist_eq_norm, show (v+w)/2-v = (w-v)/2 by ring, norm_div,
      norm_sub_rev, Complex.norm_two]
    linarith
  apply disjoint_left.mp hd (hv (mid v w h))
  rw [add_comm]
  exact hw (mid w v (by rwa [norm_sub_rev]))

theorem box_no_eight : ¬ Kisses box 8 := by
  rintro ⟨u,v,hu,hc,hd,h⟩
  apply annulus v
  · intro i
    simpa using centers_apart (inner_copy (hu i) (v i))
      (interior_maximal (ball_subset_closedBall.trans box_inner) isOpen_ball) (hd i)
  · intro i
    obtain ⟨_, ⟨x,hx,rfl⟩, hy⟩ := hc i
    have hv : ‖v i‖ ≤ ‖u i * x + v i‖ + ‖x‖ := by
      simpa only [add_sub_cancel_left, norm_mul, hu, one_mul] using
        norm_sub_le (u i * x + v i) (u i * x)
    have hsq := mul_self_le_mul_self (norm_nonneg _) hv
    nlinarith [box_outer hx, box_outer hy, sq_nonneg (‖u i * x + v i‖ - ‖x‖)]
  · exact fun i j hij => centers_apart (inner_copy (hu i) _) (inner_copy (hu j) _) (h hij)

end

/-! ## Widths and supporting lines of an ellipse -/

section
def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

def gram (a : ℝ) (u v : ℂ) : ℝ := a^2*u.re*v.re + u.im*v.im

lemma dot_self (u : ℂ) : dot u u = ‖u‖^2 := by rw [coord_sq]; unfold dot; ring
lemma dot_comm (u v : ℂ) : dot u v = dot v u := by unfold dot; ring
lemma dot_sub (u v w : ℂ) : dot (u-v) w = dot u w - dot v w := by
  simp only [dot, Complex.sub_re, Complex.sub_im]
  ring
lemma dot_add (u v w : ℂ) : dot u (v+w) = dot u v + dot u w := by
  simp only [dot, Complex.add_re, Complex.add_im]
  ring
lemma dot_neg (u v : ℂ) : dot (-u) v = -dot u v := by simp [dot]; ring
lemma dot_real (u v : ℂ) (r : ℝ) : dot u (r * v) = r * dot u v := by
  simp [dot]; ring

/-- A nonzero linear functional is strictly below its upper bound on the interior. -/
lemma interior_lt {C : Set ℂ} {v z : ℂ} {r : ℝ} (hv : v ≠ 0) (hz : z ∈ interior C)
    (h : ∀ x ∈ C, dot v x ≤ r) : dot v z < r := by
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  let t := ε / (2 * ‖v‖)
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht : 0 < t := by unfold t; positivity
  have hmem : z + (t : ℂ)*v ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    unfold t
    field_simp
    linarith
  have h₁ := h _ (interior_subset (hb hmem))
  rw [dot_add, dot_real, dot_self] at h₁
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) h₁

lemma ellipse_sq {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ ellipse a 1)
    (r s : ℝ) : (r*z.re+s*z.im)^2 ≤ a^2*r^2+s^2 := by
  change (z.re/a)^2 + (z.im/1)^2 ≤ 1 at hz
  rw [div_one] at hz
  have h₁ : z.re^2 + (a*z.im)^2 ≤ a^2 := by
    field_simp at hz
    linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ a^2*r^2 + s^2 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
  linarith [sq_nonneg (r*a^2*z.im - s*z.re)]

/-- Half-width squared of the rotated ellipse, in a not necessarily unit direction. -/
lemma rotated_sq {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : ‖u‖ = 1)
    {z : ℂ} (hz : z ∈ ellipse a 1) (v : ℂ) :
    dot v (u*z)^2 ≤ dot v v + (a^2-1)*(dot v u)^2 := by
  have hs := ellipse_sq ha hz (dot v u) (v.im*u.re-v.re*u.im)
  have h₁ : u.re^2 + u.im^2 = 1 := by rw [← coord_sq, hu, one_pow]
  have h₂ : dot v (u*z) = dot v u*z.re+(v.im*u.re-v.re*u.im)*z.im := by
    simp only [dot, Complex.mul_re, Complex.mul_im]
    ring
  rw [h₂]
  refine hs.trans (le_of_eq ?_)
  unfold dot
  linear_combination (v.re^2+v.im^2)*h₁

def foot (a : ℝ) (u : ℂ) (h : ℝ) : ℂ :=
  ⟨a^2*u.re/h, u.im/h⟩

def center (a : ℝ) (u : ℂ) (h : ℝ) : ℂ := foot a u h + (a : ℂ) * u

lemma dot_foot (a : ℝ) (u v : ℂ) (h : ℝ) :
    dot v (foot a u h) = gram a v u / h := by
  dsimp [dot, gram, foot]
  ring

structure Normal (a : ℝ) where
  u : ℂ
  h : ℝ
  unit : ‖u‖ = 1
  pos : 0 < h
  sq : gram a u u = h^2

end

/-! ## Contacts and a common separation test -/

section
namespace Normal

variable {a : ℝ} (p q : Normal a)

def shape := copy (ellipse a 1) p.u (center a p.u p.h)

lemma uu : dot p.u p.u = 1 := by rw [dot_self, p.unit, one_pow]

lemma touch (ha : 0 < a) : (p.shape ∩ ellipse a 1).Nonempty := by
  refine ⟨foot a p.u p.h, ⟨-(a : ℂ), ?_, ?_⟩, ?_⟩
  · simp [ellipse, neg_div, div_self ha.ne']
  · dsimp only [center]
    ring
  · change (a^2*p.u.re/p.h/a)^2 + (p.u.im/p.h/1)^2 ≤ 1
    have hp := p.pos
    have hh := p.sq
    unfold gram at hh
    rw [div_one]
    field_simp
    linarith

lemma avoids (ha : 0 < a) : Disjoint (interior p.shape) (interior (ellipse a 1)) := by
  rw [disjoint_left]
  intro x hx hy
  have hn : p.u ≠ 0 := norm_ne_zero_iff.mp (by rw [p.unit]; norm_num)
  have ht : dot p.u x < p.h := by
    refine interior_lt hn hy (fun z hz => ?_)
    have he := ellipse_sq ha hz p.u.re p.u.im
    have hs := p.sq
    unfold gram at hs
    unfold dot
    nlinarith [p.pos]
  obtain ⟨z,hz,rfl⟩ := interior_subset hx
  change dot p.u (p.u*z + (foot a p.u p.h + (a : ℂ)*p.u)) < p.h at ht
  rw [dot_add, dot_add, dot_real, dot_foot, p.sq, p.uu, pow_two, mul_div_cancel_right₀ _ p.pos.ne'] at ht
  have hs := rotated_sq ha p.unit hz p.u
  rw [p.uu] at hs
  nlinarith

/-- The same normal, with opposite sign, bounds both translates. -/
lemma inside {v z : ℂ} (hv : v ≠ 0) (hz : z ∈ interior p.shape) (ha : 0 < a)
    {r : ℝ} (hr : 0 ≤ r) (hr' : dot v v + (a^2-1)*(dot v p.u)^2 ≤ r^2) :
    dot v z < r + dot v (center a p.u p.h) := by
  apply interior_lt hv hz
  rintro _ ⟨x,hx,rfl⟩
  dsimp only
  rw [dot_add]
  exact add_le_add_left (by nlinarith [(rotated_sq ha p.unit hx v).trans hr']) _

def apart : Prop := Disjoint (interior p.shape) (interior q.shape)

lemma apart_symm (h : p.apart q) : q.apart p := Disjoint.symm h

lemma apart_of_gap (ha : 0 < a) (d B : ℝ)
    (hd : 1 - dot p.u q.u = d) (hdp : 0 < d) (hB : 0 ≤ B)
    (hs : 4*d*(2-d) ≤ B^2 + 4*a*d*B)
    (hgap : B * (p.h*q.h) ≤ (p.h+q.h) * (p.h*q.h - gram a p.u q.u)) :
    p.apart q := by
  let v := p.u - q.u
  have vp : dot v p.u = d := by unfold v; rw [dot_sub, p.uu, dot_comm q.u, hd]
  have vq : dot v q.u = -d := by unfold v; rw [dot_sub, q.uu]; linarith
  have vv : dot v v = 2*d := by
    change dot (p.u-q.u) v = _
    rw [dot_sub, dot_comm p.u, dot_comm q.u, vp, vq]
    ring
  have hn : v ≠ 0 := by
    intro e
    rw [dot_self, e, norm_zero] at vv
    linarith
  let r := a*d + B/2
  have hr : 0 ≤ r := by unfold r; positivity
  have hsq : 2*d + (a^2-1)*d^2 ≤ r^2 := by unfold r; linarith
  have hg : gram a q.u p.u = gram a p.u q.u := by unfold gram; ring
  have hc : 2*r ≤ dot v (center a p.u p.h) - dot v (center a q.u q.h) := by
    have hp := p.pos
    have hq := q.pos
    dsimp only [center, r]
    rw [dot_add, dot_add, dot_real, dot_real, vp, vq]
    unfold v
    rw [dot_sub, dot_sub, dot_foot, dot_foot, dot_foot, dot_foot, p.sq, q.sq, hg]
    field_simp
    linarith
  rw [apart, disjoint_left]
  intro z hz hq
  have h₁ := p.inside (neg_ne_zero.mpr hn) hz ha hr (by
    rw [dot_neg, dot_comm v, dot_neg, dot_neg, vv, vp]; nlinarith)
  have h₂ := q.inside hn hq ha hr (by rw [vv,vq,neg_sq]; exact hsq)
  rw [dot_neg, dot_neg] at h₁
  linarith

end Normal

end

/-! ## Uniform estimates for the three acute or oblique configurations -/

section
open Real

lemma three_sq : √3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
lemma three_lo : (1732:ℝ)/1000 ≤ √3 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num
lemma three_hi : √3 ≤ (1733:ℝ)/1000 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

def width (a : ℝ) := √((a^2+3)/4)

lemma width_sq (a : ℝ) : width a ^ 2 = (a^2+3)/4 :=
  Real.sq_sqrt (by positivity)

lemma width_lo {a : ℝ} (ha : √3 ≤ a) : 1224/1000 ≤ width a := by
  unfold width
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [three_sq, three_lo]

namespace Normal

variable {a : ℝ} (p q : Normal a)

lemma min_height (ha : √3 ≤ a) : 1 ≤ p.h := by
  have he := p.sq
  unfold gram at he
  have h₁ : p.u.re^2 + p.u.im^2 = 1 := by rw [← coord_sq, p.unit, one_pow]
  have h₂ : 1 ≤ a^2 := by nlinarith [three_lo]
  nlinarith [p.pos, mul_le_mul_of_nonneg_right h₂ (sq_nonneg p.u.re)]

lemma opposite (ha : √3 ≤ a) (ht : dot p.u q.u < 1)
    (hg : gram a p.u q.u ≤ 0) : p.apart q := by
  have h : 0 < a := by linarith [three_lo]
  apply p.apart_of_gap q h (1-dot p.u q.u) 2 rfl (by linarith) (by norm_num)
  · nlinarith [sq_nonneg (dot p.u q.u), mul_nonneg h.le (sub_nonneg.mpr ht.le)]
  · have hp := p.pos
    have hq := q.pos
    exact (mul_le_mul (by linarith [p.min_height ha, q.min_height ha])
      (by linarith) (by positivity) (by positivity))

lemma wide_gap (ha : √3 ≤ a) (hp : p.h = a) (hq : q.h = width a)
    (ht : dot p.u q.u = 1/2) (hg : gram a p.u q.u = a^2/2) : p.apart q := by
  have h : 0 < a := by linarith [three_lo]
  have hw := width_lo ha
  have hh := width_sq a
  have hm : a ≤ 2*width a := by nlinarith
  have hx : a^2+1 ≤ 2*a*width a := by
    have he : (a^2+1)^2 ≤ (2*a*width a)^2 := by
      nlinarith [congrArg (fun t => 4*a^2*t) hh, three_lo]
    exact le_of_sq_le_sq he (by positivity)
  apply p.apart_of_gap q h (1/2) (2*width a - a) (by linarith) (by norm_num) (by linarith)
  · linarith
  · rw [hp,hq,hg]
    have hx' : 0 ≤ 3*a*width a - a^2 - 2*width a^2 := by linarith
    linarith [mul_nonneg h.le hx']

lemma narrow_gap (ha : √3 ≤ a) (hp : p.h = 1) (hq : q.h = width a)
    (ht : dot p.u q.u = √3/2) (hg : gram a p.u q.u = √3/2) : p.apart q := by
  have h : 0 < a := by linarith [three_lo]
  have hw := width_lo ha
  have hd : 0 < 1 - √3/2 := by linarith [three_hi]
  apply p.apart_of_gap q h (1-√3/2) (645/1000) (by linarith) hd (by norm_num)
  · linarith [mul_le_mul_of_nonneg_right ha hd.le, three_sq, three_lo]
  · rw [hp,hq,hg]
    have hs : (291/1000)*width a ≤ width a - √3/2 := by linarith [three_hi]
    have hu : 0 ≤ width a := by linarith
    have ht' := mul_le_mul (show 2224/1000 ≤ 1 + width a by linarith) hs
      (by positivity) (by positivity)
    linarith

lemma cross_gap (ha : √3 ≤ a) (hb : a ≤ 4) (hp : p.h = width a)
    (hq : q.h = width a) (ht : dot p.u q.u = -(1/2))
    (hg : gram a p.u q.u = a^2/4 - 3/4) : p.apart q := by
  have h : 0 < a := by linarith [three_lo]
  have hw := width_lo ha
  have hh := width_sq a
  have hu : width a ≤ 3 := by nlinarith
  apply p.apart_of_gap q h (3/2) 1 (by linarith) (by norm_num) (by norm_num)
  · linarith [three_lo]
  · rw [hp,hq,hg, ← pow_two, hh]
    nlinarith

end Normal

end

/-! ## The eight normals -/

section
open Real

def sgn : Bool → ℝ
  | true => 1
  | false => -1

lemma same (i : Bool) : sgn i * sgn i = 1 := by cases i <;> norm_num [sgn]
lemma opposite_sign {i j : Bool} (hn : i ≠ j) : sgn i * sgn j = -1 := by
  cases i <;> cases j <;> first | contradiction | norm_num [sgn]

variable {a : ℝ}

def east (ha : √3 ≤ a) (i : Bool) : Normal a where
  u := ⟨sgn i, 0⟩
  h := a
  unit := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [coord_sq]
    simp [pow_two, same]
  pos := by linarith only [ha, three_lo]
  sq := by
    simp [gram, mul_assoc, same]

def north (i : Bool) : Normal a where
  u := ⟨0, sgn i⟩
  h := 1
  unit := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [coord_sq]
    simp [pow_two, same]
  pos := zero_lt_one
  sq := by simp [gram, same]

def diagonal (i j : Bool) : Normal a where
  u := ⟨sgn i / 2, sgn j * √3 / 2⟩
  h := width a
  unit := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [coord_sq]
    dsimp
    rw [div_pow, div_pow, mul_pow, three_sq]
    norm_num [pow_two, same]
  pos := by unfold width; positivity
  sq := by
    rw [width_sq]
    dsimp [gram]
    have h : sgn j * √3 * (sgn j * √3) = 3 := by
      rw [← pow_two, mul_pow, three_sq, pow_two, same, one_mul]
    linear_combination a^2/4 * same i + h/4

variable (ha : √3 ≤ a)

lemma ee {i j : Bool} (hn : i ≠ j) :
    (east ha i).apart (east ha j) := by
  apply Normal.opposite _ _ ha
  · norm_num [east, dot, opposite_sign hn]
  · simp [east, gram, mul_assoc, opposite_sign hn, sq_nonneg]

include ha in
lemma nn {i j : Bool} (hn : i ≠ j) :
    (north (a := a) i).apart (north j) := by
  apply Normal.opposite _ _ ha
  · norm_num [north, dot, opposite_sign hn]
  · norm_num [north, gram, opposite_sign hn]

lemma en (i j : Bool) : (east ha i).apart (north j) := by
  apply Normal.opposite _ _ ha
  · simp [east, north, dot]
  · simp [east, north, gram]

lemma ed (i j k : Bool) : (east ha i).apart (diagonal j k) := by
  by_cases e : i = j
  · subst j
    apply Normal.wide_gap _ _ ha rfl rfl
    · simp [east, diagonal, dot, ← mul_div_assoc, same]
    · simp [east, diagonal, gram, mul_assoc, ← mul_div_assoc (sgn i), same]
      ring
  · apply Normal.opposite _ _ ha
    · norm_num [east, diagonal, dot, ← mul_div_assoc, opposite_sign e]
    · simp [east, diagonal, gram, mul_assoc, ← mul_div_assoc (sgn i), opposite_sign e]
      nlinarith [sq_nonneg a]

include ha in
lemma nd (i j k : Bool) : (north (a := a) i).apart (diagonal j k) := by
  by_cases e : i = k
  · subst k
    apply Normal.narrow_gap _ _ ha rfl rfl
    · dsimp [north, diagonal, dot]
      linear_combination √3/2 * same i
    · dsimp [north, diagonal, gram]
      linear_combination √3/2 * same i
  · apply Normal.opposite _ _ ha
    · dsimp [north, diagonal, dot]
      have hn := congrArg (fun t => t * √3) (opposite_sign e)
      linarith [three_lo]
    · dsimp [north, diagonal, gram]
      have hn := congrArg (fun t => t * √3) (opposite_sign e)
      linarith [three_lo]

include ha in
lemma dd (hb : a ≤ 4) {i j k l : Bool} (h : i ≠ k ∨ j ≠ l) :
    (diagonal (a := a) i j).apart (diagonal k l) := by
  have ht : dot (diagonal (a := a) i j).u (diagonal (a := a) k l).u =
      sgn i * sgn k / 4 + (sgn j * sgn l) * 3 / 4 := by
    dsimp [diagonal, dot]
    linear_combination sgn j * sgn l / 4 * three_sq
  have hg : gram a (diagonal (a := a) i j).u (diagonal (a := a) k l).u =
      a^2 * (sgn i * sgn k) / 4 + (sgn j * sgn l) * 3 / 4 := by
    dsimp [diagonal, gram]
    linear_combination sgn j * sgn l / 4 * three_sq
  by_cases e : i = k
  · subst k
    have f : j ≠ l := h.resolve_left (not_not.mpr rfl)
    apply Normal.cross_gap _ _ ha hb rfl rfl
    · rw [ht, same, opposite_sign f]; norm_num
    · rw [hg, same, opposite_sign f]; ring
  · have he : sgn j * sgn l ≤ 1 := by
      by_cases f : j = l
      · rw [f,same]
      · rw [opposite_sign f]; norm_num
    apply Normal.opposite _ _ ha
    · rw [ht, opposite_sign e]; linarith
    · rw [hg, opposite_sign e]; nlinarith [three_sq, three_lo]

end

/-! ## Assembly of the packing -/

section
open Real

abbrev Direction := Bool ⊕ Bool ⊕ (Bool × Bool)

variable {a : ℝ}

def ray (ha : √3 ≤ a) : Direction → Normal a
  | .inl i => east ha i
  | .inr (.inl i) => north i
  | .inr (.inr (i,j)) => diagonal i j

lemma ray_apart (ha : √3 ≤ a) (hb : a ≤ 4) : Pairwise (fun i j => (ray ha i).apart (ray ha j)) := by
  rintro (i|i|⟨i,j⟩) (k|k|⟨k,l⟩) hn
  · exact ee ha (by simpa using hn)
  · exact en ha i k
  · exact ed ha i k l
  · exact Disjoint.symm (en ha k i)
  · exact nn ha (by simpa using hn)
  · exact nd ha i k l
  · exact Disjoint.symm (ed ha k i j)
  · exact Disjoint.symm (nd ha k i j)
  · apply dd ha hb
    by_contra! he
    exact hn (by rw [he.1,he.2])

/-- Four axis normals and the four signed copies of (1/2, √3/2). -/
theorem ellipse_eight (ha : √3 ≤ a) (hb : a ≤ 4) : Kisses (ellipse a 1) 8 := by
  let e := (Fintype.equivFinOfCardEq (α := Direction) (n := 8) (by decide)).symm
  let p (i : Fin 8) := ray ha (e i)
  have h : 0 < a := by linarith [three_lo]
  exact ⟨fun i => (p i).u, fun i => center a (p i).u (p i).h, fun i => (p i).unit,
    fun i => (p i).touch h, fun i => (p i).avoids h,
    fun _ _ hij => ray_apart ha hb (e.injective.ne hij)⟩

end

/-! ## Disjoint decomposition of the polygon boundary -/

section
def wall (i : Bool) : Set ℂ := {z | z.re = sgn i ∧ |z.im| ≤ 21/25}
def base (i : Bool) : Set ℂ := {z | z.im = sgn i ∧ |z.re| ≤ 21/25}
def bevel (i j : Bool) : Set ℂ :=
  {z | 21/25 < sgn i*z.re ∧ sgn i*z.re < 1 ∧ sgn i*z.re + sgn j*z.im = 46/25}

def edge : Direction → Set ℂ
  | .inl i => wall i
  | .inr (.inl i) => base i
  | .inr (.inr (i,j)) => bevel i j

lemma sign_abs (i : Bool) : |sgn i| = 1 := by cases i <;> norm_num [sgn]
lemma sign_bound (i : Bool) (x : ℝ) : sgn i * x ≤ |x| := by
  simpa [abs_mul, sign_abs] using le_abs_self (sgn i*x)
lemma sign_eq_abs {i : Bool} {x : ℝ} (h : 0 ≤ sgn i * x) : sgn i * x = |x| := by
  simpa [abs_mul, sign_abs] using (abs_of_nonneg h).symm
lemma sign_exists (x : ℝ) : ∃ i : Bool, sgn i*x = |x| := by
  rcases le_total 0 x with h|h
  · exact ⟨true, by simp [sgn,abs_of_nonneg h]⟩
  · exact ⟨false, by simp [sgn,abs_of_nonpos h]⟩
lemma sign_uniq {i j : Bool} {x : ℝ} (hi : 0 < sgn i*x) (hj : 0 < sgn j*x) : i = j := by
  cases i <;> cases j <;> first | rfl | (simp [sgn] at hi hj; linarith)
lemma sign_nn (i : Bool) : sgn i ≠ 0 := by cases i <;> norm_num [sgn]

lemma bevel_coords {i j : Bool} {z : ℂ} (h : z ∈ bevel i j) :
    21/25 < |z.re| ∧ |z.re| < 1 ∧ 21/25 < |z.im| ∧ |z.im| < 1 ∧
      |z.re| + |z.im| = 46/25 := by
  rcases h with ⟨hl, hu, hs⟩
  rw [← sign_eq_abs (i := i) (x := z.re) (by linarith),
    ← sign_eq_abs (i := j) (x := z.im) (by linarith)]
  exact ⟨hl,hu,by linarith,by linarith,hs⟩

lemma edge_front (i : Direction) : edge i ⊆ frontier box := by
  rw [box_closed.frontier_eq]
  intro z hz
  rcases i with i|i|⟨i,j⟩
  · obtain ⟨hr,hi⟩ : z ∈ wall i := hz
    refine ⟨⟨by rw [hr,sign_abs], by linarith, by rw [hr,sign_abs]; linarith⟩, fun h => ?_⟩
    have ht := interior_lt (v := ⟨sgn i,0⟩) (r := 1) (by
      intro e; exact sign_nn i (congrArg Complex.re e)) h (fun x hx => by
        simpa [dot] using (sign_bound i x.re).trans hx.1)
    simp [dot,hr,same] at ht
  · obtain ⟨hi,hr⟩ : z ∈ base i := hz
    refine ⟨⟨by linarith, by rw [hi,sign_abs], by rw [hi,sign_abs]; linarith⟩, fun h => ?_⟩
    have ht := interior_lt (v := ⟨0,sgn i⟩) (r := 1) (by
      intro e; exact sign_nn i (congrArg Complex.im e)) h (fun x hx => by
        simpa [dot] using (sign_bound i x.im).trans hx.2.1)
    simp [dot,hi,same] at ht
  · obtain ⟨_,hr,_,hi,hs⟩ := bevel_coords (i := i) (j := j) hz
    refine ⟨⟨hr.le,hi.le,hs.le⟩, fun h => ?_⟩
    have ht := interior_lt (v := ⟨sgn i,sgn j⟩) (r := 46/25) (by
      intro e; exact sign_nn i (congrArg Complex.re e)) h (fun x hx =>
        (add_le_add (sign_bound i x.re) (sign_bound j x.im)).trans hx.2.2)
    exact ht.ne ((show z ∈ bevel i j from hz).2.2)

lemma front_edges : frontier box = ⋃ i : Direction, edge i := by
  refine Subset.antisymm ?_ (iUnion_subset edge_front)
  intro z hz
  obtain ⟨hx,hy,hs⟩ := box_closed.frontier_subset hz
  obtain ⟨i,hi⟩ := sign_exists z.re
  obtain ⟨j,hj⟩ := sign_exists z.im
  rcases hx.eq_or_lt with he|he
  · refine mem_iUnion.mpr ⟨.inl i, ?_⟩
    have h : z.re = sgn i := by
      calc
        _ = sgn i*(sgn i*z.re) := by rw [← mul_assoc,same,one_mul]
        _ = _ := by rw [hi,he,mul_one]
    exact (show z ∈ wall i from ⟨h,by linarith⟩)
  rcases hy.eq_or_lt with hf|hf
  · refine mem_iUnion.mpr ⟨.inr (.inl j), ?_⟩
    have h : z.im = sgn j := by
      calc
        _ = sgn j*(sgn j*z.im) := by rw [← mul_assoc,same,one_mul]
        _ = _ := by rw [hj,hf,mul_one]
    exact (show z ∈ base j from ⟨h,by linarith⟩)
  rcases hs.eq_or_lt with hg|hg
  · exact mem_iUnion.mpr ⟨.inr (.inr (i,j)),
       (show z ∈ bevel i j from ⟨by linarith, by linarith, by linarith⟩)⟩
  let U : Set ℂ := {x | |x.re| < 1 ∧ |x.im| < 1 ∧ |x.re| + |x.im| < 46/25}
  have ho : IsOpen U :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      ((isOpen_lt Complex.continuous_im.abs continuous_const).inter
        (isOpen_lt (Complex.continuous_re.abs.add Complex.continuous_im.abs) continuous_const))
  exact (hz.2 (interior_maximal (show U ⊆ box from fun _ h =>
    ⟨h.1.le, h.2.1.le, h.2.2.le⟩) ho ⟨he,hf,hg⟩)).elim


lemma edge_disjoint : Pairwise (fun i j => Disjoint (edge i) (edge j)) := by
  have h1 (i j) : Disjoint (wall i) (base j) := by
    rw [disjoint_left]
    intro z he hf
    exact by
      rcases he with ⟨he, _⟩
      rcases hf with ⟨_,hf⟩
      rw [he,sign_abs] at hf
      norm_num at hf
  have h2 (i j k) : Disjoint (wall i) (bevel j k) := by
    rw [disjoint_left]
    rintro z ⟨he,_⟩ hf
    have ht := (bevel_coords hf).2.1
    rw [he,sign_abs] at ht
    exact lt_irrefl _ ht
  have h3 (i j k) : Disjoint (base i) (bevel j k) := by
    rw [disjoint_left]
    rintro z ⟨he,_⟩ hf
    have ht := (bevel_coords hf).2.2.2.1
    rw [he,sign_abs] at ht
    exact lt_irrefl _ ht
  have si : Function.Injective sgn := by
    rintro i j h
    cases i <;> cases j <;> first | rfl | norm_num [sgn] at h
  rintro (i|i|⟨i,j⟩) (k|k|⟨k,l⟩) hn
  · exact disjoint_left.mpr (fun _ h g => hn (by rw [si ((show _ ∈ wall i from h).1.symm.trans
      (show _ ∈ wall k from g).1)]))
  · exact h1 i k
  · exact h2 i k l
  · exact (h1 k i).symm
  · exact disjoint_left.mpr (fun _ h g => hn (by rw [si ((show _ ∈ base i from h).1.symm.trans
      (show _ ∈ base k from g).1)]))
  · exact h3 i k l
  · exact (h2 k i j).symm
  · exact (h3 k i j).symm
  · rw [disjoint_left]
    intro z h g
    obtain ⟨hi,hi',hj⟩ : z ∈ bevel i j := h
    obtain ⟨hk,hk',hl⟩ : z ∈ bevel k l := g
    have e : i = k := sign_uniq (x := z.re) (by linarith) (by linarith)
    have f : j = l := sign_uniq (x := z.im) (by linarith) (by linarith)
    exact hn (by rw [e,f])

end

/-! ## Hausdorff lengths of its sides -/

section
open MeasureTheory Real
open scoped ENNReal NNReal Pointwise

abbrev lengthM : Measure ℂ := Measure.hausdorffMeasure 1

lemma edge_meas (i : Direction) : MeasurableSet (edge i) := by
  rcases i with i|i|⟨i,j⟩
  · exact ((isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)).measurableSet
  · exact ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le Complex.continuous_re.abs continuous_const)).measurableSet
  · have hr := Complex.continuous_re.const_mul (sgn i)
    have hi := Complex.continuous_im.const_mul (sgn j)
    exact (isOpen_lt continuous_const hr).measurableSet.inter
      ((isOpen_lt hr continuous_const).measurableSet.inter
        (isClosed_eq (hr.add hi) continuous_const).measurableSet)

lemma line_length (z v : ℂ) (s : Set ℝ) :
    lengthM ((fun x : ℝ => z + x • v) '' s) = ENNReal.ofReal ‖v‖ * volume s := by
  have hi := (isometry_add_left z).hausdorffMeasure_image (Or.inl (zero_le_one : (0:ℝ) ≤ 1))
    ((fun x : ℝ => x • v) '' s)
  rw [image_image, hausdorffMeasure_smul_right_image, hausdorffMeasure_real,
    ENNReal.smul_def, ENNReal.coe_nnreal_eq] at hi
  exact hi

lemma wall_length (i : Bool) : lengthM (wall i) = ENNReal.ofReal (42/25) := by
  have hw : wall i = (fun x : ℝ => (⟨sgn i,0⟩ : ℂ) + x • Complex.I) ''
      Icc (-(21/25)) (21/25) := by
    ext z
    simp only [wall, mem_ofPred_eq, mem_image, mem_Icc, abs_le]
    constructor
    · rintro ⟨hr,hi⟩
      exact ⟨z.im,hi,by apply Complex.ext <;> simp [hr]⟩
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
  rw [hw,line_length,Complex.norm_I,Real.volume_Icc,ENNReal.ofReal_one,one_mul]
  norm_num

lemma base_length (i : Bool) : lengthM (base i) = ENNReal.ofReal (42/25) := by
  have hw : base i = (fun x : ℝ => (⟨0,sgn i⟩ : ℂ) + x • (1 : ℂ)) ''
      Icc (-(21/25)) (21/25) := by
    ext z
    simp only [base, mem_ofPred_eq, mem_image, mem_Icc, abs_le]
    constructor
    · rintro ⟨hi,hr⟩
      exact ⟨z.re,hr,by apply Complex.ext <;> simp [hi]⟩
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
  rw [hw,line_length,norm_one,Real.volume_Icc,ENNReal.ofReal_one,one_mul]
  norm_num

lemma bevel_length (i j : Bool) :
    lengthM (bevel i j) = ENNReal.ofReal (√2 * (4/25)) := by
  let v : ℂ := ⟨sgn i,-sgn j⟩
  let z : ℂ := ⟨0, (46/25)*sgn j⟩
  have hv : ‖v‖ = √2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
    rw [coord_sq,Real.sq_sqrt (by norm_num)]
    simp [v, pow_two, same]
    norm_num
  have he : bevel i j = (fun x : ℝ => z + x • v) '' Ioo (21/25) 1 := by
    ext w
    simp only [bevel, mem_ofPred_eq, mem_image, mem_Ioo]
    constructor
    · rintro ⟨hl,hr,he⟩
      refine ⟨sgn i*w.re,⟨hl,hr⟩,?_⟩
      apply Complex.ext
      · simp only [z, v, Complex.add_re, Complex.smul_re, smul_eq_mul]
        linear_combination w.re * same i
      · simp only [z, v, Complex.add_im, Complex.smul_im, smul_eq_mul]
        linear_combination w.im * same j - sgn j * he
    · rintro ⟨x,⟨hl,hr⟩,rfl⟩
      simp only [z,v,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
      have hh : sgn i * (0 + x*sgn i) = x := by linear_combination x * same i
      rw [hh]
      refine ⟨hl,hr,?_⟩
      linear_combination (46/25-x) * same j
  rw [he,line_length,hv,Real.volume_Ioo,ENNReal.ofReal_mul (by positivity)]
  norm_num

def boxP : ℝ := 168/25 + 16/25 * √2

theorem box_length : lengthM (frontier box) = ENNReal.ofReal boxP := by
  rw [front_edges, measure_iUnion edge_disjoint edge_meas, tsum_fintype,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, edge, wall_length, base_length, bevel_length]
  repeat rw [← ENNReal.ofReal_add] <;> try positivity
  congr 1
  unfold boxP
  ring

end

/-! ## Area comparison and horizontal dilation -/

section
open MeasureTheory Real
open scoped ENNReal NNReal Pointwise

open Metric

def boxA : ℝ := (volume box).toReal

lemma disk_area : volume (closedBall (0 : ℂ) 1) = ENNReal.ofReal π := by
  rw [Complex.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_nnreal_eq]
  rfl

lemma box_area_hi : volume box ≤ ENNReal.ofReal 4 := by
  let s := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have h : box ⊆ Complex.measurableEquivRealProd ⁻¹' s :=
    fun _ hz => ⟨abs_le.mp hz.1, abs_le.mp hz.2.1⟩
  apply (measure_mono h).trans
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv s,
    Measure.volume_eq_prod]
  unfold s
  rw [Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem box_area : volume box = ENNReal.ofReal boxA ∧ π ≤ boxA ∧ boxA ≤ 4 := by
  have h := box_area_hi
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine ⟨(ENNReal.ofReal_toReal hf).symm, ?_, ?_⟩
  · have hl : ENNReal.ofReal π ≤ volume box := disk_area ▸ measure_mono box_inner
    simpa [boxA, ENNReal.toReal_ofReal pi_pos.le] using ENNReal.toReal_mono hf hl
  · simpa [boxA, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 4)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h

def stretch (a : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨a*z.re,z.im⟩
  map_add' z w := by apply Complex.ext <;> simp [mul_add]
  map_smul' r z := by apply Complex.ext <;> simp; ring

lemma stretch_re (a : ℝ) (z : ℂ) : (stretch a z).re = a*z.re := rfl
lemma stretch_im (a : ℝ) (z : ℂ) : (stretch a z).im = z.im := rfl

lemma stretch_det (a : ℝ) : LinearMap.det (stretch a) = a := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    stretch_re,stretch_im]

def flatten {a : ℝ} (ha : 0 < a) : ℂ ≃ₜ ℂ where
  toFun := stretch a
  invFun := stretch a⁻¹
  left_inv z := by apply Complex.ext <;> simp [stretch_re,stretch_im,ha.ne']
  right_inv z := by apply Complex.ext <;> simp [stretch_re,stretch_im,ha.ne']
  continuous_toFun := (stretch a).continuous_of_finiteDimensional
  continuous_invFun := (stretch a⁻¹).continuous_of_finiteDimensional

lemma stretch_disk {a : ℝ} (ha : 0 < a) :
    stretch a '' closedBall (0 : ℂ) 1 = ellipse a 1 := by
  ext z
  change z ∈ flatten ha '' closedBall (0 : ℂ) 1 ↔ _
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage, mem_closedBall, dist_zero_right]
  change ‖stretch a⁻¹ z‖ ≤ 1 ↔ (z.re/a)^2 + (z.im/1)^2 ≤ 1
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coord_sq, stretch_re, stretch_im,
    div_one, one_pow, div_eq_inv_mul]

lemma ellipse_front {a : ℝ} (ha : 0 < a) :
    frontier (ellipse a 1) = stretch a '' sphere (0 : ℂ) 1 := by
  rw [← stretch_disk ha]
  change frontier (flatten ha '' _) = _
  rw [← Homeomorph.image_frontier, frontier_closedBall _ one_ne_zero]
  rfl

lemma ellipse_area {a : ℝ} (ha : 0 < a) :
    volume (ellipse a 1) = ENNReal.ofReal (a*π) := by
  rw [← stretch_disk ha, Measure.addHaar_image_linearMap, stretch_det,
    abs_of_pos ha, disk_area, ENNReal.ofReal_mul ha.le]

end

/-! ## Length comparison for parametrized sets -/

section
open MeasureTheory Real
open scoped ENNReal NNReal Pointwise

open Metric

/-- A distance comparison on a common parametrization controls Hausdorff length.
Neither parametrization is assumed to be injective. -/
lemma length_compare {ι X Y : Type} [Nonempty ι]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (s : Set ι) (f : ι → X) (g : ι → Y) {K : ℝ} (hk : 0 ≤ K)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist (g x) (g y)) :
    Measure.hausdorffMeasure 1 (f '' s) ≤ ENNReal.ofReal K * Measure.hausdorffMeasure 1 (g '' s) := by
  let w := Function.invFunOn g s
  have h (x : Y) (hx : x ∈ g '' s) : w x ∈ s ∧ g (w x) = x := Function.invFunOn_pos hx
  let k : ℝ≥0 := ⟨K,hk⟩
  have hl : LipschitzOnWith k (f ∘ w) (g '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hh := hd _ (h x hx).1 _ (h y hy).1
    rw [(h x hx).2,(h y hy).2] at hh
    exact hh
  have hi : f '' s ⊆ (f ∘ w) '' (g '' s) := by
    rintro _ ⟨x,hx,rfl⟩
    have hm := mem_image_of_mem g hx
    refine ⟨g x,hm,dist_eq_zero.mp ?_⟩
    have hh := hd _ (h (g x) hm).1 x hx
    rw [(h _ hm).2,dist_self,mul_zero] at hh
    exact le_antisymm hh dist_nonneg
  apply (measure_mono hi).trans
  have hu := hl.hausdorffMeasure_image_le (zero_le_one : 0 ≤ (1:ℝ))
  rw [ENNReal.rpow_one, ENNReal.coe_nnreal_eq] at hu
  exact hu

lemma stretch_dist {a b : ℝ} (hb : 1 ≤ b) (x y : ℂ) :
    dist (stretch a x) (stretch a y) ≤
      (1 + |a-b|) * dist (stretch b x) (stretch b y) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  let z := x-y
  have hr : |z.re| ≤ ‖stretch b z‖ := by
    apply le_trans _ (Complex.abs_re_le_norm (stretch b z))
    rw [stretch_re, abs_mul, abs_of_pos (by linarith : 0 < b)]
    exact le_mul_of_one_le_left (abs_nonneg _) hb
  have he : stretch a z = stretch b z + (↑((a-b)*z.re) : ℂ) := by
    apply Complex.ext <;> simp [stretch_re,stretch_im]; ring
  calc
    ‖stretch a z‖ = _ := congrArg norm he
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,add_mul,one_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hr (abs_nonneg _)) _

def ep (a : ℝ) : ℝ≥0∞ := lengthM (frontier (ellipse a 1))

lemma ep_compare {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ep a ≤ ENNReal.ofReal (1+|a-b|) * ep b := by
  unfold ep
  rw [ellipse_front (by linarith : 0 < a), ellipse_front (by linarith : 0 < b)]
  exact length_compare _ _ _ (by positivity) (fun x _ y _ => stretch_dist hb x y)

end

/-! ## A majorant of the speed at aspect ratio √3 -/

section
open MeasureTheory Real
open scoped ENNReal NNReal Pointwise

open Metric

def loop (x : ℝ) : ℂ := ((√3*cos x : ℝ) : ℂ) + (sin x : ℂ) * Complex.I
def tangent (x : ℝ) : ℂ := ((√3*(-sin x) : ℝ) : ℂ) + (cos x : ℂ) * Complex.I
def clock (x : ℝ) : ℝ := √2 * (x - sin (2*x)/8)
def speed (x : ℝ) : ℝ := √2 * (1 - cos (2*x)/4)

lemma loop_hasDeriv (x : ℝ) : HasDerivAt loop (tangent x) x :=
  ((Real.hasDerivAt_cos x).const_mul (√3)).ofReal_comp.add
    ((Real.hasDerivAt_sin x).ofReal_comp.mul_const Complex.I)

lemma clock_hasDeriv (x : ℝ) : HasDerivAt clock (speed x) x := by
  have h := ((hasDerivAt_id' x).sub
    (((hasDerivAt_id' x).const_mul 2).sin.div_const 8)).const_mul (√2)
  unfold speed
  rw [show cos (2*x) * (2*1) / 8 = cos (2*x) / 4 by ring] at h
  exact h

/-- Along the ellipse with axes √3 and 1, the squared speed is 2 − cos(2x).
Use the tangent majorant to the square root at 2. -/
lemma tangent_le (x : ℝ) : ‖tangent x‖ ≤ speed x := by
  have ht : ‖tangent x‖^2 = 2 - cos (2*x) := by
    rw [coord_sq]
    simp only [tangent, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
      Complex.ofReal_im, Complex.ofReal_re, neg_zero, add_zero, zero_add, mul_pow,
      three_sq, neg_sq, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq x]
  have hp : 0 ≤ speed x := mul_nonneg (sqrt_nonneg _) (by linarith [Real.cos_le_one (2*x)])
  apply le_of_sq_le_sq _ hp
  rw [ht, speed, mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [sq_nonneg (cos (2*x))]

lemma clock_diff {x y : ℝ} (h : x ≤ y) : ‖loop y - loop x‖ ≤ clock y - clock x := by
  have hf (t : ℝ) : HasDerivAt (fun s => loop s - loop x) (tangent t) t :=
    (loop_hasDeriv t).sub_const _
  have hg (t : ℝ) : HasDerivAt (fun s => clock s - clock x) (speed t) t :=
    (clock_hasDeriv t).sub_const _
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).hasDerivWithinAt) (by simp) hg
    (fun t _ => tangent_le t) (right_mem_Icc.mpr h)

lemma loop_cover : frontier (ellipse (√3) 1) ⊆ loop '' Icc (-π) π := by
  rw [ellipse_front (by positivity)]
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_sphere,dist_zero_right] at hz
  have hr := Complex.norm_mul_cos_arg z
  have hi := Complex.norm_mul_sin_arg z
  rw [hz,one_mul] at hr hi
  refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
  apply Complex.ext <;> simp [loop,hr,hi,stretch_re,stretch_im]

theorem ep_upper : ep (√3) ≤ ENNReal.ofReal (2*π*√2) := by
  have hl (x y : ℝ) (h : x ≤ y) : dist (loop x) (loop y) ≤ dist (clock x) (clock y) := by
    rw [dist_comm, dist_comm (clock x), dist_eq_norm, Real.dist_eq]
    exact (clock_diff h).trans (le_abs_self _)
  have hc := length_compare (Icc (-π) π) loop clock zero_le_one (by
    intro x _ y _
    rw [one_mul]
    rcases le_total x y with he|he
    · exact hl x y he
    · rw [dist_comm, dist_comm (clock x)]
      exact hl y x he)
  rw [ENNReal.ofReal_one, one_mul, hausdorffMeasure_real] at hc
  have hm : Monotone clock := fun x y h =>
    sub_nonneg.mp ((norm_nonneg _).trans (clock_diff h))
  refine (measure_mono loop_cover).trans (hc.trans ((measure_mono
    (hm.image_Icc_subset (a := -π) (b := π))).trans ?_))
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  simp only [clock, mul_neg, Real.sin_neg, Real.sin_two_pi]
  exact le_of_eq (by ring)

end

/-! ## Projection bound and continuity -/

section
open MeasureTheory Real
open scoped ENNReal NNReal Pointwise

open Metric

def halfRim (i : Bool) : Set ℂ :=
  frontier (ellipse 4 1) ∩ {z | 0 < sgn i * z.im}

lemma half_length (i : Bool) : ENNReal.ofReal 8 ≤ lengthM (halfRim i) := by
  have hs : Ioo (-4:ℝ) 4 ⊆ Complex.re '' halfRim i := by
    rintro x ⟨hl,hr⟩
    have h : 0 < 1 - (x/4)^2 := by nlinarith
    let z : ℂ := ⟨x/4, sgn i * √(1-(x/4)^2)⟩
    refine ⟨stretch 4 z, ⟨?_,?_⟩, ?_⟩
    · rw [ellipse_front (by norm_num)]
      refine ⟨z,?_,rfl⟩
      rw [mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, coord_sq]
      dsimp only [z]
      rw [mul_pow, Real.sq_sqrt h.le, pow_two (sgn i), same]
      ring
    · change 0 < sgn i * (sgn i * √(1-(x/4)^2))
      rw [← mul_assoc, same,one_mul]
      exact Real.sqrt_pos.mpr h
    · rw [stretch_re]
      dsimp [z]; ring
  have hr : LipschitzWith 1 Complex.re := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm,Real.norm_eq_abs,Complex.sub_re]
      using Complex.abs_re_le_norm (z-w)
  have hu := hr.hausdorffMeasure_image_le (zero_le_one : 0 ≤ (1:ℝ)) (halfRim i)
  rw [hausdorffMeasure_real, ENNReal.coe_one, ENNReal.rpow_one, one_mul] at hu
  have hh := (measure_mono hs).trans hu
  rw [Real.volume_Ioo, show (4:ℝ)-(-4) = 8 by norm_num] at hh
  exact hh

theorem ep_lower : ENNReal.ofReal 16 ≤ ep 4 := by
  have hd : Disjoint (halfRim true) (halfRim false) := by
    rw [disjoint_left]
    rintro z ⟨_,hp⟩ ⟨_,hn⟩
    simp [sgn] at hp hn
    linarith
  have hm : MeasurableSet (halfRim false) := isClosed_frontier.measurableSet.inter
    (isOpen_lt continuous_const (Complex.continuous_im.const_mul (sgn false))).measurableSet
  have hs : halfRim true ∪ halfRim false ⊆ frontier (ellipse 4 1) :=
    union_subset inter_subset_left inter_subset_left
  change _ ≤ lengthM _
  refine le_trans ?_ (measure_mono hs)
  rw [measure_union hd hm,show (16:ℝ) = 8+8 by norm_num,
    ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact add_le_add (half_length true) (half_length false)

def P (a : ℝ) : ℝ := (ep a).toReal

lemma ep_bdd {a : ℝ} (ha : 1 ≤ a) :
    ep a ≤ ENNReal.ofReal ((1+|a-√3|)*(2*π*√2)) := by
  rw [ENNReal.ofReal_mul (by positivity)]
  exact (ep_compare ha (by linarith [three_lo] : 1 ≤ √3)).trans (mul_le_mul_right ep_upper _)

lemma ep_finite {a : ℝ} (ha : 1 ≤ a) : ep a ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ep_bdd ha)

lemma P_le {a b : ℝ} (ha : a ∈ Icc (√3) 4) (hb : b ∈ Icc (√3) 4) :
    P a - P b ≤ 10*π*√2 * |a-b| := by
  have ha' : 1 ≤ a := by linarith [ha.1, three_lo]
  have hb' : 1 ≤ b := by linarith [hb.1, three_lo]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ep_finite hb'))
    (ep_compare ha' hb')
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ep_bdd hb')
  rw [ENNReal.toReal_ofReal (by positivity)] at hl
  have hu : (ep b).toReal ≤ 10*π*√2 := by
    apply hl.trans
    have he : 1+|b-√3| ≤ 5 := by rw [abs_of_nonneg (sub_nonneg.mpr hb.1)]; linarith [hb.2,three_lo]
    linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ 2*π*√2 by positivity)]
  unfold P
  linarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (a-b))]

theorem P_cont : ContinuousOn P (Icc (√3) 4) := by
  let K : ℝ≥0 := ⟨10*π*√2,by positivity⟩
  apply LipschitzOnWith.continuousOn (K := K)
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rw [Real.dist_eq,Real.dist_eq]
  have h := P_le hb ha
  rw [abs_sub_comm b a] at h
  exact abs_le.mpr ⟨by change -(10*π*√2*|a-b|) ≤ _; linarith, P_le ha hb⟩

end

/-! ## Matching the shapes -/

section
open MeasureTheory Real
open scoped ENNReal NNReal Pointwise

lemma bp_low : 7624/1000 ≤ boxP := by
  have hr : 1414/1000 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  unfold boxP
  linarith

lemma bp_high : boxP ≤ 8 := by
  have hr : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  unfold boxP
  linarith

lemma left_bound : boxA * (P (√3))^2 ≤ boxP^2 * (√3 * π) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ep_upper
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  have hl : (P (√3))^2 ≤ (2*π*√2)^2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg h 2
  have hb : (7624/1000 : ℝ)^2 ≤ boxP^2 := pow_le_pow_left₀ (by norm_num) bp_low 2
  have hu : 32*π ≤ boxP^2*√3 := by
    have hh := mul_le_mul hb three_lo (by norm_num) (sq_nonneg boxP)
    linarith [Real.pi_lt_d4]
  calc
    _ ≤ 4 * (2*π*√2)^2 := mul_le_mul box_area.2.2 hl (sq_nonneg _) (by norm_num)
    _ = (32*π)*π := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu pi_pos.le

lemma right_bound : boxP^2 * (4*π) ≤ boxA * (P 4)^2 := by
  have h := ENNReal.toReal_mono (ep_finite (by norm_num : (1:ℝ) ≤ 4)) ep_lower
  rw [ENNReal.toReal_ofReal (by norm_num)] at h
  have hp : (16:ℝ)^2 ≤ (P 4)^2 := pow_le_pow_left₀ (by norm_num) h 2
  have hb := pow_le_pow_left₀ (by linarith [bp_low] : 0 ≤ boxP) bp_high 2
  calc
    _ ≤ 8^2 * (4*π) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = π * 16^2 := by ring
    _ ≤ _ := mul_le_mul box_area.2.1 hp (by norm_num) (pi_pos.le.trans box_area.2.1)

/-- Interpolate the scale-invariant ratio, then set the scale by area. -/
theorem match_shape : ∃ a b : ℝ, √3 ≤ a ∧ a ≤ 4 ∧ 0 < b ∧
    b^2 * (a * π) = boxA ∧ b*P a = boxP := by
  let f := fun a : ℝ => boxA * (P a)^2 - boxP^2 * (a * π)
  have hc : ContinuousOn f (Icc (√3) 4) :=
    (continuousOn_const.mul (P_cont.pow 2)).sub
      (continuousOn_const.mul (continuousOn_id.mul continuousOn_const))
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by linarith [three_hi] : √3 ≤ 4)
    hc (show 0 ∈ Icc (f (√3)) (f 4) from
      ⟨sub_nonpos.mpr left_bound,sub_nonneg.mpr right_bound⟩)
  have hpos : 0 < a := by linarith [ha.1,three_lo]
  have hA := pi_pos.trans_le box_area.2.1
  let b := √(boxA/(a*π))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b^2 * (a*π) = boxA := by
    unfold b
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  refine ⟨a,b,ha.1,ha.2,hb,hb',?_⟩
  have hp : 0 ≤ P a := ENNReal.toReal_nonneg
  apply (sq_eq_sq₀ (by positivity) (by linarith [bp_low] : 0 ≤ boxP)).mp
  apply mul_right_cancel₀ (by positivity : a*π ≠ 0)
  unfold f at he
  rw [mul_pow,mul_right_comm (b^2),hb']
  exact sub_eq_zero.mp he

end

/-! ## Scaling the areas, perimeters and contacts together -/

section
open MeasureTheory Real
open scoped ENNReal NNReal Pointwise

lemma dilate_copy (C : Set ℂ) (b : ℝ) (u v : ℂ) :
    copy (b • C) u (b • v) = b • copy C u v := by
  unfold copy
  rw [← image_smul, ← image_smul, image_image, image_image]
  congr 1
  funext z
  rw [smul_add, mul_smul_comm]

lemma dilate_disjoint {b : ℝ} (hb : 0 < b) {S T : Set ℂ}
    (h : Disjoint (interior S) (interior T)) :
    Disjoint (interior (b • S)) (interior (b • T)) := by
  let f : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero b hb.ne'
  change Disjoint (interior (f '' S)) (interior (f '' T))
  rw [← f.image_interior, ← f.image_interior, disjoint_image_iff f.injective]
  exact h

lemma dilate_kisses {b : ℝ} (hb : 0 < b) {C : Set ℂ} {n : ℕ}
    (hc : Kisses C n) : Kisses (b • C) n := by
  obtain ⟨u,v,hu,ht,hd,hp⟩ := hc
  refine ⟨u,fun i => b • v i,hu,?_,?_,?_⟩
  · intro i
    rw [dilate_copy]
    obtain ⟨z,hz,hz'⟩ := ht i
    exact ⟨b • z, mem_smul_set.mpr ⟨z,hz,rfl⟩, mem_smul_set.mpr ⟨z,hz',rfl⟩⟩
  · intro i
    rw [dilate_copy]
    exact dilate_disjoint hb (hd i)
  · intro i j hij
    rw [dilate_copy, dilate_copy]
    exact dilate_disjoint hb (hp hij)

lemma dilate_ellipse (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ellipse (b*a) b = b • ellipse a 1 := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hb.ne']
  simp only [ellipse,mem_ofPred_eq,Complex.smul_re,Complex.smul_im,smul_eq_mul,inv_one,one_mul,
    div_eq_inv_mul,mul_inv_rev, mul_assoc]

lemma dilate_length {b : ℝ} (hb : 0 < b) (C : Set ℂ) :
    lengthM (frontier (b • C)) = ENNReal.ofReal b * lengthM (frontier C) := by
  let f : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero b hb.ne'
  change lengthM (frontier (f '' C)) = _
  have e : ⇑f = ⇑(AffineMap.homothety (0:ℂ) b) := by
    funext z
    simp [f, Homeomorph.smulOfNeZero_apply, AffineMap.homothety_apply]
  rw [← f.image_frontier,e]
  have h := hausdorffMeasure_homothety_image (zero_le_one : 0 ≤ (1:ℝ)) (0:ℂ)
    hb.ne' (frontier C)
  rw [NNReal.rpow_one, ENNReal.smul_def, ENNReal.coe_nnreal_eq,
    coe_nnnorm,Real.norm_eq_abs, abs_of_pos hb] at h
  exact h

theorem counterexample : ¬ (type_of% @OMA.S_mo_346563.main) := by
  intro h
  obtain ⟨a,b,ha,hu,hb,he,hp⟩ := match_shape
  have ha' : 1 ≤ a := by linarith [three_lo]
  have ha0 : 0 < a := by linarith
  have hv : volume (ellipse (b*a) b) = volume box := by
    rw [dilate_ellipse _ hb, Measure.addHaar_smul_of_nonneg _ hb.le,
      Complex.finrank_real_complex,ellipse_area ha0,
      ← ENNReal.ofReal_mul (sq_nonneg b),he,box_area.1]
  have hl : lengthM (frontier (ellipse (b*a) b)) = lengthM (frontier box) := by
    rw [dilate_ellipse _ hb, dilate_length hb, box_length]
    change ENNReal.ofReal b * ep a = _
    rw [← hp, ENNReal.ofReal_mul hb.le, P, ENNReal.ofReal_toReal (ep_finite ha')]
  apply box_no_eight
  apply h box box_region (b*a) b (by positivity) hb hv hl 8
  rw [dilate_ellipse _ hb]
  exact dilate_kisses hb (ellipse_eight ha hu)

end

end
end EightContacts

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346563.main) :=
  EightContacts.counterexample
