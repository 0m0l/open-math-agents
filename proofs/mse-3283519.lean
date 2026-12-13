import OMAStatements.S_mse_3283519

/- A counterexample to dyadic uniqueness. Two complex exponential series solve the dilation equation. A cross product enforces the conditions at zero and two. Fixed-point enclosures certify the global bound and the discrepancy at three. -/

namespace OMA.FabiusInterval

def scale : ℤ := 4294967296

structure Ball where
  center : ℤ
  radius : ℤ

def Ball.Holds (a : Ball) (x : ℝ) : Prop := |(scale : ℝ)*x - a.center| ≤ a.radius

def Ball.integer (n : ℤ) : Ball := ⟨n*scale,0⟩
def Ball.add (a b : Ball) : Ball := ⟨a.center+b.center, a.radius+b.radius⟩
def Ball.neg (a : Ball) : Ball := ⟨-a.center, a.radius⟩
def Ball.times (a : Ball) (n : ℤ) : Ball := ⟨a.center*n, a.radius*|n|⟩
def Ball.divide (a : Ball) (d : ℤ) : Ball :=
  ⟨a.center / d, a.radius / d + 2⟩

def Ball.mul (a b : Ball) : Ball :=
  (⟨a.center*b.center, |a.center| *b.radius + |b.center| *a.radius + a.radius*b.radius⟩ : Ball).divide scale

lemma scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

lemma Ball.holds_integer (n : ℤ) : (Ball.integer n).Holds (n : ℝ) := by
  simp [Ball.Holds,Ball.integer,mul_comm]

lemma Ball.Holds.add {a b : Ball} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.add b).Holds (x+y) := by
  unfold Ball.Holds Ball.add at *
  push_cast
  calc |(scale : ℝ)*(x+y) - ((a.center : ℝ)+b.center)|
      = |((scale : ℝ)*x - a.center) + ((scale : ℝ)*y - b.center)| := by ring_nf
    _ ≤ _ := (abs_add_le ..).trans (add_le_add hx hy)

lemma Ball.Holds.neg {a : Ball} {x : ℝ} (hx : a.Holds x) : a.neg.Holds (-x) := by
  unfold Ball.Holds Ball.neg at *
  push_cast
  rwa [show (scale : ℝ)*(-x) - -(a.center : ℝ) = -((scale : ℝ)*x-a.center) by ring, abs_neg]

lemma Ball.Holds.times {a : Ball} {x : ℝ} (hx : a.Holds x) (n : ℤ) :
    (a.times n).Holds (x*n) := by
  unfold Ball.Holds Ball.times at *
  push_cast
  rw [← mul_assoc, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

lemma q28 (n d : ℤ) (hd : 0 < d) :
    |(n : ℝ)/d - (↑(n/d) : ℝ)| ≤ 1 := by
  have h1 := Int.ediv_mul_le n hd.ne'
  have h2 := Int.lt_ediv_add_one_mul_self n hd
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : (↑(n/d) : ℝ) * d ≤ n := by exact_mod_cast h1
  have hu : (n : ℝ) < ((↑(n/d) : ℝ)+1) * d := by exact_mod_cast h2
  exact abs_le.mpr ⟨by linarith [(le_div_iff₀ hp).mpr hl], by linarith [(div_lt_iff₀ hp).mpr hu]⟩

lemma Ball.Holds.divide {a : Ball} {x : ℝ} (hx : a.Holds x) {d : ℤ} (hd : 0 < d) :
    (a.divide d).Holds (x/d) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hr := (abs_le.mp (q28 a.radius d hd)).2
  unfold Ball.Holds Ball.divide at *
  push_cast
  calc |(scale : ℝ)*(x/d) - (↑(a.center / d) : ℝ)|
      = |((scale : ℝ)*x-a.center)/d + ((a.center : ℝ)/d - (↑(a.center / d) : ℝ))| := by ring_nf
    _ ≤ |((scale : ℝ)*x-a.center)/d| + |(a.center : ℝ)/d - (↑(a.center / d) : ℝ)| := abs_add_le .. 
    _ ≤ _ := by rw [abs_div,abs_of_pos hp]; linarith [div_le_div_of_nonneg_right hx hp.le,q28 a.center d hd]

lemma Ball.Holds.mul {a b : Ball} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.mul b).Holds (x*y) := by
  have ha : (0 : ℝ) ≤ a.radius := (abs_nonneg _).trans hx
  have hb : (0 : ℝ) ≤ b.radius := (abs_nonneg _).trans hy
  let p : Ball := ⟨a.center*b.center, |a.center| *b.radius + |b.center| *a.radius + a.radius*b.radius⟩
  have h : p.Holds ((scale : ℝ)*(x*y)) := by
    unfold Ball.Holds
    dsimp [p]
    push_cast
    let u := (scale : ℝ)*x - a.center
    let v := (scale : ℝ)*y - b.center
    have e : (scale : ℝ)*(scale*(x*y)) - (a.center : ℝ)*b.center =
        (a.center : ℝ)*v + (b.center : ℝ)*u + u*v := by dsimp [u,v]; ring
    rw [e]
    calc _ ≤ |(a.center : ℝ)*v| + |(b.center : ℝ)*u| + |u*v| :=
            (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
      _ ≤ _ := by
        simp only [abs_mul]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _))) (mul_le_mul hx hy (abs_nonneg _) ha)
  have res := h.divide (d := scale) (by decide)
  simpa only [Ball.mul,p,mul_div_cancel_left₀ _ scale_pos.ne'] using res

lemma Ball.Holds.widen {a : Ball} {x y : ℝ} (hx : a.Holds x) {r : ℤ}
    (he : |(scale : ℝ)*(y-x)| ≤ r) : (Ball.mk a.center (a.radius+r)).Holds y := by
  unfold Ball.Holds at *
  dsimp
  push_cast
  rw [show (scale : ℝ)*y - a.center = (scale*x-a.center) + scale*(y-x) by ring]
  exact (abs_add_le ..).trans (add_le_add hx he)

def Ball.magnitude (a : Ball) : ℤ := |a.center| + a.radius

lemma Ball.Holds.magnitude {a : Ball} {x : ℝ} (hx : a.Holds x) :
    |(scale : ℝ)*x| ≤ a.magnitude := by
  unfold Ball.magnitude
  push_cast
  calc |(scale : ℝ)*x| = |(a.center : ℝ) + (scale*x-a.center)| := by ring_nf
    _ ≤ _ := (abs_add_le ..).trans (add_le_add le_rfl hx)

def q29 (a : Ball) : ℕ → Ball
  | 0 => a
  | n+1 => let b := q29 a n; b.mul b

lemma q39 {a : Ball} {x : ℝ} (h : a.Holds x) (n : ℕ) :
    (q29 a n).Holds (x ^ (2^n : ℕ)) := by
  induction n with
  | zero => simpa [q29] using h
  | succ n ih => simpa only [q29, pow_succ 2 n, pow_mul, pow_two] using ih.mul ih

def q55 (t : Ball) : Ball :=
  let b := (Ball.integer 1).add t
  ⟨b.center, b.radius + (t.mul t).magnitude⟩

lemma q35 {a : Ball} {t : ℝ} (h : a.Holds t) (ht : |t| ≤ 1) :
    (q55 a).Holds (Real.exp t) := by
  apply (((Ball.holds_integer 1).add h)).widen
  have he := Real.abs_exp_sub_one_sub_id_le ht
  have hm := (h.mul h).magnitude
  rw [abs_mul,abs_of_pos scale_pos] at hm ⊢
  rw [abs_of_nonneg (mul_self_nonneg _)] at hm
  norm_num at *
  rw [show Real.exp t - (1+t) = Real.exp t-1-t by ring]
  exact (mul_le_mul_of_nonneg_left he scale_pos.le).trans (by simpa [pow_two] using hm)

def q12 (a : Ball) : Ball := q29 (q55 (a.divide 16384)) 14

lemma q9 {a : Ball} {x : ℝ} (h : a.Holds x) (hx : |x| ≤ 16384) :
    (q12 a).Holds (Real.exp x) := by
  have hd := h.divide (d := 16384) (by decide)
  have ht : |x / 16384| ≤ 1 := by rw [abs_div]; norm_num; linarith
  have hs := q39 (q35 hd ht) 14
  norm_num only [Nat.reducePow] at hs
  rw [← Real.exp_nat_mul] at hs
  push_cast at hs
  rw [show (16384 : ℝ) * (x / 16384) = x by ring] at hs
  exact hs

def q40 (a : Ball) : Ball :=
  let q := a.mul a
  let b := (Ball.integer 1).add (q.divide 2).neg
  let err := ((q.mul q).divide 16).magnitude
  ⟨b.center, b.radius + err⟩

lemma q36 {a : Ball} {x : ℝ} (h : a.Holds x) (hx : |x| ≤ 1) :
    (q40 a).Holds (Real.cos x) := by
  have q := h.mul h
  apply ((Ball.holds_integer 1).add (q.divide (d := 2) (by decide)).neg).widen
  have hm := ((q.mul q).divide (d := 16) (by decide)).magnitude
  rw [abs_mul,abs_of_pos scale_pos] at hm ⊢
  norm_num at hm ⊢
  have hp : 0 ≤ x*x*(x*x)/16 := div_nonneg (mul_self_nonneg _) (by norm_num)
  rw [abs_of_nonneg hp] at hm
  refine le_trans (mul_le_mul_of_nonneg_left ?_ scale_pos.le) hm
  have he := Real.cos_bound hx
  rw [show (1 + -(x*x/2)) = 1-x^2/2 by ring]
  rw [show |x|^4 = x^4 by rw [← abs_pow,abs_of_nonneg (by positivity)]] at he
  nlinarith [sq_nonneg (x^2)]

def q43 (b : Ball) : Ball := ((b.mul b).times 2).add (Ball.integer (-1))

def q7 (b : Ball) : ℕ → Ball
  | 0 => b
  | n+1 => q43 (q7 b n)

lemma q26 {b : Ball} {t : ℝ} (h : b.Holds (Real.cos t)) (n : ℕ) :
    (q7 b n).Holds (Real.cos ((2:ℝ)^n*t)) := by
  induction n with
  | zero => simpa [q7] using h
  | succ n ih =>
    have hd := ((ih.mul ih).times 2).add (Ball.holds_integer (-1))
    rw [show (2:ℝ)^(n+1)*t = 2*(2^n*t) by ring, Real.cos_two_mul]
    change (q43 (q7 b n)).Holds _
    convert hd using 1 <;> first | rfl | push_cast; ring

def piBall : Ball := ⟨13493037705,2⟩

lemma pi_sound : piBall.Holds Real.pi := by
  unfold Ball.Holds piBall scale
  norm_num
  exact abs_le.mpr ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩

def unitBall : Ball := ⟨0,scale⟩

lemma q57 {x : ℝ} (h : |x| ≤ 1) : unitBall.Holds x := by
  unfold Ball.Holds unitBall
  simp only [Int.cast_zero, sub_zero, abs_mul, abs_of_pos scale_pos]
  linarith [mul_le_mul_of_nonneg_left h scale_pos.le]

def q30 (a : Ball) : Ball :=
  let k := (a.center + piBall.center) / (2*piBall.center)
  let reduced := (Ball.mk a.center 0).add (piBall.times (-(2*k)))
  let t := reduced.divide 64
  if t.magnitude ≤ scale then
    let q := q7 (q40 t) 6
    let r := q.radius + a.radius
    if r < scale then ⟨q.center,r⟩ else unitBall
  else unitBall

lemma q13 {a : Ball} {x : ℝ} (ha : a.Holds x) : (q30 a).Holds (Real.cos x) := by
  let k := (a.center + piBall.center) / (2*piBall.center)
  let x0 : ℝ := (a.center : ℝ)/scale
  let z := x0 - (k : ℝ)*(2*Real.pi)
  have hx0 : (Ball.mk a.center 0).Holds x0 := by
    unfold Ball.Holds x0
    simp [mul_div_cancel₀,scale_pos.ne']
  let t := ((Ball.mk a.center 0).add (piBall.times (-(2*k)))).divide 64
  have ht : t.Holds (z/64) := by
    have h := (hx0.add (pi_sound.times (-(2*k)))).divide (d := 64) (by decide)
    change t.Holds _ at h
    convert h using 1
    dsimp [z]; push_cast; ring
  let q := q7 (q40 t) 6
  change Ball.Holds (if t.magnitude ≤ scale then (if q.radius+a.radius < scale then ⟨q.center,q.radius+a.radius⟩ else unitBall) else unitBall) _
  split_ifs with hsmall hrad
  · have hm := ht.magnitude
    have hmag : (t.magnitude : ℝ) ≤ scale := by exact_mod_cast hsmall
    rw [abs_mul, abs_of_pos scale_pos] at hm
    have harg : |z/64| ≤ 1 := by nlinarith [scale_pos]
    have hq := q26 (q36 ht harg) 6
    have hz : Real.cos z = Real.cos x0 := by
      dsimp [z]
      simpa [sub_eq_add_neg] using Real.cos_add_int_mul_two_pi x0 (-k)
    rw [show (2:ℝ)^6*(z/64)=z by ring,hz] at hq
    change q.Holds (Real.cos x0) at hq
    refine hq.widen (r := a.radius) ?_
    rw [abs_mul, abs_of_pos scale_pos]
    have H := mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le x x0) scale_pos.le
    apply H.trans
    rw [← abs_of_pos scale_pos, ← abs_mul, mul_sub]
    unfold Ball.Holds at ha
    rwa [show (scale : ℝ)*x0 = a.center by dsimp [x0]; field_simp [scale_pos.ne']]
  all_goals exact q57 (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

def q31 (a : Ball) : Ball := q30 ((piBall.divide 2).add a.neg)

lemma q32 {a : Ball} {x : ℝ} (h : a.Holds x) : (q31 a).Holds (Real.sin x) := by
  have h' := q13 ((pi_sound.divide (d := 2) (by decide)).add h.neg)
  simpa only [q31,Int.cast_ofNat, ←sub_eq_add_neg,Real.cos_pi_div_two_sub] using h'

end OMA.FabiusInterval

namespace OMA.P_mse_3283519
open MeasureTheory Complex Real Set Filter Topology

lemma le_one_of_concave {a b : ℝ} {F F' F'' : ℝ → ℝ}
    (ha : a ≤ 1) (hb : 1 ≤ b)
    (hF1 : F 1 = 1) (hF'1 : F' 1 = 0)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Icc a b, HasDerivAt F' (F'' x) x)
    (hconc : ∀ x ∈ Icc a b, F'' x ≤ 0) :
    ∀ x ∈ Icc a b, F x ≤ 1 := by
  have hanti : AntitoneOn F' (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun x hx => (hF' x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hF' x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hF' x (interior_subset hx)).deriv]
      exact hconc x (interior_subset hx)
  intro x hx
  rcases le_total x 1 with hx1 | h1x
  · have hmono : MonotoneOn F (Icc x 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x 1)
      · exact fun t ht => (hF t ⟨hx.1.trans ht.1, ht.2.trans hb⟩).continuousAt.continuousWithinAt
      · exact fun t ht => (hF t ⟨hx.1.trans (interior_subset ht).1, (interior_subset ht).2.trans hb⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm : t ∈ Icc a b := ⟨hx.1.trans (interior_subset ht).1, (interior_subset ht).2.trans hb⟩
        rw [(hF t htm).deriv, ← hF'1]
        exact hanti htm ⟨ha, hb⟩ (interior_subset ht).2
    have := hmono ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
    linarith
  · have hantiF : AntitoneOn F (Icc 1 x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 1 x)
      · exact fun t ht => (hF t ⟨ha.trans ht.1, ht.2.trans hx.2⟩).continuousAt.continuousWithinAt
      · exact fun t ht => (hF t ⟨ha.trans (interior_subset ht).1, (interior_subset ht).2.trans hx.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm : t ∈ Icc a b := ⟨ha.trans (interior_subset ht).1, (interior_subset ht).2.trans hx.2⟩
        rw [(hF t htm).deriv, ← hF'1]
        exact hanti ⟨ha, hb⟩ htm (interior_subset ht).1
    have := hantiF ⟨le_rfl, h1x⟩ ⟨h1x, le_rfl⟩ h1x
    linarith

end OMA.P_mse_3283519

namespace OMA.FabiusSeries
open Complex Real Filter Set MeasureTheory Topology

noncomputable def coef (z : ℂ) (k : ℤ) : ℂ :=
  (2:ℂ)^(-(k*(k-1)/2)) * z^(-k)

lemma step (z : ℂ) (hz : z≠0) (k : ℤ) :
    coef z (k+1) * (z * (2:ℂ)^k) = coef z k := by
  have hk : (k+1)*(k+1-1)/2 = k*(k-1)/2+k := by
    rw [show (k+1)*(k+1-1) = k*(k-1)+k*2 by ring, Int.add_mul_ediv_right _ _ (by decide)]
  unfold coef; rw [hk,neg_add,neg_add, zpow_add₀ (by norm_num : (2:ℂ)≠0),zpow_add₀ hz]
  rw [zpow_neg,zpow_neg]
  have h2 : (2:ℂ)^k ≠ 0 := zpow_ne_zero _ (by norm_num)
  field_simp <;> ring

noncomputable def term (z : ℂ) (k : ℤ) (x : ℝ) : ℂ :=
  coef z k * Complex.exp (z * (2:ℂ)^k * (max x 0 : ℝ))

noncomputable def H (z : ℂ) (x : ℝ) : ℂ := ∑' k : ℤ, term z k x

lemma q8 {z : ℂ} (hz : z.re ≤ 0) (k : ℤ) (x : ℝ) : ‖term z k x‖ ≤ ‖coef z k‖ := by
  unfold term
  rw [norm_mul,Complex.norm_exp]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Real.exp_le_one_iff.mpr
  rw [show z*(2:ℂ)^k*(max x 0:ℝ) = z * (((2:ℝ)^k * max x 0:ℝ):ℂ) by push_cast; ring,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg hz (mul_nonneg (by positivity) (le_max_right _ _))

lemma q44 {z : ℂ} (hz : 1 ≤ ‖z‖) (n : ℕ) (hn : 1≤n) :
    ‖coef z ((n:ℤ)+1)‖ ≤ (1/2:ℝ)*‖coef z n‖ := by
  have hnz : z ≠ 0 := by intro h; norm_num [h] at hz
  have he := congrArg norm (step z hnz n)
  simp only [norm_mul, zpow_natCast,norm_pow,Complex.norm_ofNat] at he
  have h2 : (2:ℝ)^1 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  have hpos := norm_nonneg (coef z ((n:ℤ)+1))
  have hprod : 2 ≤ ‖z‖ * (2:ℝ)^n := by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (by positivity : 0 ≤ (2:ℝ)^n)]
  nlinarith [mul_le_mul_of_nonneg_left hprod hpos]

lemma q45 {z : ℂ} (hz : z≠0) (h5 : ‖z‖ ≤ 5) (n : ℕ) (hn : 4≤n) :
    ‖coef z (-((n:ℤ)+1))‖ ≤ (1/2:ℝ)*‖coef z (-(n:ℤ))‖ := by
  have he := congrArg norm (step z hz (-((n:ℤ)+1)))
  rw [show -((n:ℤ)+1)+1 = -(n:ℤ) by ring] at he
  simp only [norm_mul, norm_zpow,Complex.norm_ofNat,zpow_neg,
    ← Nat.cast_succ, zpow_natCast] at he
  change ‖coef z (-(n.succ:ℤ))‖ ≤ _
  simp only [norm_inv, norm_pow, Complex.norm_ofNat] at he
  rw [←he]
  have h2 : (2:ℝ)^5 ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : 0 < (2:ℝ)^(n+1) := by positivity
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _) |>.trans_eq (mul_comm _ _)
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  norm_num at h2; linarith

lemma q17 (f : ℕ → ℝ) (N : ℕ) (hs : ∀ j, N≤j → f (j+1) ≤ (1/2:ℝ)*f j) (k : ℕ) :
    f (k+N) ≤ f N*(1/2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+N = (k+N)+1 by omega, pow_succ]
    linarith [hs (k+N) (by omega)]

lemma q11 {z : ℂ} (h1 : 1≤‖z‖) (h5 : ‖z‖≤5) :
    Summable (fun k : ℤ => ‖coef z k‖) := by
  have hz : z≠0 := by intro hh; norm_num [hh] at h1
  have hg : Summable (fun n : ℕ => (1/2:ℝ)^n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply (summable_nat_add_iff 10).mp
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hg.mul_left ‖coef z 10‖)
    exact q17 (fun n => ‖coef z n‖) 10 (fun j hj => by simpa using q44 h1 j (by omega))
  · apply (summable_nat_add_iff 10).mp
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hg.mul_left ‖coef z (-10)‖)
    exact q17 (fun n => ‖coef z (-(n:ℤ))‖) 10
      (fun j hj => by simpa using q45 hz h5 j (by omega))

lemma q46 {z : ℂ} (hr : z.re ≤ 0) (hc : Summable (fun k : ℤ => ‖coef z k‖)) :
    Continuous (H z) :=
  continuous_tsum (fun k => by unfold term; fun_prop) hc (q8 hr)

lemma q69 {z : ℂ} (hz : z≠0) (hr : z.re ≤ 0) (hc : Summable (fun k : ℤ => ‖coef z k‖))
    {x : ℝ} (hx : 0<x) : HasDerivAt (H z) (2*H z (2*x)) x := by
  let g' := fun (k : ℤ) (y : ℝ) => (2:ℂ)*term z (k-1) (2*y)
  have shift : ∀ k : ℤ, coef z k * (z*(2:ℂ)^k) = 2*coef z (k-1) := by
    intro k
    have he := step z hz (k-1)
    rw [sub_add_cancel] at he
    rw [show (2:ℂ)^k = (2:ℂ)^(k-1)*2 by rw [←zpow_add_one₀ (by norm_num : (2:ℂ) ≠ 0),sub_add_cancel]]
    linear_combination 2*he
  have hd (k : ℤ) (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) : HasDerivAt (term z k) (g' k y) y := by
    have hlin := (hasDerivAt_id y).ofReal_comp.const_mul (z*(2:ℂ)^k)
    have h := ((Complex.hasDerivAt_exp _).comp y hlin).const_mul (coef z k)
    have hh : HasDerivAt (fun t : ℝ => coef z k * Complex.exp (z*(2:ℂ)^k*(t:ℂ)))
        (g' k y) y := by
      apply h.congr_deriv
      unfold g' term
      rw [max_eq_left (by have := hy.out; linarith : 0≤2*y)]
      have e : (2:ℂ)^(k-1)*((2*y:ℝ):ℂ)=(2:ℂ)^k*(y:ℂ) := by
        push_cast
        rw [show (2:ℂ)^k = (2:ℂ)^(k-1)*2 by rw [←zpow_add_one₀ (by norm_num : (2:ℂ)≠0),sub_add_cancel]]
        ring
      rw [show z*(2:ℂ)^(k-1)*((2*y:ℝ):ℂ) = z*(2:ℂ)^k*(y:ℂ) by rw [mul_assoc,e,mul_assoc]]
      simp only [id_eq,Complex.ofReal_one,mul_one]
      linear_combination Complex.exp (z*2^k*(y:ℂ)) * shift k
    apply hh.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy.out] with t ht
    simp [term,max_eq_left ht.le]
  have hbase : Summable (fun k : ℤ => 2*‖coef z (k-1)‖) := by
    have hs := (Equiv.subRight (1:ℤ)).summable_iff.mpr hc
    exact hs.mul_left 2
  have hder := hasDerivAt_tsum_of_isPreconnected (g := term z) (g' := g') hbase
    isOpen_Ioi isPreconnected_Ioi hd
    (fun k t _ => by
      unfold g'; rw [norm_mul,Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left (q8 hr _ _) (by norm_num))
    hx (Summable.of_norm_bounded hc (fun k => q8 hr k x)) hx
  apply hder.congr_deriv
  unfold g' H
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.subRight (1:ℤ)).tsum_eq (fun k => term z k (2*x))

noncomputable def q20 (z : ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range 11, (term z n x + term z (-(n+1:ℤ)) x)

lemma q63 {z : ℂ} (h1 : 1≤‖z‖) (h5 : ‖z‖≤5) (hr : z.re≤0) (x : ℝ) :
    ‖H z x - q20 z x‖ ≤ 1/1000000 := by
  let f := fun n : ℕ => term z n x + term z (-(n+1:ℤ)) x
  have hz : z≠0 := by intro hh; norm_num [hh] at h1
  have hs := q11 h1 h5
  have hh : Summable (fun k : ℤ => term z k x) :=
    Summable.of_norm_bounded hs (fun k => q8 hr k x)
  have hf : Summable f := hh.hasSum.nat_add_neg_add_one.summable
  have he : (∑' n : ℕ, f n) = H z x := tsum_nat_add_neg_add_one hh
  have he' := hf.sum_add_tsum_nat_add 11
  rw [he] at he'
  have hrew : H z x - q20 z x = ∑' n : ℕ, f (n+11) := by
    change (∑ n ∈ Finset.range 11, f n) + _ = _ at he'
    change H z x - (∑ n ∈ Finset.range 11, f n) = _
    rw [←he']; abel
  let C := ‖coef z 11‖ + ‖coef z (-12)‖
  have hgeo : ∀ n : ℕ, ‖f (n+11)‖ ≤ C*(1/2:ℝ)^n := by
    intro n
    have hp := q17 (fun n => ‖coef z n‖) 11
      (fun j hj => by simpa using q44 h1 j (by omega)) n
    have hm := q17 (fun n => ‖coef z (-(n:ℤ))‖) 12
      (fun j hj => by simpa using q45 hz h5 j (by omega)) n
    apply (norm_add_le ..).trans
    dsimp only [C]
    rw [add_mul]
    refine add_le_add ((q8 hr _ x).trans hp) ((q8 hr _ x).trans ?_)
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc, show (11:ℤ)+1=12 by decide] using hm
  have hg := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)
  have hg' := hg.mul_left C
  have hs' := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hgeo hg'.summable
  rw [hrew]
  apply (norm_tsum_le_tsum_norm hs').trans
  apply (hs'.tsum_le_tsum hgeo hg'.summable).trans
  rw [hg'.tsum_eq]
  have hp : ‖coef z 11‖ ≤ (1:ℝ)/2^55 := by
    norm_num [coef,norm_mul,norm_zpow, Complex.norm_ofNat]
    first | positivity | grw [←h1]; norm_num
  have hm : ‖coef z (-12)‖ ≤ (5:ℝ)^12/2^78 := by
    norm_num [coef,norm_mul,norm_zpow,Complex.norm_ofNat]
    first | grw [h5]; norm_num | nlinarith [pow_le_pow_left₀ (norm_nonneg _) h5 12]
  dsimp [C]
  norm_num at hp hm ⊢
  linarith

end OMA.FabiusSeries

namespace OMA.FabiusSeries
open OMA.FabiusInterval Complex Real

def q6 (b : ℕ) : ℚ × ℚ := (-1/4, b)

def qmul (a b : ℚ × ℚ) : ℚ × ℚ :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

def qpow (z : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | n+1 => qmul (qpow z n) z

noncomputable def embed (a : ℚ × ℚ) : ℂ := (a.1:ℂ)+(a.2:ℂ)*Complex.I

lemma q47 (a b : ℚ × ℚ) : embed (qmul a b) = embed a * embed b := by
  unfold embed qmul
  simp only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul]
  linear_combination -(a.2:ℂ)*(b.2:ℂ)*Complex.I_sq

lemma q48 (z : ℚ × ℚ) (n : ℕ) : embed (qpow z n) = embed z ^ n := by
  induction n with
  | zero => simp [qpow,embed]
  | succ n ih => simp only [qpow,q47,ih,pow_succ]

def qinv (z : ℚ × ℚ) : ℚ × ℚ :=
  (z.1/(z.1^2+z.2^2),-z.2/(z.1^2+z.2^2))

lemma q64 (z : ℚ × ℚ) (hz : z.1^2+z.2^2 ≠ 0) :
    embed (qinv z) = (embed z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←q47]
  have h : qmul (qinv z) z = (1,0) := by
    ext <;> dsimp [qmul,qinv] <;> field_simp [hz] <;> ring
  rw [h]; simp [embed]

def qc (b : ℕ) (k : ℤ) : ℚ × ℚ :=
  let z := q6 b
  let u := match k with
    | .ofNat n => qpow (qinv z) n
    | .negSucc n => qpow z (n+1)
  let w := (2:ℚ)^(-(k*(k-1)/2))
  (w*u.1,w*u.2)

lemma q56 (b : ℕ) (k : ℤ) : embed (qc b k) = coef (embed (q6 b)) k := by
  have hn : (q6 b).1^2+(q6 b).2^2≠0 := by
    dsimp [q6]; positivity
  have hs (r : ℚ) (u : ℚ × ℚ) : embed (r*u.1,r*u.2) = (r:ℂ)*embed u := by
    unfold embed; push_cast; ring
  cases k with
  | ofNat n =>
    unfold qc
    rw [hs,q48,q64 _ hn]
    unfold coef
    push_cast; simp
  | negSucc n =>
    unfold qc
    rw [hs,q48]
    unfold coef
    push_cast; simp [Int.negSucc_eq]
    left; rw [←Int.natCast_one,←Int.natCast_add,zpow_natCast]

def qball (q : ℚ) : Ball := ⟨⌊q*scale⌋,1⟩

lemma q4 (q : ℚ) : (qball q).Holds (q:ℝ) := by
  unfold Ball.Holds qball
  dsimp
  have h1 := Int.floor_le (q*(scale:ℚ))
  have h2 := Int.lt_floor_add_one (q*(scale:ℚ))
  have hh : (⌊q*(scale:ℚ)⌋:ℝ) ≤ (q:ℝ)*scale := by exact_mod_cast h1
  have hh' : (q:ℝ)*scale < (⌊q*(scale:ℚ)⌋:ℝ)+1 := by exact_mod_cast h2
  norm_num only [Int.cast_one]; exact abs_le.mpr ⟨by linarith,by linarith⟩

noncomputable def Z (b : ℕ) := embed (q6 b)

lemma Z_re (b : ℕ) : (Z b).re = -1/4 := by simp [Z,embed,q6,Complex.add_re,Complex.mul_re]
lemma Z_im (b : ℕ) : (Z b).im = b := by simp [Z,embed,q6,Complex.add_im,Complex.mul_im]

lemma q27 {b : ℕ} (h3 : 3 ≤ b) (h4 : b ≤ 4) : 1≤‖Z b‖ ∧ ‖Z b‖≤5 := by
  have h := Complex.normSq_apply (Z b)
  have he := Complex.sq_norm (Z b)
  rw [h,Z_re,Z_im] at he
  have hl : (3:ℝ)≤b := by exact_mod_cast h3
  have hu : (b:ℝ)≤4 := by exact_mod_cast h4
  have hp := norm_nonneg (Z b)
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0≤(b:ℝ)+4)]

lemma qc_re (b : ℕ) (k : ℤ) : (coef (Z b) k).re = ((qc b k).1 : ℝ) := by
  unfold Z; rw [←q56]; simp [embed,Complex.add_re,Complex.mul_re]

lemma qc_im (b : ℕ) (k : ℤ) : (coef (Z b) k).im = ((qc b k).2 : ℝ) := by
  unfold Z; rw [←q56]; simp [embed,Complex.add_im,Complex.mul_im]

def q25 (b : ℕ) (k : ℤ) (x : Ball) : Ball × Ball :=
  let a := qball (qc b k).1
  let d := qball (qc b k).2
  let s := (qball ((2:ℚ)^k)).mul x
  let e := q12 (s.neg.divide 4)
  let t := s.times b
  let co := q30 t
  let si := q31 t
  ((e.mul ((a.mul co).add (d.mul si).neg)), e.mul ((a.mul si).add (d.mul co)))

lemma q21 {x : ℝ} {X : Ball} (hx : X.Holds x) (hx0 : 0≤x) (hx32 : x≤32)
    (b : ℕ) (k : ℤ) (hk : k ≤ 10) :
    (q25 b k X).1.Holds (term (Z b) k x).re ∧
    (q25 b k X).2.Holds (term (Z b) k x).im := by
  have hp : (2:ℝ)^k ≤ 2^(10:ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
  norm_num at hp
  have hs := (q4 ((2:ℚ)^k)).mul hx
  rw [Rat.cast_zpow, Rat.cast_ofNat] at hs
  have he := q9 (hs.neg.divide (d := 4) (by decide))
    (by rw [abs_of_nonpos (by have := mul_nonneg (by positivity : 0≤(2:ℝ)^k) hx0; norm_num; linarith)];
        norm_num; nlinarith [mul_le_mul hp hx32 hx0 (by norm_num)])
  have ht := hs.times (b:ℤ)
  have hc := q13 ht
  have hi := q32 ht
  have ha := q4 (qc b k).1
  have hd := q4 (qc b k).2
  rw [←qc_re] at ha
  rw [←qc_im] at hd
  have hr := he.mul ((ha.mul hc).add (hd.mul hi).neg)
  have hm := he.mul ((ha.mul hi).add (hd.mul hc))
  have e : (Z b)*(2:ℂ)^k*((max x 0:ℝ):ℂ) = (Z b)*(((2:ℝ)^k*x:ℝ):ℂ) := by
    rw [max_eq_left hx0]; push_cast; ring
  have re : ((Z b)*(((2:ℝ)^k*x:ℝ):ℂ)).re = -(2^k*x)/4 := by
    rw [Complex.mul_re,Z_re,Complex.ofReal_re,Complex.ofReal_im]; ring
  have im : ((Z b)*(((2:ℝ)^k*x:ℝ):ℂ)).im = (2^k*x)*(b:ℝ) := by
    rw [Complex.mul_im,Z_im,Complex.ofReal_re,Complex.ofReal_im]; ring
  constructor
  · change (q25 b k X).1.Holds _ at hr
    convert hr using 1
    rw [term,e,Complex.mul_re,Complex.exp_re,Complex.exp_im,re,im]
    push_cast; ring
  · change (q25 b k X).2.Holds _ at hm
    convert hm using 1
    rw [term,e,Complex.mul_im,Complex.exp_re,Complex.exp_im,re,im]
    push_cast; ring

def q5 (b : ℕ) (X : Ball) : ℕ → Ball × Ball
  | 0 => (Ball.integer 0,Ball.integer 0)
  | j+1 =>
    let p := q25 b (j:ℤ) X
    let m := q25 b (-(j+1:ℤ)) X
    let h := q5 b X j
    (h.1.add (p.1.add m.1),h.2.add (p.2.add m.2))

def q33 (b : ℕ) (X : Ball) : Ball × Ball :=
  let v := q5 b X 11
  let pad := scale/1000000+1
  (⟨v.1.center,v.1.radius+pad⟩,⟨v.2.center,v.2.radius+pad⟩)

lemma q22 {x : ℝ} {X : Ball} (hx : X.Holds x) (hx0 : 0≤x) (hx32 : x≤32)
    {b : ℕ} (h3 : 3≤b) (h4 : b≤4) :
    (q33 b X).1.Holds (H (Z b) x).re ∧ (q33 b X).2.Holds (H (Z b) x).im := by
  let f := fun n : ℕ => term (Z b) n x + term (Z b) (-(n+1:ℤ)) x
  have hs (j : ℕ) (hj : j≤11) :
      (q5 b X j).1.Holds (∑ k ∈ Finset.range j, f k).re ∧
      (q5 b X j).2.Holds (∑ k ∈ Finset.range j, f k).im := by
    induction j with
    | zero => simp [q5,Ball.integer,Ball.Holds]
    | succ j ih =>
      have prev := ih (by omega)
      have hp := q21 hx hx0 hx32 b (j:ℤ) (by omega)
      have hm := q21 hx hx0 hx32 b (-(j+1:ℤ)) (by omega)
      rw [Finset.sum_range_succ]
      exact ⟨prev.1.add (hp.1.add hm.1),prev.2.add (hp.2.add hm.2)⟩
  have hs' := hs 11 (by decide)
  change (q5 b X 11).1.Holds (q20 (Z b) x).re ∧
    (q5 b X 11).2.Holds (q20 (Z b) x).im at hs'
  have hz := q27 h3 h4
  have ht := q63 hz.1 hz.2 (by rw [Z_re];norm_num) x
  have er := (Complex.abs_re_le_norm _).trans ht
  have ei := (Complex.abs_im_le_norm _).trans ht
  have pad {t : ℝ} (h : |t| ≤ 1/1000000) : |(scale:ℝ)*t| ≤ ((scale/1000000+1:ℤ):ℝ) := by
    rw [abs_mul,abs_of_pos scale_pos]
    apply (mul_le_mul_of_nonneg_left h scale_pos.le).trans
    norm_num [scale]
  exact ⟨hs'.1.widen (pad er),hs'.2.widen (pad ei)⟩

def q41 (b : ℕ) (k : ℤ) : Ball :=
  let a := qball (qc b k).1
  let d := qball (qc b k).2
  let s := (qball ((2:ℚ)^k)).mul (Ball.integer 32)
  (Ball.mk (a.magnitude+d.magnitude) 0).mul (q12 (s.neg.divide 4))

def q42 (b : ℕ) : ℕ → Ball
  | 0 => Ball.integer 0
  | j+1 => (q42 b j).add ((q41 b j).add (q41 b (-(j+1:ℤ))))

def q34 (b : ℕ) : Ball :=
  let h := q42 b 11
  ⟨h.center,h.radius+(scale/1000000+1)⟩

lemma q14 (b : ℕ) (k : ℤ) (hk : k≤10) {x : ℝ} (hx : 32≤x) :
    ∃ y, (q41 b k).Holds y ∧ ‖term (Z b) k x‖ ≤ y := by
  let a := qball (qc b k).1
  let d := qball (qc b k).2
  let M : ℝ := ((a.magnitude:ℝ)+d.magnitude)/scale
  have hM : (Ball.mk (a.magnitude+d.magnitude) 0).Holds M := by
    dsimp [M,Ball.Holds]; push_cast; field_simp [scale_pos.ne']; simp
  have hp : (2:ℝ)^k ≤ 2^(10:ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
  norm_num at hp
  have hs := (q4 ((2:ℚ)^k)).mul (Ball.holds_integer 32)
  simp only [Rat.cast_zpow,Rat.cast_ofNat,Int.cast_ofNat] at hs
  have hE := q9 (hs.neg.divide (d := 4) (by decide))
    (by rw [abs_of_nonpos (by have := (zpow_pos (by norm_num : (0:ℝ)<2) k); norm_num; linarith)]; norm_num; linarith)
  refine ⟨_,hM.mul hE,?_⟩
  have hnorm : ‖coef (Z b) k‖ ≤ M := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    apply (le_div_iff₀ scale_pos).2
    have ha := (q4 (qc b k).1).magnitude
    have hd := (q4 (qc b k).2).magnitude
    rw [←qc_re,abs_mul,abs_of_pos scale_pos] at ha
    rw [←qc_im,abs_mul,abs_of_pos scale_pos] at hd
    dsimp only [a,d]; linarith
  rw [term,norm_mul,Complex.norm_exp]
  apply mul_le_mul hnorm _ (Real.exp_nonneg _) ((norm_nonneg _).trans hnorm)
  apply Real.exp_le_exp.mpr
  rw [show (Z b)*(2:ℂ)^k*((max x 0:ℝ):ℂ) = (Z b)*(((2:ℝ)^k*x:ℝ):ℂ) by
    rw [max_eq_left (by linarith : 0≤x)]; push_cast; ring,
    Complex.mul_re,Z_re,Complex.ofReal_re,Complex.ofReal_im]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0≤(2:ℝ)^k)]

lemma q23 {b : ℕ} (h3 : 3≤b) (h4 : b≤4) {x : ℝ} (hx : 32≤x) :
    ∃ y, (q34 b).Holds y ∧ ‖H (Z b) x‖ ≤ y := by
  let f := fun n : ℕ => term (Z b) n x + term (Z b) (-(n+1:ℤ)) x
  have hs (j : ℕ) (hj : j≤11) :
      ∃ y, (q42 b j).Holds y ∧ ‖∑ k ∈ Finset.range j, f k‖ ≤ y := by
    induction j with
    | zero => exact ⟨0, by simpa [q42] using Ball.holds_integer 0, by simp⟩
    | succ j ih =>
      obtain ⟨v,hv,hev⟩ := ih (by omega)
      obtain ⟨p,hp,hep⟩ := q14 b (j:ℤ) (by omega) hx
      obtain ⟨m,hm,hem⟩ := q14 b (-(j+1:ℤ)) (by omega) hx
      refine ⟨_,hv.add (hp.add hm),?_⟩
      rw [Finset.sum_range_succ]
      exact (norm_add_le ..).trans (add_le_add hev ((norm_add_le ..).trans (add_le_add hep hem)))
  obtain ⟨v,hv,hev⟩ := hs 11 (by decide)
  change ‖q20 (Z b) x‖ ≤ v at hev
  have hz := q27 h3 h4
  have ht := q63 hz.1 hz.2 (by rw [Z_re];norm_num) x
  refine ⟨v+1/1000000,hv.widen ?_,?_⟩
  · norm_num [scale]
  · have h := norm_sub_le (H (Z b) x - q20 (Z b) x) (-q20 (Z b) x)
    simp only [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
    linarith

end OMA.FabiusSeries

namespace OMA.FabiusSeries
open OMA.FabiusInterval Complex Real Set MeasureTheory

structure q3 (α : Type) where
  a : α
  b : α
  c : α

noncomputable def V (x : ℝ) : q3 ℝ := ⟨(H (Z 3) x).im,(H (Z 4) x).re,(H (Z 4) x).im⟩

noncomputable def cross (v w : q3 ℝ) : q3 ℝ :=
  ⟨v.b*w.c-v.c*w.b,v.c*w.a-v.a*w.c,v.a*w.b-v.b*w.a⟩

noncomputable def dot (v w : q3 ℝ) : ℝ := (v.a*w.a+v.b*w.b)+v.c*w.c

noncomputable def weights := cross (V 0) (V 2)
noncomputable def q2 := dot weights (V 1)
noncomputable def G (x : ℝ) := dot weights (V x)/q2

lemma q15 {b : ℕ} (h3 : 3≤b) (h4 : b≤4) : Continuous (H (Z b)) := by
  have hz := q27 h3 h4
  exact q46 (by rw [Z_re];norm_num) (q11 hz.1 hz.2)

lemma q37 {b : ℕ} (h3 : 3≤b) (h4 : b≤4) {x : ℝ} (hx : 0<x) :
    HasDerivAt (H (Z b)) (2*H (Z b) (2*x)) x := by
  have hz := q27 h3 h4
  apply q69 _ (by rw [Z_re];norm_num) (q11 hz.1 hz.2) hx
  intro h; rw [h,norm_zero] at hz; linarith [hz.1]

lemma G_zero : G 0 = 0 := by
  unfold G weights dot cross; dsimp; ring

lemma G_two : G 2 = 0 := by
  unfold G weights dot cross; dsimp; ring

lemma G_one (h : q2 ≠ 0) : G 1 = 1 := div_self h

lemma G_cont : Continuous G := by
  have h3 := q15 (b := 3) (by decide) (by decide)
  have h4 := q15 (b := 4) (by decide) (by decide)
  unfold G V dot; fun_prop

lemma q54 {x : ℝ} (hx : 0<x) : HasDerivAt G (2*G (2*x)) x := by
  have h3 := q37 (b := 3) (by decide) (by decide) hx
  have h4 := q37 (b := 4) (by decide) (by decide) hx
  have h3i := (Complex.imCLM.hasFDerivAt.comp x h3.hasFDerivAt).hasDerivAt
  have h4r := (Complex.reCLM.hasFDerivAt.comp x h4.hasFDerivAt).hasDerivAt
  have h4i := (Complex.imCLM.hasFDerivAt.comp x h4.hasFDerivAt).hasDerivAt
  have hh := ((((h3i.const_mul weights.a).add (h4r.const_mul weights.b)).add
    (h4i.const_mul weights.c)).div_const q2)
  apply hh.congr_deriv
  simp [G,dot,V]; ring

lemma q68 {x : ℝ} (hx : 0<x) :
    HasDerivAt (fun t => 2*G (2*t)) (8*G (4*x)) x := by
  have h : HasDerivAt (fun t : ℝ => 2*t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  apply (((q54 (x := 2*x) (by linarith)).comp x h).const_mul 2).congr_deriv
  rw [show 2*(2*x)=4*x by ring]; ring

lemma q58 : ∀ x : ℝ, (if x≤0 then 0 else G x) =
    ∫ t in (0:ℝ)..(2*x), if t≤0 then 0 else G t := by
  intro x
  by_cases hx : x≤0
  · rw [if_pos hx]
    symm
    calc _ = ∫ t in (0:ℝ)..(2*x), (0:ℝ) := by
              apply intervalIntegral.integral_congr
              intro t ht
              rw [uIcc_of_ge (by linarith)] at ht
              exact if_pos ht.2
         _ = 0 := by simp
  · rw [if_neg hx]
    have hpos : 0 < x := lt_of_not_ge hx
    have he (t : ℝ) (ht : t ∈ uIcc 0 (2*x)) : (if t≤0 then 0 else G t) = G t := by
      rw [uIcc_of_le (by linarith)] at ht
      split_ifs with h
      · have : t=0 := le_antisymm h ht.1; subst t; exact G_zero.symm
      · rfl
    rw [intervalIntegral.integral_congr he]
    have hd (t : ℝ) (ht : t ∈ Ioo 0 (2*x)) : HasDerivAt (fun s : ℝ => G (s/2)) (G t) t := by
      have h : HasDerivAt (fun s : ℝ => s/2) (1/2) t := by simpa using (hasDerivAt_id t).div_const 2
      apply ((q54 (x := t/2) (by linarith [ht.1])).comp t h).congr_deriv
      rw [show 2*(t/2)=t by ring]; ring
    have hc : Continuous (fun s : ℝ => G (s/2)) := G_cont.comp (by fun_prop)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hc.continuousOn hd
      (G_cont.intervalIntegrable ..)]
    simp [G_zero]

lemma q24 (hn : 0<q2)
    (hleft : ∀ x ∈ Icc (0:ℝ) (3/4), |G x| ≤ 1)
    (hright : ∀ x ∈ Icc (5/4:ℝ) 32, |G x| ≤ 1)
    (htail : ∀ x : ℝ, 32≤x → |G x| ≤ 1)
    (hmid : ∀ x ∈ Icc (3/4:ℝ) (5/4), -1≤G x)
    (hconc : ∀ x ∈ Icc (3:ℝ) 5, -1<G x ∧ G x≤0) :
    ¬(type_of% @OMA.S_mse_3283519.main) := by
  have hup := OMA.P_mse_3283519.le_one_of_concave (a := 3/4) (b := 5/4)
    (by norm_num) (by norm_num) (G_one hn.ne')
    (F' := fun t => 2*G (2*t)) (F'' := fun t => 8*G (4*t))
    (by simp [G_two]) (fun t ht => q54 (by linarith [ht.1]))
    (fun t ht => q68 (by linarith [ht.1]))
    (fun t ht => mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (hconc (4*t) ⟨by linarith [ht.1],by linarith [ht.2]⟩).2)
  let F := fun x : ℝ => if x≤0 then 0 else G x
  have hb (x : ℝ) : F x ∈ Icc (-1:ℝ) 1 := by
    by_cases hx : x≤0
    · simp [F,hx]
    simp only [F,if_neg hx]
    by_cases h1 : x≤3/4
    · exact abs_le.mp (hleft x ⟨(le_of_not_ge hx),h1⟩)
    by_cases h2 : 5/4≤x
    · rcases le_total x 32 with h | h
      · exact abs_le.mp (hright x ⟨h2,h⟩)
      · exact abs_le.mp (htail x h)
    have hm : x ∈ Icc (3/4:ℝ) (5/4) := ⟨by linarith,by linarith⟩
    exact ⟨hmid x hm,hup x hm⟩
  intro hall
  have h1 : F 1 = 1 := by simpa [F,show ¬ (1:ℝ)≤0 by norm_num] using G_one hn.ne'
  have h := hall F hb q58 h1 3 0
  rw [show OMA.S_mse_3283519.calF 3 0 = -1 by decide +kernel] at h
  norm_num [F] at h
  linarith [(hconc 3 (by constructor <;> norm_num)).1]

end OMA.FabiusSeries

namespace OMA.FabiusSeries
open OMA.FabiusInterval Set

def VBox (X : Ball) : q3 Ball := ⟨(q33 3 X).2,(q33 4 X).1,(q33 4 X).2⟩
def TH (B : q3 Ball) (v : q3 ℝ) := B.a.Holds v.a ∧ B.b.Holds v.b ∧ B.c.Holds v.c
def CBox (v w : q3 Ball) : q3 Ball :=
  ⟨(v.b.mul w.c).add (v.c.mul w.b).neg,(v.c.mul w.a).add (v.a.mul w.c).neg,
    (v.a.mul w.b).add (v.b.mul w.a).neg⟩
def DBox (v w : q3 Ball) := ((v.a.mul w.a).add (v.b.mul w.b)).add (v.c.mul w.c)
lemma q18 {X : Ball} {x : ℝ} (hx : X.Holds x) (h0 : 0≤x) (h32 : x≤32) :
    TH (VBox X) (V x) := by
  have a := q22 hx h0 h32 (b := 3) (by decide) (by decide)
  have b := q22 hx h0 h32 (b := 4) (by decide) (by decide)
  exact ⟨a.2,b⟩
lemma q59 {A B : q3 Ball} {v w : q3 ℝ} (a : TH A v) (b : TH B w) :
    TH (CBox A B) (cross v w) := by
  simpa only [TH,CBox,cross,sub_eq_add_neg] using
    And.intro ((a.2.1.mul b.2.2).add (a.2.2.mul b.2.1).neg)
    (And.intro ((a.2.2.mul b.1).add (a.1.mul b.2.2).neg) ((a.1.mul b.2.1).add (a.2.1.mul b.1).neg))
lemma q38 {A B : q3 Ball} {v w : q3 ℝ} (a : TH A v) (b : TH B w) :
    (DBox A B).Holds (dot v w) := ((a.1.mul b.1).add (a.2.1.mul b.2.1)).add (a.2.2.mul b.2.2)

def wc : q3 Ball := ⟨⟨-1970874852,9896515⟩,⟨-1688334549,7183521⟩,⟨-70875995,8965310⟩⟩
def dc : Ball := ⟨5863064027,59838658⟩
def q19 (l r : ℤ) : Ball := (Ball.mk (l+r) (r-l)).divide 2

lemma q49 {x : ℝ} {l r : ℤ} (hl : (l:ℝ) ≤ scale*x) (hr : (scale:ℝ)*x ≤ r) :
    (q19 l r).Holds x := by
  have h : (Ball.mk (l+r) (r-l)).Holds (2*x) := by
    unfold Ball.Holds
    dsimp; push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h' := h.divide (d := 2) (by decide)
  simpa [q19] using h'

lemma q50 {a b : Ball} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (h : a.center+a.radius < b.center-b.radius) : x < y := by
  have e : (a.center:ℝ)+a.radius < (b.center:ℝ)-b.radius := by exact_mod_cast h
  have ex := abs_le.mp hx
  have ey := abs_le.mp hy
  apply lt_of_mul_lt_mul_left (a := (scale:ℝ)) _ scale_pos.le
  linarith

def leaf (lo hi l r : ℤ) : Bool :=
  let y := DBox wc (VBox (q19 l r))
  let a := dc.times lo
  let b := dc.times hi
  decide (a.center+a.radius < y.center-y.radius ∧ y.center+y.radius < b.center-b.radius)

lemma q10 (h : dc.Holds q2) : 1 < q2 := by
  have e := abs_le.mp h
  norm_num [dc,scale] at e
  linarith

lemma q60 {lo hi l r : ℤ} {x : ℝ} (hw : TH wc weights) (hd : dc.Holds q2)
    (h : leaf lo hi l r = true) (h0 : 0≤x) (h32 : x≤32)
    (hl : (l:ℝ) ≤ scale*x) (hr : (scale:ℝ)*x ≤ r) : (lo:ℝ)<G x ∧ G x<hi := by
  let y := DBox wc (VBox (q19 l r))
  have hy : y.Holds (dot weights (V x)) := q38 hw (q18 (q49 hl hr) h0 h32)
  have hh : (dc.times lo).center+(dc.times lo).radius < y.center-y.radius ∧
      y.center+y.radius < (dc.times hi).center-(dc.times hi).radius := of_decide_eq_true h
  have ha := q50 (hd.times lo) hy hh.1
  have hb := q50 hy (hd.times hi) hh.2
  have hp : 0<q2 := by linarith [q10 hd]
  exact ⟨(lt_div_iff₀ hp).2 (by linarith),(div_lt_iff₀ hp).2 (by linarith)⟩

lemma q61 (hw : TH wc weights) (hd : dc.Holds q2)
    (ha : q34 3 = ⟨2007242456,413046⟩) (hb : q34 4 = ⟨4270064192,700085⟩)
    (x : ℝ) (hx : 32≤x) : |G x| ≤ 1 := by
  obtain ⟨u,hu,h3⟩ := q23 (b := 3) (by decide) (by decide) hx
  obtain ⟨v,hv,h4⟩ := q23 (b := 4) (by decide) (by decide) hx
  rw [ha] at hu
  rw [hb] at hv
  have eu := abs_le.mp hu
  have ev := abs_le.mp hv
  norm_num [scale] at eu ev
  have um : ‖H (Z 3) x‖ ≤ 1 := by linarith
  have vm : ‖H (Z 4) x‖ ≤ 1 := by linarith
  have hu' := (Complex.abs_im_le_norm _).trans um
  have hv' := (Complex.abs_re_le_norm _).trans vm
  have hv'' := (Complex.abs_im_le_norm _).trans vm
  have wa := hw.1.magnitude
  have wb := hw.2.1.magnitude
  have wcc := hw.2.2.magnitude
  norm_num [wc,scale,Ball.magnitude,abs_mul] at wa wb wcc
  have wsum : |weights.a| + |weights.b| + |weights.c| ≤ 1 := by linarith
  have e : |dot weights (V x)| ≤ 1 := by
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) le_rfl).trans
    unfold V; dsimp only
    simp only [abs_mul]
    calc _ ≤ |weights.a| * 1+|weights.b| * 1+|weights.c| * 1 := add_le_add
               (add_le_add (mul_le_mul_of_nonneg_left hu' (abs_nonneg _))
                 (mul_le_mul_of_nonneg_left hv' (abs_nonneg _)))
               (mul_le_mul_of_nonneg_left hv'' (abs_nonneg _))
         _ ≤ 1 := by simpa using wsum
  have hd' := q10 hd
  have hp : 0<q2 := by linarith
  rw [G,abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).2 (by linarith)

end OMA.FabiusSeries

namespace OMA.FabiusSeries
open OMA.FabiusInterval
deriving instance DecidableEq for Ball
deriving instance DecidableEq for q3

def q65 : q3 Ball := ⟨⟨2640552486,985633⟩,⟨-3192428828,1414548⟩,⟨2619919444,1417557⟩⟩
lemma q51 : VBox (Ball.integer 0) = q65 := by decide +kernel

def q66 : q3 Ball := ⟨⟨-5217742482,739023⟩,⟨-8153703648,1175619⟩,⟨-15971151328,1901853⟩⟩
lemma q52 : VBox (Ball.integer 1) = q66 := by decide +kernel

def q67 : q3 Ball := ⟨⟨-11103553612,959852⟩,⟨13308917263,2504551⟩,⟨-8270645801,1682784⟩⟩
lemma q53 : VBox (Ball.integer 2) = q67 := by decide +kernel

lemma q62 : TH wc weights ∧ dc.Holds q2 := by
  have h0 := q18 (X := Ball.integer 0) (x := 0) (by simpa using Ball.holds_integer 0) (by norm_num) (by norm_num)
  have h1 := q18 (X := Ball.integer 1) (x := 1) (by simpa using Ball.holds_integer 1) (by norm_num) (by norm_num)
  have h2 := q18 (X := Ball.integer 2) (x := 2) (by simpa using Ball.holds_integer 2) (by norm_num) (by norm_num)
  rw [q51] at h0
  rw [q52] at h1
  rw [q53] at h2
  have w := q59 h0 h2
  rw [show CBox q65 q67 = wc by decide +kernel] at w
  have d := q38 w h1
  rw [show DBox wc q66 = dc by decide +kernel] at d
  exact ⟨w,d⟩

lemma tail3 : q34 3 = ⟨2007242456,413046⟩ := by decide +kernel
lemma tail4 : q34 4 = ⟨4270064192,700085⟩ := by decide +kernel

end OMA.FabiusSeries

namespace OMA.FabiusSeries
open OMA.FabiusInterval Set

def q16 (lo hi l r : ℤ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 32 → (l:ℝ) ≤ scale*x → (scale:ℝ)*x ≤ r → (lo:ℝ)<G x ∧ G x<hi

lemma q1 {lo hi l m r : ℤ} (a : q16 lo hi l m) (b : q16 lo hi m r) :
    q16 lo hi l r := by
  intro x h0 h32 hl hr
  rcases le_total ((scale:ℝ)*x) (m:ℝ) with h | h
  · exact a x h0 h32 hl h
  · exact b x h0 h32 h hr

lemma q0 {lo hi l r : ℤ} (hw : TH wc weights) (hd : dc.Holds q2)
    (h : leaf lo hi l r = true) : q16 lo hi l r :=
  fun _ h0 h32 hl hr => q60 hw hd h h0 h32 hl hr

lemma tile0 : leaf (-1) 1 0 805306368 = true := by decide +kernel
lemma tile1 : leaf (-1) 1 805306368 1610612736 = true := by decide +kernel
lemma tile2 : leaf (-1) 1 1610612736 2013265920 = true := by decide +kernel
lemma tile3 : leaf (-1) 1 2013265920 2415919104 = true := by decide +kernel
lemma tile4 : leaf (-1) 1 2415919104 2617245696 = true := by decide +kernel
lemma tile5 : leaf (-1) 1 2617245696 2818572288 = true := by decide +kernel
lemma tile6 : leaf (-1) 1 2818572288 3019898880 = true := by decide +kernel
lemma tile7 : leaf (-1) 1 3019898880 3120562176 = true := by decide +kernel
lemma tile8 : leaf (-1) 1 3120562176 3221225472 = true := by decide +kernel

lemma q70 (hw : TH wc weights) (hd : dc.Holds q2) : q16 (-1) 1 0 3221225472 :=
  (q1 (q1 (q0 hw hd tile0) (q0 hw hd tile1)) (q1 (q1 (q0 hw hd tile2) (q0 hw hd tile3)) (q1 (q1 (q0 hw hd tile4) (q0 hw hd tile5)) (q1 (q0 hw hd tile6) (q1 (q0 hw hd tile7) (q0 hw hd tile8))))))

lemma tile9 : leaf (-1) 1 5368709120 5497683968 = true := by decide +kernel
lemma q74 : leaf (-1) 1 5497683968 5626658816 = true := by decide +kernel
lemma q75 : leaf (-1) 1 5626658816 5884608512 = true := by decide +kernel
lemma q76 : leaf (-1) 1 5884608512 6400507904 = true := by decide +kernel
lemma q77 : leaf (-1) 1 6400507904 6916407296 = true := by decide +kernel
lemma q78 : leaf (-1) 1 6916407296 7432306688 = true := by decide +kernel
lemma q79 : leaf (-1) 1 7432306688 8464105472 = true := by decide +kernel
lemma q80 : leaf (-1) 1 8464105472 9495904256 = true := by decide +kernel
lemma q81 : leaf (-1) 1 9495904256 10527703040 = true := by decide +kernel
lemma q82 : leaf (-1) 1 10527703040 11043602432 = true := by decide +kernel
lemma q83 : leaf (-1) 1 11043602432 11301552128 = true := by decide +kernel
lemma q84 : leaf (-1) 1 11301552128 11559501824 = true := by decide +kernel
lemma q85 : leaf (-1) 1 11559501824 11817451520 = true := by decide +kernel
lemma q86 : leaf (-1) 1 11817451520 12075401216 = true := by decide +kernel
lemma q87 : leaf (-1) 1 12075401216 12333350912 = true := by decide +kernel
lemma q88 : leaf (-1) 1 12333350912 12591300608 = true := by decide +kernel
lemma q89 : leaf (-1) 1 12591300608 12849250304 = true := by decide +kernel
lemma q90 : leaf (-1) 1 12849250304 13107200000 = true := by decide +kernel
lemma q91 : leaf (-1) 1 13107200000 13623099392 = true := by decide +kernel
lemma q92 : leaf (-1) 1 13623099392 14138998784 = true := by decide +kernel
lemma q93 : leaf (-1) 1 14138998784 14654898176 = true := by decide +kernel
lemma q94 : leaf (-1) 1 14654898176 15686696960 = true := by decide +kernel
lemma q95 : leaf (-1) 1 15686696960 16718495744 = true := by decide +kernel
lemma q96 : leaf (-1) 1 16718495744 17750294528 = true := by decide +kernel
lemma q97 : leaf (-1) 1 17750294528 18782093312 = true := by decide +kernel
lemma q98 : leaf (-1) 1 18782093312 19297992704 = true := by decide +kernel
lemma q99 : leaf (-1) 1 19297992704 19813892096 = true := by decide +kernel
lemma q100 : leaf (-1) 1 19813892096 20329791488 = true := by decide +kernel
lemma q101 : leaf (-1) 1 20329791488 20845690880 = true := by decide +kernel
lemma q102 : leaf (-1) 1 20845690880 21877489664 = true := by decide +kernel
lemma q103 : leaf (-1) 1 21877489664 23941087232 = true := by decide +kernel
lemma q104 : leaf (-1) 1 23941087232 26004684800 = true := by decide +kernel
lemma q105 : leaf (-1) 1 26004684800 28068282368 = true := by decide +kernel
lemma q106 : leaf (-1) 1 28068282368 30131879936 = true := by decide +kernel
lemma q107 : leaf (-1) 1 30131879936 32195477504 = true := by decide +kernel
lemma q108 : leaf (-1) 1 32195477504 34259075072 = true := by decide +kernel
lemma q109 : leaf (-1) 1 34259075072 36322672640 = true := by decide +kernel
lemma q110 : leaf (-1) 1 36322672640 38386270208 = true := by decide +kernel
lemma q111 : leaf (-1) 1 38386270208 42513465344 = true := by decide +kernel
lemma q112 : leaf (-1) 1 42513465344 44577062912 = true := by decide +kernel
lemma q113 : leaf (-1) 1 44577062912 46640660480 = true := by decide +kernel
lemma q114 : leaf (-1) 1 46640660480 50767855616 = true := by decide +kernel
lemma q115 : leaf (-1) 1 50767855616 54895050752 = true := by decide +kernel
lemma q116 : leaf (-1) 1 54895050752 63149441024 = true := by decide +kernel
lemma q117 : leaf (-1) 1 63149441024 67276636160 = true := by decide +kernel
lemma q118 : leaf (-1) 1 67276636160 71403831296 = true := by decide +kernel
lemma q119 : leaf (-1) 1 71403831296 137438953472 = true := by decide +kernel

lemma q71 (hw : TH wc weights) (hd : dc.Holds q2) : q16 (-1) 1 5368709120 137438953472 :=
  (q1 (q1 (q1 (q1 (q1 (q1 (q1 (q1 (q1 (q1 (q0 hw hd tile9) (q0 hw hd q74)) (q0 hw hd q75)) (q0 hw hd q76)) (q1 (q0 hw hd q77) (q0 hw hd q78))) (q1 (q0 hw hd q79) (q0 hw hd q80))) (q1 (q1 (q0 hw hd q81) (q1 (q0 hw hd q82) (q1 (q0 hw hd q83) (q0 hw hd q84)))) (q1 (q1 (q1 (q0 hw hd q85) (q0 hw hd q86)) (q1 (q0 hw hd q87) (q0 hw hd q88))) (q1 (q1 (q0 hw hd q89) (q0 hw hd q90)) (q0 hw hd q91))))) (q1 (q1 (q1 (q1 (q0 hw hd q92) (q0 hw hd q93)) (q0 hw hd q94)) (q1 (q0 hw hd q95) (q0 hw hd q96))) (q1 (q1 (q0 hw hd q97) (q1 (q0 hw hd q98) (q0 hw hd q99))) (q1 (q1 (q0 hw hd q100) (q0 hw hd q101)) (q0 hw hd q102))))) (q1 (q1 (q1 (q0 hw hd q103) (q0 hw hd q104)) (q1 (q0 hw hd q105) (q0 hw hd q106))) (q1 (q1 (q0 hw hd q107) (q0 hw hd q108)) (q1 (q0 hw hd q109) (q0 hw hd q110))))) (q1 (q1 (q1 (q0 hw hd q111) (q1 (q0 hw hd q112) (q0 hw hd q113))) (q1 (q0 hw hd q114) (q0 hw hd q115))) (q1 (q0 hw hd q116) (q1 (q0 hw hd q117) (q0 hw hd q118))))) (q0 hw hd q119))

lemma q120 : leaf (-1) 4 3221225472 5368709120 = true := by decide +kernel

lemma q72 (hw : TH wc weights) (hd : dc.Holds q2) : q16 (-1) 4 3221225472 5368709120 :=
  (q0 hw hd q120)

lemma q121 : leaf (-1) 0 12884901888 13153337344 = true := by decide +kernel
lemma q122 : leaf (-1) 0 13153337344 13421772800 = true := by decide +kernel
lemma q123 : leaf (-1) 0 13421772800 13958643712 = true := by decide +kernel
lemma q124 : leaf (-1) 0 13958643712 14495514624 = true := by decide +kernel
lemma q125 : leaf (-1) 0 14495514624 15032385536 = true := by decide +kernel
lemma q126 : leaf (-1) 0 15032385536 15569256448 = true := by decide +kernel
lemma q127 : leaf (-1) 0 15569256448 16106127360 = true := by decide +kernel
lemma q128 : leaf (-1) 0 16106127360 16642998272 = true := by decide +kernel
lemma q129 : leaf (-1) 0 16642998272 17179869184 = true := by decide +kernel
lemma q130 : leaf (-1) 0 17179869184 17716740096 = true := by decide +kernel
lemma q131 : leaf (-1) 0 17716740096 18253611008 = true := by decide +kernel
lemma q132 : leaf (-1) 0 18253611008 18790481920 = true := by decide +kernel
lemma q133 : leaf (-1) 0 18790481920 19327352832 = true := by decide +kernel
lemma q134 : leaf (-1) 0 19327352832 19864223744 = true := by decide +kernel
lemma q135 : leaf (-1) 0 19864223744 20401094656 = true := by decide +kernel
lemma q136 : leaf (-1) 0 20401094656 20937965568 = true := by decide +kernel
lemma q137 : leaf (-1) 0 20937965568 21474836480 = true := by decide +kernel

lemma q73 (hw : TH wc weights) (hd : dc.Holds q2) : q16 (-1) 0 12884901888 21474836480 :=
  (q1 (q1 (q1 (q1 (q1 (q0 hw hd q121) (q0 hw hd q122)) (q0 hw hd q123)) (q1 (q0 hw hd q124) (q0 hw hd q125))) (q1 (q1 (q0 hw hd q126) (q0 hw hd q127)) (q1 (q0 hw hd q128) (q0 hw hd q129)))) (q1 (q1 (q1 (q0 hw hd q130) (q0 hw hd q131)) (q1 (q0 hw hd q132) (q0 hw hd q133))) (q1 (q1 (q0 hw hd q134) (q0 hw hd q135)) (q1 (q0 hw hd q136) (q0 hw hd q137)))))

end OMA.FabiusSeries

namespace OMA.FabiusSeries
open OMA.FabiusInterval Set
lemma finished : ¬ (type_of% @OMA.S_mse_3283519.main) := by
  obtain ⟨hw,hd⟩ := q62
  apply q24 (by linarith [q10 hd])
  · intro x hx
    have h := q70 hw hd x hx.1 (by linarith [hx.2]) (by norm_num [scale]; linarith [hx.1])
      (by norm_num [scale]; linarith [hx.2])
    exact abs_le.mpr ⟨by norm_num at h; linarith,by norm_num at h; linarith⟩
  · intro x hx
    have h := q71 hw hd x (by linarith [hx.1]) hx.2 (by norm_num [scale]; linarith [hx.1])
      (by norm_num [scale]; linarith [hx.2])
    exact abs_le.mpr ⟨by norm_num at h; linarith,by norm_num at h; linarith⟩
  · exact q61 hw hd tail3 tail4
  · intro x hx
    have h := q72 hw hd x (by linarith [hx.1]) (by linarith [hx.2])
      (by norm_num [scale]; linarith [hx.1]) (by norm_num [scale]; linarith [hx.2])
    norm_num at h
    linarith [h.1]
  · intro x hx
    have h := q73 hw hd x (by linarith [hx.1]) (by linarith [hx.2])
      (by norm_num [scale]; linarith [hx.1]) (by norm_num [scale]; linarith [hx.2])
    norm_num at h
    exact ⟨h.1,h.2.le⟩
end OMA.FabiusSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3283519.main) := OMA.FabiusSeries.finished
