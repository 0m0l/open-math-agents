import OMAStatements.S_mo_372240
open OMA.S_mo_372240 OMA.S_mo_372240.TrigExpression Real

namespace OMA_Helpers
noncomputable section

def U (x : ℝ) := √(1+x^2)
def V (x : ℝ) := √(x^2-1)

lemma usq (x : ℝ) : U x ^ 2 = 1+x^2 := sq_sqrt (by positivity)
lemma up (x : ℝ) : 0 < U x := by unfold U; positivity
lemma vsq {x : ℝ} (h : 1 < x) : V x ^ 2 = x^2-1 := sq_sqrt (by nlinarith)
lemma vp {x : ℝ} (h : 1 < x) : 0 < V x := Real.sqrt_pos.2 (by nlinarith)
lemma ug {x : ℝ} (h : 0 < x) : 1 < U x := by nlinarith [usq x, up x]
lemma vu {x : ℝ} (h : 0 < x) : V (U x) = x := by
  unfold V; rw [usq, add_sub_cancel_left, Real.sqrt_sq h.le]
lemma uv {x : ℝ} (h : 1 < x) : U (V x) = x := by
  unfold U; rw [vsq h, add_sub_cancel, Real.sqrt_sq (by linarith : 0 ≤ x)]

lemma ac (x : ℝ) : arccot x = π/2 - arctan x := by
  have ha := arctan_lt_pi_div_two x
  have hb := neg_pi_div_two_lt_arctan x
  unfold arccot
  split
  next h =>
    have hn : arctan x < 0 := by simpa using arctan_strictMono h
    have e : tan (π/2 - arctan x - π) = x⁻¹ := by
      rw [tan_sub_pi, tan_pi_div_two_sub, tan_arctan]
    rw [← e, arctan_tan (by linarith) (by linarith [pi_gt_d4])]
    ring
  next h =>
    split
    next hx => simp [hx]
    next hx =>
      have hp : 0 < arctan x := by simpa using arctan_strictMono (show 0 < x by grind)
      have e : tan (π/2 - arctan x) = x⁻¹ := by rw [tan_pi_div_two_sub, tan_arctan]
      rw [← e, arctan_tan (by linarith [pi_gt_d4]) (by linarith)]

lemma ac_pos (x : ℝ) : 0 < arccot x := by
  rw [ac]; linarith [arctan_lt_pi_div_two x]

lemma undo (x : ℝ) : eval cotangent (arccot x) = some x := by
  have h : sin (arccot x) ≠ 0 := by
    rw [ac, sin_pi_div_two_sub]; exact (cos_arctan_pos x).ne'
  rw [eval, if_neg h, cot_eq_cos_div_sin, ac, cos_pi_div_two_sub, sin_pi_div_two_sub,
    ← tan_eq_sin_div_cos, tan_arctan]

def R := comp cotangent arctangent
def J := comp cosecant (comp arctangent R)
def K := comp tangent arcsecant
def P := comp arctangent tangent
def Q := comp arccotangent cotangent

lemma seq {e f : TrigExpression} {x y : ℝ} (h : eval e x = some y) :
    eval (comp f e) x = eval f y := by rw [eval, h]; rfl

lemma chain {e f : TrigExpression} {x y z : ℝ} (h : eval e x = some y)
    (k : eval f y = some z) : eval (comp f e) x = some z := (seq h).trans k

lemma fail {e f : TrigExpression} {x : ℝ} (h : eval e x = none) :
    eval (comp f e) x = none := by rw [eval, h]; rfl

lemma er {x : ℝ} (h : x ≠ 0) : eval R x = some x⁻¹ := by
  have hn : sin (arctan x) ≠ 0 := by
    rw [sin_arctan]; exact div_ne_zero h (up x).ne'
  unfold R; rw [seq (show eval arctangent x = some (arctan x) by rw [eval]),
    eval, if_neg hn, cot_eq_cos_div_sin, ← inv_div, ← tan_eq_sin_div_cos, tan_arctan]

lemma ej {x : ℝ} (h : 0 < x) :
    eval J x = some (U x) ∧ eval J (-x) = some (-U x) := by
  have a : sin (arctan x⁻¹) = (U x)⁻¹ := by
    rw [sin_arctan, inv_pow, show 1 + (x^2)⁻¹ = (1+x^2)/x^2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq h.le]
    unfold U
    field_simp
  have b : sin (arctan (-x)⁻¹) = -(U x)⁻¹ := by
    rw [inv_neg, arctan_neg, sin_neg, a]
  have n := (inv_pos.mpr (up x)).ne'
  simp [J, eval, er h.ne', er (neg_ne_zero.mpr h.ne'), a, b, n, -inv_neg]
  simp

lemma ek {x : ℝ} (h : 1 < x) :
    eval K x = some (V x) ∧ eval K (-x) = some (-V x) := by
  have hx : 0 < x := by linarith
  have a : cos (arccos x⁻¹) = x⁻¹ :=
    cos_arccos (by linarith [inv_pos.mpr hx]) (inv_le_one_of_one_le₀ h.le)
  have b : cos (arccos (-x)⁻¹) = (-x)⁻¹ := by
    rw [inv_neg, arccos_neg, cos_pi_sub, a]
  have c : tan (arccos x⁻¹) = V x := by
    rw [tan_arccos, inv_pow, show 1 - (x^2)⁻¹ = (x^2-1)/x^2 by field_simp,
      Real.sqrt_div (by nlinarith), Real.sqrt_sq hx.le, div_inv_eq_mul, div_mul_cancel₀ _ hx.ne']
    rfl
  have d : tan (arccos (-x)⁻¹) = -V x := by
    rw [inv_neg, arccos_neg, tan_pi_sub, c]
  constructor
  · simp [K, eval, h.le, a, hx.ne', c]
  · simp [K, eval, h.le, b, hx.ne', d, -inv_neg]

lemma ep {x : ℝ} (a : -(π/2) < x) (b : x < π/2) : eval P x = some x := by
  simp [P, eval, (cos_pos_of_mem_Ioo ⟨a,b⟩).ne', arctan_tan a b]

lemma ep' {x : ℝ} (a : π/2 < x) (b : x < π) : eval P x = some (-(π-x)) := by
  have u : -(π/2) < x-π := by linarith
  have v : x-π < π/2 := by linarith [pi_gt_d4]
  have c := (cos_pos_of_mem_Ioo ⟨u,v⟩).ne'
  rw [cos_sub_pi] at c
  simp [P, eval, neg_ne_zero.mp c]
  rw [← tan_sub_pi x, arctan_tan u v]

lemma eqp {x : ℝ} (a : 0 < x) (b : x < π) : eval Q x = some x := by
  have c := (sin_pos_of_pos_of_lt_pi a b).ne'
  have d : cot x = tan (π/2-x) := by
    rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, cot_eq_cos_div_sin, inv_div]
  simp [Q, eval, c, ac, d, arctan_tan (show -(π/2) < π/2-x by linarith)
    (show π/2-x < π/2 by linarith)]

lemma eqn {x : ℝ} (a : 0 < x) (b : x < π) : eval Q (-x) = some (π-x) := by
  have h := eqp (show 0 < π-x by linarith) (show π-x < π by linarith)
  simpa [Q, eval, cot_eq_cos_div_sin, sin_pi_sub, cos_pi_sub, div_neg, neg_div,
    (sin_pos_of_pos_of_lt_pi a b).ne'] using h

lemma smallTan (x l u : ℝ) (hx : 0 ≤ x := by norm_num) (h : x ≤ 1 := by norm_num)
    (hl : 0 ≤ l := by norm_num) (hu : 0 ≤ u := by norm_num)
    (a : l * (1 - x ^ 2 / 2 + x ^ 4 * (5 / 96)) < x - x ^ 3 / 6 - x ^ 5 / 100 := by norm_num)
    (b : x - x ^ 3 / 6 + x ^ 5 / 100 < u * (1 - x ^ 2 / 2 - x ^ 4 * (5 / 96)) := by norm_num) :
    l < tan x ∧ tan x < u := by
  have hc := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [pi_gt_d4], by linarith [pi_gt_d4]⟩
  have c := abs_le.mp (cos_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx]))
  have s := abs_le.mp (sin_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx]))
  rw [abs_of_nonneg hx] at c s
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hc, div_lt_iff₀ hc]
  constructor
  · linarith [mul_le_mul_of_nonneg_left c.2 hl]
  · linarith [mul_le_mul_of_nonneg_left c.1 hu]

lemma twice {x a b : ℝ} (h : a < tan x ∧ tan x < b) (y l u : ℝ)
    (e : y = 2*x := by norm_num) (ha : 0 ≤ a := by norm_num) (hb : b < 1 := by norm_num)
    (hl : 0 ≤ l := by norm_num) (hu : 0 ≤ u := by norm_num)
    (p : l * (1 - a^2) < 2*a := by norm_num) (q : 2*b < u * (1 - b^2) := by norm_num) :
    l < tan y ∧ tan y < u := by
  have h1 : a^2 ≤ tan x ^ 2 := by gcongr; exact h.1.le
  have h2 : tan x ^ 2 ≤ b^2 := by gcongr <;> linarith [h.1,h.2]
  have ht : 0 < 1 - tan x ^ 2 := by nlinarith [h.1,h.2]
  rw [e, tan_two_mul, lt_div_iff₀ ht, div_lt_iff₀ ht]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1 hl, h.1]
  · linarith [mul_le_mul_of_nonneg_left h2 hu, h.2]

lemma t1 : 1.5573 < tan 1 ∧ tan 1 < 1.5575 := by
  have h0 := smallTan 0.0625 0.06258148 0.0625816
  have h1 := twice h0 0.125 0.12565508 0.12565533
  have h2 := twice h1 0.25 0.2553418 0.25534233
  have h3 := twice h2 0.5 0.54630219 0.54630349
  exact twice h3 1 1.5573 1.5575

lemma t03771 : 0.395 < tan 0.3771 ∧ tan 0.3771 < 0.397 := by
  have h0 := smallTan 0.18855 0.1908096 0.19084004
  exact twice h0 0.3771 0.395 0.397

lemma t03765 : 0.395 < tan 0.3765 ∧ tan 0.3765 < 0.397 := by
  have h0 := smallTan 0.094125 0.09440374 0.09440467
  have h1 := twice h0 0.18825 0.19050527 0.19050719
  exact twice h1 0.3765 0.395 0.397

lemma t0397 : 0.417 < tan 0.397 ∧ tan 0.397 < 0.421 := by
  have h0 := smallTan 0.1985 0.20113977 0.20117925
  exact twice h0 0.397 0.417 0.421

lemma t0395 : 0.414 < tan 0.395 ∧ tan 0.395 < 0.42 := by
  have h0 := smallTan 0.1975 0.20009975 0.20013823
  exact twice h0 0.395 0.414 0.42

lemma t086 : 1.15 < tan 0.86 ∧ tan 0.86 < 1.18 := by
  have h0 := smallTan 0.215 0.21836159 0.21842076
  have h1 := twice h0 0.43 0.45858954 0.45872627
  exact twice h1 0.86 1.15 1.18

lemma atan1 {a x : ℝ} (ha : 0 < a) (hb : a < π/2) (h : x < tan a) :
    arctan x < a := by
  simpa [arctan_tan (show -(π/2) < a by linarith) hb] using arctan_strictMono h

lemma atan2 {a x : ℝ} (ha : 0 < a) (hb : a < π/2) (h : tan a < x) :
    a < arctan x := by
  simpa [arctan_tan (show -(π/2) < a by linarith) hb] using arctan_strictMono h

abbrev ok (x : ℝ) := arctan (U (arccot (arccot x))) ≤ 1

lemma ok_of {x : ℝ} (h : x ≤ 2.37) : ok x := by
  have a : 0.397 < arccot x := by
    rw [ac]; apply lt_sub_comm.mp
    apply atan1 (by linarith [pi_gt_d4]) (by linarith)
    rw [tan_pi_div_two_sub]
    exact lt_of_le_of_lt h ((lt_inv_comm₀ (by norm_num) (by linarith [t0397.1])).2
      (by linarith [t0397.2]))
  have b : 0.3771 < arctan (arccot x) :=
    atan2 (by norm_num) (by linarith [pi_gt_d4]) (lt_trans t03771.2 a)
  have c : arccot (arccot x) < 1.1937 := by rw [ac]; linarith [pi_lt_d4]
  unfold ok
  apply le_of_lt
  apply atan1 (by norm_num) (by linarith [pi_gt_d4])
  have := ac_pos (arccot x)
  nlinarith [usq (arccot (arccot x)), t1.1]

lemma of_ok {x : ℝ} (h : ok x) : x < 2.43 := by
  by_contra! hh
  have a : arccot x < 0.395 := by
    rw [ac]; apply sub_lt_comm.mp
    apply atan2 (by linarith [pi_gt_d4]) (by linarith)
    rw [tan_pi_div_two_sub]
    exact lt_of_lt_of_le ((inv_lt_comm₀ (by linarith [t0395.1]) (by norm_num)).2
      (by linarith [t0395.1])) hh
  have b : arctan (arccot x) < 0.3765 :=
    atan1 (by norm_num) (by linarith [pi_gt_d4]) (lt_trans a t03765.1)
  have c : 1.1942 < arccot (arccot x) := by rw [ac]; linarith [pi_gt_d4]
  apply not_lt.mpr h
  apply atan2 (by norm_num) (by linarith [pi_gt_d4])
  nlinarith [up (arccot (arccot x)), usq (arccot (arccot x)), t1.2]

def test := comp cotangent (comp cotangent (comp K (comp tangent
    (comp (comp sine arcsine) (comp arctangent (comp J (comp arccotangent arccotangent)))))))

lemma et (x : ℝ) : eval test x = if ok x then some x else none := by
  let a := arccot (arccot x)
  have ha := ac_pos (arccot x)
  have p := arctan_strictMono (up a)
  rw [arctan_zero] at p
  have t : eval tangent (arctan (U a)) = some (U a) := by
    simp [eval, (cos_arctan_pos _).ne']
  have k : eval K (U a) = some a := by rw [(ek (ug ha)).1, vu ha]
  have z : eval (comp arccotangent arccotangent) x = some a := by rfl
  have j : eval J a = some (U a) := (ej ha).1
  have v : eval arctangent (U a) = some (arctan (U a)) := rfl
  unfold test
  by_cases h : ok x
  · have l : -1 ≤ arctan (U a) := by linarith
    have r : arctan (U a) ≤ 1 := h
    have m : eval (comp sine arcsine) (arctan (U a)) = some (arctan (U a)) := by
      simp [eval, l, r, sin_arcsin l r]
    have q : eval cotangent a = some (arccot x) := undo _
    rw [if_pos h]
    exact chain (chain (chain (chain (chain (chain (chain z j) v) m) t) k) q) (undo x)
  · have r : ¬ arctan (U a) ≤ 1 := h
    have m : eval (comp sine arcsine) (arctan (U a)) = none := by simp [eval, r]
    rw [if_neg h]
    apply fail; apply fail; apply fail; apply fail
    rw [seq (chain (chain z j) v), m]

def W := comp cotangent (comp test arccotangent)
def G := comp R (comp test (comp W (comp R W)))
abbrev Good (t : ℝ) := 0 < t ∧ ok (arccot (-t)) ∧ ok (arccot (-t⁻¹))

lemma winv {t : ℝ} (h : Good t) : Good t⁻¹ :=
  ⟨inv_pos.mpr h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

lemma bound {t : ℝ} (h : Good t) : t < 1.18 := by
  have a := of_ok h.2.1
  rw [ac, arctan_neg] at a
  by_contra! ht
  have := atan2 (by norm_num : (0:ℝ) < 0.86) (by linarith [pi_gt_d4])
    (lt_of_lt_of_le t086.2 ht)
  linarith [pi_gt_d4]

lemma good1 : Good 1 := by
  have h : ok (arccot (-1)) := by
    apply ok_of
    rw [ac, arctan_neg, arctan_one]
    linarith [pi_lt_d4]
  exact ⟨by norm_num, h, by simpa using h⟩

lemma ew (x : ℝ) : eval W x = if ok (arccot x) then some x else none := by
  unfold W
  rw [eval, seq (show eval arccotangent x = some (arccot x) from rfl), et]
  split <;> simp [undo]

lemma wp {x : ℝ} (h : 0 < x) : eval W x = some x := by
  rw [ew, if_pos]
  apply ok_of
  rw [ac]
  have := arctan_strictMono h
  rw [arctan_zero] at this
  linarith [pi_lt_d4]

lemma gp {x : ℝ} (h : 0 < x) : eval G x = if ok x⁻¹ then some x else none := by
  have p := inv_pos.mpr h
  unfold G
  rw [eval, seq (chain (chain (wp h) (er h.ne')) (wp p)), et]
  split <;> simp [er p.ne']

lemma gn {t : ℝ} (h : 0 < t) : eval G (-t) = if Good t then some (-t) else none := by
  have p := inv_pos.mpr h
  have r : eval R (-t) = some (-t⁻¹) := by rw [er (neg_ne_zero.mpr h.ne'), inv_neg]
  have s : eval R (-t⁻¹) = some (-t) := by rw [er (neg_ne_zero.mpr p.ne'), inv_neg, inv_inv]
  have u := ok_of (show -t⁻¹ ≤ 2.37 by linarith)
  unfold G
  by_cases a : ok (arccot (-t)) <;> by_cases b : ok (arccot (-t⁻¹)) <;>
    simp [eval, ew, et, r, s, Good, h, a, b, u]

def D (t : ℝ) := π-t
def C (t : ℝ) := V (π-U t)
def A (t : ℝ) := (D t)⁻¹

lemma lower {t : ℝ} (h : Good t) : 0.84 < t := by
  have a := (inv_lt_comm₀ h.1 (by norm_num : (0:ℝ) < 1.18)).mp (bound (winv h))
  norm_num at a
  linarith

lemma db {t : ℝ} (h : Good t) : π/2 < D t ∧ D t < 2.37 := by
  unfold D
  constructor <;> linarith [bound h, lower h, pi_gt_d4, pi_lt_d4]

lemma ub {t : ℝ} (h : Good t) : 1.3 < U t ∧ U t < π/2 := by
  have a := lower h
  have b := bound h
  have s := usq t
  have p := up t
  constructor
  · nlinarith
  · have : U t < 1.56 := by nlinarith
    linarith [pi_gt_d4]

lemma uc {t : ℝ} (h : Good t) : U (C t) = π-U t :=
  uv (by linarith [(ub h).2, pi_gt_d4])

lemma cb {t : ℝ} (h : Good t) : 1 < C t ∧ C t < π/2 := by
  have p : 0 < C t := vp (by linarith [(ub h).2, pi_gt_d4])
  have s := usq (C t)
  rw [uc h] at s
  constructor
  · have : 1.5 < π-U t := by linarith [(ub h).2, pi_gt_d4]
    nlinarith
  · have a : π-U t < 1.85 := by linarith [(ub h).1, pi_lt_d4]
    have b : 0 < π-U t := by linarith [(ub h).2, pi_gt_d4]
    have : C t < 1.56 := by nlinarith
    linarith [pi_gt_d4]

lemma ab {t : ℝ} (h : Good t) : 0 < A t ∧ A t < 1 := by
  have d : 1 < D t := by linarith [(db h).1, pi_gt_d4]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ d⟩

def S := comp R (comp K (comp Q (comp J R)))
def T := comp G (comp K (comp P J))
def L := comp (comp R Q) T
def H := comp L (comp S (comp G P))
def F := comp H (comp H Q)

lemma sp {x : ℝ} (p : 0 < x) (h : ok x⁻¹) : eval S x = some x := by
  have a := inv_pos.mpr p
  have b : U x⁻¹ < π := by
    have : U x⁻¹ < 3 := by nlinarith [of_ok h, usq x⁻¹]
    linarith [pi_gt_d4]
  have k := (ek (ug a)).1
  rw [vu a] at k
  unfold S
  rw [seq (chain (chain (chain (er p.ne') (ej a).1) (eqp (up _) b)) k), er a.ne', inv_inv]

lemma sn {t : ℝ} (h : Good t) : eval S (-t) = some (C t⁻¹)⁻¹ := by
  have a := winv h
  have b := (ub a).2
  have k : eval K (π-U t⁻¹) = some (C t⁻¹) := (ek (by linarith [pi_gt_d4])).1
  have r : eval R (-t) = some (-t⁻¹) := by rw [er (neg_ne_zero.mpr h.1.ne'), inv_neg]
  exact chain (chain (chain (chain r (ej a.1).2) (eqn (up _) (by linarith [pi_gt_d4]))) k)
    (er (by linarith [(cb a).1]))

lemma low {x : ℝ} (p : 0 < x) (h : U x < π/2) (o : ok x⁻¹) : eval L x = some x⁻¹ := by
  have k := (ek (ug p)).1
  rw [vu p] at k
  have g := (gp p).trans (if_pos o)
  have a := chain (chain (chain (ej p).1 (ep (by linarith [up x]) h)) k) g
  have b : x < π := by nlinarith [usq x, pi_gt_d4, up x]
  exact chain a (chain (eqp p b) (er p.ne'))

lemma high {t : ℝ} (h : Good t) : eval L (C t) = some (A t) := by
  have c := (cb h).1
  have j := (ej (show 0 < C t by linarith)).1
  rw [uc h] at j
  have a := ep' (show π/2 < π-U t by linarith [(ub h).2]) (by linarith [up t])
  rw [sub_sub_cancel] at a
  have k := (ek (ug h.1)).2
  rw [vu h.1] at k
  have g := (gn h.1).trans (if_pos h)
  have d := bound h
  exact chain (chain (chain (chain j a) k) g)
    (chain (eqn h.1 (by linarith [pi_gt_d4])) (er (by linarith [pi_gt_d4])))

lemma tiny {x : ℝ} (p : 0 < x) (h : x < 1) : U x < π/2 := by
  have : U x < 1.5 := by nlinarith [usq x]
  linarith [pi_gt_d4]

lemma lc {t : ℝ} (h : Good t) : eval L (C t)⁻¹ = some (C t) := by
  have a := (cb h).1
  have p := inv_pos.mpr (show 0 < C t by linarith)
  rw [low p (tiny p (inv_lt_one_of_one_lt₀ a))
    (ok_of (by rw [inv_inv]; linarith [(cb h).2, pi_lt_d4])), inv_inv]

lemma hd {t : ℝ} (h : Good t) : eval H (D t) = some (C t⁻¹) := by
  have a := ep' (db h).1 (by linarith [(db h).2, pi_gt_d4])
  rw [D, sub_sub_cancel] at a
  exact chain (chain (chain a ((gn h.1).trans (if_pos h))) (sn h)) (lc (winv h))

lemma hs {x : ℝ} (p : 0 < x) (b : x < π/2) (o : ok x⁻¹) :
    eval H x = eval L x := by
  exact seq (chain (chain (ep (by linarith) b) ((gp p).trans (if_pos o))) (sp p o))

lemma hc {t : ℝ} (h : Good t) : eval H (C t) = some (A t) := by
  have a := (cb h).1
  rw [hs (by linarith) (cb h).2 (ok_of (by linarith [inv_lt_one_of_one_lt₀ a])), high h]

lemma ha {t : ℝ} (h : Good t) : eval H (A t) = some (D t) := by
  obtain ⟨p,b⟩ := ab h
  have o : ok (A t)⁻¹ := by rw [A, inv_inv]; exact ok_of (db h).2.le
  rw [hs p (by linarith [pi_gt_d4]) o, low p (tiny p b) o, A, inv_inv]

lemma split_comp {e f : TrigExpression} {x z : ℝ} (h : eval (comp f e) x = some z) :
    ∃ y, eval e x = some y ∧ eval f y = some z := by
  rw [eval] at h
  cases a : eval e x with
  | none => simp [a] at h
  | some y => exact ⟨y, rfl, by simpa [a] using h⟩

lemma pole : eval P (π/2) = none := by simp [P, eval]

lemma classify {x y : ℝ} (p : 0 < x) (q : x < π) (e : eval H x = some y) :
    (y = x⁻¹ ∧ y < π) ∨ ∃ t, Good t ∧ (y = C t ∨ y = A t) := by
  obtain ⟨z, hz, _⟩ := split_comp e
  obtain ⟨w, hw, _⟩ := split_comp hz
  obtain ⟨v, hv, gw⟩ := split_comp hw
  rcases lt_trichotomy x (π/2) with a | a | a
  · have ev := ep (by linarith : -(π/2) < x) a
    have vx := Option.some.inj (hv.symm.trans ev)
    rw [vx, gp p] at gw
    have o : ok x⁻¹ := by by_contra no; simp [no] at gw
    rw [hs p a o] at e
    rcases lt_trichotomy (U x) (π/2) with b | b | b
    · have r := Option.some.inj (e.symm.trans (low p b o))
      exact Or.inl ⟨r, by rw [r]; linarith [of_ok o, pi_gt_d4]⟩
    · have n : eval P (U x) = none := by rw [b, pole]
      have m : eval (comp P J) x = none := (seq (ej p).1).trans n
      have f : eval L x = none := fail (fail (fail m))
      rw [f] at e
      contradiction
    · have u : U x < 2 := by
        have : x < 1.6 := by linarith [pi_lt_d4]
        nlinarith [usq x]
      have j : 1 < π-U x := by linarith [pi_gt_d4]
      let t := V (π-U x)
      have f : eval (comp K (comp P J)) x = some (-t) :=
        chain (chain (ej p).1 (ep' b (by linarith [pi_gt_d4]))) (ek j).2
      have g : Good t := by
        by_contra no
        have n : eval G (-t) = none := (gn (vp j)).trans (if_neg no)
        have m : eval T x = none := (seq f).trans n
        have l : eval L x = none := fail m
        rw [l] at e
        contradiction
      have ct : C t = x := by unfold C t; rw [uv j, sub_sub_cancel, vu p]
      have d := high g
      rw [ct] at d
      exact Or.inr ⟨t, g, Or.inr (Option.some.inj (e.symm.trans d))⟩
  · rw [a, pole] at hv
    contradiction
  · have vx := Option.some.inj (hv.symm.trans (ep' a q))
    rw [vx, gn (sub_pos.mpr q)] at gw
    have g : Good (π-x) := by by_contra no; simp [no] at gw
    have d := hd g
    rw [D, sub_sub_cancel] at d
    exact Or.inr ⟨_, winv g, Or.inl (Option.some.inj (e.symm.trans d))⟩

lemma fd {t : ℝ} (h : Good t) : eval F (D t) = some (A t⁻¹) := by
  have b := db h
  exact chain (chain (eqp (by linarith [pi_gt_d4]) (by linarith [pi_gt_d4])) (hd h))
    (hc (winv h))

lemma fa {t : ℝ} (h : Good t) : eval F (A t) = some (C t⁻¹) := by
  exact chain (chain (eqp (ab h).1 (by linarith [(ab h).2, pi_gt_d4])) (ha h)) (hd h)

lemma fc {t : ℝ} (h : Good t) : eval F (C t) = some (D t) := by
  have b := cb h
  exact chain (chain (eqp (by linarith) (by linarith [pi_gt_d4])) (hc h)) (ha h)

lemma cycles {x y : ℝ} (e : eval F x = some y) :
    ∃ u v, eval F y = some u ∧ eval F u = some v ∧ eval F v = some y := by
  obtain ⟨z, ez, zy⟩ := split_comp e
  obtain ⟨w, ew', wz⟩ := split_comp ez
  have wp' : 0 < w ∧ w < π := by
    obtain ⟨r, _, er'⟩ := split_comp ew'
    have hw : w = arccot r := Option.some.inj er'.symm
    rw [hw]
    exact ⟨ac_pos _, by rw [ac]; linarith [neg_pi_div_two_lt_arctan r]⟩
  have casesY : eval F y = some y ∨ ∃ t, Good t ∧ (y = D t ∨ y = C t ∨ y = A t) := by
    rcases classify wp'.1 wp'.2 wz with ⟨r, b⟩ | ⟨t, h, r | r⟩
    · have p : 0 < z := by rw [r]; exact inv_pos.mpr wp'.1
      rcases classify p b zy with ⟨s, _⟩ | ⟨t, h, d⟩
      · have yw : y = w := by rw [s, r, inv_inv]
        left
        rw [yw]
        rw [yw] at zy
        exact chain (chain (eqp wp'.1 wp'.2) wz) zy
      · exact Or.inr ⟨_, h, Or.inr d⟩
    · rw [r] at zy
      exact Or.inr ⟨_, h, Or.inr (Or.inr (Option.some.inj (zy.symm.trans (hc h))))⟩
    · rw [r] at zy
      exact Or.inr ⟨_, h, Or.inl (Option.some.inj (zy.symm.trans (ha h)))⟩
  rcases casesY with d | ⟨t, h, rfl | rfl | rfl⟩
  · exact ⟨_, _, d, d, d⟩
  · exact ⟨_, _, fd h, by simpa using fa (winv h), fc h⟩
  · exact ⟨_, _, fc h, fd h, by simpa using fa (winv h)⟩
  · exact ⟨_, _, fa h, fc (winv h), by simpa using fd (winv h)⟩

lemma short {x : ℝ} (p : 0 < x) (q : x < 1.1) (r : x⁻¹ < 1.1) :
    eval H x = some x⁻¹ := by
  have b : U x < π/2 := by
    have : U x < 1.5 := by nlinarith [usq x]
    linarith [pi_gt_d4]
  have o := ok_of (show x⁻¹ ≤ 2.37 by linarith)
  rw [hs p (by linarith [pi_gt_d4]) o, low p b o]

lemma interval : Set.Icc (1:ℝ) 1.05 ⊆ naturalDomain F := by
  intro x hx
  obtain ⟨a,b⟩ := hx
  have p : 0 < x := by linarith
  have q : x < 1.1 := by linarith
  have r : x⁻¹ < 1.1 := by linarith [inv_le_one_of_one_le₀ a]
  have t := short (inv_pos.mpr p) r (by rwa [inv_inv])
  rw [inv_inv] at t
  exact ⟨x, chain (chain (eqp p (by linarith [pi_gt_d4])) (short p q r)) t⟩

lemma period : IsPeriodOn F 3 (naturalDomain F) := by
  rintro x ⟨y,h⟩
  obtain ⟨u,v,a,b,c⟩ := cycles h
  exact ⟨y, by simp [evalIterate, h, a, b, c], by simp [evalIterate, h]⟩

lemma least (k : ℕ) (p : 0 < k) (h : IsPeriodOn F k (naturalDomain F)) : 3 ≤ k := by
  have a : eval F (D 1) = some (A 1) := by simpa using fd good1
  have b : eval F (A 1) = some (C 1) := by simpa using fa good1
  have c := fc good1
  obtain ⟨y,hy,ey⟩ := h (D 1) ⟨_, a⟩
  have e : A 1 = y := by simpa [evalIterate, a] using ey
  by_contra! hlt
  interval_cases k
  · have f : C 1 = y := by simpa [evalIterate, a, b] using hy
    linarith [(ab good1).2, (cb good1).1]
  · have f : D 1 = y := by simpa [evalIterate, a, b, c] using hy
    linarith [(ab good1).2, (db good1).1, pi_gt_d4]

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_372240.main := by
  exact ⟨F, 1, 1.05, 3, by norm_num, interval, by decide, by decide, period, least⟩
