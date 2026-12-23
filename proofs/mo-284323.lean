import OMAStatements.S_mo_284323
import Mathlib.Tactic

open Real OMA.S_mo_284323

namespace Necklace

noncomputable def X (p : Fin 3 → ℝ) (t : ℝ) := p 0 * cos t + p 1 * sin t
noncomputable def Y (p : Fin 3 → ℝ) (t : ℝ) := p 1 * cos t - p 0 * sin t

noncomputable def pt (t x y z : ℝ) : Fin 3 → ℝ :=
  ![x * cos t - y * sin t, x * sin t + y * cos t, z]

def Tube (A b x y z : ℝ) : Prop :=
  (√(x^2 + y^2) - A)^2 + z^2 ≤ b^2

lemma rot (x y t : ℝ) :
    (x * cos t + y * sin t)^2 + (y * cos t - x * sin t)^2 = x^2 + y^2 := by
  linear_combination (x^2 + y^2) * sin_sq_add_cos_sq t

lemma xy (t x y z : ℝ) : X (pt t x y z) t = x ∧ Y (pt t x y z) t = y := by
  simp [X, Y, pt]
  constructor
  · linear_combination x * sin_sq_add_cos_sq t
  · linear_combination y * sin_sq_add_cos_sq t

lemma shift (p : Fin 3 → ℝ) (R u t : ℝ) :
    (p 0 - R*cos u)^2 + (p 1 - R*sin u)^2 =
      (X p t - R*cos (u-t))^2 + (Y p t - R*sin (u-t))^2 := by
  rw [← rot (p 0 - R*cos u) (p 1 - R*sin u) t]
  unfold X Y
  rw [cos_sub, sin_sub]
  ring

variable {k : ℕ} {R A b : ℝ} {m : Fin (2*k)} {p : Fin 3 → ℝ}

noncomputable def ang {k : ℕ} (m : Fin (2*k)) : ℝ := (m.val : ℝ) * π / k

lemma hor (hm : m.val % 2 = 0) :
    p ∈ linkTorus k R A b m ↔
    Tube A b (p 0 - R*cos (ang m)) (p 1 - R*sin (ang m)) (p 2) := by
  simp [linkTorus, solidTorus, linkCenter, linkAxis, hm, dot3, normSq3, Tube, ang, sq]

lemma hor' (hm : m.val % 2 = 0) (t : ℝ) :
    p ∈ linkTorus k R A b m ↔
    Tube A b (X p t - R*cos (ang m-t)) (Y p t - R*sin (ang m-t)) (p 2) := by
  rw [hor hm]
  unfold Tube
  rw [shift p R (ang m) t]

lemma vert (hm : m.val % 2 ≠ 0) :
    p ∈ linkTorus k R A b m ↔
    Tube A b (Y p (ang m)) (p 2) (X p (ang m) - R) := by
  have H (t : ℝ) : (p 0 - R*cos t)*cos t + (p 1 - R*sin t)*sin t = X p t - R := by
    unfold X
    linear_combination -R * sin_sq_add_cos_sq t
  have E := shift p R (ang m) (ang m)
  simp only [sub_self, cos_zero, sin_zero, mul_one, mul_zero, sub_zero] at E
  simp [linkTorus, solidTorus, linkCenter, linkAxis, hm, dot3, normSq3, Tube, ← sq, H]
  unfold ang at *
  rw [E]
  ring_nf

lemma outer (r : ℝ) :
    p ∈ solidTorus ![0,0,0] ![0,0,1] R r ↔ Tube R r (p 0) (p 1) (p 2) := by
  simp [solidTorus, normSq3, dot3, Tube, sq]

lemma radial {x y d : ℝ} (hd : 0 ≤ d) :
    (√(x^2+y^2) - d)^2 ≤ (x-d)^2 + y^2 := by
  have e := Real.sq_sqrt (show 0 ≤ x^2+y^2 by positivity)
  have h : x ≤ √(x^2+y^2) := by nlinarith [Real.sqrt_nonneg (x^2+y^2), sq_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_left h hd]

lemma ball {x y z : ℝ} (ha : 0 < A) (hb : 0 < b) (h : Tube A b x y z) :
    x^2 + y^2 + z^2 ≤ (A+b)^2 := by
  unfold Tube at h
  have e := Real.sq_sqrt (show 0 ≤ x^2+y^2 by positivity)
  have f : √(x^2+y^2) ≤ A+b := by nlinarith [sq_nonneg z]
  nlinarith [mul_le_mul_of_nonneg_left f ha.le]

lemma near (ha : 0 < A) (hb : 0 < b) (h : p ∈ linkTorus k R A b m) (t : ℝ) :
    (X p t - R*cos (ang m-t))^2 + (Y p t - R*sin (ang m-t))^2 + p 2^2 ≤
      (A+b)^2 := by
  by_cases hm : m.val % 2 = 0
  · exact ball ha hb ((hor' hm t).mp h)
  · have H := ball ha hb ((vert hm).mp h)
    rw [← shift, shift p R (ang m) (ang m)]
    simp only [sub_self, cos_zero, sin_zero, mul_one, mul_zero, sub_zero]
    linarith

lemma fits {r : ℝ} (hR : 0 < R) (ha : 0 < A) (hb : 0 < b) (hr : A+b ≤ r)
    (h : p ∈ linkTorus k R A b m) :
    p ∈ solidTorus ![0,0,0] ![0,0,1] R r := by
  have H := near ha hb h (ang m)
  simp only [sub_self, cos_zero, sin_zero, mul_one, mul_zero, sub_zero] at H
  rw [outer]
  unfold Tube
  rw [← rot (p 0) (p 1) (ang m)]
  change (√(X p (ang m)^2 + Y p (ang m)^2) - R)^2 + _ ≤ _
  nlinarith [radial (x := X p (ang m)) (y := Y p (ang m)) hR.le]

lemma pierce (n m : Fin (2*k)) (R A s : ℝ) :
    normSq3 (fun i => linkPierce k R A m s i - linkCenter k R n i) =
    (R - R*cos (ang n - ang m))^2 + (s*A - R*sin (ang n - ang m))^2 := by
  let p := pt (ang m) R (s*A) 0
  have h := shift p R (ang n) (ang m)
  rw [(xy _ _ _ _).1, (xy _ _ _ _).2] at h
  simpa [p, pt, ang, linkPierce, linkCenter, normSq3, dot3, sq] using h

lemma flat {x y : ℝ} (ha : b < A) (hl : (A-b)^2 ≤ x^2+y^2)
    (hu : x^2+y^2 ≤ (A+b)^2) (hb : 0 < b) : Tube A b x y 0 := by
  have e := Real.sq_sqrt (show 0 ≤ x^2+y^2 by positivity)
  have f := Real.sqrt_nonneg (x^2+y^2)
  have l : A-b ≤ √(x^2+y^2) := by nlinarith
  have u : √(x^2+y^2) ≤ A+b := by nlinarith
  unfold Tube
  nlinarith

lemma spread {s : ℝ} (ha : b < A) (hb : 0 < b) (hs : 0 ≤ s)
    (h : s ≤ A+b) : ∃ w : ℝ, Tube A b w s 0 ∧ Tube A b w (-s) 0 := by
  let w := √((A+b)^2 - s^2)
  have e : w^2 + s^2 = (A+b)^2 := by
    have := Real.sq_sqrt (show 0 ≤ (A+b)^2 - s^2 by nlinarith)
    unfold w
    linarith
  refine ⟨w, flat ha (by nlinarith) e.le hb, ?_⟩
  rw [show Tube A b w (-s) 0 ↔ Tube A b w s 0 by simp [Tube]]
  exact flat ha (by nlinarith) e.le hb

lemma clearance {C S : ℝ} (ha : b < A) (hb : 0 < b) (hs : A+b < S)
    (hp : C^2 + (-1*A - -S)^2 < (A-b)^2)
    (hn : ¬ Tube A b C (-(A-b) - -S) 0) : S < 2*A-2*b := by
  by_contra! h
  apply hn
  apply flat ha _ _ hb
  · nlinarith [sq_nonneg C]
  · have hh : S-A < A-b := by nlinarith [sq_nonneg C]
    nlinarith [mul_lt_mul_of_pos_right hh hb]

lemma smallsin {t : ℝ} (ht : π / 9 ≤ t) (hu : t ≤ π / 2) :
    1 / 3 < sin t := by
  have hp := Real.pi_pos
  have H := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ π/9) hu ht
  apply lt_of_lt_of_le _ H
  have e := Real.sin_three_mul (π / 9)
  rw [show 3 * (π / 9) = π / 3 by ring, Real.sin_pi_div_three] at e
  have a : 23 / 27 < √3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  by_contra! h
  have f : 0 < 3 - 4 * (sin (π/9)^2 + sin (π/9)/3 + 1/9) := by
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < π/9) (by linarith)
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h) f.le]

lemma count {r S : ℝ} (hb : 0 < b) (_ha : b < A) (hr : A+b ≤ r)
    (hR : 0 < R) (he : R*b = A*r) (hs : A+b < S) (hu : S < 2*A-2*b)
    (ht : S = R*sin (π/k)) (hk : 2 ≤ k) :
    3*b < A ∧ b/(A-b) < 1/2 ∧ 10 ≤ k := by
  have H : 3*b < A := by linarith
  refine ⟨H, (div_lt_iff₀ (by linarith : 0 < A-b)).mpr (by linarith), ?_⟩
  by_contra! hh
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hh' : (k:ℝ) ≤ 9 := by exact_mod_cast (show k ≤ 9 by omega)
  have hp := Real.pi_pos
  have lo : π / 9 ≤ π / k := by
    apply div_le_div_of_nonneg_left hp.le (by linarith) hh'
  have hi : π / k ≤ π / 2 := div_le_div_of_nonneg_left hp.le (by norm_num) hk'
  have h1 : R < 3*S := by
    rw [ht]
    nlinarith [mul_lt_mul_of_pos_left (smallsin lo hi) hR]
  have h2 : A*(A+b) ≤ R*b := he.symm ▸ (mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ A))
  nlinarith [mul_lt_mul_of_pos_right (show R < 6*A-6*b by linarith) hb,
    mul_pos (show 0 < A-3*b by linarith) (show 0 < A-2*b by linarith)]

set_option maxHeartbeats 800000 in
lemma necessary {r : ℝ} (h : IsRoundAntoineNecklace k R r A b) :
    3*b < A ∧ b/(A-b) < 1/2 ∧ 10 ≤ k := by
  obtain ⟨hk, hb, ha, hr, hR, he, inside, sep, link⟩ := h
  let i : Fin (2*k) := ⟨0, by omega⟩
  let j : Fin (2*k) := ⟨1, by omega⟩
  let t := π / (k:ℝ)
  have hi : ang i = 0 := by simp [ang, i]
  have hj : ang j = t := by simp [ang, j, t]
  have h0 : i.val % 2 = 0 := rfl
  have h1 : j.val % 2 ≠ 0 := by simp [j]
  have hR' : 0 < R := by linarith
  have size : A+b ≤ r := by
    let p : Fin 3 → ℝ := ![R+(A+b),0,0]
    have hm : p ∈ linkTorus k R A b i := by
      rw [hor h0, hi]
      simp [Tube, p, Real.sqrt_sq (show 0 ≤ A+b by linarith)]
    have H := (outer r).mp (inside i hm)
    simp [Tube, p, Real.sqrt_sq (show 0 ≤ R+(A+b) by linarith)] at H
    nlinarith
  have hp : normSq3 (fun l => linkPierce k R A j (-1) l - linkCenter k R i l) <
      (A-b)^2 := (link 0 (by omega) (by omega)).1
  rw [pierce, hi, hj, zero_sub, cos_neg, sin_neg, mul_neg] at hp
  have hk2 : 2 ≤ k := by
    by_contra! hk2
    have et : t = π := by simp [t, show k = 1 by omega]
    rw [et, sin_pi, cos_pi] at hp
    nlinarith [sq_nonneg R]
  have hs : A+b < R*sin t := by
    have pk : (2:ℝ) ≤ k := by exact_mod_cast hk2
    have pp := Real.pi_pos
    have ht : t ≤ π/2 := div_le_div_of_nonneg_left pp.le (by norm_num) pk
    have pt' : 0 < t := by unfold t; positivity
    by_contra! H
    obtain ⟨w, hw, hw'⟩ := spread ha hb
      (mul_pos hR' (sin_pos_of_pos_of_lt_pi pt' (by linarith))).le H
    let l : Fin (2*k) := ⟨2, by omega⟩
    have hl : ang l = 2*t := by norm_num [ang, t, l]; ring
    let p := pt t (w+R*cos t) 0 0
    have ex : X p t = w+R*cos t := (xy _ _ _ _).1
    have ey : Y p t = 0 := (xy _ _ _ _).2
    have ez : p 2 = 0 := rfl
    refine (Set.disjoint_left.mp (sep i l (by simp [i,l]))) (a := p) ?_ ?_
    · rw [hor' h0 t, ex, ey, ez, hi, zero_sub, cos_neg, sin_neg, mul_neg,
        sub_neg_eq_add, zero_add, add_sub_cancel_right]
      exact hw
    · rw [hor' (show l.val % 2 = 0 by simp [l]) t, ex, ey, ez, hl,
        show 2*t-t = t by ring, zero_sub, add_sub_cancel_right]
      exact hw'
  refine count hb ha size hR' he hs (clearance ha hb hs hp ?_) rfl hk2
  intro H
  let p := pt t R (-(A-b)) 0
  have ex : X p t = R := (xy _ _ _ _).1
  have ey : Y p t = -(A-b) := (xy _ _ _ _).2
  have ez : p 2 = 0 := rfl
  refine (Set.disjoint_left.mp (sep i j (by simp [i,j]))) (a := p) ?_ ?_
  · rw [hor' h0 t, ex, ey, ez, hi, zero_sub, cos_neg, sin_neg, mul_neg]
    exact H
  · rw [vert h1, hj, ex, ey, ez, sub_self]
    exact flat ha (by nlinarith) (by nlinarith) hb

noncomputable def rad : ℝ := 277 / 20
noncomputable def minor : ℝ := 13 / 4
noncomputable def step : ℝ := π / 10

lemma numbers :
    17/4 < rad * sin step ∧
    (rad - rad*cos step)^2 + (rad*sin step - minor)^2 < (5/4)^2 := by
  have hp := Real.pi_pos
  have ec : cos (2*step) = (1 + √5) / 4 := by
    rw [show 2*step = π/5 by unfold step; ring, cos_pi_div_five]
  have c := Real.cos_nonneg_of_mem_Icc (x := step) (by unfold step; constructor <;> linarith)
  have s := Real.sin_pos_of_pos_of_lt_pi (by unfold step; linarith : 0 < step)
    (by unfold step; linarith)
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have l : 2236/1000 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have u : √5 < 2237/1000 := by nlinarith
  have co : 951/1000 < cos step := by nlinarith [cos_two_mul step]
  have sl : 308/1000 < sin step := by nlinarith [cos_two_mul_eq_one_sub step]
  have su : sin step < 310/1000 := by nlinarith [cos_two_mul_eq_one_sub step]
  unfold rad minor
  constructor
  · linarith
  · have c' := cos_le_one step
    nlinarith [mul_nonneg (sub_nonneg.mpr co.le) (sub_nonneg.mpr c'),
      mul_nonneg (sub_nonneg.mpr sl.le) (sub_nonneg.mpr su.le)]

lemma close_bound {C S e w : ℝ}
    (h : C^2 + (S-minor)^2 < (5/4)^2)
    (hw : (w-minor)^2 + e^2 ≤ 1^2) :
    (e+C)^2 + (w-S)^2 < (9/4)^2 := by
  nlinarith [sq_nonneg (4*C - 5*e), sq_nonneg (4*(S-minor) + 5*(w-minor))]

lemma increase {a y w S : ℝ} (hy : y ≤ w) :
    √(a^2 + (y-S)^2) ≤ √(a^2 + (w-S)^2) + (w-y) := by
  have e := Real.sq_sqrt (show 0 ≤ a^2 + (w-S)^2 by positivity)
  have d := Real.sqrt_nonneg (a^2 + (w-S)^2)
  have h : S-w ≤ √(a^2 + (w-S)^2) := by nlinarith [sq_nonneg a]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]⟩

lemma adjacent {x y z : ℝ}
    (hv : Tube minor 1 y z (x-rad))
    (hh : Tube minor 1 (x-rad*cos step) (y-rad*sin step) z) : False := by
  let w := √(y^2+z^2)
  let a := x-rad*cos step
  let S := rad*sin step
  have ew : w^2 = y^2+z^2 := Real.sq_sqrt (by positivity)
  have hy : y ≤ w := by
    have hw : 0 ≤ w := Real.sqrt_nonneg _
    nlinarith [sq_nonneg z]
  have near' := close_bound numbers.2 (w := w) (e := x-rad) hv
  rw [show x-rad+(rad-rad*cos step) = a by unfold a; ring] at near'
  have es : 17/4 < S := numbers.1
  let d := √(a^2+(w-S)^2)
  let f := √(a^2+(y-S)^2)
  have ed : d^2 = a^2+(w-S)^2 := Real.sq_sqrt (by positivity)
  have ef : f^2 = a^2+(y-S)^2 := Real.sq_sqrt (by positivity)
  change a^2 + (w-S)^2 < (9/4)^2 at near'
  have hd : d < 9/4 := by nlinarith
  have hf : f ≤ d + (w-y) := increase hy
  change (f-13/4)^2 + z^2 ≤ 1^2 at hh
  have H : (d-13/4)^2 ≤ (f-13/4)^2 + z^2 := by
    nlinarith only [ed, ef, ew, hf,
      mul_nonneg (show 0 ≤ S-13/4 by linarith) (sub_nonneg.mpr hy)]
  nlinarith only [H, hh, hd]

variable {i j : Fin (2*10)}

lemma mixed (hi : i.val % 2 = 0) (hj : j.val % 2 ≠ 0)
    (hc : cos (ang i - ang j) = cos step)
    (hs : sin (ang i - ang j) = sin step ∨ sin (ang i - ang j) = -sin step)
    (h : p ∈ linkTorus 10 rad minor 1 i) (g : p ∈ linkTorus 10 rad minor 1 j) :
    False := by
  rw [hor' hi (ang j), hc] at h
  rw [vert hj] at g
  rcases hs with hs | hs
  · rw [hs] at h
    exact adjacent g h
  · rw [hs] at h
    apply adjacent (x := X p (ang j)) (y := -Y p (ang j)) (z := p 2)
    · simpa [Tube] using g
    · rw [show -Y p (ang j) - rad*sin step = -(Y p (ang j) - rad * -sin step) by ring]
      simpa only [Tube, neg_sq] using h

lemma far {x y z t : ℝ} (hc : cos t ≤ cos (2*step))
    (h : (x-rad)^2 + y^2 + z^2 ≤ (minor+1)^2)
    (g : (x-rad*cos t)^2 + (y-rad*sin t)^2 + z^2 ≤ (minor+1)^2) :
    False := by
  have H := numbers.1
  rw [cos_two_mul_eq_one_sub] at hc
  have d : 4*(rad*sin step)^2 ≤ (rad - rad*cos t)^2 + (rad*sin t)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg rad),
      congrArg (fun u : ℝ => rad^2*u) (sin_sq_add_cos_sq t)]
  unfold minor at *
  nlinarith only [d, h, g, sq_nonneg z, sq_nonneg (2*x-rad-rad*cos t),
    sq_nonneg (2*y-rad*sin t), H]

lemma distant {t : ℝ} (hl : 2*step ≤ t) (hu : t ≤ 18*step) :
    cos t ≤ cos (2*step) := by
  have hp := Real.pi_pos
  unfold step at *
  by_cases h : t ≤ π
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h hl
  · rw [← Real.cos_two_pi_sub t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

lemma ordered (hij : i.val < j.val)
    (h : p ∈ linkTorus 10 rad minor 1 i) (g : p ∈ linkTorus 10 rad minor 1 j) :
    False := by
  have eq : ang j - ang i = ((j.val : ℝ) - i.val)*step := by
    norm_num [ang, step]
    ring
  have case' : j.val = i.val+1 ∨ j.val = i.val+19 := by
    by_contra H
    have hl : (i.val : ℝ) + 2 ≤ j.val := by
      exact_mod_cast (show i.val + 2 ≤ j.val by omega)
    have hu : (j.val : ℝ) ≤ i.val + 18 := by
      exact_mod_cast (show j.val ≤ i.val + 18 by omega)
    have hp : 0 < step := by unfold step; positivity
    have hc : cos (ang j-ang i) ≤ cos (2*step) := by
      rw [eq]
      exact distant (mul_le_mul_of_nonneg_right (by linarith) hp.le)
        (mul_le_mul_of_nonneg_right (by linarith) hp.le)
    have hm : 0 < minor := by norm_num [minor]
    have hn := near hm one_pos h (ang i)
    simp only [sub_self, cos_zero, sin_zero, mul_one, mul_zero, sub_zero] at hn
    exact far hc hn (near hm one_pos g (ang i))
  have E : ang j-ang i = step ∨ ang j-ang i = 2*π-step := by
    rw [eq]
    rcases case' with a|a
    · left
      rw [a]
      push_cast
      ring
    · right
      rw [a]
      push_cast
      unfold step
      ring
  have hc : cos (ang j-ang i) = cos step := by
    rcases E with e|e <;> rw [e]
    exact cos_two_pi_sub _
  have hs : sin (ang j-ang i) = sin step ∨ sin (ang j-ang i) = -sin step := by
    rcases E with e|e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e, sin_two_pi_sub])
  by_cases hi : i.val % 2 = 0
  · refine mixed hi (by omega : j.val % 2 ≠ 0) ?_ ?_ h g
    · rwa [← neg_sub, cos_neg]
    · rw [← neg_sub, sin_neg]
      rcases hs with hs|hs <;> simp [hs]
  · exact mixed (by omega : j.val % 2 = 0) hi hc hs g h

lemma example_necklace : IsRoundAntoineNecklace 10 rad (277/65) minor 1 := by
  refine ⟨by decide, one_pos, by norm_num [minor], by norm_num, by norm_num [rad],
    by norm_num [rad, minor], ?_, ?_, ?_⟩
  · intro m p hp
    exact fits (by norm_num [rad]) (by norm_num [minor]) one_pos
      (by norm_num [minor]) hp
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro p h g
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hij (Fin.ext he)) with a|a
    · exact ordered a h g
    · exact ordered a g h
  · intro j hj0 hj1
    dsimp only
    have e : ang (k := 10) ⟨2*j,hj0⟩ - ang (k := 10) ⟨2*j+1,hj1⟩ = -step := by
      norm_num [ang, step]
      ring
    rw [pierce, pierce, e, cos_neg, sin_neg, mul_neg]
    obtain ⟨hl,hu⟩ := numbers
    unfold minor at *
    constructor
    · linarith
    · nlinarith [sq_nonneg (rad-rad*cos step)]

end Necklace

theorem OMA.solution : type_of% @OMA.S_mo_284323.main :=
  ⟨fun _ _ _ _ _ h => Necklace.necessary h, Necklace.example_necklace⟩
