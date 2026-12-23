import OMAReductions.R_mo_297054_R1_H1_R1_H2_R1

-- Source of the Schur recurrence and target expression: merged reduction
-- reductions/mo-297054.R1.H1.R1.H2.R1.lean (Apache-2.0).
-- The five-state energy identity bounds the coefficient polynomial on the unit circle.

namespace Fifth

open Complex

private noncomputable def gap (a : ℂ) : ℝ := 1 - ‖a‖ ^ 2

private lemma gap_nonneg {a : ℂ} (h : ‖a‖ ≤ 1) : 0 ≤ gap a := by
  dsimp [gap]
  nlinarith [norm_nonneg a]

private lemma split_energy (a x y : ℂ) :
    ‖a * x + (gap a : ℂ) * y‖ ^ 2 + gap a * ‖x - starRingEnd ℂ a * y‖ ^ 2 =
      ‖x‖ ^ 2 + gap a * ‖y‖ ^ 2 := by
  simp only [gap, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma split_extra (a x y : ℂ) (k : ℝ) :
    ‖a * x + (gap a : ℂ) * y‖ ^ 2 + gap a * (‖x - starRingEnd ℂ a * y‖ ^ 2 + k) =
      ‖x‖ ^ 2 + gap a * (‖y‖ ^ 2 + k) := by
  linear_combination split_energy a x y

private structure V where
  x : ℂ
  y : ℂ
  z : ℂ
  u : ℂ
  w : ℂ

private noncomputable def energy (a b c d : ℂ) (p : V) : ℝ :=
  ‖p.x‖ ^ 2 + gap a * (‖p.y‖ ^ 2 + gap b * (‖p.z‖ ^ 2 +
    gap c * (‖p.u‖ ^ 2 + gap d * ‖p.w‖ ^ 2)))

private noncomputable def step (a b c d e v : ℂ) (p : V) : V :=
  let x := p.x - starRingEnd ℂ a * p.y
  let y := x - starRingEnd ℂ b * p.z
  let z := y - starRingEnd ℂ c * p.u
  let u := z - starRingEnd ℂ d * p.w
  ⟨v * (a * p.x + (gap a : ℂ) * p.y), b * x + (gap b : ℂ) * p.z,
    c * y + (gap c : ℂ) * p.u, d * z + (gap d : ℂ) * p.w, e * u⟩

private lemma conserved (a b c d e v : ℂ) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (p : V) :
    energy a b c d (step a b c d e v p) = energy a b c d p := by
  dsimp only [energy, step]
  rw [norm_mul v, hv, one_mul, norm_mul e, he, one_mul,
    split_energy, split_extra, split_extra, split_extra]

private noncomputable def initial : V := ⟨1, 0, 0, 0, 0⟩

private lemma iterate_bound (a b c d e v : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖((step a b c d e v)^[n] initial).x‖ ≤ 1 := by
  have h (k : ℕ) : energy a b c d ((step a b c d e v)^[k] initial) = 1 := by
    induction k with
    | zero => simp [energy, initial]
    | succ k ih => rwa [Function.iterate_succ_apply', conserved a b c d e v he hv]
  have ha' := gap_nonneg ha
  have hb' := gap_nonneg hb
  have hc' := gap_nonneg hc
  have hd' := gap_nonneg hd
  have hrest (p : V) : 0 ≤ gap a * (‖p.y‖ ^ 2 + gap b * (‖p.z‖ ^ 2 +
      gap c * (‖p.u‖ ^ 2 + gap d * ‖p.w‖ ^ 2))) := by positivity
  have hn := h n
  dsimp only [energy] at hn
  nlinarith [hrest ((step a b c d e v)^[n] initial)]

private noncomputable def val (A B C D E v : ℂ) := A + v * (B + v * (C + v * (D + v * E)))

private def coeffTest (x y z u w : ℝ) : Prop :=
  ∀ p q r s : ℝ, p^2 + q^2 = 1 → r^2 + s^2 = 1 →
    r*x + (r*p-s*q)*y + (r*(p^2-q^2)-s*(2*p*q))*z +
    (r*(p^3-3*p*q^2)-s*(3*p^2*q-q^3))*u +
    (r*(p^4-6*p^2*q^2+q^4)-s*(4*p^3*q-4*p*q^3))*w ≤ 1

private lemma re_test (A B C D E : ℂ)
    (h : ∀ v : ℂ, ‖v‖ = 1 → ‖val A B C D E v‖ ≤ 1) (m : ℂ) (hm : ‖m‖ = 1) :
    coeffTest (m*A).re (m*B).re (m*C).re (m*D).re (m*E).re := by
  intro p q r s hv hu
  let v : ℂ := ⟨p,q⟩
  let u : ℂ := ⟨r,s⟩
  have hv' : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa only [v, sq] using hv
    nlinarith [norm_nonneg v]
  have hu' : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa only [u, sq] using hu
    nlinarith [norm_nonneg u]
  have hh (i j : ℂ) (hi : ‖i‖ = 1) (hj : ‖j‖ = 1) :
      (j * m * val A B C D E i).re ≤ 1 := by
    apply le_trans (Complex.re_le_norm _)
    simpa only [norm_mul, hj, hm, one_mul] using h i hi
  have h₁ := hh v u hv' hu'
  have h₂ := hh (starRingEnd ℂ v) (starRingEnd ℂ u)
    ((Complex.norm_conj _).trans hv') ((Complex.norm_conj _).trans hu')
  simp only [val, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, v, u] at h₁ h₂ ⊢
  linear_combination (h₁ + h₂) / 2

private lemma phase (z : ℂ) : ∃ m : ℂ, ‖m‖ = 1 ∧ (m*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  refine ⟨starRingEnd ℂ z / (‖z‖ : ℂ), ?_, ?_⟩
  · simp [hp.ne']
  · rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ z), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    norm_cast
    field_simp

private noncomputable def functional (t x y z u w : ℝ) : ℝ := x + (1-t)*y +
    (1-2*t+2*t^2/3)*z + (1-3*t+2*t^2-t^3/3)*u +
    (1-4*t+4*t^2-4*t^3/3+2*t^4/15)*w

private def bound (t : ℝ) : Prop :=
  ∀ x y z u w : ℝ, coeffTest x y z u w →
    t * functional t x y z u w ≤ Real.exp (t-1)

private noncomputable def tay (v : ℝ) : ℝ :=
  1 + v + v^2/2 + v^3/6 + v^4/24 + v^5/120

private lemma tay_exp {v : ℝ} (hv : 0 ≤ v) : tay v ≤ Real.exp v := by
  have h := Real.sum_le_exp_of_nonneg hv 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  dsimp [tay]
  linarith only [h]


set_option maxHeartbeats 3000000 in
private lemma geometry (t y0 : ℝ) (y1 y2 y3 : ℂ) (htest : bound t)
    (ha : 0 ≤ y0) (ha' : y0 ≤ 1) (hb : ‖y1‖ ≤ 1) (hc : ‖y2‖ ≤ 1) (hd : ‖y3‖ ≤ 1) :
    let s0 : ℂ := ((1 - y0 ^ 2 : ℝ) : ℂ)
    let s1 : ℂ := ((1 - ‖y1‖ ^ 2 : ℝ) : ℂ)
    let s2 : ℂ := ((1 - ‖y2‖ ^ 2 : ℝ) : ℂ)
    let c0 : ℂ := (y0 : ℂ)
    let c1 : ℂ := starRingEnd ℂ y1
    let c2 : ℂ := starRingEnd ℂ y2
    let h2_1 := s2 * y3
    let h2_2 := -(c2 * y3 * h2_1)
    let h1_1 := s1 * y2
    let h1_2 := s1 * h2_1 - c1 * y2 * h1_1
    let h1_3 := s1 * h2_2 - c1 * (y2 * h1_2 + h2_1 * h1_1)
    let g0 : ℂ := (y0 : ℂ)
    let g1 := s0 * y1
    let g2 := s0 * h1_1 - c0 * y1 * g1
    let g3 := s0 * h1_2 - c0 * (y1 * g2 + h1_1 * g1)
    let g4 := s0 * h1_3 - c0 * (y1 * g3 + h1_1 * g2 + h1_2 * g1)
    let S := g4 +
      ((2 * (1 - t) : ℝ) : ℂ) * (g0 * g3 + g1 * g2) +
      ((3 * (1 - 2 * t + 2 * t ^ 2 / 3) : ℝ) : ℂ) * (g0 ^ 2 * g2 + g0 * g1 ^ 2) +
      ((4 * (1 - 3 * t + 2 * t ^ 2 - t ^ 3 / 3) : ℝ) : ℂ) * (g0 ^ 3 * g1) +
      ((1 - 4 * t + 4 * t ^ 2 - 4 * t ^ 3 / 3 + 2 * t ^ 4 / 15 : ℝ) : ℂ) * g0 ^ 5
    t * ((1 - y0 ^ 2) * (1 - ‖y1‖ ^ 2) * (1 - ‖y2‖ ^ 2) * (1 - ‖y3‖ ^ 2) + ‖S‖) ≤
      Real.exp (t - 1) := by
  intro s0 s1 s2 c0 c1 c2 h2_1 h2_2 h1_1 h1_2 h1_3 g0 g1 g2 g3 g4 S
  let R := (1-y0^2)*(1-‖y1‖^2)*(1-‖y2‖^2)*(1-‖y3‖^2)
  obtain ⟨m, hm, hmS⟩ := phase S
  let e := starRingEnd ℂ m
  have he : ‖e‖ = 1 := (Complex.norm_conj _).trans hm
  have hme : m * e = 1 := by simp [e, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm]
  let A := (R : ℂ) * e + g4
  let B := 2 * (g0 * g3 + g1 * g2)
  let C := 3 * (g0^2 * g2 + g0 * g1^2)
  let D := 4 * (g0^3 * g1)
  let E := g0^5
  have haC : ‖(y0 : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg ha] using ha'
  have hval (v : ℂ) (hv : ‖v‖ = 1) : ‖val A B C D E v‖ ≤ 1 := by
    have h := iterate_bound (y0 : ℂ) y1 y2 y3 e v haC hb hc hd he hv 5
    have hid : ((step (y0 : ℂ) y1 y2 y3 e v)^[5] initial).x = v * val A B C D E v := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, step, initial,
        A, B, C, D, E, R, val, gap, s0, s1, s2, c0, c1, c2, h2_1, h2_2, h1_1, h1_2, h1_3, g0, g1, g2, g3, g4,
        Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_mul]
      ring
    rwa [hid, norm_mul, hv, one_mul] at h
  have h := htest _ _ _ _ _ (re_test A B C D E hval m hm)
  have hid : functional t (m*A).re (m*B).re (m*C).re (m*D).re (m*E).re =
      R + (m*S).re := by
    have hA : m*A = (R : ℂ) + m*g4 := by
      dsimp only [A]
      linear_combination (R : ℂ) * hme
    rw [hA]
    simp only [functional, B, C, D, E, S, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rwa [hid, hmS] at h


-- Each test below takes the average of two conjugate circle evaluations.
section CircleTests
variable {x y z u w : ℝ} (h : coeffTest x y z u w)
include h

private lemma atom0 : 0*x + (12/13)*y + (120/169)*z + (-828/2197)*u + (-28560/28561)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) 0 (-1) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom1 : 0*x + (-3/5)*y + (24/25)*z + (-117/125)*u + (336/625)*w ≤ 1 := by
  have h₀ := h (-4/5) (3/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom2 : 0*x + (-4/5)*y + (24/25)*z + (-44/125)*u + (-336/625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom3 : 0*x + (-21/29)*y + (840/841)*z + (-15939/24389)*u + (-68880/707281)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom4 : 1*x + (-1)*y + 1*z + (-1)*u + 1*w ≤ 1 := by
  have h₀ := h (-1) 0 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom5 : 1*x + 0*y + (-1)*z + 0*u + 1*w ≤ 1 := by
  have h₀ := h 0 1 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom6 : 1*x + 1*y + 1*z + 1*u + 1*w ≤ 1 := by
  have h₀ := h 1 0 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom7 : 1*x + (-4/5)*y + (7/25)*z + (44/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (-4/5) (3/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom8 : 1*x + (-3/5)*y + (-7/25)*z + (117/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom9 : 1*x + (3/5)*y + (-7/25)*z + (-117/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom10 : 1*x + (4/5)*y + (7/25)*z + (-44/125)*u + (-527/625)*w ≤ 1 := by
  have h₀ := h (4/5) (3/5) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom11 : 1*x + (5/13)*y + (-119/169)*z + (-2035/2197)*u + (-239/28561)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom12 : (4/5)*x + (12/13)*y + (116/845)*z + (-43044/54925)*u + (-3331004/3570125)*w ≤ 1 := by
  have h₀ := h (33/65) (56/65) (4/5) (-3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom13 : (-5/13)*x + (220/221)*y + (-2075/3757)*z + (-30380/63869)*u + (1085755/1085773)*w ≤ 1 := by
  have h₀ := h (-8/17) (15/17) (-5/13) (-12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom14 : (-5/13)*x + (-33/65)*y + (323/325)*z + (-1113/1625)*u + (-1397/8125)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (-5/13) (12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom15 : (-5/13)*x + (-21/221)*y + (2075/3757)*z + (-56181/63869)*u + (1085755/1085773)*w ≤ 1 := by
  have h₀ := h (-15/17) (8/17) (-5/13) (12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom16 : (-5/13)*x + (-220/221)*y + (-2075/3757)*z + (30380/63869)*u + (1085755/1085773)*w ≤ 1 := by
  have h₀ := h (8/17) (15/17) (-5/13) (12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom17 : (5/13)*x + (220/221)*y + (2075/3757)*z + (-30380/63869)*u + (-1085755/1085773)*w ≤ 1 := by
  have h₀ := h (8/17) (15/17) (5/13) (-12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom18 : (5/13)*x + (-352/377)*y + (9875/10933)*z + (-98968/317057)*u + (-4346155/9194653)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) (5/13) (12/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom19 : (12/13)*x + (152/377)*y + (-3708/10933)*z + (-283568/317057)*u + (-8791428/9194653)*w ≤ 1 := by
  have h₀ := h (21/29) (20/29) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom20 : (-8/17)*x + (-155/493)*y + (12928/14297)*z + (-386765/414613)*u + (4598152/12023777)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) (-8/17) (15/17) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom21 : (15/17)*x + (240/289)*y + (-495/4913)*z + (-77280/83521)*u + (-1093425/1419857)*w ≤ 1 := by
  have h₀ := h (8/17) (15/17) (15/17) (-8/17) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom22 : (15/17)*x + (416/425)*y + (10593/10625)*z + (248464/265625)*u + (5305647/6640625)*w ≤ 1 := by
  have h₀ := h (24/25) (7/25) (15/17) (-8/17) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom23 : (15/17)*x + (455/697)*y + (-17025/28577)*z + (-1071305/1171657)*u + (9335535/48037937)*w ≤ 1 := by
  have h₀ := h (9/41) (40/41) (15/17) (-8/17) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom24 : (-7/25)*x + (-3/5)*y + 1*z + (-3/5)*u + (-7/25)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (-7/25) (24/25) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom25 : (-7/25)*x + (-333/725)*y + (19873/21025)*z + (-554613/609725)*u + (6580553/17682025)*w ≤ 1 := by
  have h₀ := h (-21/29) (20/29) (-7/25) (24/25) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom26 : (-7/25)*x + (-357/1325)*y + (51793/70225)*z + (-3658557/3721925)*u + (183783593/197262025)*w ≤ 1 := by
  have h₀ := h (-45/53) (28/53) (-7/25) (24/25) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom27 : (7/25)*x + (-644/725)*y + (19873/21025)*z + (-253316/609725)*u + (-6580553/17682025)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) (7/25) (24/25) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom28 : (21/29)*x + (-17/145)*y + (-627/725)*z + (-3337/3625)*u + (-4347/18125)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) (21/29) (20/29) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom29 : (-9/41)*x + (-528/697)*y + (11049/11849)*z + (-24192/201433)*u + (-2806089/3424361)*w ≤ 1 := by
  have h₀ := h (-8/17) (15/17) (-9/41) (40/41) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom30 : (9/41)*x + (-187/205)*y + (897/1025)*z + (-707/5125)*u + (-18183/25625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (9/41) (40/41) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom31 : (9/41)*x + (-1020/1189)*y + (33231/34481)*z + (-471420/999949)*u + (-9090471/28998521)*w ≤ 1 := by
  have h₀ := h (-20/29) (21/29) (9/41) (40/41) (by norm_num) (by norm_num)
  linarith only [h₀]

end CircleTests

-- Bernstein coefficients on finite intervals and Taylor coefficients on the final ray.

set_option maxHeartbeats 1500000 in
private lemma interval0 (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ (11/10)) : bound t := by
  intro x y z u w h
  have c0 : 1*x + 1*y + 1*z + 1*u + 1*w ≤ 1 := by
    linarith only [atom6 h]
  have c1 : 1*x + (29/40)*y + (9/20)*z + (7/40)*u + (-1/10)*w ≤ 1 := by
    linarith only [atom6 h, atom7 h, atom8 h, atom9 h, atom10 h]
  have c2 : 1*x + (9/20)*y + (31/900)*z + (-37/150)*u + (-59/150)*w ≤ 1 := by
    linarith only [atom4 h, atom5 h, atom7 h, atom9 h, atom10 h]
  have c3 : 1*x + (7/40)*y + (-37/150)*z + (-4511/12000)*u + (-971/3000)*w ≤ 1 := by
    linarith only [atom4 h, atom5 h, atom8 h, atom9 h, atom10 h]
  have c4 : 1*x + (-1/10)*y + (-59/150)*z + (-971/3000)*u + (-10459/75000)*w ≤ 1 := by
    linarith only [atom4 h, atom5 h, atom7 h, atom9 h, atom11 h]
  have hl : 0 ≤ t-0 := sub_nonneg.mpr ht₀
  have hr : 0 ≤ (11/10)-t := sub_nonneg.mpr ht₁
  have hb : functional t x y z u w ≤ 1 := by
    dsimp only [functional]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (10000/14641) * (t-0)^0 * ((11/10)-t)^4)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (40000/14641) * (t-0)^1 * ((11/10)-t)^3)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (60000/14641) * (t-0)^2 * ((11/10)-t)^2)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (40000/14641) * (t-0)^3 * ((11/10)-t)^1)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (10000/14641) * (t-0)^4 * ((11/10)-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4
  exact (mul_le_of_le_one_right ht₀ hb).trans (by linarith [Real.add_one_le_exp (t-1)])

set_option maxHeartbeats 1500000 in
private lemma interval1 (t : ℝ) (ht₀ : 4 ≤ t) (ht₁ : t ≤ 9) : bound t := by
  intro x y z u w h
  have c0 : 4*x + (-12)*y + (44/3)*z + (-4/3)*u + (-44/5)*w ≤ (251069/12500) := by
    linarith only [atom6 h, atom18 h, atom22 h, atom29 h, atom30 h]
  have c1 : 5*x + (-19)*y + (95/3)*z + (-41/3)*u + (-277/15)*w ≤ (251069/6250) := by
    linarith only [atom0 h, atom2 h, atom17 h, atom27 h, atom31 h]
  have c2 : 6*x + (-57/2)*y + (191/3)*z + (-107/2)*u + (-124/5)*w ≤ (4268173/50000) := by
    linarith only [atom3 h, atom12 h, atom14 h, atom19 h, atom24 h]
  have c3 : 7*x + (-81/2)*y + 119*z + (-325/2)*u + (111/5)*w ≤ (14813071/75000) := by
    linarith only [atom1 h, atom9 h, atom20 h, atom21 h, atom25 h]
  have c4 : 8*x + (-55)*y + 206*z + (-424)*u + (1696/5)*w ≤ (251069/480) := by
    linarith only [atom4 h, atom11 h, atom23 h, atom26 h, atom28 h]
  have c5 : 9*x + (-72)*y + 333*z + (-963)*u + (8631/5)*w ≤ (275422693/150000) := by
    linarith only [atom4 h, atom5 h, atom6 h, atom15 h, atom16 h]
  have hl : 0 ≤ t-4 := sub_nonneg.mpr ht₀
  have hr : 0 ≤ 9-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (251069/12500) * tay (t-4) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (1/3125) * (t-4)^0 * (9-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (1/625) * (t-4)^1 * (9-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (2/625) * (t-4)^2 * (9-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (2/625) * (t-4)^3 * (9-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (1/625) * (t-4)^4 * (9-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ (1/3125) * (t-4)^5 * (9-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((251069/12500) : ℝ) ≤ Real.exp (4-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (251069/12500)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-4)+(4-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval2 (t : ℝ) (ht₀ : 9 ≤ t) : bound t := by
  intro x y z u w h
  have c0 : 9*x + (-72)*y + 333*z + (-963)*u + (8631/5)*w ≤ (146475781/50000) := by
    linarith only [atom4 h, atom5 h, atom6 h, atom15 h, atom16 h]
  have c1 : 1*x + (-17)*y + 127*z + (-539)*u + 1387*w ≤ (146475781/50000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have c2 : 0*x + (-1)*y + 16*z + (-111)*u + 428*w ≤ (146475781/100000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have c3 : 0*x + 0*y + (2/3)*z + (-10)*u + 64*w ≤ (146475781/300000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have c4 : 0*x + 0*y + 0*z + (-1/3)*u + (14/3)*w ≤ (146475781/1200000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have c5 : 0*x + 0*y + 0*z + 0*u + (2/15)*w ≤ (146475781/6000000) := by
    linarith only [atom5 h, atom6 h, atom13 h, atom15 h, atom16 h]
  have hl : 0 ≤ t-9 := sub_nonneg.mpr ht₀
  have hb : t * functional t x y z u w ≤ (146475781/50000) * tay (t-9) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (t-9)^0)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (t-9)^1)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (t-9)^2)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (t-9)^3)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (t-9)^4)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ (t-9)^5)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((146475781/50000) : ℝ) ≤ Real.exp (9-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (146475781/50000)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-9)+(9-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

end Fifth

open Fifth

theorem OMA.solution : OMA.R_mo_297054_R1_H1_R1_H2_R1.H1 := by
  intro t y0 y1 y2 y3 ht htr ha ha' hb hc hd
  apply geometry t y0 y1 y2 y3 _ ha ha' hb hc hd
  rcases htr with h | h
  · exact interval0 t ht.le h
  · rcases le_total t 9 with h9 | h9
    · exact interval1 t h h9
    · exact interval2 t h9
