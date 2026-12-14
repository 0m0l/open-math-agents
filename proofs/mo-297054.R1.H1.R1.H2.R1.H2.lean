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

private lemma atom0 : 0*x + (-1)*y + 0*z + 1*u + 0*w ≤ 1 := by
  have h₀ := h 0 1 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom1 : 0*x + (-4/5)*y + (24/25)*z + (-44/125)*u + (-336/625)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom2 : 0*x + (-4/5)*y + (-24/25)*z + (-44/125)*u + (336/625)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) 0 1 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom3 : 0*x + (-3/5)*y + (-24/25)*z + (-117/125)*u + (-336/625)*w ≤ 1 := by
  have h₀ := h (4/5) (3/5) 0 1 (by norm_num) (by norm_num)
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

private lemma atom10 : 1*x + (-12/13)*y + (119/169)*z + (-828/2197)*u + (-239/28561)*w ≤ 1 := by
  have h₀ := h (-12/13) (5/13) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom11 : 1*x + (5/13)*y + (-119/169)*z + (-2035/2197)*u + (-239/28561)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom12 : 1*x + (-15/17)*y + (161/289)*z + (-495/4913)*u + (-31679/83521)*w ≤ 1 := by
  have h₀ := h (-15/17) (8/17) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom13 : 1*x + (7/25)*y + (-527/625)*z + (-11753/15625)*u + (164833/390625)*w ≤ 1 := by
  have h₀ := h (7/25) (24/25) 1 0 (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom14 : (-4/5)*x + (-3/5)*y + (4/5)*z + (3/5)*u + (-4/5)*w ≤ 1 := by
  have h₀ := h 0 1 (-4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom15 : (-3/5)*x + (-4/5)*y + (3/5)*z + (4/5)*u + (-3/5)*w ≤ 1 := by
  have h₀ := h 0 1 (-3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom16 : (3/5)*x + (-4/5)*y + (-3/5)*z + (4/5)*u + (3/5)*w ≤ 1 := by
  have h₀ := h 0 1 (3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom17 : (3/5)*x + (-1)*y + (3/5)*z + (7/25)*u + (-117/125)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom18 : (3/5)*x + (-7/25)*y + (-117/125)*z + (-527/625)*u + (-237/3125)*w ≤ 1 := by
  have h₀ := h (3/5) (4/5) (3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom19 : (3/5)*x + (-33/65)*y + (-837/845)*z + (-2793/10985)*u + (113523/142805)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) (3/5) (4/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom20 : (4/5)*x + (-3/5)*y + (-4/5)*z + (3/5)*u + (4/5)*w ≤ 1 := by
  have h₀ := h 0 1 (4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom21 : (4/5)*x + (-1)*y + (4/5)*z + (-7/25)*u + (-44/125)*w ≤ 1 := by
  have h₀ := h (-4/5) (3/5) (4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom22 : (4/5)*x + (-24/25)*y + (44/125)*z + (336/625)*u + (-3116/3125)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom23 : (4/5)*x + (-16/65)*y + (-836/845)*z + (-5656/10985)*u + (84724/142805)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) (4/5) (3/5) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom24 : (12/13)*x + (-5/13)*y + (-12/13)*z + (5/13)*u + (12/13)*w ≤ 1 := by
  have h₀ := h 0 1 (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom25 : (12/13)*x + (-56/65)*y + (36/325)*z + (1184/1625)*u + (-8004/8125)*w ≤ 1 := by
  have h₀ := h (-3/5) (4/5) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom26 : (12/13)*x + (-120/169)*y + (-828/2197)*z + (28560/28561)*u + (-145668/371293)*w ≤ 1 := by
  have h₀ := h (-5/13) (12/13) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom27 : (12/13)*x + 0*y + (-12/13)*z + (-120/169)*u + (828/2197)*w ≤ 1 := by
  have h₀ := h (5/13) (12/13) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

private lemma atom28 : (12/13)*x + (21/221)*y + (-3132/3757)*z + (-56181/63869)*u + (6252/1085773)*w ≤ 1 := by
  have h₀ := h (8/17) (15/17) (12/13) (5/13) (by norm_num) (by norm_num)
  linarith only [h₀]

end CircleTests

-- Bernstein coefficients on finite intervals and Taylor coefficients on the final ray.

set_option maxHeartbeats 1500000 in
private lemma interval0 (t : ℝ) (ht₀ : (11/10) ≤ t) (ht₁ : t ≤ (5/4)) : bound t := by
  intro x y z u w h
  have c0 : (11/10)*x + (-11/100)*y + (-649/1500)*z + (-10681/30000)*u + (-115049/750000)*w ≤ (110517/100000) := by
    linarith only [atom4 h, atom5 h, atom7 h, atom9 h, atom11 h]
  have c1 : (113/100)*x + (-73/500)*y + (-6931/15000)*z + (-53921/150000)*u + (-40643/300000)*w ≤ (11383251/10000000) := by
    linarith only [atom5 h, atom7 h, atom10 h, atom11 h, atom27 h]
  have c2 : (29/25)*x + (-737/4000)*y + (-29461/60000)*z + (-43231/120000)*u + (-13757/120000)*w ≤ (938178813/800000000) := by
    linarith only [atom7 h, atom8 h, atom13 h, atom27 h, atom28 h]
  have c3 : (119/100)*x + (-899/4000)*y + (-12463/24000)*z + (-8597/24000)*u + (-4367/48000)*w ≤ (19334838633/16000000000) := by
    linarith only [atom5 h, atom7 h, atom8 h, atom13 h, atom27 h]
  have c4 : (61/50)*x + (-107/400)*y + (-41/75)*z + (-6781/19200)*u + (-1241/19200)*w ≤ (797122318839/640000000000) := by
    linarith only [atom5 h, atom7 h, atom8 h, atom13 h, atom27 h]
  have c5 : (5/4)*x + (-5/16)*y + (-55/96)*z + (-265/768)*u + (-55/1536)*w ≤ (16435511451777/12800000000000) := by
    linarith only [atom5 h, atom7 h, atom12 h, atom13 h, atom27 h]
  have hl : 0 ≤ t-(11/10) := sub_nonneg.mpr ht₀
  have hr : 0 ≤ (5/4)-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (110517/100000) * tay (t-(11/10)) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (3200000/243) * (t-(11/10))^0 * ((5/4)-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (16000000/243) * (t-(11/10))^1 * ((5/4)-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (32000000/243) * (t-(11/10))^2 * ((5/4)-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (32000000/243) * (t-(11/10))^3 * ((5/4)-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (16000000/243) * (t-(11/10))^4 * ((5/4)-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ (3200000/243) * (t-(11/10))^5 * ((5/4)-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((110517/100000) : ℝ) ≤ Real.exp ((11/10)-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (11/10)-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (110517/100000)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-(11/10))+((11/10)-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval1 (t : ℝ) (ht₀ : (5/4) ≤ t) (ht₁ : t ≤ (3/2)) : bound t := by
  intro x y z u w h
  have c0 : (5/4)*x + (-5/16)*y + (-55/96)*z + (-265/768)*u + (-55/1536)*w ≤ (64201/50000) := by
    linarith only [atom5 h, atom7 h, atom12 h, atom13 h, atom27 h]
  have c1 : (13/10)*x + (-31/80)*y + (-37/60)*z + (-1273/3840)*u + (47/3840)*w ≤ (1348221/1000000) := by
    linarith only [atom5 h, atom7 h, atom10 h, atom11 h, atom27 h]
  have c2 : (27/20)*x + (-15/32)*y + (-631/960)*z + (-99/320)*u + (43/640)*w ≤ (22662953/16000000) := by
    linarith only [atom5 h, atom7 h, atom10 h, atom24 h, atom27 h]
  have c3 : (7/5)*x + (-89/160)*y + (-111/160)*z + (-89/320)*u + (41/320)*w ≤ (285887053/192000000) := by
    linarith only [atom7 h, atom10 h, atom23 h, atom24 h, atom27 h]
  have c4 : (29/20)*x + (-13/20)*y + (-29/40)*z + (-19/80)*u + (31/160)*w ≤ (801934691/512000000) := by
    linarith only [atom7 h, atom10 h, atom23 h, atom24 h, atom27 h]
  have c5 : (3/2)*x + (-3/4)*y + (-3/4)*z + (-3/16)*u + (21/80)*w ≤ (10129697981/6144000000) := by
    linarith only [atom7 h, atom10 h, atom23 h, atom24 h, atom27 h]
  have hl : 0 ≤ t-(5/4) := sub_nonneg.mpr ht₀
  have hr : 0 ≤ (3/2)-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (64201/50000) * tay (t-(5/4)) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ 1024 * (t-(5/4))^0 * ((3/2)-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 5120 * (t-(5/4))^1 * ((3/2)-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 10240 * (t-(5/4))^2 * ((3/2)-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 10240 * (t-(5/4))^3 * ((3/2)-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ 5120 * (t-(5/4))^4 * ((3/2)-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ 1024 * (t-(5/4))^5 * ((3/2)-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((64201/50000) : ℝ) ≤ Real.exp ((5/4)-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (5/4)-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (64201/50000)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-(5/4))+((5/4)-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval2 (t : ℝ) (ht₀ : (3/2) ≤ t) (ht₁ : t ≤ 2) : bound t := by
  intro x y z u w h
  have c0 : (3/2)*x + (-3/4)*y + (-3/4)*z + (-3/16)*u + (21/80)*w ≤ (20609/12500) := by
    linarith only [atom7 h, atom10 h, atom23 h, atom24 h, atom27 h]
  have c1 : (8/5)*x + (-19/20)*y + (-4/5)*z + (-7/80)*u + (2/5)*w ≤ (226699/125000) := by
    linarith only [atom10 h, atom23 h, atom24 h, atom25 h, atom26 h]
  have c2 : (17/10)*x + (-47/40)*y + (-33/40)*z + (1/20)*u + (11/20)*w ≤ (1999073/1000000) := by
    linarith only [atom10 h, atom19 h, atom23 h, atom24 h, atom26 h]
  have c3 : (9/5)*x + (-57/40)*y + (-49/60)*z + (9/40)*u + (7/10)*w ≤ (13251587/6000000) := by
    linarith only [atom3 h, atom4 h, atom7 h, atom18 h, atom20 h]
  have c4 : (19/10)*x + (-17/10)*y + (-23/30)*z + (13/30)*u + (5/6)*w ≤ (58715041/24000000) := by
    linarith only [atom2 h, atom3 h, atom4 h, atom7 h, atom20 h]
  have c5 : 2*x + (-2)*y + (-2/3)*z + (2/3)*u + (14/15)*w ≤ (130475579/48000000) := by
    linarith only [atom2 h, atom4 h, atom7 h, atom20 h, atom22 h]
  have hl : 0 ≤ t-(3/2) := sub_nonneg.mpr ht₀
  have hr : 0 ≤ 2-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (20609/12500) * tay (t-(3/2)) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ 32 * (t-(3/2))^0 * (2-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 160 * (t-(3/2))^1 * (2-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 320 * (t-(3/2))^2 * (2-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 320 * (t-(3/2))^3 * (2-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ 160 * (t-(3/2))^4 * (2-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ 32 * (t-(3/2))^5 * (2-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((20609/12500) : ℝ) ≤ Real.exp ((3/2)-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (3/2)-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (20609/12500)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-(3/2))+((3/2)-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval3 (t : ℝ) (ht₀ : 2 ≤ t) (ht₁ : t ≤ (5/2)) : bound t := by
  intro x y z u w h
  have c0 : 2*x + (-2)*y + (-2/3)*z + (2/3)*u + (14/15)*w ≤ (67957/25000) := by
    linarith only [atom2 h, atom4 h, atom7 h, atom20 h, atom22 h]
  have c1 : (21/10)*x + (-23/10)*y + (-17/30)*z + (9/10)*u + (31/30)*w ≤ (747527/250000) := by
    linarith only [atom2 h, atom4 h, atom16 h, atom20 h, atom22 h]
  have c2 : (11/5)*x + (-21/8)*y + (-5/12)*z + (139/120)*u + (11/10)*w ≤ (6591829/2000000) := by
    linarith only [atom2 h, atom4 h, atom16 h, atom20 h, atom22 h]
  have c3 : (23/10)*x + (-119/40)*y + (-5/24)*z + (43/30)*u + (67/60)*w ≤ (43696351/12000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have c4 : (12/5)*x + (-67/20)*y + (1/15)*z + (137/80)*u + (16/15)*w ≤ (193609493/48000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have c5 : (5/2)*x + (-15/4)*y + (5/12)*z + (95/48)*u + (15/16)*w ≤ (430235767/96000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have hl : 0 ≤ t-2 := sub_nonneg.mpr ht₀
  have hr : 0 ≤ (5/2)-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (67957/25000) * tay (t-2) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ 32 * (t-2)^0 * ((5/2)-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 160 * (t-2)^1 * ((5/2)-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 320 * (t-2)^2 * ((5/2)-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ 320 * (t-2)^3 * ((5/2)-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ 160 * (t-2)^4 * ((5/2)-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ 32 * (t-2)^5 * ((5/2)-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((67957/25000) : ℝ) ≤ Real.exp (2-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (67957/25000)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-2)+(2-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

set_option maxHeartbeats 1500000 in
private lemma interval4 (t : ℝ) (ht₀ : (5/2) ≤ t) (ht₁ : t ≤ 4) : bound t := by
  intro x y z u w h
  have c0 : (5/2)*x + (-15/4)*y + (5/12)*z + (95/48)*u + (15/16)*w ≤ (56021/12500) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have c1 : (14/5)*x + (-99/20)*y + (22/15)*z + (667/240)*u + (11/20)*w ≤ (728273/125000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom16 h, atom22 h]
  have c2 : (31/10)*x + (-51/8)*y + (383/120)*z + (52/15)*u + (-11/20)*w ≤ (7674877/1000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom15 h, atom17 h]
  have c3 : (17/5)*x + (-321/40)*y + (349/60)*z + (431/120)*u + (-27/10)*w ≤ (20559707/2000000) := by
    linarith only [atom0 h, atom4 h, atom6 h, atom15 h, atom17 h]
  have c4 : (37/10)*x + (-99/10)*y + (287/30)*z + (71/30)*u + (-59/10)*w ≤ (112658231/8000000) := by
    linarith only [atom6 h, atom14 h, atom15 h, atom17 h, atom21 h]
  have c5 : 4*x + (-12)*y + (44/3)*z + (-4/3)*u + (-44/5)*w ≤ (319935931/16000000) := by
    linarith only [atom1 h, atom6 h, atom17 h]
  have hl : 0 ≤ t-(5/2) := sub_nonneg.mpr ht₀
  have hr : 0 ≤ 4-t := sub_nonneg.mpr ht₁
  have hb : t * functional t x y z u w ≤ (56021/12500) * tay (t-(5/2)) := by
    dsimp only [functional, tay]
    have w0 := mul_le_mul_of_nonneg_left c0 (by positivity : 0 ≤ (32/243) * (t-(5/2))^0 * (4-t)^5)
    have w1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ (160/243) * (t-(5/2))^1 * (4-t)^4)
    have w2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ (320/243) * (t-(5/2))^2 * (4-t)^3)
    have w3 := mul_le_mul_of_nonneg_left c3 (by positivity : 0 ≤ (320/243) * (t-(5/2))^3 * (4-t)^2)
    have w4 := mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ (160/243) * (t-(5/2))^4 * (4-t)^1)
    have w5 := mul_le_mul_of_nonneg_left c5 (by positivity : 0 ≤ (32/243) * (t-(5/2))^5 * (4-t)^0)
    linear_combination w0 + w1 + w2 + w3 + w4 + w5
  have hm : ((56021/12500) : ℝ) ≤ Real.exp ((5/2)-1) := by
    have hp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (5/2)-1) 15
    norm_num [Finset.sum_range_succ, Nat.factorial] at hp ⊢
    linarith only [hp]
  have he := mul_le_mul (tay_exp hl) hm (by norm_num : (0 : ℝ) ≤ (56021/12500)) (Real.exp_pos _).le
  rw [← Real.exp_add, show (t-(5/2))+((5/2)-1) = t-1 by ring, mul_comm (tay _)] at he
  exact hb.trans he

end Fifth

open Fifth

theorem OMA.solution : OMA.R_mo_297054_R1_H1_R1_H2_R1.H2 := by
  intro t y0 y1 y2 y3 ht ht' ha ha' hb hc hd
  apply geometry t y0 y1 y2 y3 _ ha ha' hb hc hd
  have lo := ht.le
  rcases le_total t ((5/4) : ℝ) with hi | lo
  · exact interval0 t lo hi
  rcases le_total t ((3/2) : ℝ) with hi | lo
  · exact interval1 t lo hi
  rcases le_total t (2 : ℝ) with hi | lo
  · exact interval2 t lo hi
  rcases le_total t ((5/2) : ℝ) with hi | lo
  · exact interval3 t lo hi
  exact interval4 t lo ht'.le
