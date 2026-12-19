import OMAReductions.R_mo_107534_R2

open Finset Set MeasureTheory intervalIntegral
open PowerSumUpperRegions

namespace GapFour

/- For 4 ≤ p ≤ 6, bound a linear combination of three moments with the
   fourth-order trapezoid formula. The quadratic below is its fourth
   derivative after removing the factor t^(p-4). -/

private def P (p : ℝ) := p*(p-1)*(p-2)*(p-3)
private def B (p : ℝ) := 4*p^3-18*p^2+22*p-6
private def C (p : ℝ) := 12*p^2-36*p+22

private def Quad (p c z : ℝ) :=
  P p*z^2 - (2*B p+4*c*P p)*z + C p+4*c*B p+2*c^2*P p

private lemma P_pos {p : ℝ} (hp : 4 ≤ p) : 0 < P p := by
  unfold P
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private lemma B_ge {p : ℝ} (hp : 4 ≤ p) (hP : p ≤ 6) :
    (9/10:ℝ)*P p ≤ B p := by
  let x := (p-4)/2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx' : 0 ≤ 1-x := by dsimp [x]; linarith
  apply sub_nonneg.mp
  have he : B p - (9/10:ℝ)*P p = (142:ℝ)/5*x^0*(1-x)^4 + (818:ℝ)/5*x^1*(1-x)^3 + (1572:ℝ)/5*x^2*(1-x)^2 + (1058:ℝ)/5*x^3*(1-x)^1 + (18:ℝ)/1*x^4*(1-x)^0 := by
    unfold P B
    dsimp [x]
    ring
  rw [he]
  positivity

private lemma quad_anti {p c x y : ℝ} (hp : 4 ≤ p) (hP : p ≤ 6)
    (hc : 0 ≤ c) (hxy : x ≤ y) (hy : y ≤ 9/10) : Quad p c y ≤ Quad p c x := by
  have h0 := P_pos hp
  have h1 := B_ge hp hP
  have h2 : P p*(x+y) ≤ P p*(9/5) :=
    mul_le_mul_of_nonneg_left (by linarith) h0.le
  have h3 : 0 ≤ 4*c*P p := by positivity
  have h4 : 0 ≤ (y-x)*(2*B p+4*c*P p-P p*(x+y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold Quad
  linarith only [show Quad p c x - Quad p c y =
    (y-x)*(2*B p+4*c*P p-P p*(x+y)) by unfold Quad; ring, h4]

private lemma quad_c_mono {p c c₀ z : ℝ} (hp : 4 ≤ p) (hP : p ≤ 6)
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c) (hz : z ≤ 9/10) : Quad p c₀ z ≤ Quad p c z := by
  have h0 := P_pos hp
  have h1 := B_ge hp hP
  have h2 := mul_le_mul_of_nonneg_left hz h0.le
  have h3 : 0 ≤ (c+c₀)*P p := mul_nonneg (by linarith) h0.le
  have h4 := mul_nonneg (sub_nonneg.mpr hc)
    (show 0 ≤ 4*(B p-P p*z)+2*(c+c₀)*P p by linarith)
  linarith only [h4, show Quad p c z - Quad p c₀ z =
    (c-c₀)*(4*(B p-P p*z)+2*(c+c₀)*P p) by unfold Quad; ring]

private lemma quad_square (p c z : ℝ) (hp : 4 ≤ p) :
    (C p+4*c*B p+2*c^2*P p) - (B p + 2*c*P p)^2/P p ≤ Quad p c z := by
  have h := mul_nonneg (P_pos hp).le (sq_nonneg (z-(B p+2*c*P p)/P p))
  have he : Quad p c z - ((C p+4*c*B p+2*c^2*P p) - (B p + 2*c*P p)^2/P p) =
      P p*(z-(B p+2*c*P p)/P p)^2 := by
    unfold Quad
    field_simp [(P_pos hp).ne']
    <;> ring
  linarith only [he, h]

-- Polynomial certificates in the Bernstein basis on the indicated intervals.
private lemma quad_low (p : ℝ) (hp : 4 ≤ p) (hP : p ≤ 5) :
    0 ≤ Quad p (1/(p+1)) (17/20) := by
  let x := p-4
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx' : 0 ≤ 1-x := by dsimp [x]; linarith
  have hp' : 0 < p+1 := by linarith
  have he : (p+1)^2*Quad p (1/(p+1)) (17/20) =
    (1397:ℝ)/2 * x^0 * (1-x)^6 +
    (176437:ℝ)/40 * x^1 * (1-x)^5 +
    (4477161:ℝ)/400 * x^2 * (1-x)^4 +
    (2882797:ℝ)/200 * x^3 * (1-x)^3 +
    (969189:ℝ)/100 * x^4 * (1-x)^2 +
    (152703:ℝ)/50 * x^5 * (1-x)^1 +
    (1482:ℝ)/5 * x^6 * (1-x)^0 := by
    unfold Quad P B C
    dsimp [x]
    field_simp [hp'.ne']
    <;> ring
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hp')
  rw [he]
  positivity

private lemma quad_high (p : ℝ) (hp : 5 ≤ p) (hP : p ≤ 6) :
    0 ≤ Quad p (1/(p+1)) (7/10) := by
  let x := p-5
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx' : 0 ≤ 1-x := by dsimp [x]; linarith
  have hp' : 0 < p+1 := by linarith
  have he : (p+1)^2*Quad p (1/(p+1)) (7/10) =
    (6936:ℝ)/5 * x^0 * (1-x)^6 +
    (203454:ℝ)/25 * x^1 * (1-x)^5 +
    (476439:ℝ)/25 * x^2 * (1-x)^4 +
    (1115627:ℝ)/50 * x^3 * (1-x)^3 +
    (1314861:ℝ)/100 * x^4 * (1-x)^2 +
    (161329:ℝ)/50 * x^5 * (1-x)^1 +
    (422:ℝ)/5 * x^6 * (1-x)^0 := by
    unfold Quad P B C
    dsimp [x]
    field_simp [hp'.ne']
    <;> ring
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hp')
  rw [he]
  positivity

private lemma quad_outer (p : ℝ) (hp : 4 ≤ p) (hP : p ≤ 6) :
    (B p)^2/P p - C p + 2*(1/(p+1))^2*P p ≤ Quad p (1/(p+1)) (1/3) := by
  let x := (p-4)/2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx' : 0 ≤ 1-x := by dsimp [x]; linarith
  have hp' : 0 < p+1 := by linarith
  have hpos : 0 < P p*(p+1) := mul_pos (P_pos hp) hp'
  have he : (P p*(p+1))*(Quad p (1/(p+1)) (1/3) -
      ((B p)^2/P p - C p + 2*(1/(p+1))^2*P p)) =
    (4652:ℝ)/1 * x^0 * (1-x)^9 +
    (72756:ℝ)/1 * x^1 * (1-x)^8 +
    (4414064:ℝ)/9 * x^2 * (1-x)^7 +
    (5624176:ℝ)/3 * x^3 * (1-x)^6 +
    (13444456:ℝ)/3 * x^4 * (1-x)^5 +
    (62497864:ℝ)/9 * x^5 * (1-x)^4 +
    (20888816:ℝ)/3 * x^6 * (1-x)^3 +
    (4343152:ℝ)/1 * x^7 * (1-x)^2 +
    (1521948:ℝ)/1 * x^8 * (1-x)^1 +
    (226692:ℝ)/1 * x^9 * (1-x)^0 := by
    unfold Quad P B C
    dsimp [x]
    have hp1 : p-1 ≠ 0 := by linarith
    have hp2 : p-2 ≠ 0 := by linarith
    have hp3 : p-3 ≠ 0 := by linarith
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp'.ne', hp1, hp2, hp3, hp0]
    <;> ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hpos
  rw [he]
  positivity

private lemma quad_weighted {p c X Y Z a b : ℝ}
    (hp : 4 ≤ p) (hP : p ≤ 6) (hc : 0 ≤ c) (hZ : Z ≤ 9/10)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : a*X+b*Y ≤ (a+b)*Z)
    (hq : 0 ≤ Quad p c Z) : 0 ≤ a*Quad p c X + b*Quad p c Y := by
  have h0 := (P_pos hp).le
  have h1 := B_ge hp hP
  have hz := mul_le_mul_of_nonneg_left hZ h0
  have hc' : 0 ≤ 4*c*P p := by positivity
  have hs : 0 ≤ 2*B p+4*c*P p-2*P p*Z := by linarith
  have he :
      a*Quad p c X+b*Quad p c Y =
        (a+b)*Quad p c Z+
        (2*B p+4*c*P p-2*P p*Z)*((a+b)*Z-(a*X+b*Y))+
        P p*(a*(X-Z)^2+b*(Y-Z)^2) := by unfold Quad; ring
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg (add_nonneg ha hb) hq)
    (mul_nonneg hs (sub_nonneg.mpr hm))) (by positivity)

private lemma gamma_nonneg {p c : ℝ} (hp : 4 ≤ p) :
    0 ≤ (B p)^2/P p-C p+2*c^2*P p := by
  let x := p-4
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : (B p)^2-P p*C p =
      4*x^6+60*x^5+370*x^4+1200*x^3+2162*x^2+2060*x+820 := by
    unfold P B C
    dsimp [x]
    ring
  have hs : 0 ≤ (B p)^2-P p*C p := by rw [he]; positivity
  have h : C p ≤ (B p)^2/P p := (le_div_iff₀ (P_pos hp)).2 (by linarith only [hs])
  have ht : 0 ≤ 2*c^2*P p := mul_nonneg (by positivity) (P_pos hp).le
  linarith only [h,ht]

private lemma quad_dominate {p c : ℝ} (hp : 4 ≤ p) (hP : p ≤ 6) (hc : 1/(p+1) ≤ c) :
    (B p)^2/P p-C p+2*c^2*P p ≤ Quad p c (1/3) := by
  let d : ℝ := 1/(p+1)
  have h := quad_outer p hp hP
  have ha := B_ge hp hP
  have h₀ := (P_pos hp).le
  have hs : 0 ≤ B p-P p/3 := by linarith only [ha,h₀]
  have hm := mul_nonneg (show 0 ≤ c-d from sub_nonneg.mpr hc) hs
  have he : (Quad p c (1/3) - ((B p)^2/P p-C p+2*c^2*P p)) -
      (Quad p d (1/3) - ((B p)^2/P p-C p+2*d^2*P p)) =
      4*((c-d)*(B p-P p/3)) := by
    unfold Quad
    ring
  change (B p)^2/P p-C p+2*d^2*P p ≤ Quad p d (1/3) at h
  linarith only [h,hm,he]

private lemma log_prod_bound {t : ℝ} (ht : 1/4 ≤ t) (ht' : t ≤ 1/2) :
    -Real.log t + -Real.log (1-t) ≤ 17/10 := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < 1-t := by linarith
  have hh : 0 ≤ (t-1/4)*(3/4-t) := mul_nonneg (by linarith) (by linarith)
  have hprod : (3/16:ℝ) ≤ t*(1-t) := by nlinarith only [hh]
  have hh' : Real.log (3/16:ℝ) ≤ Real.log (t*(1-t)) :=
    Real.log_le_log (by norm_num) hprod
  have e : (16/3:ℝ) ≤ Real.exp (17/10) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 17/10) 6)
    norm_num [Finset.sum_range_succ]
  have hl : Real.log (16/3:ℝ) ≤ 17/10 := Real.log_le_iff_le_exp (by norm_num) |>.2 e
  have hlog : Real.log (16/3:ℝ) = -Real.log (3/16:ℝ) := by
    rw [← Real.log_inv]
    norm_num
  rw [hlog] at hl
  rw [Real.log_mul ht0.ne' ht1.ne'] at hh'
  linarith only [hh',hl]

-- Close to zero use a bound on the depth of the quadratic. On the remaining
-- interval use an upper bound on the weighted mean of the two logarithms.
private lemma quad_pair (p c t : ℝ) (hp : 4 ≤ p) (hP : p ≤ 6) (hc : 1/(p+1) ≤ c)
    (ht : 0 < t) (ht' : t ≤ 1/2) :
    0 ≤ t^(p-4)*Quad p c (-Real.log t) + (1-t)^(p-4)*Quad p c (-Real.log (1-t)) := by
  let X := -Real.log t
  let Y := -Real.log (1-t)
  let A := t^(p-4)
  let D := (1-t)^(p-4)
  have ht1 : 0 < 1-t := by linarith
  have ha : 0 ≤ A := Real.rpow_nonneg ht.le _
  have hb : 0 ≤ D := Real.rpow_nonneg ht1.le _
  have hab : A ≤ D := Real.rpow_le_rpow ht.le (by linarith) (sub_nonneg.mpr hp)
  have hxy : Y ≤ X := neg_le_neg (Real.log_le_log ht (by linarith))
  have hc₀ : 0 ≤ 1/(p+1) := one_div_nonneg.mpr (by linarith)
  have hc' : 0 ≤ c := hc₀.trans hc
  change 0 ≤ A*Quad p c X+D*Quad p c Y
  by_cases he : t ≤ 1/4
  · have hlog := Real.one_sub_inv_le_log_of_pos ht1
    have hinv : (1-t)⁻¹ ≤ (4/3:ℝ) := by
      rw [inv_eq_one_div, div_le_iff₀ ht1]
      linarith
    have hy : Y ≤ 1/3 := by dsimp [Y]; linarith only [hlog,hinv]
    let gamma := (B p)^2/P p-C p+2*c^2*P p
    have hg : 0 ≤ gamma := gamma_nonneg hp
    have hs : -gamma ≤ Quad p c X := by
      have h := quad_square p c X hp
      have he' : (C p+4*c*B p+2*c^2*P p)-(B p+2*c*P p)^2/P p = -gamma := by
        dsimp [gamma]
        field_simp [(P_pos hp).ne']
        ring
      rwa [he'] at h
    have hu : gamma ≤ Quad p c Y :=
      (quad_dominate hp hP hc).trans (quad_anti hp hP hc' hy (by norm_num))
    have h1 := mul_le_mul_of_nonneg_left hs ha
    have h2 := mul_le_mul_of_nonneg_left hu hb
    have h3 := mul_nonneg (sub_nonneg.mpr hab) hg
    linarith only [h1,h2,h3]
  by_cases hpl : p ≤ 5
  · have hz : X+Y ≤ 17/10 := log_prod_bound (by linarith) ht'
    have h1 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy)
    have h2 := mul_le_mul_of_nonneg_left hz (add_nonneg ha hb)
    have hm : A*X+D*Y ≤ (A+D)*(17/20) := by linarith only [h1,h2]
    have hq := (quad_low p hp hpl).trans (quad_c_mono hp hP hc₀ hc (by norm_num : (17/20:ℝ) ≤ 9/10))
    exact quad_weighted hp hP hc' (by norm_num) ha hb hm hq
  · have hmul : A*(1-t) ≤ D*t := by
      have hr := Real.rpow_le_rpow ht.le (by linarith : t ≤ 1-t)
        (show 0 ≤ p-4-1 by linarith)
      have e₁ : A = t^(p-4-1)*t := by
        dsimp [A]
        rw [← Real.rpow_add_one ht.ne']
        congr 1
        ring
      have e₂ : D = (1-t)^(p-4-1)*(1-t) := by
        dsimp [D]
        rw [← Real.rpow_add_one ht1.ne']
        congr 1
        ring
      rw [e₁,e₂]
      nlinarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg ht.le ht1.le)]
    have hent : t*X+(1-t)*Y ≤ 7/10 := by
      have h := Real.strictConvexOn_mul_log.convexOn.2
        (show t ∈ Ici (0:ℝ) from ht.le) (show 1-t ∈ Ici (0:ℝ) from ht1.le)
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
        (show (1/2:ℝ)+(1/2)=1 by norm_num)
      have eq : (1/2:ℝ) • t + (1/2:ℝ) • (1-t) = 1/2 := by
        simp only [smul_eq_mul]; ring
      rw [eq] at h
      simp only [smul_eq_mul] at h
      have hl : Real.log (1/2:ℝ) = -Real.log 2 := by
        simpa [one_div] using (Real.log_inv (2:ℝ))
      rw [hl] at h
      dsimp [X,Y]
      linarith only [h,Real.log_two_lt_d9]
    have h1 := mul_nonneg (sub_nonneg.mpr hmul) (sub_nonneg.mpr hxy)
    have h2 := mul_le_mul_of_nonneg_left hent (add_nonneg ha hb)
    have hm : A*X+D*Y ≤ (A+D)*(7/10) := by linarith only [h1,h2]
    have hq := (quad_high p (by linarith) hP).trans
      (quad_c_mono hp hP hc₀ hc (by norm_num : (7/10:ℝ) ≤ 9/10))
    exact quad_weighted hp hP hc' (by norm_num) ha hb hm hq

private abbrev Coeff := ℝ × ℝ × ℝ

private noncomputable def logPoly (r : ℝ) (v : Coeff) (t : ℝ) :=
  t^r*(v.1 * Real.log t^2+v.2.1*Real.log t+v.2.2)

private def coeff (p : ℝ) (v : Coeff) : ℕ → Coeff
  | 0 => v
  | k+1 =>
    let w := coeff p v k
    let r := p-(k:ℝ)
    (r*w.1, 2*w.1+r*w.2.1, w.2.1+r*w.2.2)

private noncomputable def logJet (p : ℝ) (v : Coeff) (k : ℕ) :=
  logPoly (p-(k:ℝ)) (coeff p v k)

private lemma logJet_zero (p : ℝ) (v : Coeff) : logJet p v 0 = logPoly p v := by
  simp [logJet,coeff]

private lemma logJet_deriv (p : ℝ) (v : Coeff) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logJet p v k) (logJet p v (k+1) t) t := by
  unfold logJet logPoly
  simpa [coeff,Nat.cast_succ,sub_add_eq_sub_sub] using
    PowerSumRealEndpoint.deriv_log_polynomial (p-(k:ℝ)) (coeff p v k).1
      (coeff p v k).2.1 (coeff p v k).2.2 t ht

private lemma logPoly_integral (p : ℝ) (hp : 0 < p) (v : Coeff) :
    (∫ t in (0:ℝ)..1, logPoly p v t) =
      v.2.2/(p+1)-v.2.1/(p+1)^2+2*v.1/(p+1)^3 := by
  let q := p+1
  have hq : 0 < q := by dsimp [q]; linarith
  let a := v.1/q
  let b := v.2.1/q-2*v.1/q^2
  let d := v.2.2/q-v.2.1/q^2+2*v.1/q^3
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (logPoly q (a,b,d)) (logPoly p v t) t := by
    have e₀ : q-1 = p := by dsimp [q]; ring
    have e₁ : q*a = v.1 := by dsimp [a]; field_simp
    have e₂ : 2*a+q*b = v.2.1 := by dsimp [a,b]; field_simp; ring
    have e₃ : b+q*d = v.2.2 := by dsimp [b,d]; field_simp; ring
    unfold logPoly
    simpa [e₀,e₁,e₂,e₃] using
      PowerSumRealEndpoint.deriv_log_polynomial q a b d t ht
  have hi := PowerSumRealEndpoint.intervalIntegrable_log_polynomial p v.1 v.2.1 v.2.2
    (by linarith)
  have hcont := (PowerSumRealEndpoint.continuousOn_log_polynomial q a b d hq).mono
    (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun _ h => h.1)
  have he := integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont (fun _ h => hd _ h.1) hi
  change (∫ t in (0:ℝ)..1, logPoly p v t) =
    logPoly q (a,b,d) 1 - logPoly q (a,b,d) 0 at he
  rw [he]
  simp [logPoly, Real.zero_rpow hq.ne',d,q]

-- Reflect the second half of the integral and pair the fourth derivatives.
private lemma symKernel_nonneg (N : ℕ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 1)
    (hs : ∀ t ∈ Ioc (0:ℝ) (1/2), 0 ≤ f t+f (1-t)) :
    0 ≤ ∫ t in (0:ℝ)..1,
      (Int.fract ((N:ℝ)*t))^2*(1-Int.fract ((N:ℝ)*t))^2/(N:ℝ)^4 * f t := by
  let K : ℝ → ℝ := fun t =>
    (Int.fract ((N:ℝ)*t))^2*(1-Int.fract ((N:ℝ)*t))^2/(N:ℝ)^4
  let g := fun t => K t * f t
  change 0 ≤ ∫ t in (0:ℝ)..1, g t
  have hK : Continuous K := PowerSumFourPeano.continuous_kernel N
  have hi : IntervalIntegrable g volume 0 1 := hf.continuousOn_mul hK.continuousOn
  have hh : (1/2:ℝ) ∈ uIcc (0:ℝ) 1 := by norm_num
  have h₀ := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hh)
  have h₁ := hi.mono_set (uIcc_subset_uIcc hh right_mem_uIcc)
  have href : (∫ t in (0:ℝ)..(1/2), g (1-t)) = ∫ t in (1/2:ℝ)..1, g t := by
    convert integral_comp_sub_left g (a:=0) (b:=1/2) 1 using 1 <;> norm_num
  have hr : IntervalIntegrable (fun t => g (1-t)) volume 0 (1/2) := by
    convert (h₁.comp_sub_left 1).symm using 1 <;> norm_num
  rw [← integral_add_adjacent_intervals h₀ h₁, ← href, ← intervalIntegral.integral_add h₀ hr]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  change 0 ≤ K t * f t + K (1-t) * f (1-t)
  have hkr : K (1-t) = K t := PowerSumFourPeano.kernel_reflect N t
  rw [hkr,← mul_add]
  rcases ht.1.eq_or_lt with h | h
  · simp [← h,K]
  exact mul_nonneg (PowerSumFourPeano.kernel_nonneg N t) (hs t ⟨h,ht.2⟩)

private lemma trap_logPoly_le (N : ℕ) (hN : 0 < N) (p : ℝ) (hp : 3 < p) (v : Coeff)
    (hs : ∀ t ∈ Ioc (0:ℝ) (1/2), 0 ≤ logJet p v 4 t + logJet p v 4 (1-t)) :
    (N:ℝ)*trapezoidal_integral (logPoly p v) N 0 1 ≤
      N*(v.2.2/(p+1)-v.2.1/(p+1)^2+2*v.1/(p+1)^3)+
        (v.2.1+p*v.2.2)/(12*N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hc (k : ℕ) (hk : k ≤ 3) : ContinuousOn (logJet p v k) (Icc 0 1) := by
    have hk' : (k:ℝ) ≤ 3 := by exact_mod_cast hk
    exact (PowerSumRealEndpoint.continuousOn_log_polynomial _ _ _ _ (by linarith)).mono
      (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun _ h => h.1)
  have hI : IntervalIntegrable (logJet p v 4) volume 0 1 :=
    PowerSumRealEndpoint.intervalIntegrable_log_polynomial _ _ _ _
      (by push_cast; linarith)
  have he := TrapezoidFourth.composite_error N hN
    (logJet p v 0) (logJet p v 1) (logJet p v 2) (logJet p v 3) (logJet p v 4)
    (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide)) (hc 3 (by decide))
    (fun _ h => logJet_deriv p v 0 h.1) (fun _ h => logJet_deriv p v 1 h.1)
    (fun _ h => logJet_deriv p v 2 h.1) (fun _ h => logJet_deriv p v 3 h.1) hI
  have g0 : logJet p v 1 0 = 0 := by
    simp [logJet, logPoly, Real.zero_rpow (show p-(1:ℝ) ≠ 0 by linarith)]
  have g1 : logJet p v 1 1 = v.2.1+p*v.2.2 := by
    simp [logJet, logPoly,coeff]
  rw [logJet_zero, g0, g1,sub_zero,trapezoidal_error,logPoly_integral p (by linarith)] at he
  have hw := symKernel_nonneg N (logJet p v 4) hI hs
  have hle : trapezoidal_integral (logPoly p v) N 0 1 ≤
      (v.2.2/(p+1)-v.2.1/(p+1)^2+2*v.1/(p+1)^3) +
        (v.2.1+p*v.2.2)/(12*(N:ℝ)^2) := by linarith only [he,hw]
  have hh := mul_le_mul_of_nonneg_left hle hN'.le
  refine hh.trans_eq ?_
  field_simp [hN'.ne']
  <;> ring

-- Compare the moment estimates with the leading trapezoid corrections.
private lemma base_bounds (p N : ℝ) (hp : 4 ≤ p) (hP : p ≤ 6) (hN : 7 ≤ N) :
    let a := N/(p+1)
    let b := a/(p+1)-1/(12*N)
    let A := a+p/(12*N)
    let D := A-1/(4*A)
    0 < D ∧ 1/(p+1) ≤ b/D ∧ D*(2*a/(p+1)^2) ≤ 2*b^2 := by
  dsimp only
  let a := N/(p+1)
  let b := a/(p+1)-1/(12*N)
  let A := a+p/(12*N)
  let D := A-1/(4*A)
  change 0 < D ∧ 1/(p+1) ≤ b/D ∧ D*(2*a/(p+1)^2) ≤ 2*b^2
  have hp' : 0 < p+1 := by linarith
  have hn : 0 < N := by linarith
  have ha : 1 ≤ a := (le_div_iff₀ hp').2 (by linarith)
  have hA : 1 ≤ A := ha.trans (le_add_of_nonneg_right (by positivity))
  have hA' : 0 < A := by linarith
  have hAi : 1/(4*A) ≤ 1/4 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hD : 0 < D := by dsimp only [D]; linarith only [hA,hAi]
  let u := (p+1)/(12*N^2)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hN2 : 49 ≤ N^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hN) (show 0 ≤ N+7 by linarith)]
  have hu' : u ≤ 1/84 := (div_le_iff₀ (by positivity)).2 (by linarith only [hN2,hP])
  have hpu : 0 < 1+p*u := by positivity
  have hAeq : A = a*(1+p*u) := by
    dsimp only [A,a,u]
    field_simp [hn.ne',hp'.ne']
    <;> ring
  have e₁ : (p+1)*b-D =
      a*u*(p+2-p*(2*p+1)*u)/(1+p*u) := by
    dsimp only [b,D]
    rw [hAeq]
    dsimp only [a,u]
    field_simp [hn.ne',hp'.ne',show 12*N^2+p*(p+1) ≠ 0 by positivity]
    <;> ring
  have e₂ : 2*b^2-D*(2*a/(p+1)^2) =
      2*a^2/(p+1)^2 * u * (1+(1-2*p^2)*u+p*(p+1)^2*u^2)/(1+p*u) := by
    dsimp only [b,D]
    rw [hAeq]
    dsimp only [a,u]
    field_simp [hn.ne',hp'.ne',show 12*N^2+p*(p+1) ≠ 0 by positivity]
    <;> ring
  have hp2 : p^2 ≤ 36 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hP) (show 0 ≤ 6+p by linarith)]
  have hpq : p*(2*p+1) ≤ 78 := by linarith only [hp2,hP]
  have hbn : 0 ≤ p+2-p*(2*p+1)*u := by
    linarith only [hp, mul_le_mul_of_nonneg_right hpq hu, hu']
  have hcn : 0 ≤ 1+(1-2*p^2)*u+p*(p+1)^2*u^2 := by
    have hout := mul_le_mul_of_nonneg_right (show 2*p^2-1 ≤ 71 by linarith only [hp2]) hu
    have htail : 0 ≤ p*(p+1)^2*u^2 := by positivity
    linarith only [hout,htail,hu']
  refine ⟨hD, ?_, ?_⟩
  · apply (le_div_iff₀ hD).2
    have h := (div_le_iff₀ hp').2 (show D ≤ b*(p+1) from by
      apply sub_nonneg.mp
      rw [mul_comm b,e₁]
      positivity)
    simpa only [one_div,mul_comm (p+1)⁻¹ D,div_eq_mul_inv,one_mul] using h
  · apply sub_nonneg.mp
    rw [e₂]
    positivity

private lemma grid_logPoly (n : ℕ) (p : ℝ) (hp : 0 < p) (v : Coeff) :
    let w := fun k : ℕ => Real.exp (p*(Real.log k-Real.log ((n:ℝ)+1)))
    let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
    ((n:ℝ)+1)*trapezoidal_integral (logPoly p v) (n+1) 0 1 =
      v.1*(∑ k ∈ Icc 1 n,w k*g k^2) - v.2.1*(∑ k ∈ Icc 1 n,w k*g k) +
        v.2.2*((∑ k ∈ Icc 1 n,w k)+1/2) := by
  let w := fun k : ℕ => Real.exp (p*(Real.log k-Real.log ((n:ℝ)+1)))
  let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
  let N := (n:ℝ)+1
  change N*trapezoidal_integral (logPoly p v) (n+1) 0 1 =
    v.1*(∑ k ∈ Icc 1 n,w k*g k^2) - v.2.1*(∑ k ∈ Icc 1 n,w k*g k) +
      v.2.2*((∑ k ∈ Icc 1 n,w k)+1/2)
  have hN : 0 < N := by dsimp [N]; positivity
  have hf0 : logPoly p v 0 = 0 := by simp [logPoly,Real.zero_rpow hp.ne']
  rw [PowerSumDenominator.trapezoid_half_endpoint _ _ (by omega) hf0,
    sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  push_cast
  change N*(((∑ k ∈ Icc 1 n, (if k=n+1 then (1/2:ℝ) else 1)*
    logPoly p v ((k:ℝ)/N))+(if n=n then (1/2:ℝ) else 1)*logPoly p v (N/N))/N) = _
  rw [div_self hN.ne']
  simp only [if_pos rfl, ite_true, logPoly, Real.log_one, Real.one_rpow, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add, one_mul, mul_div_cancel₀ _ hN.ne']
  have e : (∑ k ∈ Icc 1 n, (if k=n+1 then (1/2:ℝ) else 1)*
      (((k:ℝ)/N)^p*(v.1*Real.log ((k:ℝ)/N)^2+v.2.1*Real.log ((k:ℝ)/N)+v.2.2))) =
      ∑ k ∈ Icc 1 n, (v.1*(w k*g k^2)-v.2.1*(w k*g k)+v.2.2*w k) := by
    apply sum_congr rfl
    intro k hk
    have hkn : k ≠ n+1 := by have := (mem_Icc.mp hk).2; omega
    simp only [if_neg hkn,one_mul]
    have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by have := (mem_Icc.mp hk).1; omega)
    have hlog : Real.log ((k:ℝ)/N) = -g k := by
      rw [Real.log_div hk0.ne' hN.ne']
      dsimp [g,N]
      ring
    have hw : ((k:ℝ)/N)^p = w k := by
      rw [Real.rpow_def_of_pos (div_pos hk0 hN), Real.log_div hk0.ne' hN.ne']
      dsimp [w,N]
      congr 1
      ring
    rw [hlog,hw]
    ring
  rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [←Finset.mul_sum]
  ring

private lemma jet4_power (p t : ℝ) :
    logJet p (0,0,1) 4 t = t^(p-4)*P p := by
  norm_num [logJet, logPoly, coeff, P]
  left
  ring

private lemma jet4_quad (p c t : ℝ) :
    logJet p (1,4*c,2*c^2) 4 t = t^(p-4)*Quad p c (-Real.log t) := by
  norm_num [logJet, logPoly, coeff, Quad, P, B, C]
  left
  ring

-- Use the tangent with slope parameter c, then complete the square.
lemma bounded (n : ℕ) (hn : 6 ≤ n) (p : ℝ) (hp : 4 ≤ p) (hP : p ≤ 6) :
    let w := fun k : ℕ => Real.exp (p*(Real.log k-Real.log ((n:ℝ)+1)))
    let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
    let S := ∑ k ∈ Icc 1 n, w k
    0 ≤ (1+2*S)*(∑ k ∈ Icc 1 n,w k*g k)^2 -
      S*(1+S)*(∑ k ∈ Icc 1 n,w k*g k^2) := by
  let w := fun k : ℕ => Real.exp (p*(Real.log k-Real.log ((n:ℝ)+1)))
  let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
  let S := ∑ k ∈ Icc 1 n, w k
  let T := ∑ k ∈ Icc 1 n,w k*g k
  let U := ∑ k ∈ Icc 1 n,w k*g k^2
  change 0 ≤ (1+2*S)*T^2-S*(1+S)*U
  let N := (n:ℝ)+1
  let a := N/(p+1)
  let b := a/(p+1)-1/(12*N)
  let A := a+p/(12*N)
  let D := A-1/(4*A)
  let c := b/D
  let Aq := S+1/2
  have hN : 7 ≤ N := by dsimp [N]; exact_mod_cast (show 7 ≤ n+1 by omega)
  have hN' : 0 < N := by linarith
  have hp0 : 0 < p := by linarith
  have hq : 0 < p+1 := by linarith
  have hS : 0 < S := PowerSumTail.gap_sum_pos n (by omega) p
  have hAq : 0 < Aq := by dsimp only [Aq]; linarith
  obtain ⟨hD,hc,hbase⟩ := base_bounds p N hp hP hN
  change 0 < D at hD
  change 1/(p+1) ≤ c at hc
  change D*(2*a/(p+1)^2) ≤ 2*b^2 at hbase
  have hp_pair : ∀ t ∈ Ioc (0:ℝ) (1/2), 0 ≤ logJet p (0,0,1) 4 t + logJet p (0,0,1) 4 (1-t) := by
    intro t ht
    rw [jet4_power,jet4_power]
    have ht₀ : 0 ≤ t := ht.1.le
    have ht₁ : 0 ≤ 1-t := by linarith [ht.2]
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg ht₀ _) (P_pos hp).le)
      (mul_nonneg (Real.rpow_nonneg ht₁ _) (P_pos hp).le)
  have hAp := trap_logPoly_le (n+1) (by omega) p (by linarith) (0,0,1) hp_pair
  have ge := grid_logPoly n p hp0 (0,0,1)
  change N*trapezoidal_integral (logPoly p (0,0,1)) (n+1) 0 1 = 0*U-0*T+1*Aq at ge
  rw [show (0:ℝ)*U-0*T+1*Aq = Aq by ring] at ge
  have hAp' : N*trapezoidal_integral (logPoly p (0,0,1)) (n+1) 0 1 ≤ A := by
    simpa [A,a,N,Nat.cast_add,div_eq_mul_inv] using hAp
  have hAqA : Aq ≤ A := ge ▸ hAp'
  have hA : 0 < A := hAq.trans_le hAqA
  have hpair : ∀ t ∈ Ioc (0:ℝ) (1/2),
      0 ≤ logJet p (1,4*c,2*c^2) 4 t+logJet p (1,4*c,2*c^2) 4 (1-t) := by
    intro t ht
    rw [jet4_quad,jet4_quad]
    exact quad_pair p c t hp hP hc ht.1 ht.2
  have hcomb := trap_logPoly_le (n+1) (by omega) p (by linarith) (1,4*c,2*c^2) hpair
  have gec := grid_logPoly n p hp0 (1,4*c,2*c^2)
  change N*trapezoidal_integral (logPoly p (1,4*c,2*c^2)) (n+1) 0 1 =
    1*U-(4*c)*T+(2*c^2)*Aq at gec
  have hce : U-4*c*T+2*c^2*Aq ≤ (2*a/(p+1)^2)-4*c*b+2*c^2*A := by
    have he' : N*trapezoidal_integral (logPoly p (1,4*c,2*c^2)) (n+1) 0 1 ≤
      N*((2*c^2)/(p+1)-4*c/(p+1)^2+2/(p+1)^3)+(4*c+p*(2*c^2))/(12*N) := by
      simpa only [Nat.cast_add,Nat.cast_one,Prod.fst,Prod.snd,mul_one] using hcomb
    rw [gec] at he'
    simp only [one_mul] at he'
    convert he' using 1
    dsimp only [a,b,A]
    field_simp [hN'.ne',hq.ne']
    <;> ring
  have hrest : 2*a/(p+1)^2-4*c*b+2*c^2*A ≤ c^2/(2*A) := by
    have h := (le_div_iff₀ hD).2 (show (2*a/(p+1)^2)*D ≤ 2*b^2 by linarith only [hbase])
    have he : 2*a/(p+1)^2-4*c*b+2*c^2*A-c^2/(2*A) =
        2*a/(p+1)^2-2*b^2/D := by
      have hDA : D = A-1/(4*A) := rfl
      have hcb : c*D=b := by dsimp only [c]; exact div_mul_cancel₀ _ hD.ne'
      have e₁ : 2*c^2*A-c^2/(2*A) = 2*c^2*D := by
        rw [hDA]
        field_simp [hA.ne'] <;> ring
      have e₂ : 2*b^2/D = 2*c*b := by
        dsimp only [c]
        field_simp [hD.ne'] <;> ring
      have hprod := congrArg (fun x : ℝ => c*x) hcb
      change c*(c*D)=c*b at hprod
      linarith only [e₁,e₂,hprod]
    linarith only [he,h]
  have hi : c^2/(2*A) ≤ c^2/(2*Aq) :=
    div_le_div_of_nonneg_left (sq_nonneg c) (by positivity) (by linarith)
  have hU : U ≤ 4*c*T-2*c^2*(Aq-1/(4*Aq)) := by
    have h := hce.trans (hrest.trans hi)
    have he : 2*c^2*(Aq-1/(4*Aq)) = 2*c^2*Aq-c^2/(2*Aq) := by
      field_simp [hAq.ne'] <;> ring
    rw [he]
    linarith only [h]
  have hDq : 0 ≤ Aq-1/(4*Aq) := by
    have hde : Aq-1/(4*Aq) = S*(1+S)/Aq := by
      field_simp [hAq.ne']
      dsimp only [Aq]
      ring
    rw [hde]
    positivity
  have hm := mul_le_mul_of_nonneg_left hU hDq
  have hs := sq_nonneg (T-c*(Aq-1/(4*Aq)))
  have hfin : (Aq-1/(4*Aq))*U ≤ 2*T^2 := by linarith only [hm,hs]
  have hm' := mul_le_mul_of_nonneg_left hfin hAq.le
  have he : Aq*(Aq-1/(4*Aq)) = S*(1+S) := by
    field_simp [hAq.ne']
    dsimp only [Aq]
    ring
  rw [← mul_assoc,he] at hm'
  dsimp only [Aq] at hm'
  linarith only [hm']

end GapFour

open Finset Set Filter MeasureTheory intervalIntegral
open scoped Topology
open PowerSumUpperRegions

namespace GapFourLarge

/- For p ≥ 6, prove that the trapezoid sum of t^p log(t)^2 increases with
   grid size. The variance-to-trapezoid comparison is from fedja
   (https://mathoverflow.net/a/380326), as formalized in the reduction. -/

private lemma cut_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^4) (4*(max x 0)^3) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le]
    simp only [zero_pow (by decide : 3 ≠ 0),mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [max_eq_right hy.le]
  · simp only [max_self,zero_pow (by decide : 3 ≠ 0),mul_zero]
    apply hasDerivWithinAt_univ.mp
    rw [← Set.Iic_union_Ici (a:=(0:ℝ))]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro t ht
        simp [max_eq_right (show t ≤ 0 from ht)]
      · norm_num
    · have hh : HasDerivAt (fun t : ℝ => t^4) 0 0 := by
        change HasDerivAt (id ^ 4) 0 (0:ℝ)
        apply ((hasDerivAt_id (0:ℝ)).pow 4).congr_deriv
        norm_num
      apply hh.hasDerivWithinAt.congr
      · intro t ht
        simp [max_eq_left (show 0 ≤ t from ht)]
      · norm_num
  · rw [max_eq_left h.le]
    have hh := (hasDerivAt_id x).pow 4
    apply (hh.congr_deriv (by simp)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp [max_eq_left hy.le]

-- The derivative of the grid sum for the quartic hinge is a finite power sum.
private lemma hinge_identity (m : ℕ) (z : ℝ) :
    ∑ j ∈ range (m+1), (j:ℝ)^2*(z-j)^3*(3*z-7*j) =
      let u := z-(m:ℝ)
      (m:ℝ)*(m+1)/6*((m:ℝ)*(6*u^2*(1-u)^2-1)+3*u^4-6*u^2+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    dsimp only
    push_cast
    ring

private lemma hinge_poly_nonpos (m : ℕ) (z : ℝ) (h₀ : (m:ℝ) ≤ z) (h₁ : z ≤ (m:ℝ)+1) :
    ∑ j ∈ range (m+1), (j:ℝ)^2*(z-j)^3*(3*z-7*j) ≤ 0 := by
  rw [hinge_identity]
  dsimp only
  by_cases hm : m = 0
  · simp [hm]
  let u := z-(m:ℝ)
  change (m:ℝ)*(m+1)/6*((m:ℝ)*(6*u^2*(1-u)^2-1)+3*u^4-6*u^2+1) ≤ 0
  have hu : 0 ≤ u := sub_nonneg.mpr h₀
  have hu' : u ≤ 1 := by dsimp [u]; linarith
  have hq : 0 ≤ u*(1-u) := by positivity
  have hq' : u*(1-u) ≤ 1/4 := by nlinarith only [sq_nonneg (u-1/2)]
  have he : 6*u^2*(1-u)^2-1 ≤ 0 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ 1/4+u*(1-u) by linarith)]
  have hf : 3*u^3*(3*u-4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hm' : 0 ≤ (m:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ m by omega))
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have hid : (m:ℝ)*(6*u^2*(1-u)^2-1)+3*u^4-6*u^2+1 =
      ((m:ℝ)-1)*(6*u^2*(1-u)^2-1)+3*u^3*(3*u-4) := by ring
  rw [hid]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hm' he) hf

private noncomputable def hingeStep (a : ℝ) (M : ℕ) (h : ℝ) :=
  ∑ j ∈ range (M+1), h^3*(j:ℝ)^2*(max (a-(j:ℝ)*h) 0)^4

private lemma hingeStep_deriv (a h : ℝ) (M : ℕ) :
    HasDerivAt (hingeStep a M)
      (∑ j ∈ range (M+1), h^2*(j:ℝ)^2*(max (a-(j:ℝ)*h) 0)^3*
        (3*max (a-(j:ℝ)*h) 0-4*(j:ℝ)*h)) h := by
  unfold hingeStep
  apply HasDerivAt.fun_sum
  intro j hj
  have ha := (hasDerivAt_const h a).sub ((hasDerivAt_id h).const_mul (j:ℝ))
  have hcut := (cut_deriv (a-(j:ℝ)*h)).comp h ha
  have hh := (((hasDerivAt_id h).pow 3).mul_const ((j:ℝ)^2)).mul hcut
  exact hh.congr_deriv (by simp only [Pi.pow_apply, Function.comp_apply, Pi.sub_apply,id_eq,zero_sub]; ring)

private lemma hingeStep_antitone {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) {M : ℕ} (hM : 0 < M) :
    AntitoneOn (hingeStep a M) (Ici (1/(M:ℝ))) := by
  have hmpos : (0:ℝ) < M := by exact_mod_cast hM
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact (continuous_iff_continuousAt.mpr (fun h => (hingeStep_deriv a h M).continuousAt)).continuousOn
  · intro h _
    exact (hingeStep_deriv a h M).differentiableAt.differentiableWithinAt
  · intro h hh
    rw [(hingeStep_deriv a h M).deriv]
    have hmh : 1/(M:ℝ) ≤ h := interior_subset hh
    have hp : 0 < h := (one_div_pos.mpr hmpos).trans_le hmh
    let z := a/h
    let m := ⌊z⌋₊
    have hz : 0 ≤ z := div_nonneg ha hp.le
    have hlow : (m:ℝ) ≤ z := Nat.floor_le hz
    have hhigh : z < (m:ℝ)+1 := Nat.lt_floor_add_one z
    have hzM : z ≤ (M:ℝ) := by
      have h₀ := (div_le_iff₀ hmpos).mp hmh
      apply (div_le_iff₀ hp).2
      linarith
    have hmM : m ≤ M := by exact_mod_cast (hlow.trans hzM)
    let f := fun j : ℕ => h^2*(j:ℝ)^2*(max (a-(j:ℝ)*h) 0)^3*
        (3*max (a-(j:ℝ)*h) 0-4*(j:ℝ)*h)
    have hsubset : range (m+1) ⊆ range (M+1) := range_mono (by omega)
    have he : ∑ j ∈ range (m+1), f j = ∑ j ∈ range (M+1), f j := by
      apply sum_subset hsubset
      intro j hj hj'
      have hjm : (m:ℝ)+1 ≤ j := by
        have : m+1 ≤ j := not_lt.mp (fun hlt => hj' (mem_range.mpr hlt))
        exact_mod_cast this
      have hle : z ≤ j := hhigh.le.trans hjm
      have hle' : a ≤ (j:ℝ)*h := (div_le_iff₀ hp).1 hle
      simp [f,max_eq_right (sub_nonpos.mpr hle')]
    change ∑ j ∈ range (M+1), f j ≤ 0
    rw [←he]
    have heq : ∑ j ∈ range (m+1), f j =
        h^6*(∑ j ∈ range (m+1), (j:ℝ)^2*(z-j)^3*(3*z-7*j)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hjm : (j:ℝ) ≤ m := by exact_mod_cast (show j ≤ m from by simpa using mem_range.mp hj)
      have hle' : (j:ℝ)*h ≤ a := (le_div_iff₀ hp).1 (hjm.trans hlow)
      simp only [f,max_eq_left (sub_nonneg.mpr hle')]
      dsimp [z]
      field_simp [hp.ne']
      <;> ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hinge_poly_nonpos m z hlow hhigh.le)

private noncomputable def grid (N : ℕ) (f : ℝ → ℝ) :=
  (∑ j ∈ Finset.Icc 1 (N-1), f (1-(j:ℝ)/N))/(N:ℝ)

private noncomputable def hinge (s t : ℝ) := (1-t)^2*(max (t-s) 0)^4

private lemma grid_hinge_eq {s : ℝ} (hs : 0 ≤ s) {N M : ℕ}
    (hN : 0 < N) (hNM : N ≤ M) :
    grid N (hinge s) = hingeStep (1-s) M (1/(N:ℝ)) := by
  let h := 1/(N:ℝ)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hsub : Finset.Icc 1 (N-1) ⊆ range (M+1) := by
    intro j hj
    have := (Finset.mem_Icc.mp hj).2
    exact mem_range.mpr (by omega)
  unfold grid hingeStep
  change (∑ j ∈ Finset.Icc 1 (N-1), hinge s (1-(j:ℝ)/N))/(N:ℝ) =
    ∑ j ∈ range (M+1), h^3*(j:ℝ)^2*(max (1-s-(j:ℝ)*h) 0)^4
  have hz : ∑ j ∈ Finset.Icc 1 (N-1), h^3*(j:ℝ)^2*(max (1-s-(j:ℝ)*h) 0)^4 =
      ∑ j ∈ range (M+1), h^3*(j:ℝ)^2*(max (1-s-(j:ℝ)*h) 0)^4 := by
    apply sum_subset hsub
    intro j hj hnot
    by_cases hj0 : j=0
    · simp [hj0]
    · have hb : N ≤ j := by
        by_contra hh
        apply hnot
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      have hj' : (N:ℝ) ≤ j := by exact_mod_cast hb
      have hh : 1 ≤ (j:ℝ)*h := by
        dsimp [h]
        rw [mul_one_div,le_div_iff₀ hn]
        simpa
      simp [max_eq_right (show 1-s-(j:ℝ)*h ≤ 0 by linarith)]
  rw [←hz,Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  have et : 1-(j:ℝ)/N-s = 1-s-(j:ℝ)*h := by dsimp [h]; ring
  unfold hinge
  rw [et]
  dsimp [h]
  ring

private lemma hinge_grid_mono {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : grid N (hinge s) ≤ grid M (hinge s) := by
  have hM := hN.trans_le hNM
  have hle : 1/(M:ℝ) ≤ 1/(N:ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hN) (by exact_mod_cast hNM)
  rw [grid_hinge_eq hs.1 hN hNM,grid_hinge_eq hs.1 hM le_rfl]
  exact hingeStep_antitone (sub_nonneg.mpr hs.2) (by linarith [hs.1]) hM (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hle) hle

private lemma grid_node {N j : ℕ} (hj : j ∈ Finset.Icc 1 (N-1)) :
    1-(j:ℝ)/N ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hj₀,hj₁⟩ := Finset.mem_Icc.mp hj
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hjN : (j:ℝ) < N := by exact_mod_cast (show j < N by omega)
  have hpos : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  exact ⟨sub_pos.mpr ((div_lt_one hN).2 hjN), by linarith [div_pos hpos hN]⟩

private lemma grid_congr {N : ℕ} {f g : ℝ → ℝ} (h : ∀ t ∈ Ioo (0:ℝ) 1, f t = g t) :
    grid N f = grid N g := by
  unfold grid
  congr 1
  exact sum_congr rfl (fun j hj => h _ (grid_node hj))

private lemma grid_mul (N : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    grid N (fun t => c*f t) = c*grid N f := by
  rw [grid,grid,←mul_sum]
  ring

private lemma grid_integral (N : ℕ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, IntervalIntegrable (fun s => f s t) volume 0 1) :
    grid N (fun t => ∫ s in (0:ℝ)..1, f s t) =
      ∫ s in (0:ℝ)..1, grid N (f s) := by
  unfold grid
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum]
  intro j hj
  exact hf _ (grid_node hj)

private lemma grid_mix_mono (N M : ℕ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, IntervalIntegrable (fun s => f s t) volume 0 1)
    (hm : ∀ s ∈ Ioo (0:ℝ) 1, grid N (f s) ≤ grid M (f s)) :
    grid N (fun t => ∫ s in (0:ℝ)..1, f s t) ≤
      grid M (fun t => ∫ s in (0:ℝ)..1, f s t) := by
  rw [grid_integral _ _ hf, grid_integral _ _ hf]
  have hi (K : ℕ) : IntervalIntegrable (fun s => grid K (f s)) volume 0 1 := by
    unfold grid
    simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum (Finset.Icc 1 (K-1))
        (f:=fun j s => f s (1-(j:ℝ)/K)) (fun j hj => hf _ (grid_node hj))).div_const (K:ℝ)
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hi N) (hi M) hm

-- Taylor remainder with all four lower derivatives and the value zero at 0.
-- The derivative of G telescopes to the fourth-power kernel times F 5.
private lemma taylor_hinge (F : ℕ → ℝ → ℝ)
    (hc : ∀ k ≤ 5, ContinuousOn (F k) (Icc (0:ℝ) 1))
    (hd : ∀ k < 5, ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (F k) (F (k+1) s) s)
    (hz : ∀ k < 5, F k 0 = 0) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    (1-t)^2*F 0 t = ∫ s in (0:ℝ)..1, (F 5 s/24)*hinge s t := by
  let G := fun s => F 0 s+(t-s)*F 1 s+(t-s)^2/2*F 2 s+(t-s)^3/6*F 3 s+(t-s)^4/24*F 4 s
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 1 := fun _ hx => ⟨hx.1,hx.2.trans ht.2.le⟩
  have hc' (k : ℕ) (hk : k ≤ 5) : ContinuousOn (F k) (Icc (0:ℝ) t) := (hc k hk).mono hsub
  have hg : ContinuousOn G (Icc 0 t) :=
    ((((hc' 0 (by decide)).add ((by fun_prop : Continuous (fun s : ℝ => t-s)).continuousOn.mul (hc' 1 (by decide)))).add
      ((by fun_prop : Continuous (fun s : ℝ => (t-s)^2/2)).continuousOn.mul (hc' 2 (by decide)))).add
      ((by fun_prop : Continuous (fun s : ℝ => (t-s)^3/6)).continuousOn.mul (hc' 3 (by decide)))).add
      ((by fun_prop : Continuous (fun s : ℝ => (t-s)^4/24)).continuousOn.mul (hc' 4 (by decide)))
  have hG (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) : HasDerivAt G ((t-s)^4/24*F 5 s) s := by
    have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans ht.2⟩
    have hL := (hasDerivAt_const s t).sub (hasDerivAt_id s)
    have hh := ((((hd 0 (by decide) s hs').add (hL.mul (hd 1 (by decide) s hs'))).add
      (((hL.pow 2).div_const 2).mul (hd 2 (by decide) s hs'))).add
      (((hL.pow 3).div_const 6).mul (hd 3 (by decide) s hs'))).add
      (((hL.pow 4).div_const 24).mul (hd 4 (by decide) s hs'))
    refine hh.congr_deriv ?_
    simp only [Pi.sub_apply,Pi.pow_apply,id_eq,zero_sub, Nat.reduceAdd, Nat.reduceSub,Nat.cast_ofNat]
    ring
  have hi : IntervalIntegrable (fun s => (t-s)^4/24*F 5 s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1.le]
    exact (by fun_prop : Continuous (fun s : ℝ => (t-s)^4/24)).continuousOn.mul (hc' 5 le_rfl)
  have e := integral_eq_sub_of_hasDerivAt_of_le ht.1.le hg hG hi
  have g0 : G 0 = 0 := by simp [G,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide),hz 3 (by decide),hz 4 (by decide)]
  have gt : G t = F 0 t := by simp [G]
  rw [g0,gt,sub_zero] at e
  have hi' : IntervalIntegrable (fun s => F 5 s/24*hinge s t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact ((hc 5 le_rfl).div_const 24).mul (by unfold hinge; fun_prop)
  have cut := (show t ∈ uIcc (0:ℝ) 1 from mem_uIcc_of_le ht.1.le ht.2.le)
  have h₁ := hi'.mono_set (uIcc_subset_uIcc left_mem_uIcc cut)
  have h₂ := hi'.mono_set (uIcc_subset_uIcc cut right_mem_uIcc)
  rw [← integral_add_adjacent_intervals h₁ h₂]
  have e₁ : (∫ s in (0:ℝ)..t, F 5 s/24*hinge s t) =
      (1-t)^2*(∫ s in (0:ℝ)..t, (t-s)^4/24*F 5 s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.1.le] at hs
    dsimp only [hinge]
    rw [max_eq_left (sub_nonneg.mpr hs.2)]
    ring
  have e₂ : (∫ s in t..(1:ℝ), F 5 s/24*hinge s t) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=t) (b:=(1:ℝ))]
    apply integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.2.le] at hs
    simp [hinge,max_eq_right (sub_nonpos.mpr hs.1)]
  rw [e₁,e₂,e,add_zero]

-- Express derivatives in powers of a / (a + b*t) to keep their signs visible.
private def atomCoeff (p : ℝ) (k j : ℕ) : ℝ :=
  ((j+1).factorial:ℝ)*(k.choose j:ℝ)*∏ i ∈ range (k-j), (p-((i+j+2:ℕ):ℝ))

private noncomputable def atomJet (p a b : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range (k+1), atomCoeff p k j *
    (t^(p-(k:ℝ))/(a+b*t)^2*(a/(a+b*t))^j)

private lemma atomJet_zero (p a b t : ℝ) : atomJet p a b 0 t = t^p/(a+b*t)^2 := by
  simp [atomJet,atomCoeff]

private lemma atom_basis_deriv (r a b t : ℝ) (j : ℕ) (ht : 0 < t) (ha : 0 < a+b*t) :
    HasDerivAt (fun x => x^r/(a+b*x)^2*(a/(a+b*x))^j)
      (t^(r-1)/(a+b*t)^2*((a/(a+b*t))^j*(r-2-(j:ℝ))+((j:ℝ)+2)*(a/(a+b*t))^(j+1))) t := by
  have hd : HasDerivAt (fun x => a+b*x) b t := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul b).const_add a
  have hpow := Real.hasDerivAt_rpow_const (p:=r) (Or.inl ht.ne')
  have he : t^r = t^(r-1)*t := by
    rw [←Real.rpow_add_one ht.ne']
    congr 1
    ring
  have hbase : HasDerivAt (fun x => x^r/(a+b*x)^2)
      (t^(r-1)/(a+b*t)^2*(r-2+2*(a/(a+b*t)))) t := by
    apply (hpow.div (hd.pow 2) (pow_ne_zero _ ha.ne')).congr_deriv
    rw [he]
    simp only [Pi.pow_apply, Nat.reduceSub,Nat.cast_ofNat,pow_one]
    field_simp [ha.ne']
    <;> ring
  have hu := (hasDerivAt_const t a).div hd ha.ne'
  cases j with
  | zero =>
    simpa only [pow_zero,mul_one,one_mul,Nat.cast_zero,sub_zero,Nat.zero_add,pow_one,zero_add] using hbase
  | succ j =>
    apply (hbase.mul (hu.pow (j+1))).congr_deriv
    simp only [Pi.div_apply,Pi.pow_apply,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel,zero_mul,zero_sub]
    rw [he, pow_succ (a/(a+b*t)) j, pow_succ (a/(a+b*t)) (j+1),
      pow_succ (a/(a+b*t)) j]
    field_simp [ha.ne']
    <;> ring

private lemma atomCoeff_step (p u : ℝ) (k : ℕ) (hk : k < 5) :
    (∑ j ∈ range (k+1), atomCoeff p k j*(u^j*(p-(k:ℝ)-2-(j:ℝ))+((j:ℝ)+2)*u^(j+1))) =
       ∑ j ∈ range (k+1+1), atomCoeff p (k+1) j*u^j := by
  interval_cases k <;> norm_num [atomCoeff,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose_succ_succ,Nat.factorial_succ] <;> ring

private lemma atomJet_deriv (p a b : ℝ) (k : ℕ) (hk : k < 5) {t : ℝ} (ht : 0 < t)
    (ha : 0 < a+b*t) : HasDerivAt (atomJet p a b k) (atomJet p a b (k+1) t) t := by
  let u := a/(a+b*t)
  let c := t^(p-(k:ℝ)-1)/(a+b*t)^2
  unfold atomJet
  have h := HasDerivAt.fun_sum (u:=range (k+1)) (fun j _ =>
    (atom_basis_deriv (p-(k:ℝ)) a b t j ht ha).const_mul (atomCoeff p k j))
  apply h.congr_deriv
  change (∑ j ∈ range (k+1), atomCoeff p k j*(c*(u^j*(p-(k:ℝ)-2-(j:ℝ))+((j:ℝ)+2)*u^(j+1)))) =
      ∑ j ∈ range (k+1+1), atomCoeff p (k+1) j*(t^(p-((k+1:ℕ):ℝ))/(a+b*t)^2*u^j)
  have hc : t^(p-((k+1:ℕ):ℝ))/(a+b*t)^2 = c := by
    dsimp only [c]
    rw [Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub]
  rw [hc]
  simp_rw [←mul_assoc, mul_comm (atomCoeff p k _) c, mul_comm (atomCoeff p (k+1) _) c, mul_assoc]
  rw [←mul_sum,←mul_sum,atomCoeff_step p u k hk]

private lemma atomJet_cont (p a b : ℝ) (hp : 6 ≤ p) (ha : 0 < a) (hb : 0 ≤ b)
    (k : ℕ) (hk : k ≤ 5) : ContinuousOn (atomJet p a b k) (Icc (0:ℝ) 1) := by
  have hk' : (k:ℝ) ≤ 5 := by exact_mod_cast hk
  have hq : 0 ≤ p-(k:ℝ) := by linarith
  have hden (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < a+b*x :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hb hx.1)
  have hd : Continuous (fun x : ℝ => a+b*x) := by fun_prop
  have hnu : Continuous (fun x : ℝ => x^(p-(k:ℝ))) :=
    continuous_iff_continuousAt.mpr (fun x => Real.continuousAt_rpow_const x _ (Or.inr hq))
  unfold atomJet
  apply continuousOn_finsetSum
  intro j hj
  have h1 : ContinuousOn (fun x : ℝ => x^(p-(k:ℝ))/(a+b*x)^2) (Icc 0 1) :=
    hnu.continuousOn.div (hd.pow 2).continuousOn (fun x hx => pow_ne_zero _ (hden x hx).ne')
  have h2 : ContinuousOn (fun x : ℝ => a/(a+b*x)) (Icc 0 1) :=
    continuousOn_const.div hd.continuousOn (fun x hx => (hden x hx).ne')
  exact continuousOn_const.mul (h1.mul (h2.pow j))

private lemma atomJet_fifth_nonneg (p a b t : ℝ) (hp : 6 ≤ p) (ha : 0 < a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) : 0 ≤ atomJet p a b 5 t := by
  have hd : 0 < a+b*t := add_pos_of_pos_of_nonneg ha (mul_nonneg hb ht)
  unfold atomJet
  apply sum_nonneg
  intro j hj
  have hc : 0 ≤ atomCoeff p 5 j := by
    unfold atomCoeff
    refine mul_nonneg (by positivity) (prod_nonneg fun i hi => ?_)
    have hij : i+j+2 ≤ 6 := by
      have := mem_range.mp hi
      have := mem_range.mp hj
      omega
    have hij' : ((i+j+2:ℕ):ℝ) ≤ 6 := by exact_mod_cast hij
    linarith
  exact mul_nonneg hc (mul_nonneg (div_nonneg (Real.rpow_nonneg ht _) (sq_nonneg _))
    (pow_nonneg (div_nonneg ha.le hd.le) _))

private lemma atom_grid_mono {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (p a b : ℝ) (hp : 6 ≤ p) (ha : 0 < a) (hb : 0 ≤ b) :
    grid N (fun t => (1-t)^2 * (t^p/(a+b*t)^2)) ≤
      grid M (fun t => (1-t)^2 * (t^p/(a+b*t)^2)) := by
  let F := atomJet p a b
  let g := fun s t => (F 5 s/24)*hinge s t
  have cont := atomJet_cont p a b hp ha hb
  have hz (k : ℕ) (hk : k < 5) : F k 0 = 0 := by
    have hk' : (k:ℝ) < 5 := by exact_mod_cast hk
    simp [F,atomJet,Real.zero_rpow (show p-(k:ℝ) ≠ 0 by linarith)]
  have eq (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1-t)^2 * (t^p/(a+b*t)^2) = ∫ s in (0:ℝ)..1, g s t := by
    have h := taylor_hinge F cont
      (fun k hk s hs => atomJet_deriv p a b k hk hs.1
        (add_pos_of_pos_of_nonneg ha (mul_nonneg hb hs.1.le))) hz t ht
    change (1-t)^2*atomJet p a b 0 t = _ at h
    rwa [atomJet_zero] at h
  rw [grid_congr eq, grid_congr eq]
  apply grid_mix_mono
  · intro t ht
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact ((cont 5 le_rfl).div_const 24).mul (by unfold hinge; fun_prop)
  · intro s hs
    change grid N (fun t => (F 5 s/24)*hinge s t) ≤ grid M (fun t => (F 5 s/24)*hinge s t)
    rw [grid_mul, grid_mul]
    exact mul_le_mul_of_nonneg_left (hinge_grid_mono hN hNM (Ioo_subset_Icc_self hs))
      (div_nonneg (atomJet_fifth_nonneg p a b s hp ha hb hs.1.le) (by norm_num))


private def mix (s a b : ℝ) := (1-s)*a+s*b

private lemma mix_pos {s a b : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < mix s a b := by
  unfold mix
  rcases hs.1.eq_or_lt with h | h
  · simp [←h,ha]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) ha.le) (mul_pos h hb)

private lemma mix_deriv (s a b : ℝ) : HasDerivAt (fun s => mix s a b) (b-a) s := by
  unfold mix
  have h := (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).mul_const a).add
    ((hasDerivAt_id s).mul_const b)
  exact h.congr_deriv (by ring)

private lemma mix_continuous (a b : ℝ) : Continuous (fun s => mix s a b) := by unfold mix; fun_prop

-- The reciprocal of a product is a mixture of reciprocals of squares.
private lemma integral_inv_sq_mix (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ s in (0:ℝ)..1, 1/(mix s a b)^2) = 1/(a*b) := by
  by_cases he : b=a
  · subst b
    have h (s : ℝ) : mix s a a = a := by unfold mix; ring
    simp [h,pow_two]
  let g := fun s => -1/((b-a)*mix s a b)
  have hab : b-a ≠ 0 := sub_ne_zero.mpr he
  have hc : ContinuousOn g (Icc (0:ℝ) 1) :=
    continuousOn_const.div ((mix_continuous a b).const_mul (b-a)).continuousOn
      (fun s hs => mul_ne_zero hab (mix_pos hs ha hb).ne')
  have hd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (1/(mix s a b)^2) s := by
    have hms := (mix_pos (Ioo_subset_Icc_self hs) ha hb).ne'
    refine ((hasDerivAt_const s (-1:ℝ)).div ((mix_deriv s a b).const_mul (b-a))
      (mul_ne_zero hab hms)).congr_deriv ?_
    field_simp [hab,hms]
    <;> ring
  have hi : IntervalIntegrable (fun s => 1/(mix s a b)^2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div ((mix_continuous a b).pow 2).continuousOn
      (fun s hs => pow_ne_zero _ (mix_pos hs ha hb).ne')
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi]
  simp [g,mix]
  field_simp [ha.ne',hb.ne',hab]
  <;> ring

private def den (u t : ℝ) := u+(1-u)*t

private lemma den_pos {u t : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ht : 0 < t) : 0 < den u t := by
  unfold den
  rcases hu.1.eq_or_lt with h | h
  · simpa [←h] using ht
  exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr hu.2) ht.le)

private lemma den_continuous (t : ℝ) : Continuous (fun u => den u t) := by unfold den; fun_prop

private lemma recip_den_continuous {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun u => 1/den u t) (Icc (0:ℝ) 1) :=
  continuousOn_const.div (den_continuous t).continuousOn (fun u hu => (den_pos hu ht).ne')

-- Write each logarithm as an integral of an affine reciprocal.
private lemma log_recip (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ s in (0:ℝ)..1, 1/den s t) = -Real.log t/(1-t) := by
  let g := fun s => Real.log (den s t)/(1-t)
  have hpos : 0 < 1-t := sub_pos.mpr ht.2
  have hc : ContinuousOn g (Icc (0:ℝ) 1) :=
    ((den_continuous t).continuousOn.log (fun s hs => (den_pos hs ht.1).ne')).div_const _
  have hd (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt g (1/den s t) s := by
    have h : HasDerivAt (fun s => den s t) (1-t) s := by
      unfold den
      refine ((hasDerivAt_id s).add
        (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).mul_const t)).congr_deriv ?_
      ring
    have hd₀ := (den_pos (Ioo_subset_Icc_self hs) ht.1).ne'
    refine (((h.log hd₀).div_const (1-t))).congr_deriv ?_
    field_simp [hpos.ne',hd₀]
  have hi : IntervalIntegrable (fun s => 1/den s t) volume 0 1 :=
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact recip_den_continuous ht.1 : ContinuousOn (fun s => 1/den s t) (uIcc (0:ℝ) 1)).intervalIntegrable
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi]
  simp [g,den,neg_div]

private noncomputable def productAtom (p u v t : ℝ) :=
    ((1-t)^2*t^p) * (1/den u t) * (1/den v t)

private lemma productAtom_mono {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (p : ℝ) (hp : 6 ≤ p) {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    grid N (productAtom p u v) ≤ grid M (productAtom p u v) := by
  let f := fun s t => (1-t)^2*(t^p/(den (mix s u v) t)^2)
  have em (s t : ℝ) : den (mix s u v) t = mix s (den u t) (den v t) := by
    unfold den mix
    ring
  have e (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      productAtom p u v t = ∫ s in (0:ℝ)..1, f s t := by
    have hu' := den_pos (Ioo_subset_Icc_self hu) ht.1
    have hv' := den_pos (Ioo_subset_Icc_self hv) ht.1
    have e₀ := integral_inv_sq_mix _ _ hu' hv'
    have e₁ : (∫ s in (0:ℝ)..1, f s t) =
        ((1-t)^2*t^p)*(∫ s in (0:ℝ)..1, 1/(mix s (den u t) (den v t))^2) := by
      rw [←intervalIntegral.integral_const_mul]
      apply integral_congr
      intro s hs
      dsimp only [f]
      rw [em]
      ring
    rw [e₁,e₀]
    unfold productAtom
    field_simp [hu'.ne',hv'.ne']
    <;> ring
  rw [grid_congr (N:=N) e,grid_congr (N:=M) e]
  apply grid_mix_mono
  · intro t ht
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    have hd : Continuous (fun s => den (mix s u v) t) :=
      (den_continuous t).comp (mix_continuous u v)
    have hn (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : (den (mix s u v) t)^2 ≠ 0 := by
      rw [em]
      exact pow_ne_zero _ (mix_pos hs (den_pos (Ioo_subset_Icc_self hu) ht.1)
        (den_pos (Ioo_subset_Icc_self hv) ht.1)).ne'
    exact continuousOn_const.mul (continuousOn_const.div (hd.pow 2).continuousOn hn)
  · intro s hs
    have hm : mix s u v < 1 := by
      have h := mix_pos (Ioo_subset_Icc_self hs) (show 0 < 1-u by linarith [hu.2])
        (show 0 < 1-v by linarith [hv.2])
      unfold mix at h ⊢
      linarith only [h]
    exact atom_grid_mono hN hNM p (mix s u v) (1-mix s u v) hp
      (mix_pos (Ioo_subset_Icc_self hs) hu.1 hv.1) (sub_nonneg.mpr hm.le)

private noncomputable def logAtom (p u t : ℝ) :=
  ((1-t)^2*t^p) * (1/den u t) * (-Real.log t/(1-t))

private lemma logAtom_mono {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (p : ℝ) (hp : 6 ≤ p) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    grid N (logAtom p u) ≤ grid M (logAtom p u) := by
  have e (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      logAtom p u t = ∫ v in (0:ℝ)..1, productAtom p u v t := by
    unfold logAtom productAtom
    rw [intervalIntegral.integral_const_mul,log_recip t ht]
  rw [grid_congr (N:=N) e,grid_congr (N:=M) e]
  apply grid_mix_mono
  · intro t ht
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (recip_den_continuous ht.1)
  · exact fun _ hv => productAtom_mono hN hNM p hp hu hv

private lemma log_sq_grid_mono {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) (p : ℝ) (hp : 6 ≤ p) :
    grid N (fun t => t^p*Real.log t^2) ≤ grid M (fun t => t^p*Real.log t^2) := by
  have e (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      t^p*Real.log t^2 = ∫ u in (0:ℝ)..1, logAtom p u t := by
    have he (u : ℝ) : logAtom p u t =
        (((1-t)^2*t^p)*(-Real.log t/(1-t)))*(1/den u t) := by unfold logAtom; ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,log_recip t ht]
    field_simp [(sub_pos.mpr ht.2).ne']
    <;> ring
  rw [grid_congr (N:=N) e,grid_congr (N:=M) e]
  apply grid_mix_mono
  · intro t ht
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_const.mul (recip_den_continuous ht.1)).mul continuousOn_const
  · exact fun _ hu => logAtom_mono hN hNM p hp hu

private lemma grid_trapezoid (N : ℕ) (hN : 0 < N) (f : ℝ → ℝ) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    grid N f = trapezoidal_integral f N 0 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hsym {j : ℕ} (hj : j ∈ Finset.Icc 1 (N-1)) :
      N-j ∈ Finset.Icc 1 (N-1) := by
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hre : (∑ j ∈ Finset.Icc 1 (N-1), f (1-(j:ℝ)/N)) =
      ∑ j ∈ Finset.Icc 1 (N-1), f ((j:ℝ)/N) := by
    refine sum_bij (fun j _ => N-j) (fun _ hj => hsym hj) ?_ ?_ ?_
    · intro a ha b hb heq
      have := (Finset.mem_Icc.mp ha).2
      have := (Finset.mem_Icc.mp hb).2
      omega
    · intro j hj
      have := (Finset.mem_Icc.mp hj).2
      exact ⟨N-j,hsym hj,by omega⟩
    · intro j hj
      have hjN : j ≤ N := by have := (Finset.mem_Icc.mp hj).2; omega
      congr 1
      rw [Nat.cast_sub hjN]
      field_simp [hn.ne']
  unfold grid
  rw [hre,PowerSumDenominator.sum_Icc_one_eq_range,trapezoidal_integral,h0,h1]
  push_cast
  simp only [sub_zero,zero_add,zero_div,mul_one,one_div]
  ring

private lemma ratio_mono (p : ℝ) (hp : 6 ≤ p) :
    Monotone (fun m : ℕ =>
      (∑ k ∈ Finset.Icc 1 m,Real.exp (p*(Real.log k-Real.log (m+1:ℕ)))*
        (Real.log (m+1:ℕ)-Real.log k)^2)/
      ((∑ k ∈ Finset.Icc 1 m,Real.exp (p*(Real.log k-Real.log (m+1:ℕ))))+1/2)) := by
  intro n m hnm
  dsimp only
  rw [PowerSumPutAssembly.normalized_ratio_grid,PowerSumPutAssembly.normalized_ratio_grid]
  have hN : 1 ≤ n+1 := by omega
  have hM : 1 ≤ m+1 := by omega
  apply PowerSumPutAssembly.ratio_of_numerator_near p (by linarith) _ _ hN (by omega)
  have hp0 : 0 < p := by linarith
  rw [←PowerSumPutAssembly.trapezoid_real_g0_eq_gridLog p hp0 _ hN,
    ←PowerSumPutAssembly.trapezoid_real_g0_eq_gridLog p hp0 _ hM]
  have eq (K : ℕ) (hK : 0 < K) :
      grid K (fun t => t^p*Real.log t^2) =
        trapezoidal_integral (fun t => t^p*Real.log t^2) K 0 1 := by
    apply grid_trapezoid _ hK <;> simp
  rw [←eq (n+1) (by omega),←eq (m+1) (by omega)]
  exact log_sq_grid_mono (by omega) (by omega) p hp

lemma large (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp : 6 ≤ p) :
    let w := fun k : ℕ => Real.exp (p*(Real.log k-Real.log ((n:ℝ)+1)))
    let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
    let S := ∑ k ∈ Finset.Icc 1 n, w k
    0 ≤ (1+2*S)*(∑ k ∈ Finset.Icc 1 n,w k*g k)^2 -
      S*(1+S)*(∑ k ∈ Finset.Icc 1 n,w k*g k^2) :=
  PowerSumMonotone.exp_gap_moment_of_monotone_ratio p (ratio_mono p hp) n hn

end GapFourLarge

theorem OMA.solution : OMA.R_mo_107534_R2.H4 := by
  intro n hn x hx _
  by_cases h : x ≤ 6
  · exact GapFour.bounded n hn x hx.le h
  · exact GapFourLarge.large n (by omega) x (le_of_lt (lt_of_not_ge h))
