import OMAStatements.S_mo_435078
import Mathlib
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
-- Source module: G435078ConstantsV4
section
namespace MO435078.Angle

open Real Set

noncomputable def L (h t : ℝ) : ℝ := Real.arctan (h * Real.tan t)
noncomputable def den (h t : ℝ) : ℝ := 1 - (1 - h^2) * Real.sin t ^ 2
noncomputable def D (h t : ℝ) : ℝ := h / den h t
def acute (t : ℝ) : Prop := 0 ≤ t ∧ t < Real.pi / 2

theorem cos_ne {t : ℝ} (ht : acute t) : Real.cos t ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).ne'

theorem den_eq (h t : ℝ) :
    den h t = Real.cos t ^ 2 + (h * Real.sin t)^2 := by
  unfold den
  linarith only [Real.sin_sq_add_cos_sq t]

theorem den_pos (h : ℝ) {t : ℝ} (ht : acute t) : 0 < den h t := by
  rw [den_eq]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (cos_ne ht)) (sq_nonneg _)

theorem L_deriv (h : ℝ) {t : ℝ} (ht : acute t) :
    HasDerivAt (L h) (D h t) t := by
  have hc := cos_ne ht
  have hp := (den_pos h ht).ne'
  have hr : 1 / (1 + (h * Real.tan t)^2) * (h * (1 / Real.cos t ^ 2)) = D h t := by
    unfold D
    rw [Real.tan_eq_sin_div_cos]
    have he : 1 + (h * (Real.sin t / Real.cos t))^2 = den h t / Real.cos t ^ 2 := by
      rw [den_eq]
      field_simp
      <;> ring
    rw [he]
    field_simp
    <;> ring
  rw [← hr]
  exact ((Real.hasDerivAt_tan hc).const_mul h).arctan

theorem D_mono {h s t : ℝ} (hh : 0 < h) (hu : h < 1)
    (hs : acute s) (ht : acute t) (hst : s < t) : D h s < D h t := by
  have hsn : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1
    (by linarith [hs.2, Real.pi_pos])
  have hst' : Real.sin s < Real.sin t := Real.strictMonoOn_sin
    ⟨by linarith [hs.1, Real.pi_pos], hs.2.le⟩
    ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩ hst
  have hsquare : Real.sin s ^ 2 < Real.sin t ^ 2 := by
    nlinarith only [hst', hsn]
  have hd : den h t < den h s := by
    unfold den
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left hsquare (by nlinarith)) 1
  unfold D
  rw [div_lt_div_iff₀ (den_pos h hs) (den_pos h ht)]
  exact mul_lt_mul_of_pos_left hd hh

theorem chord (h : ℝ) {s t : ℝ} (hs : acute s) (ht : acute t) (hst : s < t) :
    ∃ z : ℝ, s < z ∧ z < t ∧ acute z ∧ L h t - L h s = D h z * (t - s) := by
  have hder (z : ℝ) (hz : z ∈ Icc s t) : HasDerivAt (L h) (D h z) z :=
    L_deriv h ⟨hs.1.trans hz.1, lt_of_le_of_lt hz.2 ht.2⟩
  have hcont : ContinuousOn (L h) (Icc s t) :=
    fun z hz => (hder z hz).continuousAt.continuousWithinAt
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (L h) (D h) hst hcont
    (fun z hz => hder z ⟨hz.1.le,hz.2.le⟩)
  exact ⟨z, hz.1, hz.2, ⟨hs.1.trans hz.1.le, hz.2.trans ht.2⟩,
    ((eq_div_iff (sub_pos.mpr hst).ne').mp he).symm⟩

theorem tangent {h s t : ℝ} (hh : 0 < h) (hu : h < 1)
    (hs : acute s) (ht : acute t) :
    L h s + D h s * (t - s) ≤ L h t := by
  rcases lt_trichotomy s t with hst | hst | hst
  · obtain ⟨z, hsz, _, hz, he⟩ := chord h hs ht hst
    have hp := mul_lt_mul_of_pos_right (D_mono hh hu hs hz hsz) (sub_pos.mpr hst)
    linarith only [he, hp]
  · subst t
    simp
  · obtain ⟨z, _, hzs, hz, he⟩ := chord h ht hs hst
    have hp := mul_lt_mul_of_pos_right (D_mono hh hu hz hs hzs) (sub_pos.mpr hst)
    linarith only [he, hp]

theorem L_lower {h t : ℝ} (hh : 0 < h) (hu : h < 1) (ht : acute t) :
    h*t ≤ L h t := by
  have zero : acute 0 := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  simpa [L, D, den] using (tangent hh hu zero ht)

theorem L_grows {h c t : ℝ} (lt : h < c) (ht : acute t) (hp : 0 < t) :
    L h t < L c t :=
  Real.arctan_strictMono (mul_lt_mul_of_pos_right lt
    (Real.tan_pos_of_pos_of_lt_pi_div_two hp ht.2))

 

theorem oneMarked {h c a b w x y z : ℝ}
    (hh : 0 < h) (hu : h < 1) (hc : h < c) (hw : 0 < w)
    (ha : acute a) (hb : acute b)
    (hbase : b + 2*a = Real.pi)
    (hla : L h a = 3 * Real.pi / 10) (hlb : L h b = 11 * Real.pi / 30)
    (balance : 2 * D h b = (2+w) * D h a)
    (hx : acute x) (hy : acute y) (hz : acute z)
    (hxp : 0 < x) (hyp : 0 < y) (hzp : 0 < z)
    (hsum : x + y + z = Real.pi) :
    (2+w)*Real.pi - 2*L c x - (2+w)*L c y - (2+w)*L c z
       < Real.pi/15 + 2*w*Real.pi/5 := by
  have hw' : 0 < 2 + w := by linarith
  have tx := lt_of_le_of_lt (tangent hh hu hb hx) (L_grows hc hx hxp)
  have ty := mul_lt_mul_of_pos_left
    (lt_of_le_of_lt (tangent hh hu ha hy) (L_grows hc hy hyp)) hw'
  have tz := mul_lt_mul_of_pos_left
    (lt_of_le_of_lt (tangent hh hu ha hz) (L_grows hc hz hzp)) hw'
  have cancel : 2 * D h b * (x-b) + (2+w)*D h a*(y-a) + (2+w)*D h a*(z-a) = 0 := by
    rw [balance]
    have e : (x-b)+(y-a)+(z-a) = 0 := by linarith only [hbase, hsum]
    linear_combination ((2 + w) * D h a) * e
  rw [hlb] at tx
  rw [hla] at ty tz
  linarith only [tx, ty, tz, cancel]

end MO435078.Angle

namespace MO435078.Angle
open Real Set

theorem acute_even {h c w x y z : ℝ}
    (hh : 0 < h) (hu : h < 1) (hc : h < c)
    (wl : 0.05649 ≤ w) (wu : w ≤ 0.056492)
    (hL : 1.01163 ≤ L h (Real.pi/3))
    (hx : acute x) (hy : acute y) (hz : acute z)
    (hxp : 0 < x) (hyp : 0 < y) (hzp : 0 < z)
    (hsum : x + y + z = Real.pi) :
    let E := 2*Real.pi - 2*(L c x + L c y + L c z)
    let B := Real.pi/15 + 2*w*Real.pi/5
    E < B - 0.065 ∧ E+w*(Real.pi + E) < B+0.13 := by
  dsimp only
  have ht : acute (Real.pi/3) := by constructor <;> linarith [Real.pi_pos]
  have tx := lt_of_le_of_lt (tangent hh hu ht hx) (L_grows hc hx hxp)
  have ty := lt_of_le_of_lt (tangent hh hu ht hy) (L_grows hc hy hyp)
  have tz := lt_of_le_of_lt (tangent hh hu ht hz) (L_grows hc hz hzp)
  have sum : 3 * 1.01163 < L c x + L c y + L c z := by
    have zero : D h (Real.pi/3) * (x+y+z-Real.pi) = 0 := by rw [hsum]; ring
    linarith only [hL, tx, ty, tz, zero]
  have wp : 0 ≤ w := by linarith
  have lower := mul_le_mul_of_nonneg_right wl Real.pi_pos.le
  have upper := mul_le_mul_of_nonneg_left Real.pi_lt_d4.le wp
  have sw := mul_le_mul_of_nonneg_left sum.le wp
  constructor
  · linarith only [sum, lower, Real.pi_gt_d4, Real.pi_lt_d4]
  · linarith only [sum, sw, upper, wu, wl, Real.pi_gt_d4, Real.pi_lt_d4]

theorem acute_two {h c w x y z p q : ℝ}
    (hh : 0 < h) (hu : h < 1) (hc : h < c)
    (wl : 0.05649 ≤ w) (wu : w ≤ 0.056492)
    (hp : acute p) (hq : acute q) (pq : 2*p+q = Real.pi)
    (lp : 1.07515 ≤ L h p) (lq : 0.88628 ≤ L h q)
    (slope : |(2+w)*D h p - (2+2*w)*D h q| ≤ 0.0001)
    (hx : acute x) (hy : acute y) (hz : acute z)
    (hxp : 0 < x) (hyp : 0 < y) (hzp : 0 < z)
    (hsum : x + y + z = Real.pi) :
    (2+2*w)*Real.pi - (2+w)*(L c x + L c y) - (2+2*w)*L c z
      < Real.pi/15 + 2*w*Real.pi/5 + 0.065 := by
  have hw : 0 ≤ w := by linarith
  have hw₁ : 0 ≤ 2+w := by linarith
  have hw₂ : 0 ≤ 2+2*w := by linarith
  have tx := mul_le_mul_of_nonneg_left
    ((tangent hh hu hp hx).trans (L_grows hc hx hxp).le) hw₁
  have ty := mul_le_mul_of_nonneg_left
    ((tangent hh hu hp hy).trans (L_grows hc hy hyp).le) hw₁
  have tz := mul_le_mul_of_nonneg_left
    ((tangent hh hu hq hz).trans (L_grows hc hz hzp).le) hw₂
  have err : ((2+w)*D h p - (2+2*w)*D h q)*(z-q) ≤ 0.0001 * Real.pi := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    have shift : |z-q| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> linarith [hz.1,hz.2,hq.1,hq.2,Real.pi_pos]
    exact mul_le_mul slope shift (abs_nonneg _) (by norm_num)
  have balance : (2+w)*D h p*((x-p)+(y-p)+(z-q)) = 0 := by
    rw [show (x-p)+(y-p)+(z-q) = 0 by linarith only [pq,hsum]]
    ring
  have lowerP := mul_le_mul_of_nonneg_left lp hw₁
  have lowerQ := mul_le_mul_of_nonneg_left lq hw₂
  have upper := mul_le_mul_of_nonneg_left Real.pi_lt_d4.le hw
  linarith only [tx, ty, tz, balance, err, lowerP, lowerQ, upper,
    wl, wu, Real.pi_lt_d4, Real.pi_gt_d4]

end MO435078.Angle

 

namespace MO435078.Angle
open Real Set

theorem atan_drop {x y r : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hr : x - y ≤ r * (1 + x*y)) :
    Real.arctan x - Real.arctan y ≤ r := by
  have hx := hy.trans hyx
  have hp : 0 < 1 + x*y := by positivity
  have hn : x * (-y) < 1 := by linarith [mul_nonneg hx hy]
  have he : Real.arctan x - Real.arctan y =
      Real.arctan ((x-y)/(1+x*y)) := by
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add hn, mul_neg, sub_neg_eq_add,
      sub_eq_add_neg]
  rw [he]
  have ha := Real.le_tan (Real.arctan_nonneg.mpr
    (div_nonneg (sub_nonneg.mpr hyx) hp.le)) (Real.arctan_lt_pi_div_two _)
  rw [Real.tan_arctan] at ha
  exact ha.trans ((div_le_iff₀ hp).mpr hr)

theorem loss_cert {h t r : ℝ} (hlo : 0.9226 ≤ h) (hu : h < 1)
    (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hs : t - 0.9226*t ≤ r * (1 + t*(0.9226*t))) :
    Real.arctan t - r ≤ L h (Real.arctan t) := by
  have hp : 0.9226*t ≤ h*t := mul_le_mul_of_nonneg_right hlo ht
  have hm := mul_le_mul_of_nonneg_left hp ht
  have he : t - h*t ≤ r * (1 + t*(h*t)) := by
    linarith only [hs, hp, mul_le_mul_of_nonneg_left hm hr]
  have hnon : 0 ≤ h := by linarith
  have hlt : h*t ≤ t := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu.le) ht]
  have d := atan_drop (mul_nonneg hnon ht) hlt he
  unfold L
  rw [Real.tan_arctan]
  linarith only [d]

theorem third_cert {h : ℝ} (hlo : 0.9226 ≤ h) (hu : h < 1) :
    1.01160 ≤ L h (Real.pi / 3) := by
  have ht : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have tup : Real.sqrt 3 ≤ 1.7321 := by nlinarith only [hs, ht]
  have l := loss_cert (r := 0.03559) hlo hu ht (by norm_num) (by linarith only [hs,tup])
  rw [Real.arctan_sqrt_three] at l
  linarith only [l, Real.pi_gt_d6]

theorem D_atan (h t : ℝ) :
    D h (Real.arctan t) = h * (1+t^2) / (1+h^2*t^2) := by
  have hp : 0 < 1+t^2 := by positivity
  have hp' : 0 < 1+h^2*t^2 := by positivity
  have he : den h (Real.arctan t) = (1+h^2*t^2)/(1+t^2) := by
    unfold den
    rw [Real.sin_sq_arctan]
    field_simp
    <;> ring
  unfold D
  rw [he]
  field_simp
  <;> ring

theorem D_cert {h t a b : ℝ} (hlo : 0.9226 ≤ h) (hhi : h ≤ 0.92261)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ca : a*(1+0.92261^2*t^2) ≤ 0.9226*(1+t^2))
    (cb : 0.92261*(1+t^2) ≤ b*(1+0.9226^2*t^2)) :
    a ≤ D h (Real.arctan t) ∧ D h (Real.arctan t) ≤ b := by
  have hlo2 : (0.9226:ℝ)^2 ≤ h^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ h + 0.9226 by linarith)]
  have hhi2 : h^2 ≤ (0.92261:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 0.92261 + h by linarith)]
  have hp : 0 < 1+h^2*t^2 := by positivity
  rw [D_atan, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · exact (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right hhi2 (sq_nonneg t))) ha).trans
      (ca.trans (mul_le_mul_of_nonneg_right hlo (by positivity)))
  · exact (mul_le_mul_of_nonneg_right hhi (by positivity : 0 ≤ 1+t^2)).trans
      (cb.trans (mul_le_mul_of_nonneg_left
        (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right hlo2 (sq_nonneg t))) hb))

theorem pair_cert {h w : ℝ} (hlo : 0.9226 ≤ h) (hhi : h ≤ 0.92261)
    (wl : 0.05649 ≤ w) (wu : w ≤ 0.056492) :
    ∃ p q : ℝ, acute p ∧ acute q ∧ 2*p+q=Real.pi ∧ 0.91 ≤ q ∧
      p - 0.03296 ≤ L h p ∧ q - 0.03913 ≤ L h q ∧
      |(2+w)*D h p - (2+2*w)*D h q| ≤ 0.0001 := by
  let t : ℝ := 2.0048
  let v : ℝ := -(2*t / (1-t^2))
  have hu : h < 1 := by linarith
  have ht : 0 ≤ t := by norm_num [t]
  have hv : 0 ≤ v := by norm_num [v,t]
  have hsum : 2*Real.arctan t + Real.arctan v = Real.pi := by
    unfold v
    rw [Real.two_mul_arctan_add_pi (show 1 < t by norm_num [t]), Real.arctan_neg]
    ring
  have qlo : 0.91 ≤ Real.arctan v := by
    have rt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
    have rs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have rl : (1.7:ℝ) ≤ Real.sqrt 3 := by nlinarith only [rt,rs]
    have ru : Real.sqrt 3 ≤ 1.733 := by nlinarith only [rt,rs]
    have vx : v ≤ Real.sqrt 3 := le_trans (by norm_num [v,t]) rl
    have d := atan_drop (r := 0.13) hv vx (by
      have vm : 1.328 ≤ v := by norm_num [v,t]
      linarith only [vm, ru, mul_le_mul rl vm (by norm_num) rt])
    rw [Real.arctan_sqrt_three] at d
    linarith only [d,Real.pi_gt_d4]
  refine ⟨Real.arctan t, Real.arctan v,
    ⟨Real.arctan_nonneg.mpr ht, Real.arctan_lt_pi_div_two _⟩,
    ⟨Real.arctan_nonneg.mpr hv, Real.arctan_lt_pi_div_two _⟩,
    hsum, qlo, loss_cert hlo hu ht (by norm_num) (by norm_num [t]),
    loss_cert hlo hu hv (by norm_num) (by norm_num [v,t]), ?_⟩
  obtain ⟨al,au⟩ := D_cert (t := t) (a := 1.04739) (b := 1.04743) hlo hhi
    (by norm_num) (by norm_num) (by norm_num [t]) (by norm_num [t])
  obtain ⟨bl,bu⟩ := D_cert (t := v) (a := 1.01939) (b := 1.01942) hlo hhi
    (by norm_num) (by norm_num) (by norm_num [v,t]) (by norm_num [v,t])
  have wp : 0 ≤ w := by linarith
  have pal := mul_le_mul_of_nonneg_left al wp
  have pau := mul_le_mul_of_nonneg_left au wp
  have pbl := mul_le_mul_of_nonneg_left bl wp
  have pbu := mul_le_mul_of_nonneg_left bu wp
  rw [abs_le]
  constructor <;> linarith only [wl,wu,al,au,bl,bu,pal,pau,pbl,pbu]

end MO435078.Angle

namespace MO435078.Angle
open Real Set

theorem acute_even_cert {h c w x y z : ℝ}
    (hh : 0 < h) (hu : h < 1) (hc : h < c)
    (wl : 0.05649 ≤ w) (wu : w ≤ 0.056492)
    (hlo : 0.9226 ≤ h)
    (hx : acute x) (hy : acute y) (hz : acute z)
    (hxp : 0 < x) (hyp : 0 < y) (hzp : 0 < z)
    (hsum : x + y + z = Real.pi) :
    let E := 2*Real.pi - 2*(L c x + L c y + L c z)
    let B := Real.pi/15 + 2*w*Real.pi/5
    E < B - 0.065 ∧ E+w*(Real.pi + E) < B+0.13 := by
  dsimp only
  have hL := third_cert hlo hu
  have ht : acute (Real.pi/3) := by constructor <;> linarith [Real.pi_pos]
  have tx := lt_of_le_of_lt (tangent hh hu ht hx) (L_grows hc hx hxp)
  have ty := lt_of_le_of_lt (tangent hh hu ht hy) (L_grows hc hy hyp)
  have tz := lt_of_le_of_lt (tangent hh hu ht hz) (L_grows hc hz hzp)
  have sum : 3 * 1.01160 < L c x + L c y + L c z := by
    have zero : D h (Real.pi/3) * (x+y+z-Real.pi) = 0 := by rw [hsum]; ring
    linarith only [hL, tx, ty, tz, zero]
  have wp : 0 ≤ w := by linarith
  have lower := mul_le_mul_of_nonneg_right wl Real.pi_pos.le
  have upper := mul_le_mul_of_nonneg_left Real.pi_lt_d4.le wp
  have sw := mul_le_mul_of_nonneg_left sum.le wp
  constructor
  · linarith only [sum, lower, Real.pi_gt_d4, Real.pi_lt_d4]
  · linarith only [sum, sw, upper, wu, wl, Real.pi_gt_d4, Real.pi_lt_d4]

theorem acute_two_cert {h c w x y z : ℝ}
    (hh : 0 < h) (hu : h < 1) (hc : h < c)
    (wl : 0.05649 ≤ w) (wu : w ≤ 0.056492)
    (hlo : 0.9226 ≤ h) (hhi : h ≤ 0.92261)
    (hx : acute x) (hy : acute y) (hz : acute z)
    (hxp : 0 < x) (hyp : 0 < y) (hzp : 0 < z)
    (hsum : x + y + z = Real.pi) :
    (2+2*w)*Real.pi - (2+w)*(L c x + L c y) - (2+2*w)*L c z
      < Real.pi/15 + 2*w*Real.pi/5 + 0.065 := by
  obtain ⟨p,q,hp,hq,pq,ql,lp,lq,slope⟩ := pair_cert hlo hhi wl wu
  have hw : 0 ≤ w := by linarith
  have hw₁ : 0 ≤ 2+w := by linarith
  have hw₂ : 0 ≤ 2+2*w := by linarith
  have tx := mul_le_mul_of_nonneg_left
    ((tangent hh hu hp hx).trans (L_grows hc hx hxp).le) hw₁
  have ty := mul_le_mul_of_nonneg_left
    ((tangent hh hu hp hy).trans (L_grows hc hy hyp).le) hw₁
  have tz := mul_le_mul_of_nonneg_left
    ((tangent hh hu hq hz).trans (L_grows hc hz hzp).le) hw₂
  have err : ((2+w)*D h p - (2+2*w)*D h q)*(z-q) ≤ 0.0001 * Real.pi := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    have shift : |z-q| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> linarith [hz.1,hz.2,hq.1,hq.2,Real.pi_pos]
    exact mul_le_mul slope shift (abs_nonneg _) (by norm_num)
  have balance : (2+w)*D h p*((x-p)+(y-p)+(z-q)) = 0 := by
    rw [show (x-p)+(y-p)+(z-q) = 0 by linarith only [pq,hsum]]
    ring
  have lowerP := mul_le_mul_of_nonneg_left lp hw₁
  have lowerQ := mul_le_mul_of_nonneg_left lq hw₂
  have upper := mul_le_mul_of_nonneg_left Real.pi_lt_d4.le hw
  have qw := mul_le_mul_of_nonneg_left ql hw
  have pw : w*(2*p+q) = w*Real.pi := congrArg (fun u : ℝ => w*u) pq
  linarith only [tx, ty, tz, balance, err, lowerP, lowerQ, upper,
    pq, pw, qw, wl, wu, Real.pi_lt_d4, Real.pi_gt_d4]

end MO435078.Angle

 

namespace MO435078.Angle
open Real Set

theorem subroot_band {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hl : a^2 ≤ x^2) (hu : x^2 ≤ b^2) : a ≤ x ∧ x ≤ b := by
  constructor
  · by_contra! h
    linarith only [hl, mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg ha hx)]
  · by_contra! h
    linarith only [hu, mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hb hx)]

theorem prod_band {x y z a b : ℝ} (hy : 0 < y) (he : x*y = z)
    (hl : a*y ≤ z) (hu : z ≤ b*y) : a ≤ x ∧ x ≤ b :=
  ⟨le_of_mul_le_mul_right (hl.trans he.symm.le) hy,
   le_of_mul_le_mul_right (he.le.trans hu) hy⟩

theorem sharp_angles :
    let T := Real.tan (3*Real.pi/10)
    let U := Real.tan (11*Real.pi/30)
    (1.37638192 ≤ T ∧ T ≤ 1.37638193) ∧ (2.2460367 ≤ U ∧ U ≤ 2.2460368) := by
  let x := 3*Real.pi/10
  let y := 11*Real.pi/30
  let t := Real.tan x
  let u := Real.tan y
  let s := Real.sqrt 3
  change (1.37638192 ≤ t ∧ t ≤ 1.37638193) ∧ (2.2460367 ≤ u ∧ u ≤ 2.2460368)
  have ax : acute x := by unfold x; constructor <;> linarith [Real.pi_pos]
  have ay : acute y := by unfold y; constructor <;> linarith [Real.pi_pos]
  have tp : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by unfold x; linarith [Real.pi_pos]) ax.2
  have sp : 0 < s := by unfold s; positivity
  have sr := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have fr := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  obtain ⟨sl,su⟩ : 1.732050807 ≤ s ∧ s ≤ 1.732050808 :=
    subroot_band sp.le (by norm_num) (by norm_num)
      (by unfold s; linarith only [sr]) (by unfold s; linarith only [sr])
  obtain ⟨fl,fu⟩ : 2.236067977 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ 2.236067978 :=
    subroot_band (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
      (by linarith only [fr]) (by linarith only [fr])
  have sx : Real.sin x = (1+Real.sqrt 5)/4 := by
    rw [show x = Real.pi/2 - Real.pi/5 by unfold x; ring,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_five]
  have sx2 : Real.sin x ^ 2 = (3 + Real.sqrt 5)/8 := by
    rw [sx]
    linarith only [fr]
  have cx2 : Real.cos x ^ 2 = (5 - Real.sqrt 5)/8 := by
    linarith only [sx2,Real.sin_sq_add_cos_sq x]
  have tt : t^2 = 1 + 2*Real.sqrt 5/5 := by
    unfold t
    rw [Real.tan_eq_sin_div_cos, div_pow, div_eq_iff (pow_ne_zero 2 (cos_ne ax)), sx2, cx2]
    linarith only [fr]
  obtain ⟨tl,tu⟩ : 1.37638192 ≤ t ∧ t ≤ 1.37638193 :=
    subroot_band tp.le (by norm_num) (by norm_num)
      (by linarith only [tt,fl]) (by linarith only [tt,fu])
  refine ⟨⟨tl,tu⟩, ?_⟩
  have reg (z : ℝ) (hz : acute z) : ∀ k : ℤ, z ≠ (2*k+1)*Real.pi/2 := by
    have ht := Real.arctan_tan (by linarith [hz.1,Real.pi_pos] : -(Real.pi/2) < z) hz.2
    intro k
    rw [← ht]
    exact Real.arctan_ne_mul_pi_div_two k
  have ta : -s = (t+u)/(1-t*u) := by
    have ht := Real.tan_add' ⟨reg x ax, reg y ay⟩
    rw [show x+y = Real.pi - Real.pi/3 by unfold x y; ring, Real.tan_pi_sub,
      Real.tan_pi_div_three] at ht
    exact ht
  have dn : 1-t*u ≠ 0 := by
    intro he
    rw [he, div_zero] at ta
    linarith only [ta,sp]
  have eq : u*(s*t-1) = s+t := by linarith only [(eq_div_iff dn).mp ta]
  have low := mul_le_mul sl tl (by norm_num) sp.le
  have high := mul_le_mul su tu tp.le (by norm_num)
  exact prod_band (by linarith only [low]) eq
    (by linarith only [high,sl,tl]) (by linarith only [low,su,tu])

theorem ordinate {h a b t u : ℝ} (hh : 0 < h)
    (hbase : b + 2*a = Real.pi) (ht : t = h*Real.tan a)
    (hu : u = h*Real.tan b) (up : 0 < u) :
    h^2 * (u + 2*t) = t^2*u := by
  have hb : u = -h * (2*Real.tan a/(1-Real.tan a ^ 2)) := by
    rw [hu, show b = Real.pi - 2*a by linarith only [hbase],
      Real.tan_pi_sub, Real.tan_two_mul]
    ring
  have dn : 1 - Real.tan a ^ 2 ≠ 0 := by
    intro e
    rw [e,div_zero,mul_zero] at hb
    exact up.ne' hb
  have he : u * (1 - Real.tan a ^ 2) = -h * (2 * Real.tan a) := by
    apply (eq_div_iff dn).mp
    rw [hb]
    simp only [div_eq_mul_inv]
    ring
  rw [ht]
  linear_combination h^2 * he

theorem scaledD {h x t : ℝ} (hx : acute x) (ht : t = h * Real.tan x) :
    h*D h x*(1+t^2) = h^2+t^2 := by
  have he := D_atan h (Real.tan x)
  rw [Real.arctan_tan (by linarith [hx.1,Real.pi_pos]) hx.2] at he
  have hp : 0 < 1+h^2*Real.tan x ^ 2 := by positivity
  rw [ht, mul_pow]
  have hscaled := (eq_div_iff hp.ne').mp he
  linear_combination h * hscaled

theorem base_constants {h a b w : ℝ} (hh : 0 < h) (ha : acute a) (hb : acute b)
    (hbase : b + 2*a = Real.pi)
    (hla : L h a = 3*Real.pi/10) (hlb : L h b = 11*Real.pi/30)
    (balance : 2*D h b = (2+w)*D h a) :
    (0.9226 ≤ h ∧ h ≤ 0.92261) ∧ (0.05649 ≤ w ∧ w ≤ 0.056492) := by
  let t := Real.tan (3*Real.pi/10)
  let u := Real.tan (11*Real.pi/30)
  have ht : t = h*Real.tan a := by
    unfold t
    rw [← hla,L,Real.tan_arctan]
  have hu : u = h*Real.tan b := by
    unfold u
    rw [← hlb,L,Real.tan_arctan]
  obtain ⟨⟨tl,tu⟩,⟨ul,uu⟩⟩ :
      (1.37638192 ≤ t ∧ t ≤ 1.37638193) ∧ (2.2460367 ≤ u ∧ u ≤ 2.2460368) :=
    sharp_angles
  have tp : 0 < t := by linarith
  have up : 0 < u := by linarith
  have tl2 : (1.37638192:ℝ)^2 ≤ t^2 := by
    linarith only [mul_le_mul tl tl (by norm_num) tp.le]
  have tu2 : t^2 ≤ (1.37638193:ℝ)^2 := by
    linarith only [mul_le_mul tu tu tp.le (by norm_num)]
  have ul2 : (2.2460367:ℝ)^2 ≤ u^2 := by
    linarith only [mul_le_mul ul ul (by norm_num) up.le]
  have uu2 : u^2 ≤ (2.2460368:ℝ)^2 := by
    linarith only [mul_le_mul uu uu up.le (by norm_num)]
  have lower := mul_le_mul tl2 ul (by norm_num) (sq_nonneg t)
  have upper := mul_le_mul tu2 uu up.le (by norm_num)
  obtain ⟨hl,hr⟩ : 0.8511947 ≤ h^2 ∧ h^2 ≤ 0.8511949 :=
    prod_band (by positivity) (ordinate hh hbase ht hu up)
      (by linarith only [lower,uu,tu]) (by linarith only [upper,ul,tl])
  refine ⟨subroot_band hh.le (by norm_num) (by norm_num)
    (by linarith only [hl]) (by linarith only [hr]), ?_⟩
  obtain ⟨al,ar⟩ : 0.94858902 ≤ h*D h a ∧ h*D h a ≤ 0.94858912 :=
    prod_band (by positivity) (scaledD ha ht)
      (by linarith only [hl,tl2,tu2]) (by linarith only [hr,tl2,tu2])
  obtain ⟨bl,br⟩ : 0.97538236 ≤ h*D h b ∧ h*D h b ≤ 0.97538255 :=
    prod_band (by positivity) (scaledD hb hu)
      (by linarith only [hl,ul2,uu2]) (by linarith only [hr,ul2,uu2])
  have eq : w*(h*D h a) = 2*(h*D h b) - 2*(h*D h a) := by
    linear_combination (-h) * balance
  exact prod_band (by linarith only [al]) eq
    (by linarith only [ar,bl]) (by linarith only [al,br])

end MO435078.Angle

 

namespace MO435078.Angle
open Real Set

theorem baseline_raw :
    let T := Real.tan (3*Real.pi/10)
    let U := Real.tan (11*Real.pi/30)
    T^2 = 1+2*Real.sqrt 5/5 ∧ U*(Real.sqrt 3*T-1) = Real.sqrt 3+T := by
  let x := 3*Real.pi/10
  let y := 11*Real.pi/30
  let t := Real.tan x
  let u := Real.tan y
  let s := Real.sqrt 3
  change t^2 = 1+2*Real.sqrt 5/5 ∧ u*(s*t-1) = s+t
  have ax : acute x := by unfold x; constructor <;> linarith [Real.pi_pos]
  have ay : acute y := by unfold y; constructor <;> linarith [Real.pi_pos]
  have sp : 0 < s := by unfold s; positivity
  have fr := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have sx : Real.sin x = (1+Real.sqrt 5)/4 := by
    rw [show x = Real.pi/2 - Real.pi/5 by unfold x; ring,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_five]
  have sx2 : Real.sin x ^ 2 = (3 + Real.sqrt 5)/8 := by
    rw [sx]
    linarith only [fr]
  have cx2 : Real.cos x ^ 2 = (5 - Real.sqrt 5)/8 := by
    linarith only [sx2,Real.sin_sq_add_cos_sq x]
  have tt : t^2 = 1 + 2*Real.sqrt 5/5 := by
    unfold t
    rw [Real.tan_eq_sin_div_cos, div_pow, div_eq_iff (pow_ne_zero 2 (cos_ne ax)), sx2, cx2]
    linarith only [fr]
  have reg (z : ℝ) (hz : acute z) : ∀ k : ℤ, z ≠ (2*k+1)*Real.pi/2 := by
    have ht := Real.arctan_tan (by linarith [hz.1,Real.pi_pos] : -(Real.pi/2) < z) hz.2
    intro k
    rw [← ht]
    exact Real.arctan_ne_mul_pi_div_two k
  have ta : -s = (t+u)/(1-t*u) := by
    have ht := Real.tan_add' ⟨reg x ax, reg y ay⟩
    rw [show x+y = Real.pi - Real.pi/3 by unfold x y; ring, Real.tan_pi_sub,
      Real.tan_pi_div_three] at ht
    exact ht
  have dn : 1-t*u ≠ 0 := by
    intro he
    rw [he, div_zero] at ta
    linarith only [ta,sp]
  have eq : u*(s*t-1) = s+t := by linarith only [(eq_div_iff dn).mp ta]
  exact ⟨tt,eq⟩

theorem base_height_aux {t u s g h : ℝ}
    (st : t^2 = 1+2*g/5) (ut : u*(s*t-1) = s+t)
    (gsq : g^2 = 5) (ssq : s^2 = 3)
    (ht : h^2*(u+2*t) = t^2*u) :
    0 < 3+g/3-4*(s*t/3) ∧
    (3+g/3-4*(s*t/3))*h^2 = 1+g/3-2*(s*t/3)^2 := by
  let S := t^2
  let R := s*t
  have se : S = 1+2*g/5 := st
  have re : R^2 = 3*S := by unfold R S; rw [mul_pow,ssq]
  have sp : 5*S^2-10*S+1 = 0 := by rw [se]; linarith only [gsq]
  have dz : 0 < 3-R+6*S := by linarith only [re,sq_nonneg (R-1/4)]
  have dp : 0 < 13+5*S-8*R := by linarith only [re,sq_nonneg (R-12/5)]
  have ut' : u*s*(R-1) = 3+R := by
    unfold R
    linear_combination s * ut + ssq
  have z : (u+2*t)*s*(R-1) = 3-R+6*S := by
    have tR : t*s = R := by unfold R; ring
    linear_combination ut' + 2 * (R-1) * tR + 2 * re
  have hh : h^2*(3-R+6*S) = S*(3+R) := by
    calc
      _ = h^2*((u+2*t)*s*(R-1)) := by rw [z]
      _ = h^2*(u+2*t)*s*(R-1) := by ring
      _ = S*(u*s*(R-1)) := by rw [ht]; unfold S; ring
      _ = S*(3+R) := by rw [ut']
  have pol : S*(3+R)*(13+5*S-8*R) = (1+S)*(3-R+6*S) := by
    linear_combination (R-3) * sp - 8*S * re
  have ee : (13+5*S-8*R)*h^2 = 1+S := by
    apply mul_right_cancel₀ dz.ne'
    linear_combination (13+5*S-8*R) * hh + pol
  change 0 < 3+g/3-4*(R/3) ∧ (3+g/3-4*(R/3))*h^2 = 1+g/3-2*(R/3)^2
  constructor
  · linarith only [dp,se]
  · have lhs : 6*(3+g/3-4*(R/3)) = 13+5*S-8*R := by linarith only [se]
    have rhs : 6*(1+g/3-2*(R/3)^2) = 1+S := by linarith only [se,re]
    rw [← lhs, ← rhs] at ee
    linarith only [ee]

theorem base_dot {t : ℝ} (tp : 0 < t) (st : t^2 = 1+2*Real.sqrt 5/5) :
    let f := (1+Real.sqrt 5)/2
    f^2/(Real.sqrt 3*Real.sqrt (f+2)) = Real.sqrt 3*t/3 := by
  let f := (1+Real.sqrt 5)/2
  let n := Real.sqrt (f+2)
  let s := Real.sqrt 3
  have sp : 0 < s := by unfold s; positivity
  have fp : 0 < f := by unfold f; positivity
  have np : 0 < n := by unfold n; positivity
  have ns : n^2 = f+2 := Real.sq_sqrt (by positivity)
  have ss : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have gs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have sq : (f^2)^2 = (t*n)^2 := by
    rw [mul_pow,ns,st]
    unfold f
    linear_combination ((5*(Real.sqrt 5)^2+20*Real.sqrt 5+39)/80) * gs
  have he : f^2 = t*n := by
    apply mul_right_cancel₀ (show f^2+t*n ≠ 0 by positivity)
    linarith only [sq]
  change f^2/(s*n)=s*t/3
  rw [div_eq_iff (show s*n ≠ 0 by positivity),he]
  linear_combination (-t*n/3) * ss

theorem baseline :
    let f := (1+Real.sqrt 5)/2
    let A := f^2/(Real.sqrt 3*Real.sqrt (f+2))
    let B := Real.sqrt 5/3
    ∃ h a b w : ℝ, 0 < h ∧ acute a ∧ acute b ∧ b+2*a=Real.pi ∧
      L h a=3*Real.pi/10 ∧ L h b=11*Real.pi/30 ∧ 2*D h b=(2+w)*D h a ∧
      0 < 3+B-4*A ∧ (3+B-4*A)*h^2 = 1+B-2*A^2 := by
  let t := Real.tan (3*Real.pi/10)
  let u := Real.tan (11*Real.pi/30)
  obtain ⟨st,ut⟩ : t^2 = 1+2*Real.sqrt 5/5 ∧ u*(Real.sqrt 3*t-1) = Real.sqrt 3+t :=
    baseline_raw
  obtain ⟨⟨tl,_⟩,⟨ul,_⟩⟩ :
      (1.37638192 ≤ t ∧ t ≤ 1.37638193) ∧ (2.2460367 ≤ u ∧ u ≤ 2.2460368) :=
    sharp_angles
  have tp : 0 < t := by linarith only [tl]
  have up : 0 < u := by linarith only [ul]
  let h := Real.sqrt (t^2*u/(u+2*t))
  have hp : 0 < h := by unfold h; positivity
  have hs : h^2 = t^2*u/(u+2*t) := Real.sq_sqrt (by positivity)
  have ht : h^2*(u+2*t) = t^2*u := (eq_div_iff (by positivity)).mp hs
  have lt : h < t := by
    by_contra! bad
    have e : t^2 ≤ h^2 := by linarith only [mul_le_mul bad bad tp.le hp.le]
    linarith only [ht,mul_le_mul_of_nonneg_right e up.le,mul_pos (sq_pos_of_ne_zero hp.ne') tp]
  have gt : 1 < t/h := by rw [lt_div_iff₀ hp]; linarith only [lt]
  have dn : 1-(t/h)^2 ≠ 0 := by nlinarith only [gt]
  have eq : 2*(t/h)/(1-(t/h)^2) = -(u/h) := by
    rw [div_eq_iff dn]
    field_simp
    <;> linarith only [ht]
  let a := Real.arctan (t/h)
  let b := Real.arctan (u/h)
  have ha : acute a := ⟨Real.arctan_nonneg.mpr (by positivity), Real.arctan_lt_pi_div_two _⟩
  have hb : acute b := ⟨Real.arctan_nonneg.mpr (by positivity), Real.arctan_lt_pi_div_two _⟩
  have ap : 0 < D h a := div_pos hp (den_pos h ha)
  let w := 2 * D h b / D h a - 2
  refine ⟨h,a,b,w,hp,ha,hb,?_,?_,?_,?_,?_⟩
  · unfold a b
    rw [Real.two_mul_arctan_add_pi gt, eq, Real.arctan_neg]
    ring
  · unfold L a
    rw [Real.tan_arctan,show h*(t/h)=t by field_simp]
    unfold t
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  · unfold L b
    rw [Real.tan_arctan,show h*(u/h)=u by field_simp]
    unfold u
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  · unfold w
    field_simp
    <;> ring
  · try dsimp only
    have ea := base_dot tp st
    try dsimp only at ea
    rw [ea]
    exact base_height_aux st ut (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num)) ht

end MO435078.Angle
end

-- Source module: G435078BaselineV3
section
namespace MO435078.Octant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

def span3 (v p q r : E) : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ v = a • p + b • q + c • r

theorem side {p q m n : ℝ} (hp : 1 < p*q) (hm : m ≤ p*n) (hn : n ≤ q*m) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ m = r+p*s ∧ n = q*r+s := by
  have h := sub_pos.mpr hp
  refine ⟨(p*n-m)/(p*q-1), (q*m-n)/(p*q-1),
    div_nonneg (sub_nonneg.mpr hm) h.le, div_nonneg (sub_nonneg.mpr hn) h.le, ?_, ?_⟩
  all_goals
    rw [← mul_div_assoc, ← add_div]
    apply (eq_div_iff h.ne').2
    ring

theorem split_octant (i j k : E) {x y z f : ℝ} (hf : 1 < f)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxz : x ≤ z) (hyz : y ≤ z) :
    let M := x • i + y • j + z • k
    let V := j + f • k
    let U := f • i + k
    let P := i + j + k
    let Q := i + f^2 • k
    let R := -i + f^2 • k
    let S := f^2 • j + k
    span3 M V Q R ∨ span3 M V P Q ∨ span3 M V P S ∨ span3 M U P Q := by
  dsimp only
  have fp : 0 < f := by linarith
  have ff : 1 < f^2 := by nlinarith
  have f3 : 1 < f^2*f := by
    linarith only [mul_lt_mul_of_pos_right ff fp,hf]
  by_cases hz : f*y + f^2*x ≤ z
  · let d := (z-f*y-f^2*x)/(2*f^2)
    have hd : 0 ≤ d := div_nonneg (by linarith only [hz]) (by positivity)
    have he : z = f*y + f^2*(x+2*d) := by
      unfold d
      field_simp
      <;> ring
    left
    refine ⟨y,x+d,d,hy,add_nonneg hx hd,hd,?_⟩
    rw [he]
    module
  right
  have dp : 0 < f+f^2-1 := by linarith
  let d := (f*y+f^2*x-z)/(f+f^2-1)
  have hd : 0 ≤ d := div_nonneg (by linarith only [hz]) dp.le
  have eq : d*(f+f^2-1) = f*y+f^2*x-z := div_mul_cancel₀ _ dp.ne'
  by_cases dx : d ≤ x
  · by_cases dy : d ≤ y
    · left
      refine ⟨y-d,d,x-d,sub_nonneg.mpr dy,hd,sub_nonneg.mpr dx,?_⟩
      have ez : z = f*(y-d)+d+f^2*(x-d) := by linarith only [eq]
      rw [ez]
      module
    · right; right
      have hn : z-y ≤ f^2*(x-y) := by
        linarith only [eq,mul_lt_mul_of_pos_right (lt_of_not_ge dy) dp]
      have hm : x-y ≤ f*(z-y) := by
        linarith only [hxz,mul_nonneg (sub_nonneg.mpr hf.le) (sub_nonneg.mpr hyz)]
      obtain ⟨r,s,hr,hs,em,en⟩ := side (p := f) (q := f^2)
        (by linarith only [f3]) hm hn
      refine ⟨s,y,r,hs,hy,hr,?_⟩
      rw [show x = y+r+f*s by linarith only [em], show z = y+f^2*r+s by linarith only [en]]
      module
  · right; left
    have hn : z-x ≤ f*(y-x) := by
      linarith only [eq,mul_lt_mul_of_pos_right (lt_of_not_ge dx) dp]
    have hm : y-x ≤ f^2*(z-x) := by
      linarith only [hyz,mul_nonneg (sub_nonneg.mpr ff.le) (sub_nonneg.mpr hxz)]
    obtain ⟨r,s,hr,hs,em,en⟩ := side f3 hm hn
    refine ⟨r,x,s,hr,hx,hs,?_⟩
    rw [show y = x+r+f^2*s by linarith only [em], show z = x+f*r+s by linarith only [en]]
    module

theorem gram_lower {A B h a b c : ℝ}
    (hb : B ≤ 1) (hp : 0 < 3+B-4*A)
    (hh : (3+B-4*A)*h^2 = 1+B-2*A^2) :
    h^2*(a+b+c)^2 ≤ a^2+b^2+c^2+2*A*a*(b+c)+2*B*b*c := by
  apply le_of_mul_le_mul_left _ hp
  have sum := sq_nonneg (2*(1-A)*a - (1+B-2*A)*(b+c))
  have dif := mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hb)) (sq_nonneg (b-c))
  linarith only [sum,dif, congrArg (fun x : ℝ => x * (a+b+c)^2) hh]

theorem cone_support {v i j k : E} {A B h : ℝ} (hn : ‖v‖ = 1)
    (hi : ‖i‖ = 1) (hj : ‖j‖ = 1) (hk : ‖k‖ = 1)
    (ij : ⟪i,j⟫_ℝ = A) (ik : ⟪i,k⟫_ℝ = A) (jk : ⟪j,k⟫_ℝ = B)
    (hp : 0 < 3+B-4*A) (hh : (3+B-4*A)*h^2 = 1+B-2*A^2)
    (hv : span3 v i j k) :
    h ≤ ⟪v,i⟫_ℝ ∨ h ≤ ⟪v,j⟫_ℝ ∨ h ≤ ⟪v,k⟫_ℝ := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := hv
  have vv : ⟪v,v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  have eq : a*⟪v,i⟫_ℝ + b*⟪v,j⟫_ℝ + c*⟪v,k⟫_ℝ = 1 := by
    calc
      _ = ⟪v,a • i + b • j + c • k⟫_ℝ := by
        simp only [inner_add_right,real_inner_smul_right]
      _ = 1 := by rw [← he,vv]
  have gg : a^2+b^2+c^2+2*A*a*(b+c)+2*B*b*c = 1 := by
    rw [he] at vv
    simp only [inner_add_left, inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hi,hj,hk,real_inner_comm i j,real_inner_comm i k,
      real_inner_comm j k,ij,ik,jk] at vv
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
      abs_of_nonneg hc, hi, hj, hk, mul_one] at vv
    linarith only [vv]
  have hB : B ≤ 1 := by rw [← jk]; exact real_inner_le_one_of_norm_eq_one hj hk
  have eb := gram_lower (a := a) (b := b) (c := c) hB hp hh
  have e : h*(a+b+c) ≤ 1 := by
    by_contra! bad
    linarith only [eb,gg,mul_pos (sub_pos.mpr bad) (show 0 < h*(a+b+c)+1 by linarith)]
  by_contra! bad
  have d1 := mul_nonneg ha (sub_nonneg.mpr bad.1.le)
  have d2 := mul_nonneg hb (sub_nonneg.mpr bad.2.1.le)
  have d3 := mul_nonneg hc (sub_nonneg.mpr bad.2.2.le)
  rcases ha.eq_or_lt with ea|pa
  · rcases hb.eq_or_lt with eb'|pb
    · rcases hc.eq_or_lt with ec|pc
      · rw [← ea,← eb',← ec] at eq
        norm_num at eq
      · linarith only [eq,e,d1,d2,mul_pos pc (sub_pos.mpr bad.2.2)]
    · linarith only [eq,e,d1,d3,mul_pos pb (sub_pos.mpr bad.2.1)]
  · linarith only [eq,e,d2,d3,mul_pos pa (sub_pos.mpr bad.1)]

end MO435078.Octant

 
namespace MO435078.Octant
open OMA.S_mo_435078
open scoped InnerProductSpace
noncomputable section

def φ : ℝ := (1+Real.sqrt 5)/2

theorem φgt : 1 < φ := by
  unfold φ
  nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem φsq : φ^2 = φ+1 := by
  unfold φ
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

def bit (x : ℝ) : Prop := x = 1 ∨ x = -1

structure Frame (i j k : Space) : Prop where
  ii : ⟪i,i⟫_ℝ = 1
  jj : ⟪j,j⟫_ℝ = 1
  kk : ⟪k,k⟫_ℝ = 1
  ij : ⟪i,j⟫_ℝ = 0
  jk : ⟪j,k⟫_ℝ = 0
  ki : ⟪k,i⟫_ℝ = 0
  v : ∀ a b : ℝ, bit a → bit b → a • j + (b*φ) • k ∈ vertices
  u : ∀ a b : ℝ, bit a → bit b → (b*φ) • i + a • k ∈ vertices
  w : ∀ a b : ℝ, bit a → bit b → a • i + (b*φ) • j ∈ vertices

theorem Frame.rotate {i j k : Space} (h : Frame i j k) : Frame j k i := by
  refine ⟨h.jj,h.kk,h.ii,h.jk,h.ki,h.ij,?_,?_,?_⟩
  · intro a b ha hb
    rw [add_comm]
    exact h.u a b ha hb
  · intro a b ha hb
    rw [add_comm]
    exact h.w a b ha hb
  · exact h.v

theorem bit_sq {a : ℝ} (ha : bit a) : a*a = 1 := by
  rcases ha with rfl|rfl <;> norm_num

theorem bit_mul {a b : ℝ} (ha : bit a) (hb : bit b) : bit (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [bit]

theorem signedFrame {a b c : ℝ} (ha : bit a) (hb : bit b) (hc : bit c) :
    Frame (point a 0 0) (point 0 b 0) (point 0 0 c) := by
  constructor
  · simp only [PiLp.inner_apply]
    simpa [point,Fin.sum_univ_succ,bit_sq ha,bit] using ha
  · simp only [PiLp.inner_apply]
    simpa [point,Fin.sum_univ_succ,bit_sq hb,bit] using hb
  · simp only [PiLp.inner_apply]
    simpa [point,Fin.sum_univ_succ,bit_sq hc,bit] using hc
  · simp [point,PiLp.inner_apply,Fin.sum_univ_succ]
  · simp [point,PiLp.inner_apply,Fin.sum_univ_succ]
  · simp [point,PiLp.inner_apply,Fin.sum_univ_succ]
  · intro s t hs ht
    refine ⟨s*b,t*c,bit_mul hs hb,bit_mul ht hc,Or.inl ?_⟩
    ext r
    fin_cases r <;> simp [point,φ] <;> ring
  · intro s t hs ht
    refine ⟨s*c,t*a,bit_mul hs hc,bit_mul ht ha,Or.inr (Or.inl ?_)⟩
    ext r
    fin_cases r <;> simp [point,φ] <;> ring
  · intro s t hs ht
    refine ⟨s*a,t*b,bit_mul hs ha,bit_mul ht hb,Or.inr (Or.inr ?_)⟩
    ext r
    fin_cases r <;> simp [point,φ] <;> ring

theorem bit_choice (x : ℝ) : ∃ a : ℝ, bit a ∧ |x| * a = x := by
  rcases le_total 0 x with hx|hx
  · exact ⟨1,Or.inl rfl,by rw [abs_of_nonneg hx,mul_one]⟩
  · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos hx]; ring⟩

theorem frame_choice (v : Space) :
    ∃ (i j k : Space) (x y z : ℝ), Frame i j k ∧ 0 ≤ x ∧ 0 ≤ y ∧
      x ≤ z ∧ y ≤ z ∧ v=x • i + y • j + z • k := by
  obtain ⟨a,ha,ea⟩ := bit_choice (v 0)
  obtain ⟨b,hb,eb⟩ := bit_choice (v 1)
  obtain ⟨c,hc,ec⟩ := bit_choice (v 2)
  have h := signedFrame ha hb hc
  have he : v = |v 0| • point a 0 0 + |v 1| • point 0 b 0 + |v 2| • point 0 0 c := by
    ext r
    fin_cases r <;> simp [point,ea,eb,ec]
  by_cases hx : |v 0| ≤ |v 2|
  · by_cases hy : |v 1| ≤ |v 2|
    · exact ⟨_,_,_,|v 0|,|v 1|,|v 2|,h,abs_nonneg _,abs_nonneg _,hx,hy,he⟩
    · have yz := le_of_not_ge hy
      refine ⟨_,_,_,|v 2|,|v 0|,|v 1|,h.rotate.rotate,abs_nonneg _,abs_nonneg _,yz,hx.trans yz,?_⟩
      exact he.trans (by ac_rfl)
  · have zx := le_of_not_ge hx
    by_cases hxy : |v 0| ≤ |v 1|
    · refine ⟨_,_,_,|v 2|,|v 0|,|v 1|,h.rotate.rotate,abs_nonneg _,abs_nonneg _,zx.trans hxy,hxy,?_⟩
      exact he.trans (by ac_rfl)
    · refine ⟨_,_,_,|v 1|,|v 2|,|v 0|,h.rotate,abs_nonneg _,abs_nonneg _,le_of_not_ge hxy,zx,?_⟩
      exact he.trans (by ac_rfl)

theorem equal_edge {a b : Space} (ha : ⟪a,a⟫_ℝ=φ+2) (hb : ⟪b,b⟫_ℝ=φ+2)
    (he : ⟪a,b⟫_ℝ=φ) : dist a b = 2 := by
  rw [dist_eq_norm]
  rw [real_inner_self_eq_norm_sq] at ha hb
  have e := norm_sub_sq_real a b
  rw [ha,hb,he] at e
  nlinarith [norm_nonneg (a-b)]

theorem centroid {a b c x : Space} {d : ℝ} (hd : 0 < d)
    (ha : a ∈ vertices) (hb : b ∈ vertices) (hc : c ∈ vertices)
    (aa : ⟪a,a⟫_ℝ=φ+2) (bb : ⟪b,b⟫_ℝ=φ+2) (cc : ⟪c,c⟫_ℝ=φ+2)
    (ab : ⟪a,b⟫_ℝ=φ) (bc : ⟪b,c⟫_ℝ=φ) (ca : ⟪c,a⟫_ℝ=φ)
    (ex : a+b+c=d • x) : radial x ∈ centers := by
  refine Or.inr ⟨a,ha,b,hb,c,hc,equal_edge aa bb ab,
    equal_edge bb cc bc,equal_edge cc aa ca,?_⟩
  rw [ex]
  unfold radial
  rw [norm_smul,Real.norm_of_nonneg hd.le,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ hd.ne',mul_one]

theorem norm_from_dot {x : Space} {n : ℝ} (hn : 0 < n) (hx : ⟪x,x⟫_ℝ=n^2) :
    ‖x‖=n := by rw [norm_eq_sqrt_real_inner,hx,Real.sqrt_sq hn.le]

theorem unit_radial {x : Space} {n : ℝ} (hn : 0 < n) (hx : ‖x‖=n) :
    ‖radial x‖ = 1 := by
  unfold radial
  rw [norm_smul,hx,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']

theorem dot_radial {x y : Space} {n m A : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hx : ‖x‖=n) (hy : ‖y‖=m) (he : ⟪x,y⟫_ℝ=A*(n*m)) :
    ⟪radial x,radial y⟫_ℝ = A := by
  unfold radial
  rw [real_inner_smul_left,real_inner_smul_right,hx,hy,he]
  field_simp
  <;> ring

theorem radial_coeff {x : Space} {n : ℝ} (a : ℝ) (hn : 0 < n) (hx : ‖x‖=n) :
    (a*n) • radial x = a • x := by
  unfold radial
  rw [hx,smul_smul,mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]

theorem pass_cone {v i j k : Space} {n m l A B h : ℝ}
    (hv : ‖v‖ = 1) (hn : 0 < n) (hm : 0 < m) (hl : 0 < l)
    (hi : radial i ∈ centers) (hj : radial j ∈ centers) (hk : radial k ∈ centers)
    (ii : ⟪i,i⟫_ℝ=n^2) (jj : ⟪j,j⟫_ℝ=m^2) (kk : ⟪k,k⟫_ℝ=l^2)
    (ij : ⟪i,j⟫_ℝ=A*(n*m)) (ik : ⟪i,k⟫_ℝ=A*(n*l)) (jk : ⟪j,k⟫_ℝ=B*(m*l))
    (hp : 0 < 3+B-4*A) (hh : (3+B-4*A)*h^2 = 1+B-2*A^2)
    (hs : span3 v i j k) :
    ∃ p ∈ centers, ‖p‖=1 ∧ h ≤ ⟪v,p⟫_ℝ := by
  have ni := norm_from_dot hn ii
  have nj := norm_from_dot hm jj
  have nk := norm_from_dot hl kk
  have ri := unit_radial hn ni
  have rj := unit_radial hm nj
  have rk := unit_radial hl nk
  have hr : span3 v (radial i) (radial j) (radial k) := by
    obtain ⟨a,b,c,ha,hb,hc,he⟩ := hs
    refine ⟨a*n,b*m,c*l,mul_nonneg ha hn.le,mul_nonneg hb hm.le,mul_nonneg hc hl.le,?_⟩
    rw [radial_coeff a hn ni,radial_coeff b hm nj,radial_coeff c hl nk,he]
  rcases cone_support hv ri rj rk (dot_radial hn hm ni nj ij)
      (dot_radial hn hl ni nk ik) (dot_radial hm hl nj nk jk) hp hh hr with h1|h2|h3
  · exact ⟨_,hi,ri,h1⟩
  · exact ⟨_,hj,rj,h2⟩
  · exact ⟨_,hk,rk,h3⟩

end
end MO435078.Octant

 
namespace MO435078.Octant
open OMA.S_mo_435078
open scoped InnerProductSpace
noncomputable section

set_option maxHeartbeats 1500000 in
theorem cover {h : ℝ} (v : Space) (hv : ‖v‖ = 1)
    (hp : 0 < 3+Real.sqrt 5/3-4*(φ^2/(Real.sqrt 3*Real.sqrt (φ+2))))
    (hh : (3+Real.sqrt 5/3-4*(φ^2/(Real.sqrt 3*Real.sqrt (φ+2))))*h^2 =
      1+Real.sqrt 5/3-2*(φ^2/(Real.sqrt 3*Real.sqrt (φ+2)))^2) :
    ∃ p ∈ centers, ‖p‖=1 ∧ h ≤ ⟪v,p⟫_ℝ := by
  obtain ⟨i,j,k,x,y,z,H,hx,hy,hxz,hyz,he⟩ := frame_choice v
  let V := j + φ • k
  let U := φ • i + k
  let W := i + φ • j
  let V' := -j + φ • k
  let U' := -(φ • i) + k
  let W' := -i + φ • j
  let P := i + j + k
  let Q := i + φ^2 • k
  let R := -i + φ^2 • k
  let S := φ^2 • j + k
  have one : bit 1 := Or.inl rfl
  have neg : bit (-1) := Or.inr rfl
  have hvv : V ∈ vertices := by simpa [V] using H.v 1 1 one one
  have huu : U ∈ vertices := by simpa [U] using H.u 1 1 one one
  have hww : W ∈ vertices := by simpa [W] using H.w 1 1 one one
  have hvv' : V' ∈ vertices := by simpa [V'] using H.v (-1) 1 neg one
  have huu' : U' ∈ vertices := by simpa [U'] using H.u 1 (-1) one neg
  have hww' : W' ∈ vertices := by simpa [W'] using H.w (-1) 1 neg one
  have hf : 0 < φ := by linarith only [φgt]
  have f3 : φ^3 = 2*φ+1 := by linear_combination (φ+1) * φsq
  have f4 : φ^4 = 3*φ+2 := by linear_combination (φ^2+φ+2) * φsq
  have ji : ⟪j,i⟫_ℝ=0 := (real_inner_comm i j).trans H.ij
  have kj : ⟪k,j⟫_ℝ=0 := (real_inner_comm j k).trans H.jk
  have ik : ⟪i,k⟫_ℝ=0 := (real_inner_comm k i).trans H.ki
  have dots :
      ⟪V,V⟫_ℝ=φ+2 ∧
      ⟪U,U⟫_ℝ=φ+2 ∧
      ⟪W,W⟫_ℝ=φ+2 ∧
      ⟪V',V'⟫_ℝ=φ+2 ∧
      ⟪U',U'⟫_ℝ=φ+2 ∧
      ⟪W',W'⟫_ℝ=φ+2 ∧
      ⟪V,U⟫_ℝ=φ ∧
      ⟪U,W⟫_ℝ=φ ∧
      ⟪W,V⟫_ℝ=φ ∧
      ⟪V,V'⟫_ℝ=φ ∧
      ⟪V',U⟫_ℝ=φ ∧
      ⟪U,V⟫_ℝ=φ ∧
      ⟪V',U'⟫_ℝ=φ ∧
      ⟪U',V⟫_ℝ=φ ∧
      ⟪W,W'⟫_ℝ=φ ∧
      ⟪W',V⟫_ℝ=φ ∧
      ⟪V,W⟫_ℝ=φ ∧
      ⟪P,P⟫_ℝ=3 ∧
      ⟪Q,Q⟫_ℝ=3*φ^2 ∧
      ⟪R,R⟫_ℝ=3*φ^2 ∧
      ⟪S,S⟫_ℝ=3*φ^2 ∧
      ⟪V,P⟫_ℝ=φ^2 ∧
      ⟪U,P⟫_ℝ=φ^2 ∧
      ⟪V,Q⟫_ℝ=φ^3 ∧
      ⟪V,R⟫_ℝ=φ^3 ∧
      ⟪V,S⟫_ℝ=φ^3 ∧
      ⟪U,Q⟫_ℝ=φ^3 ∧
      ⟪P,Q⟫_ℝ=1+φ^2 ∧
      ⟪P,S⟫_ℝ=1+φ^2 ∧
      ⟪Q,R⟫_ℝ=φ^4-1 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      simp only [V,U,W,V',U',W',P,Q,R,S,inner_add_left,inner_add_right,
        inner_neg_left,inner_neg_right,real_inner_smul_left,real_inner_smul_right,
        H.ii,H.jj,H.kk,H.ij,H.jk,H.ki,ji,kj,ik]
      <;> linarith only [φsq,f3,f4]
  obtain ⟨eVV,eUU,eWW,eVaVa,eUaUa,eWaWa,eVU,eUW,eWV,eVVa,eVaU,eUV,eVaUa,eUaV,eWWa,eWaV,eVW,ePP,eQQ,eRR,eSS,eVP,eUP,eVQ,eVR,eVS,eUQ,ePQ,ePS,eQR⟩ := dots
  have mv : radial V ∈ centers := Or.inl ⟨V,hvv,rfl⟩
  have mu : radial U ∈ centers := Or.inl ⟨U,huu,rfl⟩
  have mp : radial P ∈ centers := by
    apply centroid (show 0 < φ^2 by positivity) hvv huu hww eVV eUU eWW eVU eUW eWV
    unfold V U W P
    rw [φsq]
    module
  have f3' : φ*φ^2=2*φ+1 := by linarith only [f3]
  have mq : radial Q ∈ centers := by
    apply centroid hf hvv hvv' huu eVV eVaVa eUU eVVa eVaU eUV
    unfold V V' U Q
    rw [smul_add,smul_smul,f3']
    module
  have mr : radial R ∈ centers := by
    apply centroid hf hvv hvv' huu' eVV eVaVa eUaUa eVVa eVaUa eUaV
    unfold V V' U' R
    rw [smul_add,smul_smul,f3']
    module
  have ms : radial S ∈ centers := by
    apply centroid hf hww hww' hvv eWW eWaWa eVV eWWa eWaV eVW
    unfold W W' V S
    rw [smul_add,smul_smul,f3']
    module
  let n := Real.sqrt (φ+2)
  let s := Real.sqrt 3
  let A := φ^2/(s*n)
  let B := Real.sqrt 5/3
  have np : 0 < n := by unfold n; positivity
  have sp : 0 < s := by unfold s; positivity
  have fs := mul_pos hf sp
  have ns : n^2=φ+2 := Real.sq_sqrt (by positivity)
  have ss : s^2=3 := Real.sq_sqrt (by norm_num)
  have fs2 : (φ*s)^2 = 3*φ^2 := by rw [mul_pow,ss]; ring
  have a1 : A*(n*s)=φ^2 := by unfold A; field_simp <;> ring
  have a2 : A*(n*(φ*s))=φ^3 := by
    linear_combination φ*a1
  have be : B=(2*φ-1)/3 := by unfold B φ; ring
  have b1 : B*(s*(φ*s))=1+φ^2 := by
    rw [be,show s*(φ*s)=φ*s^2 by ring,ss]
    linarith only [φsq,f3]
  have b2 : B*((φ*s)*(φ*s))=φ^4-1 := by
    rw [be,← sq,fs2]
    linarith only [φsq,f3,f4]
  rw [← ns] at eVV eUU
  rw [← ss] at ePP
  rw [← fs2] at eQQ eRR eSS
  rw [← a1] at eVP eUP
  rw [← a2] at eVQ eVR eVS eUQ
  rw [← b1] at ePQ ePS
  rw [← b2] at eQR
  have hs := split_octant i j k φgt hx hy hxz hyz
  dsimp only at hs
  rw [← he] at hs
  rcases hs with h1|h2|h3|h4
  · exact pass_cone hv np fs fs mv mq mr eVV eQQ eRR eVQ eVR eQR hp hh h1
  · exact pass_cone hv np sp fs mv mp mq eVV ePP eQQ eVP eVQ ePQ hp hh h2
  · exact pass_cone hv np sp fs mv mp ms eVV ePP eSS eVP eVS ePS hp hh h3
  · exact pass_cone hv np sp fs mu mp mq eUU ePP eQQ eUP eUQ ePQ hp hh h4

end
end MO435078.Octant

 
namespace MO435078.Octant
open OMA.S_mo_435078
open scoped InnerProductSpace

theorem radius_lower_point {C : Set Space} (hC : C.Nonempty)
    (hs : C ⊆ Metric.sphere (0 : Space) 1) (v : Space) (hv : ‖v‖ = 1) :
    Metric.infDist v C ≤ coveringRadius C := by
  obtain ⟨p,hp⟩ := hC
  have np : ‖p‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hs hp
  unfold coveringRadius
  refine le_csSup ?_ ⟨v,by simpa only [Metric.mem_sphere,dist_zero_right] using hv,rfl⟩
  refine ⟨2,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have nx : ‖x‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hx
  change Metric.infDist x C ≤ 2
  apply (Metric.infDist_le_dist_of_mem hp).trans
  rw [dist_eq_norm]
  exact (norm_sub_le x p).trans (by rw [nx,np]; norm_num)

theorem better_support {C : Set Space} (hC : C.Nonempty)
    (hs : C ⊆ Metric.sphere (0 : Space) 1) (better : coveringRadius C < coveringRadius centers)
    {h : ℝ} (hu : h < 1)
    (hp : 0 < 3+Real.sqrt 5/3-4*(φ^2/(Real.sqrt 3*Real.sqrt (φ+2))))
    (hh : (3+Real.sqrt 5/3-4*(φ^2/(Real.sqrt 3*Real.sqrt (φ+2))))*h^2 =
      1+Real.sqrt 5/3-2*(φ^2/(Real.sqrt 3*Real.sqrt (φ+2)))^2) :
    ∃ g : ℝ, h < g ∧ ∀ v : Space, ‖v‖ = 1 → ∃ p ∈ C, g < ⟪v,p⟫_ℝ := by
  obtain ⟨p₀,hp₀⟩ := hC
  have n₀ : ‖p₀‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hs hp₀
  have hC' : C.Nonempty := ⟨p₀,hp₀⟩
  let r := Real.sqrt (2-2*h)
  have rs : r^2 = 2-2*h := Real.sq_sqrt (by linarith only [hu])
  have rp : 0 < r := Real.sqrt_pos.mpr (by linarith only [hu])
  have upper : coveringRadius centers ≤ r := by
    unfold coveringRadius
    apply csSup_le
    · exact ⟨_,p₀,hs hp₀,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      have nx : ‖x‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hx
      obtain ⟨p,hpc,np,dot⟩ := cover x nx hp hh
      change Metric.infDist x centers ≤ r
      apply (Metric.infDist_le_dist_of_mem hpc).trans
      rw [dist_eq_norm]
      have ee := norm_sub_sq_real x p
      rw [nx,np] at ee
      by_contra! bad
      linarith only [ee,dot,rs,mul_pos (sub_pos.mpr bad)
        (add_pos_of_pos_of_nonneg rp (norm_nonneg (x-p)))]
  have nonneg : 0 ≤ coveringRadius C := Metric.infDist_nonneg.trans
    (radius_lower_point hC' hs p₀ n₀)
  let d := (coveringRadius C+r)/2
  have dl : coveringRadius C < d := by unfold d; linarith only [better,upper]
  have dr : d < r := by unfold d; linarith only [better,upper]
  have dp : 0 < d := nonneg.trans_lt dl
  refine ⟨1-d^2/2,?_,?_⟩
  · linarith only [rs,mul_pos (sub_pos.mpr dr) (add_pos rp dp)]
  · intro v hv
    obtain ⟨p,pc,dd⟩ := (Metric.infDist_lt_iff hC').mp
      ((radius_lower_point hC' hs v hv).trans_lt dl)
    have np : ‖p‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hs pc
    refine ⟨p,pc,?_⟩
    rw [dist_eq_norm] at dd
    have ee := norm_sub_sq_real v p
    rw [hv,np] at ee
    linarith only [ee,mul_pos (sub_pos.mpr dd)
      (add_pos_of_pos_of_nonneg dp (norm_nonneg (v-p)))]

end MO435078.Octant
end

-- Source module: G435078BetterDataV2
section
namespace MO435078
open OMA.S_mo_435078
open scoped InnerProductSpace

theorem better_cover_data
    (C : Finset Space) (hcard : C.card = 32)
    (hs : (↑C : Set Space) ⊆ Metric.sphere (0 : Space) 1)
    (hb : coveringRadius (↑C : Set Space) < coveringRadius centers) :
    ∃ h a b w g : ℝ,
      0.9226 ≤ h ∧ h ≤ 0.92261 ∧ 0.05649 ≤ w ∧ w ≤ 0.056492 ∧ h < g ∧
      Angle.acute a ∧ Angle.acute b ∧ b + 2*a = Real.pi ∧
      Angle.L h a = 3*Real.pi/10 ∧ Angle.L h b = 11*Real.pi/30 ∧
      2*Angle.D h b = (2+w)*Angle.D h a ∧
      ∀ v : Space, ‖v‖ = 1 → ∃ p ∈ C, g < ⟪v,p⟫_ℝ := by
  have hex : (↑C : Set Space).Nonempty := by
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < C.card by rw [hcard]; decide)
    exact ⟨p,hp⟩
  obtain ⟨h,a,b,w,hh,ha,hba,hsum,hal,hbl,bal,dd,eq⟩ := Angle.baseline
  obtain ⟨⟨hl,hu⟩,wl,wu⟩ := Angle.base_constants hh ha hba hsum hal hbl bal
  have hu1 : h < 1 := by linarith only [hu]
  rcases Octant.better_support hex hs hb hu1 dd eq with ⟨g,hg,hsup⟩
  exact ⟨h,a,b,w,g,hl,hu,wl,wu,hg,ha,hba,hsum,hal,hbl,bal,hsup⟩

end MO435078
end

-- Source module: G435078ChartV2
section
namespace MO435078.TangentPlane
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def depth (p q : E) : ℝ := 1 - ⟪p, q⟫_ℝ
noncomputable def chart (p q : E) : E :=
  (depth p q)⁻¹ • (q - ⟪p, q⟫_ℝ • p)

theorem depth_pos {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : p ≠ q) :
    0 < depth p q := by
  have hnorm : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have he := norm_sub_sq_real p q
  rw [hp, hq] at he
  unfold depth
  nlinarith [sq_pos_of_pos hnorm]

theorem chart_in_plane {p q : E} (hp : ‖p‖ = 1) : ⟪p, chart p q⟫_ℝ = 0 := by
  simp [chart, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hp]

theorem chart_back {p q : E} (h : depth p q ≠ 0) :
    q - p = depth p q • (chart p q - p) := by
  rw [chart, smul_sub, smul_smul, mul_inv_cancel₀ h, one_smul]
  unfold depth
  module

theorem chart_height {p q : E} (n : E) (h : depth p q ≠ 0) :
    ⟪n, q⟫_ℝ - ⟪n, p⟫_ℝ = depth p q * (⟪n, chart p q⟫_ℝ - ⟪n, p⟫_ℝ) := by
  calc
    _ = ⟪n, q - p⟫_ℝ := by rw [inner_sub_right]
    _ = ⟪n, depth p q • (chart p q - p)⟫_ℝ := by rw [chart_back h]
    _ = _ := by rw [real_inner_smul_right, inner_sub_right]

theorem chart_height_le_iff {p q : E} (n : E) (h : 0 < depth p q) :
    ⟪n, q⟫_ℝ ≤ ⟪n, p⟫_ℝ ↔ ⟪n, chart p q⟫_ℝ ≤ ⟪n, p⟫_ℝ := by
  constructor
  · intro hq
    by_contra! hc
    have hz := mul_pos h (sub_pos.mpr hc)
    linarith only [hz, hq, chart_height n h.ne']
  · intro hc
    have hz := mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr hc)
    linarith only [hz, chart_height n h.ne']

theorem chart_height_eq_iff {p q : E} (n : E) (h : 0 < depth p q) :
    ⟪n, q⟫_ℝ = ⟪n, p⟫_ℝ ↔ ⟪n, chart p q⟫_ℝ = ⟪n, p⟫_ℝ := by
  rw [← sub_eq_zero, chart_height n h.ne', mul_eq_zero]
  simpa [h.ne', sub_eq_zero]

end MO435078.TangentPlane
end

-- Source module: G435078Support
section
namespace MO435078.TangentPlane
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem chart_normal_project {p q n : E} (hp : ‖p‖ = 1) :
    ⟪n - ⟪n, p⟫_ℝ • p, p⟫_ℝ = 0 ∧
    ⟪n - ⟪n, p⟫_ℝ • p, chart p q⟫_ℝ = ⟪n, chart p q⟫_ℝ := by
  constructor
  · simp [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
  · simp [inner_sub_left, real_inner_smul_left, chart_in_plane hp]

theorem support_lift {p q u : E} {c : ℝ}
    (hp : ‖p‖ = 1) (hup : ⟪u,p⟫_ℝ = 0) (hd : 0 < depth p q) :
    ⟪u + c • p, p⟫_ℝ = c ∧
    (⟪u + c • p, q⟫_ℝ ≤ c ↔ ⟪u, chart p q⟫_ℝ ≤ c) ∧
    (⟪u + c • p, q⟫_ℝ = c ↔ ⟪u, chart p q⟫_ℝ = c) := by
  have hbase : ⟪u + c • p, p⟫_ℝ = c := by
    simp [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp, hup]
  have hplane : ⟪u + c • p, chart p q⟫_ℝ = ⟪u, chart p q⟫_ℝ := by
    simp [inner_add_left, real_inner_smul_left, chart_in_plane hp]
  constructor
  · exact hbase
  · constructor
    · simpa only [hbase, hplane] using (chart_height_le_iff (u + c • p) hd)
    · simpa only [hbase, hplane] using (chart_height_eq_iff (u + c • p) hd)

theorem chart_straddles {ι : Type*} (X : ι → E) (i : ι) {h : ℝ}
    (hu : ∀ j, ‖X j‖ = 1) (hx : Function.Injective X)
    (hpos : 0 < h) (hcover : ∀ u : E, ‖u‖ = 1 → ∃ j, h ≤ ⟪u, X j⟫_ℝ)
    (u : E) (hu1 : ‖u‖ = 1) (htan : ⟪u, X i⟫_ℝ = 0) :
    (∃ j, j ≠ i ∧ 0 < ⟪u, chart (X i) (X j)⟫_ℝ) ∧
    (∃ j, j ≠ i ∧ ⟪u, chart (X i) (X j)⟫_ℝ < 0) := by
  obtain ⟨j, hj⟩ := hcover u hu1
  have hjpos := hpos.trans_le hj
  have hji : j ≠ i := by
    rintro rfl
    linarith only [hjpos, htan]
  have hjd := depth_pos (hu i) (hu j) (fun e => hji (hx e).symm)
  obtain ⟨k, hk⟩ := hcover (-u) (by simpa only [norm_neg] using hu1)
  have hkneg : ⟪u, X k⟫_ℝ < 0 := by
    rw [inner_neg_left] at hk
    linarith only [hk, hpos]
  have hki : k ≠ i := by
    rintro rfl
    linarith only [hkneg, htan]
  have hkd := depth_pos (hu i) (hu k) (fun e => hki (hx e).symm)
  constructor
  · refine ⟨j, hji, ?_⟩
    by_contra! hc
    have hval := (chart_height_le_iff u hjd).mpr (by simpa only [htan] using hc)
    linarith only [hval, htan, hjpos]
  · refine ⟨k, hki, ?_⟩
    by_contra! hc
    have hval := chart_height u hkd.ne'
    rw [htan, sub_zero, sub_zero] at hval
    linarith only [hkneg, hval, mul_nonneg hkd.le hc]

end MO435078.TangentPlane
end

-- Source module: G435078ChartInjectiveV2
section
namespace MO435078.TangentPlane
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem depth_mul_chartNorm {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hne : p ≠ q) : depth p q * (1 + ‖chart p q‖^2) = 2 := by
  have hd := depth_pos hp hq hne
  have h := norm_sub_sq_real p q
  rw [hp, hq] at h
  have hs := norm_sub_sq_real (chart p q) p
  rw [real_inner_comm p (chart p q), chart_in_plane hp, hp] at hs
  have hr := congrArg (fun v : E => ‖v‖^2) (chart_back hd.ne')
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_pow] at hr
  have hnorm := norm_sub_rev p q
  rw [hnorm] at h
  have aux : ‖q - p‖^2 = 2 * depth p q := by
    unfold depth
    linarith only [h]
  rw [aux, hs] at hr
  have he : depth p q * (depth p q * (1 + ‖chart p q‖^2)) =
      depth p q * 2 := by linear_combination -hr
  exact mul_left_cancel₀ hd.ne' he

theorem chart_injective_unit {p q r : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hr : ‖r‖ = 1) (hqne : p ≠ q) (hrne : p ≠ r)
    (he : chart p q = chart p r) : q = r := by
  have a := depth_mul_chartNorm hp hq hqne
  have b := depth_mul_chartNorm hp hr hrne
  rw [he] at a
  have hpos : 0 < 1 + ‖chart p r‖^2 := by positivity
  have eq : depth p q = depth p r := mul_right_cancel₀ hpos.ne' (a.trans b.symm)
  have hq' := chart_back (depth_pos hp hq hqne).ne'
  have hr' := chart_back (depth_pos hp hr hrne).ne'
  rw [eq, he] at hq'
  have hc := congrArg (fun v : E => v + p) (hq'.trans hr'.symm)
  simpa only [sub_add_cancel] using hc

end MO435078.TangentPlane
end

-- Source module: G435078SupportStable
section
namespace MO435078
open OMA.S_mo_435078
open scoped InnerProductSpace

 

theorem support_stable {ι : Type*} (X Y : ι → Space) {h g ε : ℝ}
    (hm : h + ε < g) (close : ∀ i, ‖Y i - X i‖ ≤ ε)
    (cover : ∀ v : Space, ‖v‖ = 1 → ∃ i, g < ⟪v,X i⟫_ℝ) :
    ∀ v : Space, ‖v‖ = 1 → ∃ i, h < ⟪v,Y i⟫_ℝ := by
  intro v hv
  obtain ⟨i,hi⟩ := cover v hv
  have gain := real_inner_le_norm v (X i - Y i)
  rw [inner_sub_right, hv, one_mul, norm_sub_rev] at gain
  exact ⟨i, by linarith only [gain,close i,hi,hm]⟩

end MO435078
end

-- Source module: G435078GenericParameterV2
section
namespace MO435078.GenericCurve
open Polynomial

noncomputable def test (a b c : ℝ) : Polynomial ℝ :=
  C a * (1 - X^2 - X^4) + C b * X + C c * X^2

theorem eval_test (a b c t : ℝ) :
    (test a b c).eval t = a * (1-t^2-t^4) + b*t + c*t^2 := by simp [test]

theorem test_ne_zero {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    test a b c ≠ 0 := by
  intro hh
  have ev (t : ℝ) : a * (1-t^2-t^4) + b*t + c*t^2 = 0 := by
    rw [← eval_test, hh, eval_zero]
  have h0 := ev 0
  have hp := ev 1
  have hm := ev (-1)
  norm_num at h0 hp hm
  have hb : b = 0 := by linarith
  have hc : c = 0 := by linarith
  simpa [h0,hb,hc] using h

 

theorem choose_parameter {ι : Type*} [Finite ι] (a b c : ι → ℝ)
    (h : ∀ i, a i ≠ 0 ∨ b i ≠ 0 ∨ c i ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, t ∈ Set.Ioo 0 δ ∧ ∀ i, a i*(1-t^2-t^4)+b i*t+c i*t^2 ≠ 0 := by
  let Z (i : ι) : Set ℝ := { t | (test (a i) (b i) (c i)).IsRoot t }
  have hfin : (⋃ i, Z i).Finite :=
    Set.finite_iUnion fun i => finite_setOfPred_isRoot (test_ne_zero (h i))
  by_contra! hn
  have hsub : Set.Ioo 0 δ ⊆ (⋃ i, Z i) := by
    intro t ht
    obtain ⟨i,hi⟩ := hn t ht
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    change (test (a i) (b i) (c i)).eval t = 0
    rw [eval_test]
    exact hi
  exact (Set.Ioo_infinite hδ) (hfin.subset hsub)

end MO435078.GenericCurve

namespace MO435078.GenericCurve
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def curve (p u v : E) (t : ℝ) : E :=
  (1/(1+t^2+t^4)) • ((1-t^2-t^4) • p + (2*t) • u + (2*t^2) • v)

theorem continuous_curve (p u v : E) : Continuous (curve p u v) := by
  unfold curve
  have h (t : ℝ) : 1+t^2+t^4 ≠ 0 := by positivity
  fun_prop (disch := exact h _)

theorem curve_zero (p u v : E) : curve p u v 0 = p := by simp [curve]

theorem curve_unit {p u v : E} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpu : ⟪p,u⟫_ℝ = 0) (hpv : ⟪p,v⟫_ℝ = 0) (huv : ⟪u,v⟫_ℝ = 0) (t : ℝ) :
    ‖curve p u v t‖ = 1 := by
  let a := 1-t^2-t^4
  let b := 2*t
  let c := 2*t^2
  let d := 1+t^2+t^4
  have hd : 0 < d := by dsimp [d]; positivity
  have hn : ‖a • p + b • u + c • v‖ ^ 2 = d^2 := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
    simp only [real_inner_smul_left, real_inner_smul_right, hpu, hpv, huv,
      mul_zero, zero_add, add_zero, norm_smul, hp, hu, hv, mul_one,
      Real.norm_eq_abs, sq_abs]
    dsimp [a,b,c,d]
    ring
  have hnorm : ‖a • p + b • u + c • v‖ = d := by
    nlinarith only [hn, norm_nonneg (a • p + b • u + c • v), hd]
  change ‖(1/d) • (a • p + b • u + c • v)‖ = 1
  rw [norm_smul, hnorm, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd),
    one_div_mul_cancel hd.ne']

end MO435078.GenericCurve
end

-- Source module: G435078GenericPlanes
section
namespace MO435078.GenericCurve
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem curve_near_avoiding {ι : Type*} [Finite ι] (p u v : E)
    (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i p ≠ 0 ∨ L i u ≠ 0 ∨ L i v ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t > 0, ‖curve p u v t - p‖ < ε ∧ ∀ i, L i (curve p u v t) ≠ 0 := by
  have hcont : ContinuousAt (curve p u v) 0 := (continuous_curve p u v).continuousAt
  obtain ⟨δ, hδ, close⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have coeff (i : ι) : L i p ≠ 0 ∨ 2 * L i u ≠ 0 ∨ 2 * L i v ≠ 0 := by
    rcases hL i with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (mul_ne_zero (by norm_num) h))
    · exact Or.inr (Or.inr (mul_ne_zero (by norm_num) h))
  obtain ⟨t, ht, h⟩ :=
    choose_parameter (fun i => L i p) (fun i => 2 * L i u) (fun i => 2 * L i v) coeff hδ
  have hdist : dist t 0 < δ := by simpa [Real.dist_eq,abs_of_pos ht.1] using ht.2
  refine ⟨t, ht.1, ?_, ?_⟩
  · simpa [curve_zero, dist_eq_norm] using close hdist
  · intro i
    have eqn : L i (curve p u v t) =
        (1/(1+t^2+t^4)) *
          (L i p*(1-t^2-t^4)+(2*L i u)*t+(2*L i v)*t^2) := by
      simp only [curve, map_smul, map_add, smul_eq_mul]
      ring
    rw [eqn]
    exact mul_ne_zero (by positivity) (h i)

end MO435078.GenericCurve
end

-- Source module: G435078GenericBasisV2
section
namespace MO435078.GenericCurve
open OMA.S_mo_435078
open scoped InnerProductSpace

theorem sphere_avoids_finite_planes {ι : Type*} [Finite ι] (p : Space) (hp : ‖p‖ = 1)
    (L : ι → Space →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Space, ‖q‖ = 1 ∧ ‖q - p‖ < ε ∧ ∀ i, L i q ≠ 0 := by
  classical
  let X : Set (Fin 3) := {0}
  have hv : Orthonormal ℝ (X.domRestrict (fun _ : Fin 3 => p)) := by
    letI : Subsingleton X := ⟨fun a b => Subtype.ext
      ((show a.val = 0 from a.property).trans (show b.val = 0 from b.property).symm)⟩
    exact orthonormal_subsingleton_iff.mpr fun _ => hp
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ Space = Fintype.card (Fin 3) by simp [finrank_euclideanSpace_fin])
  have h0 : b 0 = p := hb 0 (by simp [X])
  have coeff (i : ι) : L i p ≠ 0 ∨ L i (b 1) ≠ 0 ∨ L i (b 2) ≠ 0 := by
    by_contra! h
    apply hL i
    apply b.toBasis.ext
    intro j
    change L i (b j) = 0
    fin_cases j
    · change L i (b (0 : Fin 3)) = 0
      rw [h0]
      exact h.1
    · exact h.2.1
    · exact h.2.2
  obtain ⟨t,_,hne,havoid⟩ := curve_near_avoiding p (b 1) (b 2) L coeff hε
  refine ⟨curve p (b 1) (b 2) t, ?_, hne, havoid⟩
  rw [← h0]
  exact curve_unit (b.orthonormal.norm_eq_one 0) (b.orthonormal.norm_eq_one 1)
    (b.orthonormal.norm_eq_one 2) (b.orthonormal.inner_eq_zero (by decide))
    (b.orthonormal.inner_eq_zero (by decide)) (b.orthonormal.inner_eq_zero (by decide)) t

end MO435078.GenericCurve

namespace MO435078.GenericCurve
open Polynomial

noncomputable def affineTest (a b c d : ℝ) : Polynomial ℝ :=
  test a c d - C b * (1 + X^2 + X^4)

theorem eval_affineTest (a b c d t : ℝ) :
    (affineTest a b c d).eval t =
      a*(1-t^2-t^4)+c*t+d*t^2-b*(1+t^2+t^4) := by
  simp [affineTest, eval_test]

theorem affineTest_ne_zero {a b c d : ℝ} (h : a ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    affineTest a b c d ≠ 0 := by
  intro hh
  have ev (t : ℝ) : a*(1-t^2-t^4)+c*t+d*t^2-b*(1+t^2+t^4) = 0 := by
    rw [← eval_affineTest, hh, eval_zero]
  have h0 := ev 0
  have h1 := ev 1
  have hm := ev (-1)
  have h2 := ev 2
  norm_num at h0 h1 hm h2
  have ha : a = 0 := by linarith
  have hc : c = 0 := by linarith
  have hd : d = 0 := by linarith
  simpa [ha,hc,hd] using h

theorem choose_affine_parameter {ι : Type*} [Finite ι] (a b c d : ι → ℝ)
    (h : ∀ i, a i ≠ 0 ∨ c i ≠ 0 ∨ d i ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, t ∈ Set.Ioo 0 δ ∧ ∀ i,
      a i*(1-t^2-t^4)+c i*t+d i*t^2-b i*(1+t^2+t^4) ≠ 0 := by
  let Z (i : ι) : Set ℝ := { t | (affineTest (a i) (b i) (c i) (d i)).IsRoot t }
  have hfin : (⋃ i, Z i).Finite :=
    Set.finite_iUnion fun i => finite_setOfPred_isRoot (affineTest_ne_zero (h i))
  by_contra! hn
  have hsub : Set.Ioo 0 δ ⊆ (⋃ i, Z i) := by
    intro t ht
    obtain ⟨i,hi⟩ := hn t ht
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    change (affineTest (a i) (b i) (c i) (d i)).eval t = 0
    rwa [eval_affineTest]
  exact (Set.Ioo_infinite hδ) (hfin.subset hsub)

end MO435078.GenericCurve
end

-- Source module: G435078AffineSphere
section
namespace MO435078.GenericCurve
open OMA.S_mo_435078
open scoped InnerProductSpace

theorem sphere_avoids_affine_planes {ι : Type*} [Finite ι]
    (p : Space) (hp : ‖p‖ = 1) (L : ι → Space →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hL : ∀ i, L i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Space, ‖q‖ = 1 ∧ ‖q - p‖ < ε ∧ ∀ i, L i q ≠ c i := by
  classical
  let X : Set (Fin 3) := {0}
  have hv : Orthonormal ℝ (X.domRestrict (fun _ : Fin 3 => p)) := by
    letI : Subsingleton X := ⟨fun a b => Subtype.ext
      ((show a.val = 0 from a.property).trans (show b.val = 0 from b.property).symm)⟩
    exact orthonormal_subsingleton_iff.mpr fun _ => hp
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ Space = Fintype.card (Fin 3) by simp [finrank_euclideanSpace_fin])
  have h0 : b 0 = p := hb 0 (by simp [X])
  have coeff (i : ι) : L i p ≠ 0 ∨ 2 * L i (b 1) ≠ 0 ∨ 2 * L i (b 2) ≠ 0 := by
    by_contra! h
    apply hL i
    apply b.toBasis.ext
    intro j
    change L i (b j) = 0
    fin_cases j
    · change L i (b (0 : Fin 3)) = 0
      rw [h0]
      exact h.1
    · have hz := h.2.1
      change L i (b (1 : Fin 3)) = 0
      linarith
    · have hz := h.2.2
      change L i (b (2 : Fin 3)) = 0
      linarith
  have hcont : ContinuousAt (curve p (b 1) (b 2)) 0 := (continuous_curve p _ _).continuousAt
  obtain ⟨δ,hδ,close⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨t,ht,avoid⟩ :=
    choose_affine_parameter (fun i => L i p) c (fun i => 2*L i (b 1))
      (fun i => 2*L i (b 2)) coeff hδ
  have hdist : dist t 0 < δ := by simpa [Real.dist_eq,abs_of_pos ht.1] using ht.2
  refine ⟨curve p (b 1) (b 2) t, ?_, ?_, ?_⟩
  · rw [← h0]
    exact curve_unit (b.orthonormal.norm_eq_one 0) (b.orthonormal.norm_eq_one 1)
      (b.orthonormal.norm_eq_one 2) (b.orthonormal.inner_eq_zero (by decide))
      (b.orthonormal.inner_eq_zero (by decide)) (b.orthonormal.inner_eq_zero (by decide)) t
  · simpa [curve_zero, dist_eq_norm] using close hdist
  · intro i hi
    have eqn : L i (curve p (b 1) (b 2) t) =
        (1/(1+t^2+t^4)) *
          (L i p*(1-t^2-t^4)+(2*L i (b 1))*t+(2*L i (b 2))*t^2) := by
      simp only [curve, map_smul, map_add, smul_eq_mul]
      ring
    rw [eqn] at hi
    have hden : (1+t^2+t^4 : ℝ) ≠ 0 := by positivity
    field_simp [hden] at hi
    exact avoid i (by linarith only [hi])

end MO435078.GenericCurve

namespace MO435078.GenericCurve
open OMA.S_mo_435078

 

theorem perturb_list {ε : ℝ} (hε : 0 < ε) (P : List Space → Prop) (hNil : P [])
    (hstep : ∀ l, P l →
      ∃ (n : ℕ) (L : Fin n → Space →ₗ[ℝ] ℝ) (c : Fin n → ℝ),
        (∀ i, L i ≠ 0) ∧
        ∀ q, ‖q‖ = 1 → (∀ i, L i q ≠ c i) → P (q :: l))
    (centers : List Space) (hu : ∀ p ∈ centers, ‖p‖ = 1) :
    ∃ new : List Space, P new ∧
      List.Forall₂ (fun q p : Space => ‖q‖ = 1 ∧ ‖q-p‖ < ε) new centers := by
  induction centers with
  | nil => exact ⟨[],hNil,List.Forall₂.nil⟩
  | cons p ps ih =>
    obtain ⟨l,hl,hclose⟩ := ih (fun u h => hu u (List.mem_cons_of_mem _ h))
    obtain ⟨n,L,c,hL,hcons⟩ := hstep l hl
    obtain ⟨q,hq,hp,havoid⟩ :=
      sphere_avoids_affine_planes p (hu p (by simp)) L c hL hε
    exact ⟨q::l,hcons q hq havoid,List.Forall₂.cons ⟨hq,hp⟩ hclose⟩

end MO435078.GenericCurve
end

-- Source module: G435078FiniteConstraintsV2
section
namespace MO435078.GenericCurve
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem chord_line_unit_endpoints {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a ≠ b) {t : ℝ} (hu : ‖a+t • (b-a)‖ = 1) :
    t = 0 ∨ t = 1 := by
  let v := b-a
  have hv : v ≠ 0 := sub_ne_zero.mpr hab.symm
  have e1 : 2*⟪a,v⟫_ℝ+‖v‖^2=0 := by
    have he := norm_add_sq_real a v
    have hadd : a+v=b := by dsimp [v]; abel
    rw [hadd,ha,hb] at he
    linarith only [he]
  have e2 : 2*t*⟪a,v⟫_ℝ+t^2*‖v‖^2=0 := by
    have he := norm_add_sq_real a (t • v)
    have h := hu
    change ‖a+t • v‖=1 at h
    rw [h,ha,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at he
    linarith only [he]
  have hf : (t*(t-1))*‖v‖^2=0 := by nlinarith only [e2,congrArg (fun x : ℝ => t*x) e1]
  rcases mul_eq_zero.mp hf with he | he
  · rcases mul_eq_zero.mp he with hz | hz
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp hz)
  · exact False.elim ((pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)) he)

end MO435078.GenericCurve

namespace MO435078.GenericCurve
open OMA.S_mo_435078

theorem three_points_in_plane (a b c : Space) :
    ∃ L : Space →ₗ[ℝ] ℝ, L ≠ 0 ∧ L b = L a ∧ L c = L a := by
  classical
  let s : Finset Space := {b-a,c-a}
  letI : Fintype (s : Set Space) := s.finite_toSet.fintype
  have hcard : ((s : Set Space).toFinset).card < Module.finrank ℝ Space := by
    rw [finrank_euclideanSpace_fin]
    have hc : s.card ≤ 2 := by
      dsimp [s]
      exact le_trans (Finset.card_insert_le _ _) (by simp)
    simpa using (show s.card < 3 by omega)
  have hs : Submodule.span ℝ (s : Set Space) < ⊤ :=
    span_lt_top_of_card_lt_finrank hcard
  obtain ⟨L,hL,hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hs inferInstance
  have annih (x : Space) (hx : x ∈ s) : L x = 0 := by
    have hm : L x ∈ (Submodule.span ℝ (s : Set Space)).map L :=
      Submodule.mem_map_of_mem (Submodule.subset_span hx)
    rwa [hmap, Submodule.mem_bot] at hm
  have h₁ := annih (b-a) (by simp [s])
  have h₂ := annih (c-a) (by simp [s])
  rw [map_sub,sub_eq_zero] at h₁ h₂
  exact ⟨L,hL,h₁,h₂⟩

end MO435078.GenericCurve
end

-- Source module: G435078AffineIndependence
section
namespace MO435078.GenericCurve
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_three_differences_independent {a b c : E}
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) {r s : ℝ}
    (hz : r • (b-a) + s • (c-a)=0) : r=0 ∧ s=0 := by
  have hs : s=0 := by
    by_contra hne
    have e : s • (c-a) = (-r) • (b-a) := by
      rw [neg_smul]
      calc
        s • (c-a) = s • (c-a) + (-(r • (b-a) + s • (c-a))) := by
          rw [hz,neg_zero,add_zero]
        _ = -(r • (b-a)) := by abel
    have e' := congrArg (fun v : E => s⁻¹ • v) e
    simp only [smul_smul,inv_mul_cancel₀ hne,one_smul] at e'
    have he : c = a+(s⁻¹*(-r)) • (b-a) := by
      rw [←e']
      abel
    have ht := chord_line_unit_endpoints ha hb hab (t := s⁻¹*(-r)) (he ▸ hc)
    rcases ht with ht | ht
    · apply hac
      rw [ht,zero_smul,add_zero] at he
      exact he.symm
    · apply hbc
      rw [ht,one_smul] at he
      calc
        b = a+(b-a) := by abel
        _ = c := he.symm
  have hr : r=0 := by
    have h : r • (b-a)=0 := by simpa [hs] using hz
    exact (smul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hab.symm)
  exact ⟨hr,hs⟩

theorem affine_extension_independent {a b c q : E}
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (L : E →ₗ[ℝ] ℝ) (hlb : L b = L a) (hlc : L c = L a)
    (hlq : L q ≠ L a) {r s w : ℝ}
    (hz : r • (b-a) + s • (c-a) + w • (q-a)=0) :
    r=0 ∧ s=0 ∧ w=0 := by
  have h := congrArg L hz
  simp only [map_add,map_sub,map_smul,smul_eq_mul,map_zero,hlb,hlc,
    sub_self,mul_zero,zero_add] at h
  have hw := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hlq)
  obtain ⟨hr,hs⟩ := unit_three_differences_independent ha hb hc hab hac hbc
    (show r • (b-a)+s • (c-a)=0 by simpa [hw] using hz)
  exact ⟨hr,hs,hw⟩

end MO435078.GenericCurve
end

-- Source module: G435078GenericReplacementV2
section
namespace MO435078.GenericCurve
open OMA.S_mo_435078

 

inductive GeneralPosition : List Space → Prop
  | nil : GeneralPosition []
  | cons {l : List Space} {q : Space} :
      GeneralPosition l → ‖q‖=1 →
      (∀ a ∈ l, q≠a ∧ q≠-a) →
      (∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a≠b → a≠c → b≠c →
        ∀ r s t : ℝ, r • (b-a)+s • (c-a)+t • (q-a)=0 →
        r=0 ∧ s=0 ∧ t=0) →
      GeneralPosition (q::l)

theorem GeneralPosition.unit {l : List Space} (hl : GeneralPosition l) :
    ∀ p ∈ l, ‖p‖=1 := by
  induction hl with
  | nil => simp
  | @cons l q _ hq _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hq
    · exact ih p hp

theorem constraints_for_general_position (l : List Space) (hl : GeneralPosition l) :
    ∃ (n : ℕ) (L : Fin n → Space →ₗ[ℝ] ℝ) (c : Fin n → ℝ),
      (∀ i, L i ≠ 0) ∧
      ∀ q, ‖q‖=1 → (∀ i, L i q ≠ c i) → GeneralPosition (q::l) := by
  classical
  let J := {x : Space // x ∈ l.toFinset}
  let K := (J × Bool) ⊕ (J × J × J)
  have hpoint (a : J) : a.val ≠ 0 := by
    have h := hl.unit a.val (List.mem_toFinset.mp a.property)
    intro e
    simp [e] at h
  have pL (a : J) : ∃ f : Space →ₗ[ℝ] ℝ, f a.val ≠ 0 :=
    Module.Projective.exists_dual_ne_zero ℝ (hpoint a)
  choose f hf using pL
  choose g hg hgb hgc using three_points_in_plane
  let mapL : K → Space →ₗ[ℝ] ℝ :=
    Sum.elim (fun a => f a.1) (fun x => g x.1.val x.2.1.val x.2.2.val)
  let offset : K → ℝ :=
    Sum.elim (fun a => if a.2 then f a.1 (-(a.1.val)) else f a.1 a.1.val)
      (fun x => g x.1.val x.2.1.val x.2.2.val x.1.val)
  let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  refine ⟨Fintype.card K, mapL ∘ e.symm, offset ∘ e.symm, ?_, ?_⟩
  · intro i
    change mapL (e.symm i) ≠ 0
    rcases e.symm i with x|x
    · change f x.1 ≠ 0
      intro h
      exact hf x.1 (by simp [h])
    · exact hg _ _ _
  · intro q hq havoid
    have avoid (i : K) : mapL i q ≠ offset i := by
      simpa [Function.comp_def] using havoid (e i)
    apply GeneralPosition.cons hl hq
    · intro a ha
      let A : J := ⟨a,by simpa using ha⟩
      constructor
      · intro eqn
        have hn := avoid (Sum.inl (A,false))
        apply hn
        simp [mapL,offset,A,eqn]
      · intro eqn
        have hn := avoid (Sum.inl (A,true))
        apply hn
        simp [mapL,offset,A,eqn]
    · intro a ha b hb c hc hab hac hbc r s t he
      let A : J := ⟨a,by simpa using ha⟩
      let B : J := ⟨b,by simpa using hb⟩
      let C : J := ⟨c,by simpa using hc⟩
      have hn := avoid (Sum.inr (A,B,C))
      change g a b c q ≠ g a b c a at hn
      exact affine_extension_independent (hl.unit a ha) (hl.unit b hb) (hl.unit c hc)
        hab hac hbc (g a b c) (hgb a b c) (hgc a b c) hn he

theorem generic_replacement (l : List Space) (hu : ∀ p ∈ l, ‖p‖=1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l' : List Space, GeneralPosition l' ∧
      List.Forall₂ (fun q p : Space => ‖q‖ = 1 ∧ ‖q-p‖ < ε) l' l :=
  perturb_list hε GeneralPosition GeneralPosition.nil constraints_for_general_position l hu

end MO435078.GenericCurve
end

-- Source module: G435078GenericSupport
section
namespace MO435078.GenericCurve
open OMA.S_mo_435078
open scoped InnerProductSpace

theorem GeneralPosition.nodup {l : List Space} (h : GeneralPosition l) : l.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons l q _ _ hne _ ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro hq
    exact (hne q hq).1 rfl

theorem close_partner {l l' : List Space} {ε : ℝ}
    (h : List.Forall₂ (fun y x : Space => ‖y‖=1 ∧ ‖y-x‖<ε) l' l) :
    ∀ x∈l, ∃ y∈l', ‖y-x‖<ε := by
  induction h with
  | nil => simp
  | @cons y x l' l hy _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y,List.mem_cons_self,hy.2⟩
    · obtain ⟨w,hw,hclose⟩ := ih z hz
      exact ⟨w,List.mem_cons_of_mem _ hw,hclose⟩

theorem generic_support_replacement (l : List Space) (hu : ∀ p∈l, ‖p‖=1)
    {h g : ℝ} (hm : h < g)
    (cover : ∀ v : Space, ‖v‖=1 → ∃ p∈l, g < ⟪v,p⟫_ℝ) :
    ∃ l' : List Space, GeneralPosition l' ∧ l'.length=l.length ∧
      ∀ v : Space, ‖v‖=1 → ∃ q∈l', (h+g)/2 < ⟪v,q⟫_ℝ := by
  let ε := (g-h)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨l',hgen,hclose⟩ := generic_replacement l hu hε
  refine ⟨l',hgen,hclose.length_eq,?_⟩
  intro v hv
  obtain ⟨p,hp,hg⟩ := cover v hv
  obtain ⟨q,hq,hd⟩ := close_partner hclose p hp
  have gain := real_inner_le_norm v (p-q)
  rw [inner_sub_right,hv,one_mul,norm_sub_rev] at gain
  exact ⟨q,hq,by dsimp [ε] at hd; linarith⟩

end MO435078.GenericCurve
end

-- Source module: G435078BetterGenericData
section
namespace MO435078
open OMA.S_mo_435078
open scoped InnerProductSpace

theorem better_cover_generic_data
    (C : Finset Space) (hcard : C.card = 32)
    (hs : (↑C : Set Space) ⊆ Metric.sphere (0 : Space) 1)
    (hb : coveringRadius (↑C : Set Space) < coveringRadius centers) :
    ∃ (h a b w g : ℝ) (l : List Space),
      0.9226 ≤ h ∧ h ≤ 0.92261 ∧ 0.05649 ≤ w ∧ w ≤ 0.056492 ∧ h < g ∧
      Angle.acute a ∧ Angle.acute b ∧ b + 2*a = Real.pi ∧
      Angle.L h a = 3*Real.pi/10 ∧ Angle.L h b = 11*Real.pi/30 ∧
      2*Angle.D h b = (2+w)*Angle.D h a ∧
      GenericCurve.GeneralPosition l ∧ l.length = 32 ∧
      ∀ v : Space, ‖v‖=1 → ∃ p∈l, g < ⟪v,p⟫_ℝ := by
  classical
  obtain ⟨h,a,b,w,g,hl,hu,wl,wu,hg,ha,hb',hsum,hal,hbl,hbal,hcov⟩ :=
    better_cover_data C hcard hs hb
  have hunit (p : Space) (hp : p ∈ C.toList) : ‖p‖=1 :=
    mem_sphere_zero_iff_norm.mp (hs (Finset.mem_toList.mp hp))
  have hcover (v : Space) (hv : ‖v‖=1) : ∃ p∈C.toList, g < ⟪v,p⟫_ℝ := by
    obtain ⟨p,hp,h⟩ := hcov v hv
    exact ⟨p,Finset.mem_toList.mpr hp,h⟩
  obtain ⟨l,hgen,hlen,hsup⟩ := GenericCurve.generic_support_replacement C.toList hunit hg hcover
  refine ⟨h,a,b,w,(h+g)/2,l,hl,hu,wl,wu,by linarith,ha,hb',hsum,hal,hbl,hbal,hgen,?_,hsup⟩
  rwa [Finset.length_toList,hcard] at hlen

end MO435078
end

-- Source module: G435078LevelCard
section
namespace MO435078.GenericCurve
open OMA.S_mo_435078

theorem independent_differences_force_functional_zero
    {a b c q : Space} (L : Space →ₗ[ℝ] ℝ) (d : ℝ)
    (ha : L a = d) (hb : L b = d) (hc : L c = d) (hq : L q = d)
    (hind : ∀ r s t : ℝ, r • (b-a)+s • (c-a)+t • (q-a)=0 →
       r=0 ∧ s=0 ∧ t=0) : L = 0 := by
  let v : Fin 3 → Space := ![b-a,c-a,q-a]
  have hv : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have e : g 0 • (b-a)+g 1 • (c-a)+g 2 • (q-a) = 0 := by
      simpa [Fin.sum_univ_three,v] using hg
    obtain ⟨e0,e1,e2⟩ := hind _ _ _ e
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  let B := basisOfLinearIndependentOfCardEqFinrank' v hv
    (show Fintype.card (Fin 3) = Module.finrank ℝ Space by simp [finrank_euclideanSpace_fin])
  apply B.ext
  intro i
  change L (B i) = 0
  have hB : (B : Fin 3 → Space) = v := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  rw [congrFun hB i]
  fin_cases i <;> simp [v,ha,hb,hc,hq]

theorem GeneralPosition.level_card_le_three {l : List Space} (hl : GeneralPosition l)
    (L : Space →ₗ[ℝ] ℝ) (hL : L ≠ 0) (d : ℝ) :
    ((l.toFinset).filter fun p => L p = d).card ≤ 3 := by
  classical
  induction hl with
  | nil => simp
  | @cons l q _ _ hqden hind ih =>
    let F := l.toFinset.filter fun p => L p = d
    by_cases hq : L q = d
    · rw [List.toFinset_cons, Finset.filter_insert, if_pos hq]
      change (insert q F).card ≤ 3
      have hF : F.card ≤ 2 := by
        by_contra! hbig
        obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp hbig
        have unpack {p : Space} (hp : p ∈ F) : p ∈ l ∧ L p = d := by simpa [F] using hp
        exact hL (independent_differences_force_functional_zero L d
          (unpack ha).2 (unpack hb).2 (unpack hc).2 hq
          (hind a (unpack ha).1 b (unpack hb).1 c (unpack hc).1 hab hac hbc))
      exact (Finset.card_insert_le q F).trans (by omega)
    · simpa [List.toFinset_cons, Finset.filter_insert, hq, F] using ih

end MO435078.GenericCurve
end

-- Source module: G435078FaceEdge
section
namespace MO435078.TangentPlane
open OMA.S_mo_435078
open scoped InnerProductSpace

 
def SupportFaceAt (l : List Space) (p b c : Space) : Prop :=
  ∃ n : Space, n ≠ 0 ∧
    ⟪n,b⟫_ℝ = ⟪n,p⟫_ℝ ∧ ⟪n,c⟫_ℝ = ⟪n,p⟫_ℝ ∧
    ∀ q ∈ l, q ≠ p → q ≠ b → q ≠ c → ⟪n,q⟫_ℝ < ⟪n,p⟫_ℝ

 
def ChartSupportEdgeAt (l : List Space) (p b c : Space) : Prop :=
  ∃ (u : Space) (d : ℝ), u ≠ 0 ∧ ⟪u,p⟫_ℝ = 0 ∧
    ⟪u,chart p b⟫_ℝ = d ∧ ⟪u,chart p c⟫_ℝ = d ∧
    ∀ q ∈ l, q ≠ p → q ≠ b → q ≠ c → ⟪u,chart p q⟫_ℝ < d

theorem supportFaceAt_iff_chartSupportEdgeAt
    {l : List Space} (hl : GenericCurve.GeneralPosition l)
    {p b c : Space} (hp : p ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hbp : b ≠ p) (hcp : c ≠ p) :
    SupportFaceAt l p b c ↔ ChartSupportEdgeAt l p b c := by
  have hpu := hl.unit p hp
  have dep (q : Space) (hq : q∈l) (hne : q≠p) : 0 < depth p q :=
    depth_pos hpu (hl.unit q hq) (Ne.symm hne)
  constructor
  · rintro ⟨n,hn,eb,ec,hs⟩
    let d := ⟪n,p⟫_ℝ
    let u := n-d • p
    have proj (q : Space) := chart_normal_project (p := p) (q := q) (n := n) hpu
    have hb' : ⟪u,chart p b⟫_ℝ = d :=
      (proj b).2.trans ((chart_height_eq_iff n (dep b hb hbp)).mp eb)
    have hu : u ≠ 0 := by
      intro heu
      have hd : d = 0 := by simpa [heu] using hb'.symm
      have e : n = 0 := by
        change n - d • p = 0 at heu
        simpa [hd] using heu
      exact hn e
    refine ⟨u,d,hu,(proj b).1,hb',?_,?_⟩
    · exact (proj c).2.trans ((chart_height_eq_iff n (dep c hc hcp)).mp ec)
    · intro q hq hqp hqb hqc
      have h := hs q hq hqp hqb hqc
      rw [(proj q).2]
      exact lt_of_le_of_ne ((chart_height_le_iff n (dep q hq hqp)).mp h.le)
        (fun e => h.ne ((chart_height_eq_iff n (dep q hq hqp)).mpr e))
  · rintro ⟨u,d,hu,ht,eb,ec,hs⟩
    let n := u+d • p
    have lift (q : Space) (hq : q∈l) (hqp : q≠p) :=
      support_lift (c := d) hpu ht (dep q hq hqp)
    have hn : n ≠ 0 := by
      intro en
      have hnd : ⟪n,p⟫_ℝ = d := (lift b hb hbp).1
      have hd : d = 0 := by simpa [en] using hnd.symm
      change u + d • p = 0 at en
      exact hu (by simpa [hd] using en)
    have hnval : ⟪n,p⟫_ℝ = d := (lift b hb hbp).1
    refine ⟨n,hn,?_⟩
    rw [hnval]
    refine ⟨(lift b hb hbp).2.2.mpr eb, (lift c hc hcp).2.2.mpr ec, ?_⟩
    intro q hq hqp hqb hqc
    have h := hs q hq hqp hqb hqc
    exact lt_of_le_of_ne ((lift q hq hqp).2.1.mpr h.le)
      (fun e => h.ne ((lift q hq hqp).2.2.mp e))

end MO435078.TangentPlane
end

-- Source module: G435078ChartProperties
section
namespace MO435078.TangentPlane
open OMA.S_mo_435078
open scoped InnerProductSpace

theorem chart_level_card_le_two {l : List Space} (hl : GenericCurve.GeneralPosition l)
    {p u : Space} (hp : p∈l) (hu : u ≠ 0) (htan : ⟪u,p⟫_ℝ = 0) (d : ℝ) :
    (((l.toFinset).filter fun q => q ≠ p ∧ ⟪u,chart p q⟫_ℝ = d)).card ≤ 2 := by
  classical
  let T := l.toFinset.filter fun q => q ≠ p ∧ ⟪u,chart p q⟫_ℝ = d
  let n : Space := u+d • p
  let L : Space →ₗ[ℝ] ℝ := innerₗ Space n
  have hpu := hl.unit p hp
  have hpval : ⟪n,p⟫_ℝ = d := by
    simp [n, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,htan,hpu]
  have hn : n ≠ 0 := by
    intro e
    have hd : d = 0 := by simpa [e] using hpval.symm
    change u+d • p = 0 at e
    exact hu (by simpa [hd] using e)
  have hL : L ≠ 0 := by
    intro e
    have hh := LinearMap.congr_fun e n
    change ⟪n,n⟫_ℝ = 0 at hh
    exact hn (inner_self_eq_zero.mp hh)
  have hs : insert p T ⊆ l.toFinset.filter (fun q => L q = d) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with hqp | hqT
    · subst q
      exact Finset.mem_filter.mpr ⟨by simpa using hp,hpval⟩
    · obtain ⟨hqmem,hqp,hqe⟩ : q ∈ l ∧ q ≠ p ∧ ⟪u,chart p q⟫_ℝ = d := by
        simpa [T] using hqT
      have hd := depth_pos hpu (hl.unit q hqmem) hqp.symm
      have hval : L q = d := (support_lift (c := d) hpu htan hd).2.2.mpr hqe
      exact Finset.mem_filter.mpr ⟨by simpa using hqmem,hval⟩
  have h := (Finset.card_le_card hs).trans (hl.level_card_le_three L hL d)
  have hpt : p ∉ T := by simp [T]
  rw [Finset.card_insert_of_notMem hpt] at h
  change T.card ≤ 2
  omega

theorem chart_support_value_pos {l : List Space} (hl : GenericCurve.GeneralPosition l)
    {p u : Space} (hp : p∈l) (hu : u ≠ 0) (htan : ⟪u,p⟫_ℝ = 0)
    {h d : ℝ} (hh : 0 < h)
    (hcover : ∀ v : Space, ‖v‖=1 → ∃ q∈l, h ≤ ⟪v,q⟫_ℝ)
    (hbound : ∀ q ∈ l, q ≠ p → ⟪u,chart p q⟫_ℝ ≤ d) : 0 < d := by
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖u‖⁻¹ • u from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  obtain ⟨q,hq,hvq⟩ := hcover v hv
  have hqpos := hh.trans_le hvq
  have hc : 0 < ⟪u,q⟫_ℝ := by
    change 0 < ⟪‖u‖⁻¹ • u,q⟫_ℝ at hqpos
    rw [real_inner_smul_left] at hqpos
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg u)) hn)) hqpos
  have hqp : q ≠ p := by intro e; rw [e,htan] at hc; exact (lt_irrefl _) hc
  have hd := depth_pos (hl.unit p hp) (hl.unit q hq) hqp.symm
  have hch : 0 < ⟪u,chart p q⟫_ℝ := by
    by_contra! hn
    have hweak := (chart_height_le_iff u hd).mpr (by simpa [htan] using hn)
    exact (not_le_of_gt hc) (by simpa only [htan] using hweak)
  exact hch.trans_le (hbound q hq hqp)

end MO435078.TangentPlane
end

-- Source module: G435078Cross
section
noncomputable section

 

namespace MO435078.Cut

variable {V : Type*} (x y : V → ℝ)

def spans (p : V × V) : Prop := y p.1 < 0 ∧ 0 < y p.2

def hit (p : V × V) : ℝ :=
  (x p.1 * y p.2 - x p.2 * y p.1) / (y p.2 - y p.1)

def side (p : V × V) (j : V) : ℝ :=
  (x p.2 - x p.1) * (y j - y p.1) - (y p.2 - y p.1) * (x j - x p.1)

def left (p : V × V) : Prop := ∀ j, 0 ≤ side x y p j
def right (p : V × V) : Prop := ∀ j, side x y p j ≤ 0

theorem intercept {p q : V × V} (hp : spans y p) (hq : spans y q) :
    hit x y q ≤ hit x y p ↔
      0 ≤ y q.2 * side x y p q.1 - y q.1 * side x y p q.2 := by
  have dp : 0 < y p.2 - y p.1 := sub_pos.mpr (lt_trans hp.1 hp.2)
  have dq : 0 < y q.2 - y q.1 := sub_pos.mpr (lt_trans hq.1 hq.2)
  unfold hit side
  rw [div_le_div_iff₀ dq dp]
  constructor <;> intro h <;> linarith only [h]

theorem left_iff (nz : ∀ j, y j ≠ 0) {p : V × V} (hp : spans y p) :
    left x y p ↔ ∀ q, spans y q → hit x y q ≤ hit x y p := by
  constructor
  · intro L q hq
    rw [intercept x y hp hq]
    exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg hq.1.le (L q.2))
      (mul_nonneg hq.2.le (L q.1)))
  · intro H j
    rcases lt_or_gt_of_ne (nz j) with hn | hn
    · have hq : spans y (j, p.2) := ⟨hn, hp.2⟩
      have he := (intercept x y hp hq).mp (H _ hq)
      have hz : side x y p p.2 = 0 := by unfold side; ring
      change 0 ≤ y p.2 * side x y p j - y j * side x y p p.2 at he
      rw [hz, mul_zero, sub_zero] at he
      exact nonneg_of_mul_nonneg_right he hp.2
    · have hq : spans y (p.1, j) := ⟨hp.1, hn⟩
      have he := (intercept x y hp hq).mp (H _ hq)
      have hz : side x y p p.1 = 0 := by unfold side; ring
      change 0 ≤ y j * side x y p p.1 - y p.1 * side x y p j at he
      rw [hz, mul_zero, zero_sub, ← neg_mul] at he
      exact nonneg_of_mul_nonneg_right he (neg_pos.mpr hp.1)

theorem right_iff (nz : ∀ j, y j ≠ 0) {p : V × V} (hp : spans y p) :
    right x y p ↔ ∀ q, spans y q → hit x y p ≤ hit x y q := by
  have hs (q : V × V) (j : V) : side (fun i => -x i) y q j = - side x y q j := by
    unfold side; ring
  have hh (q : V × V) : hit (fun i => -x i) y q = - hit x y q := by
    unfold hit; ring
  have h := left_iff (fun i => -x i) y nz hp
  simpa only [left, right, hs, hh, neg_le_neg_iff, neg_nonneg] using h

theorem distinct {p q : V × V} (hp : spans y p) (hq : spans y q)
    (sep : ∀ j, side x y p j = 0 → j = p.1 ∨ j = p.2)
    (L : left x y p) (eq : hit x y p = hit x y q) : p = q := by
  have dp : 0 < y p.2 - y p.1 := sub_pos.mpr (lt_trans hp.1 hp.2)
  have dq : 0 < y q.2 - y q.1 := sub_pos.mpr (lt_trans hq.1 hq.2)
  have eq' : y q.2 * side x y p q.1 - y q.1 * side x y p q.2 = 0 := by
    unfold hit at eq
    rw [div_eq_div_iff dp.ne' dq.ne'] at eq
    unfold side
    linarith only [eq]
  have h₁ : side x y p q.1 = 0 := by
    by_contra hn
    have hp' := mul_pos hq.2 (lt_of_le_of_ne (L q.1) (Ne.symm hn))
    have hn' := mul_nonpos_of_nonpos_of_nonneg hq.1.le (L q.2)
    linarith only [hp', hn', eq']
  have h₂ : side x y p q.2 = 0 := by
    rw [h₁, mul_zero, zero_sub, neg_eq_zero] at eq'
    exact (mul_eq_zero.mp eq').resolve_left hq.1.ne
  have ha : q.1 = p.1 := (sep _ h₁).resolve_right (by
    intro h
    have hn := hq.1
    rw [h] at hn
    exact (lt_asymm hn hp.2))
  have hb : q.2 = p.2 := (sep _ h₂).resolve_left (by
    intro h
    have hn := hq.2
    rw [h] at hn
    exact (lt_asymm hn hp.1))
  exact Prod.ext ha.symm hb.symm

theorem twoCrossings [Fintype V] (nz : ∀ j, y j ≠ 0)
    (present : ∃ p, spans y p)
    (sep : ∀ p, spans y p → ∀ j, side x y p j = 0 → j = p.1 ∨ j = p.2)
    (full : ∀ p, spans y p → ∃ j, side x y p j ≠ 0) :
    ∃ p q : V × V, p ≠ q ∧ (∀ r, (spans y r ∧ (left x y r ∨ right x y r)) ↔
      r = p ∨ r = q) := by
  classical
  let S := Finset.univ.filter (spans y)
  have mem (r : V × V) : r ∈ S ↔ spans y r := by simp [S]
  obtain ⟨r, hr⟩ := present
  have ne : S.Nonempty := ⟨r, (mem r).mpr hr⟩
  obtain ⟨p, hp, maxp⟩ := Finset.exists_max_image S (hit x y) ne
  obtain ⟨q, hq, minq⟩ := Finset.exists_min_image S (hit x y) ne
  have sp := (mem p).mp hp
  have sq := (mem q).mp hq
  have lp := (left_iff x y nz sp).mpr (fun i hi => maxp i ((mem i).mpr hi))
  have rq := (right_iff x y nz sq).mpr (fun i hi => minq i ((mem i).mpr hi))
  have neq : p ≠ q := by
    intro he
    subst q
    obtain ⟨j, hj⟩ := full p sp
    exact hj (le_antisymm (rq j) (lp j))
  refine ⟨p, q, neq, fun i => ?_⟩
  constructor
  · rintro ⟨si, li | ri⟩
    · left
      exact (distinct x y sp si (sep p sp) lp
        (le_antisymm ((left_iff x y nz si).mp li p sp) (maxp i ((mem i).mpr si)))).symm
    · right
      have eq : hit x y q = hit x y i :=
        le_antisymm (minq i ((mem i).mpr si)) ((right_iff x y nz si).mp ri q sq)
      have hs (j : V) : side (fun l => -x l) y q j = - side x y q j := by
        unfold side; ring
      have hh (j : V × V) : hit (fun l => -x l) y j = - hit x y j := by
        unfold hit; ring
      apply Eq.symm
      apply distinct (fun l => -x l) y sq si
      · intro j hj
        rw [hs, neg_eq_zero] at hj
        exact sep q sq j hj
      · intro j
        rw [hs, neg_nonneg]
        exact rq j
      · rw [hh, hh, eq]
  · rintro (rfl | rfl)
    · exact ⟨sp, Or.inl lp⟩
    · exact ⟨sq, Or.inr rq⟩

end MO435078.Cut
end

-- Source module: G435078Coordinates
section
namespace MO435078.TangentPlane
open OMA.S_mo_435078
open scoped InnerProductSpace

theorem tangent_coordinates {p : Space} (hp : ‖p‖ = 1) :
    ∃ e f : Space, ‖e‖=1 ∧ ‖f‖=1 ∧ ⟪p,e⟫_ℝ=0 ∧ ⟪p,f⟫_ℝ=0 ∧ ⟪e,f⟫_ℝ=0 ∧
      ∀ v : Space, ⟪p,v⟫_ℝ=0 → v = ⟪e,v⟫_ℝ • e + ⟪f,v⟫_ℝ • f := by
  classical
  let X : Set (Fin 3) := {0}
  have hv : Orthonormal ℝ (X.domRestrict (fun _ : Fin 3 => p)) := by
    letI : Subsingleton X := ⟨fun a b => Subtype.ext
      ((show a.val = 0 from a.property).trans (show b.val = 0 from b.property).symm)⟩
    exact orthonormal_subsingleton_iff.mpr fun _ => hp
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ Space = Fintype.card (Fin 3) by simp [finrank_euclideanSpace_fin])
  have h0 : b 0 = p := hb 0 (by simp [X])
  refine ⟨b 1,b 2,b.orthonormal.norm_eq_one 1,b.orthonormal.norm_eq_one 2,?_,?_,?_,?_⟩
  · rw [←h0]
    exact b.orthonormal.inner_eq_zero (by decide)
  · rw [←h0]
    exact b.orthonormal.inner_eq_zero (by decide)
  · exact b.orthonormal.inner_eq_zero (by decide)
  · intro v hv
    have H := (b.sum_repr' v).symm
    simpa only [Fin.sum_univ_three,h0,hv,zero_smul,zero_add] using H

 

theorem chart_side_is_linear_height {e f a b x : Space} :
    (⟪e,b⟫_ℝ - ⟪e,a⟫_ℝ)*(⟪f,x⟫_ℝ - ⟪f,a⟫_ℝ) -
      (⟪f,b⟫_ℝ - ⟪f,a⟫_ℝ)*(⟪e,x⟫_ℝ - ⟪e,a⟫_ℝ) =
    ⟪(⟪e,b⟫_ℝ - ⟪e,a⟫_ℝ) • f - (⟪f,b⟫_ℝ - ⟪f,a⟫_ℝ) • e,x⟫_ℝ -
    ⟪(⟪e,b⟫_ℝ - ⟪e,a⟫_ℝ) • f - (⟪f,b⟫_ℝ - ⟪f,a⟫_ℝ) • e,a⟫_ℝ := by
  simp only [inner_sub_left,real_inner_smul_left]
  ring

end MO435078.TangentPlane
end

-- Source module: G435078DetSupport
section
namespace MO435078.TangentPlane
open OMA.S_mo_435078
open scoped InnerProductSpace

theorem chart_support_strict_of_two_points {l : List Space} (hl : GenericCurve.GeneralPosition l)
    {p b c u : Space} (hp : p ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hbp : b ≠ p) (hcp : c ≠ p) (hbc : b ≠ c)
    {d : ℝ} (hu : u ≠ 0) (ht : ⟪u,p⟫_ℝ = 0)
    (eb : ⟪u,chart p b⟫_ℝ = d) (ec : ⟪u,chart p c⟫_ℝ = d)
    (hw : ∀ q ∈ l, q ≠ p → ⟪u,chart p q⟫_ℝ ≤ d) :
    ChartSupportEdgeAt l p b c := by
  classical
  refine ⟨u,d,hu,ht,eb,ec,?_⟩
  intro q hq hqp hqb hqc
  apply lt_of_le_of_ne (hw q hq hqp)
  intro heq
  let T := l.toFinset.filter fun q => q ≠ p ∧ ⟪u,chart p q⟫_ℝ = d
  have hbT : b ∈ T := by simp [T,hb,hbp,eb]
  have hcT : c ∈ T := by simp [T,hc,hcp,ec]
  have hqT : q ∈ T := by simp [T,hq,hqp,heq]
  have hbig : 2 < T.card := Finset.two_lt_card.mpr ⟨q,hqT,b,hbT,c,hcT,hqb,hqc,hbc⟩
  exact (not_lt_of_ge (chart_level_card_le_two hl hp hu ht d)) hbig

theorem determinant_side_chart_support {l : List Space} (hl : GenericCurve.GeneralPosition l)
    {p b c e f : Space} (hp : p ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hbp : b ≠ p) (hcp : c ≠ p) (hbc : b ≠ c)
    (he : ‖e‖ = 1) (hte : ⟪e,p⟫_ℝ = 0) (htf : ⟪f,p⟫_ℝ = 0)
    (hef : ⟪e,f⟫_ℝ = 0)
    {sgn : ℝ} (hs : sgn ≠ 0)
    (hy : ⟪f,chart p c⟫_ℝ ≠ ⟪f,chart p b⟫_ℝ)
    (hside : ∀ q ∈ l, q ≠ p →
      0 ≤ sgn * ((⟪e,chart p c⟫_ℝ - ⟪e,chart p b⟫_ℝ) *
        (⟪f,chart p q⟫_ℝ - ⟪f,chart p b⟫_ℝ) -
        (⟪f,chart p c⟫_ℝ - ⟪f,chart p b⟫_ℝ) *
        (⟪e,chart p q⟫_ℝ - ⟪e,chart p b⟫_ℝ))) :
    SupportFaceAt l p b c := by
  let dx := ⟪e,chart p c⟫_ℝ - ⟪e,chart p b⟫_ℝ
  let dy := ⟪f,chart p c⟫_ℝ - ⟪f,chart p b⟫_ℝ
  let u : Space := (-sgn) • (dx • f - dy • e)
  have hdy : dy ≠ 0 := sub_ne_zero.mpr hy
  have hnon : ⟪e,u⟫_ℝ = sgn*dy := by
    simp [u,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hef]
  have hu : u ≠ 0 := by
    intro h
    rw [h,inner_zero_right] at hnon
    exact (mul_ne_zero hs hdy) hnon.symm
  have ht : ⟪u,p⟫_ℝ = 0 := by
    simp [u,inner_sub_left,real_inner_smul_left,hte,htf]
  let d := ⟪u,chart p b⟫_ℝ
  have rel (q : Space) :
      ⟪u,chart p q⟫_ℝ - d =
      -sgn*(dx*(⟪f,chart p q⟫_ℝ - ⟪f,chart p b⟫_ℝ) -
        dy*(⟪e,chart p q⟫_ℝ - ⟪e,chart p b⟫_ℝ)) := by
    simp only [u,d,inner_sub_left,real_inner_smul_left]
    ring
  have e2 : ⟪u,chart p c⟫_ℝ = d := by
    have eq := rel c
    change ⟪u,chart p c⟫_ℝ - d = -sgn*(dx*dy - dy*dx) at eq
    rw [mul_comm dx dy,sub_self,mul_zero] at eq
    exact sub_eq_zero.mp eq
  apply (supportFaceAt_iff_chartSupportEdgeAt hl hp hb hc hbp hcp).mpr
  refine chart_support_strict_of_two_points hl hp hb hc hbp hcp hbc hu ht rfl e2 ?_
  intro q hq hqp
  have hh : 0 ≤ sgn*(dx*(⟪f,chart p q⟫_ℝ - ⟪f,chart p b⟫_ℝ) -
    dy*(⟪e,chart p q⟫_ℝ - ⟪e,chart p b⟫_ℝ)) := hside q hq hqp
  linarith only [rel q,hh]

end MO435078.TangentPlane
end

-- Source module: G435078SupportSign
section
namespace MO435078.TangentPlane
open OMA.S_mo_435078
open scoped InnerProductSpace

theorem support_gives_determinant_sign
    {l : List Space} {p b c e f : Space}
    (hcoord : ∀ u : Space, ⟪p,u⟫_ℝ = 0 →
      u = ⟪e,u⟫_ℝ • e + ⟪f,u⟫_ℝ • f)
    (hdy : ⟪f,chart p b⟫_ℝ < ⟪f,chart p c⟫_ℝ)
    (h : ChartSupportEdgeAt l p b c) :
    let s := fun q : Space =>
      (⟪e,chart p c⟫_ℝ - ⟪e,chart p b⟫_ℝ) *
        (⟪f,chart p q⟫_ℝ - ⟪f,chart p b⟫_ℝ) -
      (⟪f,chart p c⟫_ℝ - ⟪f,chart p b⟫_ℝ) *
        (⟪e,chart p q⟫_ℝ - ⟪e,chart p b⟫_ℝ)
    (∀ q ∈ l, q ≠ p → 0 ≤ s q) ∨ (∀ q ∈ l, q ≠ p → s q ≤ 0) := by
  rcases h with ⟨u,d,hu,ht,eb,ec,hs⟩
  let x := fun q : Space => ⟪e,chart p q⟫_ℝ
  let y := fun q : Space => ⟪f,chart p q⟫_ℝ
  let dx := x c - x b
  let dy := y c - y b
  let s := fun q : Space => dx*(y q - y b) - dy*(x q - x b)
  let A := ⟪e,u⟫_ℝ
  let B := ⟪f,u⟫_ℝ
  change (∀ q ∈ l, q ≠ p → 0 ≤ s q) ∨ (∀ q ∈ l, q ≠ p → s q ≤ 0)
  have hdy' : 0 < dy := sub_pos.mpr hdy
  have huRep : u = A • e + B • f := hcoord u (by rwa [real_inner_comm])
  have hx (q : Space) : ⟪u,chart p q⟫_ℝ = A*x q+B*y q := by
    conv_lhs => rw [huRep]
    simp only [inner_add_left,real_inner_smul_left,x,y]
  have hzero : A*dx+B*dy=0 := by
    dsimp [dx,dy]
    linarith only [hx b,hx c,eb,ec]
  have hA : A ≠ 0 := by
    intro ha
    have hB : B = 0 := (mul_eq_zero.mp (by simpa [ha] using hzero)).resolve_right hdy'.ne'
    exact hu (by simpa [ha,hB] using huRep)
  have hrel (q : Space) : dy*(⟪u,chart p q⟫_ℝ - d) = -A*s q := by
    rw [←eb, hx q,hx b]
    dsimp [s]
    have h' := congrArg (fun t : ℝ => t*(y q - y b)) hzero
    simp only [zero_mul] at h'
    linear_combination h'
  have hun (q : Space) (hq : q∈l) (hqp : q≠p) : -A*s q ≤ 0 := by
    rw [←hrel q]
    apply mul_nonpos_of_nonneg_of_nonpos hdy'.le
    apply sub_nonpos.mpr
    by_cases hqb : q=b
    · simpa [hqb] using eb.le
    by_cases hqc : q=c
    · simpa [hqc] using ec.le
    exact (hs q hq hqp hqb hqc).le
  rcases lt_or_gt_of_ne hA with ha | ha
  · right
    intro q hq hqp
    by_contra! hq'
    exact (not_lt_of_ge (hun q hq hqp)) (mul_pos (neg_pos.mpr ha) hq')
  · left
    intro q hq hqp
    by_contra! hq'
    exact (not_lt_of_ge (hun q hq hqp)) (mul_pos_of_neg_of_neg (neg_neg_of_pos ha) hq')

end MO435078.TangentPlane
end

-- Source module: G435078DetSep
section
namespace MO435078.TangentPlane
open OMA.S_mo_435078
open scoped InnerProductSpace

theorem chart_determinant_zero_iff_endpoints {l : List Space}
    (hl : GenericCurve.GeneralPosition l) {p b c e f q : Space}
    (hp : p ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hq : q ∈ l)
    (hbp : b ≠ p) (hcp : c ≠ p) (hqp : q ≠ p)
    (he : ‖e‖ = 1) (hte : ⟪e,p⟫_ℝ = 0) (htf : ⟪f,p⟫_ℝ = 0)
    (hef : ⟪e,f⟫_ℝ = 0)
    (hdy : ⟪f,chart p b⟫_ℝ < ⟪f,chart p c⟫_ℝ)
    (hz : (⟪e,chart p c⟫_ℝ - ⟪e,chart p b⟫_ℝ) *
        (⟪f,chart p q⟫_ℝ - ⟪f,chart p b⟫_ℝ) -
      (⟪f,chart p c⟫_ℝ - ⟪f,chart p b⟫_ℝ) *
        (⟪e,chart p q⟫_ℝ - ⟪e,chart p b⟫_ℝ) = 0) :
    q = b ∨ q = c := by
  classical
  let dx := ⟪e,chart p c⟫_ℝ - ⟪e,chart p b⟫_ℝ
  let dy := ⟪f,chart p c⟫_ℝ - ⟪f,chart p b⟫_ℝ
  let u : Space := dx • f - dy • e
  have hdy0 : 0 < dy := sub_pos.mpr hdy
  have hu : u ≠ 0 := by
    intro h
    have e0 : ⟪e,u⟫_ℝ = -dy := by
      simp [u,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hef]
    rw [h,inner_zero_right] at e0
    linarith only [e0,hdy0]
  have ht : ⟪u,p⟫_ℝ = 0 := by
    simp [u,inner_sub_left,real_inner_smul_left,hte,htf]
  have ech : ⟪u,chart p c⟫_ℝ = ⟪u,chart p b⟫_ℝ := by
    have hh := chart_side_is_linear_height (e := e) (f := f)
      (a := chart p b) (b := chart p c) (x := chart p c)
    change dx*dy - dy*dx = ⟪u,chart p c⟫_ℝ - ⟪u,chart p b⟫_ℝ at hh
    rw [mul_comm dx dy,sub_self] at hh
    exact sub_eq_zero.mp hh.symm
  have eqh : ⟪u,chart p q⟫_ℝ = ⟪u,chart p b⟫_ℝ := by
    have hh := chart_side_is_linear_height (e := e) (f := f)
      (a := chart p b) (b := chart p c) (x := chart p q)
    rw [hz] at hh
    exact sub_eq_zero.mp hh.symm
  by_contra! hh
  let T := l.toFinset.filter fun q' => q' ≠ p ∧
    ⟪u,chart p q'⟫_ℝ = ⟪u,chart p b⟫_ℝ
  have hbc : b ≠ c := fun e0 => by rw [e0] at hdy; exact (lt_irrefl _) hdy
  have hbT : b ∈ T := by simp [T,hb,hbp]
  have hcT : c ∈ T := by simp [T,hc,hcp,ech]
  have hqT : q ∈ T := by simp [T,hq,hqp,eqh]
  have h3 : 2 < T.card := Finset.two_lt_card.mpr ⟨q,hqT,b,hbT,c,hcT,hh.1,hh.2,hbc⟩
  exact (not_lt_of_ge (chart_level_card_le_two hl hp hu ht _)) h3

end MO435078.TangentPlane
end

-- Source module: G435078TwoFaces
section
namespace MO435078.TangentPlane
open OMA.S_mo_435078
open scoped InnerProductSpace

 

theorem two_support_faces_crossing
    {V : Type*} [Fintype V] (X : V → Space) (l : List Space) (p e f : Space)
    (hl : GenericCurve.GeneralPosition l) (hp : p ∈ l)
    (hX : ∀ i, X i ∈ l ∧ X i ≠ p) (hinj : Function.Injective X)
    (hthird : ∀ i j : V, ∃ k, k ≠ i ∧ k ≠ j)
    (he : ‖e‖ = 1) (hte : ⟪e,p⟫_ℝ = 0) (htf : ⟪f,p⟫_ℝ = 0)
    (hef : ⟪e,f⟫_ℝ = 0)
    (hcoord : ∀ w : Space, ⟪p,w⟫_ℝ = 0 → w = ⟪e,w⟫_ℝ • e + ⟪f,w⟫_ℝ • f)
    
    (hcover : ∀ q, q ∈ l → q ≠ p → ∃ i, X i = q)
    (d : ℝ)
    (hnz : ∀ i, ⟪f,chart p (X i)⟫_ℝ ≠ d)
    (hboth : (∃ i, ⟪f,chart p (X i)⟫_ℝ < d) ∧ (∃ j, d < ⟪f,chart p (X j)⟫_ℝ)) :
    ∃ a b : V × V, a ≠ b ∧ ∀ r : V × V,
      ( (⟪f,chart p (X r.1)⟫_ℝ < d ∧ d < ⟪f,chart p (X r.2)⟫_ℝ) ∧
        SupportFaceAt l p (X r.1) (X r.2)) ↔ r = a ∨ r = b := by
  let x : V → ℝ := fun i => ⟪e,chart p (X i)⟫_ℝ
  let y : V → ℝ := fun i => ⟪f,chart p (X i)⟫_ℝ - d
  have nz (j : V) : y j ≠ 0 := sub_ne_zero.mpr (hnz j)
  have span (r : V × V) : Cut.spans y r ↔
      ⟪f,chart p (X r.1)⟫_ℝ < d ∧ d < ⟪f,chart p (X r.2)⟫_ℝ := by
    simp [Cut.spans,y,sub_neg,sub_pos]
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hboth
  have present : ∃ r, Cut.spans y r := ⟨(i,j),(span _).mpr ⟨hi,hj⟩⟩
  have side (r : V × V) (j : V) : Cut.side x y r j =
    (⟪e,chart p (X r.2)⟫_ℝ - ⟪e,chart p (X r.1)⟫_ℝ) *
      (⟪f,chart p (X j)⟫_ℝ - ⟪f,chart p (X r.1)⟫_ℝ) -
    (⟪f,chart p (X r.2)⟫_ℝ - ⟪f,chart p (X r.1)⟫_ℝ) *
      (⟪e,chart p (X j)⟫_ℝ - ⟪e,chart p (X r.1)⟫_ℝ) := by
    unfold Cut.side
    dsimp [x,y]
    ring
  have sep (r : V × V) (hr : Cut.spans y r) (j : V) :
      Cut.side x y r j = 0 → j = r.1 ∨ j = r.2 := by
    intro h
    rw [side] at h
    have t := (span r).mp hr
    rcases chart_determinant_zero_iff_endpoints hl hp (hX r.1).1 (hX r.2).1 (hX j).1
      (hX r.1).2 (hX r.2).2 (hX j).2 he hte htf hef (t.1.trans t.2) h with e0 | e0
    · exact Or.inl (hinj e0)
    · exact Or.inr (hinj e0)
  have full (r : V × V) (hr : Cut.spans y r) : ∃ j, Cut.side x y r j ≠ 0 := by
    obtain ⟨j,h1,h2⟩ := hthird r.1 r.2
    exact ⟨j,fun h => (sep r hr j h).elim h1 h2⟩
  have link (r : V × V) (hr : Cut.spans y r) :
      SupportFaceAt l p (X r.1) (X r.2) ↔ Cut.left x y r ∨ Cut.right x y r := by
    have t := (span r).mp hr
    have ht := t.1.trans t.2
    have hd : X r.1 ≠ X r.2 := by intro h; rw [h] at ht; exact (lt_irrefl _) ht
    constructor
    · intro h
      have hS := (supportFaceAt_iff_chartSupportEdgeAt hl hp (hX r.1).1
        (hX r.2).1 (hX r.1).2 (hX r.2).2).mp h
      rcases support_gives_determinant_sign (e:=e) (f:=f) hcoord ht hS with H | H
      · exact Or.inl fun j => by rw [side]; exact H _ (hX j).1 (hX j).2
      · exact Or.inr fun j => by rw [side]; exact H _ (hX j).1 (hX j).2
    · intro hh
      rcases hh with hL | hR
      · refine determinant_side_chart_support hl hp (hX r.1).1 (hX r.2).1
          (hX r.1).2 (hX r.2).2 hd he hte htf hef (sgn := 1)
          one_ne_zero ht.ne' ?_
        intro q hq hqp
        obtain ⟨j,rfl⟩ := hcover q hq hqp
        rw [one_mul,←side]
        exact hL j
      · refine determinant_side_chart_support hl hp (hX r.1).1 (hX r.2).1
          (hX r.1).2 (hX r.2).2 hd he hte htf hef (sgn := -1)
          (by norm_num) ht.ne' ?_
        intro q hq hqp
        obtain ⟨j,rfl⟩ := hcover q hq hqp
        rw [←side,neg_one_mul,neg_nonneg]
        exact hR j
  obtain ⟨a,b,hab,H⟩ := Cut.twoCrossings x y nz present sep full
  refine ⟨a,b,hab,fun r => ?_⟩
  rw [←span r, ←H r]
  constructor
  · rintro ⟨hr,h⟩
    exact ⟨hr,(link r hr).mp h⟩
  · rintro ⟨hr,h⟩
    exact ⟨hr,(link r hr).mpr h⟩

end MO435078.TangentPlane
end

-- Source module: G435078GlobalHeightV2
section
namespace MO435078.TangentPlane
open OMA.S_mo_435078
open scoped InnerProductSpace

theorem two_support_faces_straddling_height
    {V : Type*} [Fintype V] (X : V → Space) (l : List Space) (p e f w : Space)
    (hl : GenericCurve.GeneralPosition l) (hp : p ∈ l)
    (hX : ∀ i, X i ∈ l ∧ X i ≠ p) (hinj : Function.Injective X)
    (hthird : ∀ i j : V, ∃ k, k ≠ i ∧ k ≠ j)
    (hp1 : ‖p‖ = 1) (hX1 : ∀ i, ‖X i‖ = 1)
    (he : ‖e‖ = 1) (hte : ⟪e,p⟫_ℝ = 0) (htf : ⟪f,p⟫_ℝ = 0)
    (hef : ⟪e,f⟫_ℝ = 0)
    (hcoord : ∀ v : Space, ⟪p,v⟫_ℝ = 0 → v = ⟪e,v⟫_ℝ • e + ⟪f,v⟫_ℝ • f)
    (hcover : ∀ q, q ∈ l → q ≠ p → ∃ i, X i = q)
    {c : ℝ} (hc : 0 < c)
    (hf : ∀ v : Space, ⟪p,v⟫_ℝ = 0 → ⟪f,v⟫_ℝ = c * ⟪w,v⟫_ℝ)
    (hne : ∀ i, ⟪w,X i⟫_ℝ ≠ ⟪w,p⟫_ℝ)
    (hboth : (∃ i, ⟪w,X i⟫_ℝ < ⟪w,p⟫_ℝ) ∧ (∃ j, ⟪w,p⟫_ℝ < ⟪w,X j⟫_ℝ)) :
    ∃ a b : V × V, a ≠ b ∧ ∀ r : V × V,
      ((⟪w,X r.1⟫_ℝ < ⟪w,p⟫_ℝ ∧ ⟪w,p⟫_ℝ < ⟪w,X r.2⟫_ℝ) ∧
        SupportFaceAt l p (X r.1) (X r.2)) ↔ r = a ∨ r = b := by
  let d := c * ⟪w,p⟫_ℝ
  have dep (i : V) := depth_pos hp1 (hX1 i) (hX i).2.symm
  have hcI (i : V) : ⟪f,chart p (X i)⟫_ℝ = c * ⟪w,chart p (X i)⟫_ℝ :=
    hf _ (chart_in_plane hp1)
  have ll (i : V) : ⟪w,X i⟫_ℝ < ⟪w,p⟫_ℝ ↔ ⟪f,chart p (X i)⟫_ℝ < d := by
    rw [hcI,show d = c * ⟪w,p⟫_ℝ from rfl, mul_lt_mul_iff_right₀ hc]
    rw [lt_iff_le_and_ne,lt_iff_le_and_ne]
    exact and_congr (chart_height_le_iff w (dep i)) (not_congr (chart_height_eq_iff w (dep i)))
  have gg (i : V) : ⟪w,p⟫_ℝ < ⟪w,X i⟫_ℝ ↔ d < ⟪f,chart p (X i)⟫_ℝ := by
    rw [hcI,show d = c * ⟪w,p⟫_ℝ from rfl, mul_lt_mul_iff_right₀ hc]
    simpa only [not_le] using not_congr (chart_height_le_iff w (dep i))
  have ee (i : V) : ⟪f,chart p (X i)⟫_ℝ ≠ d := by
    intro h
    apply hne i
    have h' : c * ⟪w,chart p (X i)⟫_ℝ = c * ⟪w,p⟫_ℝ := by
      simpa only [hcI,d] using h
    exact (chart_height_eq_iff w (dep i)).mpr (mul_left_cancel₀ hc.ne' h')
  obtain ⟨⟨i,hi⟩, ⟨j,hj⟩⟩ := hboth
  obtain ⟨a,b,hab,H⟩ := two_support_faces_crossing X l p e f hl hp hX hinj
    hthird he hte htf hef hcoord hcover d ee ⟨⟨i,(ll i).mp hi⟩,⟨j,(gg j).mp hj⟩⟩
  exact ⟨a,b,hab,fun r => by rw [ll r.1, gg r.2]; exact H r⟩

end MO435078.TangentPlane
end

-- Source module: G435078AngularSweepV2
section
namespace MO435078.HeightIndex

open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

abbrev Nbr (i : V) := { j : V // j ≠ i }
abbrev PairAt (i : V) := Nbr i × Nbr i
def Cross (h : V → ℝ) (S : V → V → V → Prop) (i : V) (r : PairAt i) : Prop :=
  (h r.1.val < h i ∧ h i < h r.2.val) ∧ S i r.1.val r.2.val
abbrev Slice (h : V → ℝ) (S : V → V → V → Prop) (i : V) :=
  { r : PairAt i // Cross h S i r }
abbrev Faces (h : V → ℝ) (S : V → V → V → Prop) := Σ i, Slice h S i

structure SymmSupport (S : V → V → V → Prop) : Prop where
  first : ∀ {a b c}, S a b c → S b a c
  last : ∀ {a b c}, S a b c → S c b a

variable {h : V → ℝ} {S : V → V → V → Prop}
theorem SymmSupport.tail (T : SymmSupport S) {a b c : V}
    (H : S a b c) : S a c b := T.first (T.last (T.first H))

 

theorem symm_of_set (P : Set V → Prop) :
    SymmSupport (fun a b c => P {a,b,c}) := by
  constructor
  · intro a b c H
    have e : ({a,b,c} : Set V) = {b,a,c} := by ext; simp; tauto
    rw [← e]
    exact H
  · intro a b c H
    have e : ({a,b,c} : Set V) = {c,b,a} := by ext; simp; tauto
    rw [← e]
    exact H

def lo (f : Faces h S) : V := f.2.val.1.val
def hi (f : Faces h S) : V := f.2.val.2.val
def code (f : Faces h S) : V × V × V := (f.1, lo f, hi f)

theorem code_injective : Function.Injective (code (h := h) (S := S)) := by
  intro f g eq
  have hm : f.1 = g.1 := congrArg Prod.fst eq
  have hl : lo f = lo g := congrArg (fun x => x.2.1) eq
  have hu : hi f = hi g := congrArg (fun x => x.2.2) eq
  rcases f with ⟨i,r⟩
  rcases g with ⟨j,s⟩
  change i = j at hm
  subst j
  have hrs : r = s := Subtype.ext (Prod.ext (Subtype.ext hl) (Subtype.ext hu))
  rw [hrs]

def make (h : V → ℝ) (S : V → V → V → Prop) (a b c : V)
    (ab : h a < h b) (bc : h b < h c) (hs : S b a c) : Faces h S :=
  ⟨b, ⟨(⟨a, fun e => ab.ne (congrArg h e)⟩, ⟨c, fun e => bc.ne' (congrArg h e)⟩),
    ⟨⟨ab,bc⟩,hs⟩⟩⟩

def Incident (i : V) (f : Faces h S) : Prop := i = f.1 ∨ i = lo f ∨ i = hi f
def other (i : V) (f : Faces h S) : V × V :=
  if i = f.1 then (lo f, hi f) else
  if i = lo f then (f.1, hi f) else (lo f, f.1)

def codeOf (h : V → ℝ) (i : V) (r : V × V) : V × V × V :=
  if h i < h r.1 then (r.1, i, r.2) else
  if h r.2 < h i then (r.2, r.1, i) else (i, r.1, r.2)

def Base (S : V → V → V → Prop) (i a b : V) : Prop :=
  a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ S i a b
def Asc (h : V → ℝ) (a b : V) : Prop := h a < h b
abbrev Edges (S : V → V → V → Prop) (i : V) (O : V → V → Prop) :=
  { r : V × V // Base S i r.1 r.2 ∧ O r.1 r.2 }

theorem remove_vertex (T : SymmSupport S) (i : V) (f : Faces h S) (e : Incident i f) :
    (Base S i (other i f).1 (other i f).2 ∧ Asc h (other i f).1 (other i f).2) ∧
      codeOf h i (other i f) = code f := by
  have l : h (lo f) < h f.1 := f.2.property.1.1
  have u : h f.1 < h (hi f) := f.2.property.1.2
  have s : S f.1 (lo f) (hi f) := f.2.property.2
  have lm : lo f ≠ f.1 := fun a => l.ne (congrArg h a)
  have mu : f.1 ≠ hi f := fun a => u.ne (congrArg h a)
  have lu : lo f ≠ hi f := fun a => (l.trans u).ne (congrArg h a)
  unfold Incident at e
  rcases e with e | e | e <;> subst i
  · rw [show other f.1 f = (lo f, hi f) by simp [other]]
    refine ⟨⟨⟨lm, mu.symm, lu, s⟩, l.trans u⟩, ?_⟩
    simp [codeOf, code, not_lt.mpr l.le, not_lt.mpr u.le]
  · rw [show other (lo f) f = (f.1, hi f) by simp [other, lm]]
    refine ⟨⟨⟨lm.symm, lu.symm, mu, T.first s⟩, u⟩, ?_⟩
    simp [codeOf, code, l]
  · rw [show other (hi f) f = (lo f, f.1) by simp [other, mu.symm, lu.symm]]
    refine ⟨⟨⟨lu, mu, lm, T.last s⟩, l⟩, ?_⟩
    simp [codeOf, code, not_lt.mpr (l.trans u).le, u]

def dropVertex (h : V → ℝ) (T : SymmSupport S) (i : V)
    (f : { f : Faces h S // Incident i f }) : Edges S i (Asc h) :=
  ⟨other i f.val, (remove_vertex T i f.val f.property).1⟩

theorem drop_bijective (hh : Function.Injective h) (T : SymmSupport S) (i : V) :
    Function.Bijective (dropVertex h T i) := by
  constructor
  · intro f g eq
    have a : other i f.val = other i g.val := congrArg Subtype.val eq
    apply Subtype.ext
    apply code_injective
    exact (remove_vertex T i f.val f.property).2.symm.trans
      ((congrArg (codeOf h i) a).trans (remove_vertex T i g.val g.property).2)
  · rintro ⟨⟨a,b⟩,⟨⟨hai,hbi,_,s⟩,ab⟩⟩
    change a ≠ i at hai
    change b ≠ i at hbi
    change S i a b at s
    change h a < h b at ab
    rcases lt_or_gt_of_ne (show h i ≠ h a from fun E => hai (hh E.symm)) with ia | ai
    · refine ⟨⟨make h S i a b ia ab (T.first s), Or.inr (Or.inl rfl)⟩,
        Subtype.ext ?_⟩
      change other i (make h S i a b ia ab (T.first s)) = (a,b)
      simp [other, make, lo, hi, hai.symm]
    · rcases lt_or_gt_of_ne (show h i ≠ h b from fun E => hbi (hh E.symm)) with ib | bi
      · refine ⟨⟨make h S a i b ai ib s, Or.inl rfl⟩, Subtype.ext ?_⟩
        change other i (make h S a i b ai ib s) = (a,b)
        simp [other, make, lo, hi]
      · refine ⟨⟨make h S a b i ab bi (T.last s), Or.inr (Or.inr rfl)⟩,
          Subtype.ext ?_⟩
        change other i (make h S a b i ab bi (T.last s)) = (a,b)
        simp [other, make, lo, hi, hai.symm, hbi.symm]

def incidentEquiv (hh : Function.Injective h) (T : SymmSupport S) (i : V) :
    { f : Faces h S // Incident i f } ≃ Edges S i (Asc h) :=
  Equiv.ofBijective (dropVertex h T i) (drop_bijective hh T i)

 

def UniqueOrder (S : V → V → V → Prop) (i : V) (O : V → V → Prop) : Prop :=
  ∀ a b, Base S i a b → (O a b ↔ ¬ O b a)

theorem asc_order (hh : Function.Injective h) (S : V → V → V → Prop) (i : V) :
    UniqueOrder S i (Asc h) := by
  intro a b hab
  have ne : h a ≠ h b := fun e => hab.2.2.1 (hh e)
  change h a < h b ↔ ¬ h b < h a
  exact ⟨fun hlt => not_lt.mpr hlt.le, fun hle => lt_of_le_of_ne (le_of_not_gt hle) ne⟩

def orient {i : V} {O P : V → V → Prop} (T : SymmSupport S)
    (onlyP : UniqueOrder S i P) (e : Edges S i O) : Edges S i P :=
  if c : P e.val.1 e.val.2 then ⟨e.val,e.property.1,c⟩ else
    ⟨(e.val.2,e.val.1),
      ⟨e.property.1.2.1,e.property.1.1,e.property.1.2.2.1.symm,T.tail e.property.1.2.2.2⟩,
      Classical.byContradiction fun d => c ((onlyP _ _ e.property.1).mpr d)⟩

theorem reorient_twice {i : V} {O P : V → V → Prop} (T : SymmSupport S)
    (onlyO : UniqueOrder S i O) (onlyP : UniqueOrder S i P) (e : Edges S i O) :
    orient T onlyO (orient T onlyP e) = e := by
  have he := e.property.2
  have hn := (onlyO _ _ e.property.1).mp he
  apply Subtype.ext
  by_cases c : P e.val.1 e.val.2
  · simp [orient, c, he]
  · simp [orient, c, hn]

def orderEquiv {i : V} {O P : V → V → Prop} (T : SymmSupport S)
    (onlyO : UniqueOrder S i O) (onlyP : UniqueOrder S i P) :
    Edges S i O ≃ Edges S i P where
  toFun := orient T onlyP
  invFun := orient T onlyO
  left_inv := reorient_twice T onlyO onlyP
  right_inv := reorient_twice T onlyP onlyO

def localEquiv {i : V} {O : V → V → Prop} (hh : Function.Injective h)
    (T : SymmSupport S) (onlyO : UniqueOrder S i O) :
    { f : Faces h S // Incident i f } ≃ Edges S i O :=
  (incidentEquiv hh T i).trans (orderEquiv T (asc_order hh S i) onlyO)

def vertexAngle (A : V → V → V → ℝ) (f : Faces h S) (i : V) : ℝ :=
  if Incident i f then A i (other i f).1 (other i f).2 else 0

theorem orient_angle {i : V} {O P : V → V → Prop} (T : SymmSupport S)
    (onlyP : UniqueOrder S i P) (A : V → V → V → ℝ)
    (symA : ∀ a b, A i a b = A i b a) (e : Edges S i O) :
    A i e.val.1 e.val.2 =
      A i (orient T onlyP e).val.1 (orient T onlyP e).val.2 := by
  by_cases c : P e.val.1 e.val.2
  · simp [orient,c]
  · simpa [orient,c] using symA e.val.1 e.val.2

variable [Fintype V]

 
theorem sum_at_vertex {i : V} {O : V → V → Prop}
    (hh : Function.Injective h) (T : SymmSupport S) (onlyO : UniqueOrder S i O)
    (A : V → V → V → ℝ) (symA : ∀ a b, A i a b = A i b a) :
    (∑ f : Faces h S, vertexAngle A f i) =
    ∑ e : Edges S i O, A i e.val.1 e.val.2 := by
  let W : Faces h S → ℝ := fun f => A i (other i f).1 (other i f).2
  calc
    (∑ f : Faces h S, vertexAngle A f i)
        = ∑ f ∈ univ.filter (Incident i), W f := by
            exact (Finset.sum_filter (s := univ) (Incident i) W).symm
    _ = ∑ f : {f : Faces h S // Incident i f}, W f.val :=
          Finset.sum_subtype (p := Incident i) _ (by simp) W
    _ = ∑ e : Edges S i O, A i e.val.1 e.val.2 := by
          apply Fintype.sum_equiv (localEquiv hh T onlyO)
          intro f
          exact orient_angle T onlyO A symA (dropVertex h T i f)

theorem around {i : V} {O : V → V → Prop}
    (hh : Function.Injective h) (T : SymmSupport S) (onlyO : UniqueOrder S i O)
    (A : V → V → V → ℝ) (symA : ∀ a b, A i a b = A i b a)
    (planar : (∑ e : Edges S i O, A i e.val.1 e.val.2) = 2 * Real.pi) :
    (∑ f : Faces h S, vertexAngle A f i) = 2 * Real.pi :=
  (sum_at_vertex hh T onlyO A symA).trans planar

 

def chartEquiv {i : V} {O : V → V → Prop} (Q : PairAt i → Prop)
    (spec : ∀ r : PairAt i, Q r ↔
      Base S i r.1.val r.2.val ∧ O r.1.val r.2.val) :
    Edges S i O ≃ {r : PairAt i // Q r} where
  toFun e := ⟨(⟨e.val.1, e.property.1.1⟩, ⟨e.val.2, e.property.1.2.1⟩),
    (spec (⟨e.val.1, e.property.1.1⟩, ⟨e.val.2, e.property.1.2.1⟩)).mpr e.property⟩
  invFun r := ⟨(r.val.1.val, r.val.2.val), (spec r.val).mp r.property⟩
  left_inv e := by apply Subtype.ext; rfl
  right_inv r := by apply Subtype.ext; rfl

theorem around_chart {i : V} {O : V → V → Prop}
    (hh : Function.Injective h) (T : SymmSupport S) (onlyO : UniqueOrder S i O)
    (Q : PairAt i → Prop)
    (spec : ∀ r : PairAt i, Q r ↔
      Base S i r.1.val r.2.val ∧ O r.1.val r.2.val)
    (A : V → V → V → ℝ) (symA : ∀ a b, A i a b = A i b a)
    (B : PairAt i → ℝ)
    (bridge : ∀ r : PairAt i, Q r → A i r.1.val r.2.val = B r)
    (planar : (∑ r : {r : PairAt i // Q r}, B r.val) = 2 * Real.pi) :
    (∑ f : Faces h S, vertexAngle A f i) = 2 * Real.pi := by
  apply around hh T onlyO A symA
  refine Eq.trans ?_ planar
  apply Fintype.sum_equiv (chartEquiv Q spec)
  intro e
  exact bridge _ ((chartEquiv Q spec) e).property

theorem slice_two (h : V → ℝ) (S : V → V → V → Prop) (i : V)
    (ht : ∃ a b : PairAt i, a ≠ b ∧ ∀ r, Cross h S i r ↔ r = a ∨ r = b) :
    Fintype.card (Slice h S i) = 2 := by
  obtain ⟨a,b,hab,eq⟩ := ht
  have hset : univ.filter (Cross h S i) = ({a,b} : Finset (PairAt i)) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, eq, mem_insert, mem_singleton]
  rw [show Fintype.card (Slice h S i) = (univ.filter (Cross h S i)).card from
      Fintype.card_subtype (Cross h S i), hset]
  simp [hab]

theorem slice_empty (h : V → ℝ) (S : V → V → V → Prop) (i : V)
    (hn : (∀ j, h i ≤ h j) ∨ (∀ j, h j ≤ h i)) :
    Fintype.card (Slice h S i) = 0 := by
  have hnone (r : PairAt i) : ¬ Cross h S i r := by
    intro c
    rcases hn with hmin | hmax
    · exact (not_lt.mpr (hmin _)) c.1.1
    · exact (not_lt.mpr (hmax _)) c.1.2
  have hset : univ.filter (Cross h S i) = ∅ := by
    ext r
    simp [hnone]
  rw [show Fintype.card (Slice h S i) = (univ.filter (Cross h S i)).card from
      Fintype.card_subtype (Cross h S i), hset, card_empty]

theorem count_faces (nv : Fintype.card V = 32) (hh : Function.Injective h)
    (local_two : ∀ i : V,
      ((∃ a : Nbr i, h a.val < h i) ∧ (∃ b : Nbr i, h i < h b.val)) →
        ∃ a b : PairAt i, a ≠ b ∧ ∀ r, Cross h S i r ↔ r = a ∨ r = b) :
    Fintype.card (Faces h S) = 60 := by
  have ne : (univ : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, nv]
    decide
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image univ h ne
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image univ h ne
  have minH (i : V) : h l ≤ h i := hl i (mem_univ _)
  have maxH (i : V) : h i ≤ h u := hu i (mem_univ _)
  have lu : l ≠ u := by
    intro e
    have allL (i : V) : l = i := hh (le_antisymm (minH i) (e.symm ▸ maxH i))
    have onlyL : (univ : Finset V) = {l} := by
      ext i
      rw [Finset.mem_singleton]
      exact ⟨fun _ => (allL i).symm, fun _ => mem_univ _⟩
    have hcard := congrArg Finset.card onlyL
    rw [Finset.card_univ, Finset.card_singleton] at hcard
    omega
  have count (i : V) : Fintype.card (Slice h S i) +
      2 * ((if i = l then 1 else 0) + (if i = u then 1 else 0)) = 2 := by
    by_cases il : i = l
    · subst i
      simp [slice_empty h S l (Or.inl minH), lu]
    by_cases iu : i = u
    · subst i
      simp [slice_empty h S u (Or.inr maxH), lu.symm]
    have big := lt_of_le_of_ne (minH i) (fun e => il (hh e).symm)
    have small := lt_of_le_of_ne (maxH i) (fun e => iu (hh e))
    have two := slice_two h S i (local_two i
      ⟨⟨⟨l,fun e => il e.symm⟩,big⟩,⟨⟨u,fun e => iu e.symm⟩,small⟩⟩)
    rw [two, if_neg il, if_neg iu]
  have total : (∑ i : V, (Fintype.card (Slice h S i) +
      2 * ((if i = l then 1 else 0) + (if i = u then 1 else 0)))) = ∑ _i : V, (2 : ℕ) :=
    Finset.sum_congr rfl (fun i _ => count i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at total
  change Fintype.card (Sigma (Slice h S)) = 60
  rw [Fintype.card_sigma]
  simp [Finset.sum_const, nv] at total
  omega

def incN (f : Faces h S) (i : V) : ℕ :=
  (if i = f.1 then 1 else 0) +
  (if i = lo f then 1 else 0) +
  (if i = hi f then 1 else 0)

def inc (f : Faces h S) (i : V) : ℝ := incN f i

def degree (h : V → ℝ) (S : V → V → V → Prop) (i : V) : ℕ :=
  ∑ f : Faces h S, incN f i

theorem inc_three (f : Faces h S) : (∑ i, inc f i) = 3 := by
  have n : (∑ i, incN f i) = 3 := by simp [incN, Finset.sum_add_distrib]
  unfold inc
  exact_mod_cast n

theorem inc_degree (i : V) : (∑ f : Faces h S, inc f i) = (degree h S i : ℝ) := by
  simp only [inc, degree, Nat.cast_sum]

end
end MO435078.HeightIndex

 

namespace MO435078.Sweep
open Real Finset
open scoped Classical
noncomputable section

 
structure Ray where
  t : ℝ
  plus : Bool
  lo : 0 ≤ t
  hi : t ≤ π

def x (p : Ray) := if p.plus then cos p.t else -cos p.t
def y (p : Ray) := if p.plus then sin p.t else -sin p.t
def side (p : Ray) (z : ℝ) : Prop := if p.plus then z < p.t else p.t < z
def cut (p q : Ray) (z : ℝ) : Prop := ¬ (side p z ↔ side q z)
def cross (p : Ray) (z : ℝ) := cos z * y p - sin z * x p

theorem polar {a b : ℝ} (hu : a^2 + b^2 = 1) :
    ∃ p : Ray, x p = a ∧ y p = b := by
  have hlo : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a+1)]
  have hhi : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a-1)]
  by_cases hb : 0 ≤ b
  · refine ⟨⟨arccos a, true, arccos_nonneg _, arccos_le_pi _⟩, ?_, ?_⟩
    · exact cos_arccos hlo hhi
    · change sin (arccos a) = b
      rw [sin_arccos, show 1-a^2 = b^2 by linarith, sqrt_sq hb]
  · refine ⟨⟨arccos (-a), false, arccos_nonneg _, arccos_le_pi _⟩, ?_, ?_⟩
    · change -cos (arccos (-a)) = a
      rw [cos_arccos (show -1 ≤ -a by linarith) (show -a ≤ 1 by linarith), neg_neg]
    · change -sin (arccos (-a)) = b
      rw [sin_arccos, show 1-(-a)^2 = (-b)^2 by nlinarith,
        sqrt_sq (by linarith : 0 ≤ -b), neg_neg]

theorem cross_spec (p : Ray) {z : ℝ} (lo : 0 < z) (hi : z < π) (nz : z ≠ p.t) :
    cross p z ≠ 0 ∧ (0 < cross p z ↔ side p z) := by
  have cp : cross p z = if p.plus then sin (p.t-z) else -sin (p.t-z) := by
    unfold cross x y
    cases h : p.plus <;> simp [sin_sub] <;> ring
  rw [cp]
  unfold side
  rcases lt_or_gt_of_ne nz with lt | gt
  · have a := sin_pos_of_pos_of_lt_pi (sub_pos.mpr lt) (by linarith [p.hi])
    cases h : p.plus <;> simp [a,a.ne',lt,not_lt.mpr lt.le,not_lt.mpr a.le]
  · have a := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr gt) (by linarith [p.lo])
    cases h : p.plus <;> simp [a,a.ne,gt,not_lt.mpr gt.le,not_lt.mpr a.le]

def arc (p q : Ray) (z : ℝ) :=
  if p.plus = q.plus then |min z p.t - min z q.t| else z - |min z p.t - min z q.t|

theorem start (p q : Ray) : arc p q 0 = 0 := by
  simp [arc, min_eq_left p.lo, min_eq_left q.lo]

theorem finish (p q : Ray) :
    arc p q π = arccos (x p * x q + y p * y q) := by
  have ha : |p.t - q.t| ≤ π := abs_le.mpr ⟨by linarith [p.lo,q.hi],
    by linarith [q.lo,p.hi]⟩
  have hc : cos |p.t - q.t| = cos p.t * cos q.t + sin p.t * sin q.t := by
    rw [Real.cos_abs, cos_sub]
  have hp := arccos_cos (abs_nonneg _) ha
  have hn := arccos_cos (sub_nonneg.mpr ha) (sub_le_self π (abs_nonneg _))
  rw [hc] at hp
  rw [cos_pi_sub,hc] at hn
  unfold arc x y
  rw [min_eq_right p.hi, min_eq_right q.hi]
  cases a : p.plus <;> cases b : q.plus
  · change |p.t - q.t| = arccos ((-cos p.t) * (-cos q.t) + (-sin p.t) * (-sin q.t))
    simpa only [neg_mul_neg] using hp.symm
  · change π - |p.t - q.t| = arccos ((-cos p.t) * cos q.t + (-sin p.t) * sin q.t)
    rw [← hn]; congr 1; ring
  · change π - |p.t - q.t| = arccos (cos p.t * (-cos q.t) + sin p.t * (-sin q.t))
    rw [← hn]; congr 1; ring
  · exact hp.symm

theorem arc_step (p q : Ray) {a b z : ℝ} (az : a < z) (zb : z < b)
    (hp : p.t ≤ a ∨ b ≤ p.t) (hq : q.t ≤ a ∨ b ≤ q.t) :
    arc p q b - arc p q a = (if cut p q z then (1 : ℝ) else 0) * (b-a) := by
  have ab := az.trans zb
  have d : |min b p.t - min b q.t| - |min a p.t - min a q.t| =
      (if (z < p.t ↔ z < q.t) then 0 else b-a) := by
    rcases hp with pl | pr <;> rcases hq with ql | qr
    · simp [min_eq_right (pl.trans ab.le),min_eq_right (ql.trans ab.le),
        min_eq_right pl,min_eq_right ql,not_lt.mpr (pl.trans az.le),not_lt.mpr (ql.trans az.le)]
    · simp only [min_eq_right (pl.trans ab.le),min_eq_right pl,min_eq_left qr,
        min_eq_left (ab.le.trans qr),abs_of_nonpos (sub_nonpos.mpr (pl.trans ab.le)),
        abs_of_nonpos (sub_nonpos.mpr pl)]
      simp [not_lt.mpr (pl.trans az.le),zb.trans_le qr]
      <;> ring
    · simp only [min_eq_left pr,min_eq_left (ab.le.trans pr),min_eq_right (ql.trans ab.le),
        min_eq_right ql,abs_of_nonneg (sub_nonneg.mpr (ql.trans ab.le)),
        abs_of_nonneg (sub_nonneg.mpr ql)]
      simp [zb.trans_le pr,not_lt.mpr (ql.trans az.le)]
      <;> ring
    · simp [min_eq_left pr,min_eq_left qr,min_eq_left (ab.le.trans pr),
        min_eq_left (ab.le.trans qr),zb.trans_le pr,zb.trans_le qr]
  have np : p.t < z ↔ ¬ z < p.t := by rcases hp with h|h <;> constructor <;> intro <;> linarith
  have nq : q.t < z ↔ ¬ z < q.t := by rcases hq with h|h <;> constructor <;> intro <;> linarith
  unfold arc cut side
  cases a₁ : p.plus <;> cases b₁ : q.plus <;>
    by_cases pp : z < p.t <;> by_cases qq : z < q.t <;>
    simp [np,nq,pp,qq] at d ⊢ <;> linarith

 

theorem sweep_partition (s : Finset ℝ) (F : ℝ → ℝ) {l r : ℝ} (lr : l ≤ r)
    (step : ∀ a b : ℝ, l ≤ a → a < b → b ≤ r →
      (∀ x ∈ s, x ≤ a ∨ b ≤ x) → F b = F a) : F r = F l := by
  induction s using Finset.induction_on generalizing l r with
  | empty =>
    rcases lr.eq_or_lt with h|h
    · rw [h]
    · exact step l r le_rfl h le_rfl (by simp)
  | @insert x s _ ih =>
    by_cases xl : x ≤ l
    · apply ih lr
      intro a b la ab br gap
      apply step a b la ab br
      intro t ht
      rcases mem_insert.mp ht with rfl | h
      · exact Or.inl (xl.trans la)
      · exact gap t h
    by_cases rx : r ≤ x
    · apply ih lr
      intro a b la ab br gap
      apply step a b la ab br
      intro t ht
      rcases mem_insert.mp ht with rfl | h
      · exact Or.inr (br.trans rx)
      · exact gap t h
    have lx := le_of_not_ge xl
    have xr := le_of_not_ge rx
    trans F x
    · apply ih xr
      intro a b xa ab br gap
      apply step a b (lx.trans xa) ab br
      intro t ht
      rcases mem_insert.mp ht with rfl | h
      · exact Or.inl xa
      · exact gap t h
    · apply ih lx
      intro a b la ab bx gap
      apply step a b la ab (bx.trans xr)
      intro t ht
      rcases mem_insert.mp ht with rfl | h
      · exact Or.inr bx
      · exact gap t h

 

theorem angle_sum {V E : Type*} [Fintype V] [Fintype E] (R : V → Ray) (u v : E → V)
    (two : ∀ z : ℝ, 0 < z → z < π → (∀ i, z ≠ (R i).t) →
      (∑ e, if cut (R (u e)) (R (v e)) z then (1:ℝ) else 0) = 2) :
    (∑ e, arccos (x (R (u e)) * x (R (v e)) + y (R (u e)) * y (R (v e)))) = 2 * π := by
  let F : ℝ → ℝ := fun z => (∑ e, arc (R (u e)) (R (v e)) z) - 2 * z
  have main : F π = F 0 := by
    apply sweep_partition (univ.image fun i => (R i).t) F pi_pos.le
    intro a b lo ab hi gap
    obtain ⟨z,az,zb⟩ := exists_between ab
    have noCut (i : V) := gap _ (mem_image_of_mem (fun i => (R i).t) (mem_univ i))
    have hz (i : V) : z ≠ (R i).t := by
      rcases noCut i with h|h <;> linarith
    have hsum := two z (lo.trans_lt az) (zb.trans_le hi) hz
    have hd : (∑ e, arc (R (u e)) (R (v e)) b) -
        (∑ e, arc (R (u e)) (R (v e)) a) = 2 * (b-a) := by
      rw [← Finset.sum_sub_distrib]
      calc
        _ = ∑ e, (if cut (R (u e)) (R (v e)) z then (1:ℝ) else 0) * (b-a) :=
          Finset.sum_congr rfl fun e _ => arc_step _ _ az zb (noCut _) (noCut _)
        _ = _ := by rw [← Finset.sum_mul,hsum]
    dsimp [F]
    linarith
  simpa only [F,start,finish,Finset.sum_const_zero,mul_zero,sub_zero,sub_eq_zero] using main

end
end MO435078.Sweep

 

namespace MO435078.HeightIndex
open Real Finset MO435078.Sweep
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {i : V} {h : V → ℝ} {S : V → V → V → Prop}

def byHeight (h : V → ℝ) (S : V → V → V → Prop) (i : V) (r : PairAt i) : Prop :=
  h r.1.val < h r.2.val ∧ S i r.1.val r.2.val

theorem byHeight_spec (h : V → ℝ) (S : V → V → V → Prop) (i : V) (r : PairAt i) :
    byHeight h S i r ↔ Base S i r.1.val r.2.val ∧ Asc h r.1.val r.2.val := by
  exact ⟨fun t => ⟨⟨r.1.property, r.2.property, fun e => t.1.ne (congrArg h e), t.2⟩,
    t.1⟩, fun t => ⟨t.2,t.1.2.2.2⟩⟩

theorem swapSum (F : PairAt i → ℝ) :
    (∑ r : PairAt i, F (Prod.swap r)) = ∑ r : PairAt i, F r :=
  Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)

 

theorem rotating_count (hh : Function.Injective h) (T : SymmSupport S)
    (R : Nbr i → Ray) (z : ℝ) (g : V → ℝ)
    (sgn : ∀ j : Nbr i, (g j.val < g i ↔ ¬ side (R j) z) ∧
                         (g i < g j.val ↔ side (R j) z))
    (ht : ∃ a b : PairAt i, a ≠ b ∧ ∀ r, Cross g S i r ↔ r = a ∨ r = b) :
    (∑ e : {r : PairAt i // byHeight h S i r},
      if cut (R e.val.1) (R e.val.2) z then (1:ℝ) else 0) = 2 := by
  let I : PairAt i → ℝ := fun r => if cut (R r.1) (R r.2) z then 1 else 0
  let D : PairAt i → ℝ := fun r => if byHeight h S i r then I r else 0
  let C : PairAt i → ℝ := fun r => if Cross g S i r then 1 else 0
  have pair (r : PairAt i) : D r + D r.swap = C r + C r.swap := by
    rcases r with ⟨j,k⟩
    have sym : S i k.val j.val ↔ S i j.val k.val := ⟨T.tail, T.tail⟩
    simp only [D, I, C, Cross, byHeight, cut, Prod.swap, sym, (sgn j).1,
      (sgn k).1, (sgn j).2, (sgn k).2]
    rcases lt_trichotomy (h j.val) (h k.val) with lt|eq|gt
    · by_cases sj : side (R j) z <;> by_cases sk : side (R k) z <;>
        simp [lt,not_lt.mpr lt.le,sj,sk]
    · have jk : j = k := Subtype.ext (hh eq)
      subst k
      by_cases sj : side (R j) z <;> simp [sj]
    · by_cases sj : side (R j) z <;> by_cases sk : side (R k) z <;>
        simp [gt,not_lt.mpr gt.le,sj,sk]
  have hs : (∑ r, (D r + D r.swap)) = ∑ r, (C r + C r.swap) :=
    Finset.sum_congr rfl fun r _ => pair r
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,swapSum D,swapSum C] at hs
  have hc : (∑ r, C r) = 2 := by
    change (∑ r : PairAt i, if Cross g S i r then (1:ℝ) else 0) = 2
    rw [← Finset.sum_filter]
    have n := slice_two g S i ht
    rw [show Fintype.card (Slice g S i) = (univ.filter (Cross g S i)).card from
      Fintype.card_subtype (Cross g S i)] at n
    simp [n]
  have hd : (∑ r, D r) = 2 := by linarith
  change (∑ e : {r : PairAt i // byHeight h S i r}, I e.val) = 2
  rw [← Finset.sum_subtype (p := byHeight h S i) (univ.filter (byHeight h S i))
       (by simp) I, Finset.sum_filter]
  exact hd

theorem around_sweep (hh : Function.Injective h) (T : SymmSupport S)
    (A : V → V → V → ℝ) (symA : ∀ a b, A i a b = A i b a)
    (R : Nbr i → Ray)
    (angle : ∀ j k : Nbr i, S i j.val k.val →
      A i j.val k.val = arccos (x (R j) * x (R k) + y (R j) * y (R k)))
    (lines : ∀ z : ℝ, 0 < z → z < π → (∀ j, z ≠ (R j).t) →
      ∃ g : V → ℝ, (∀ j : Nbr i, (g j.val < g i ↔ ¬ side (R j) z) ∧
          (g i < g j.val ↔ side (R j) z)) ∧
        ∃ a b : PairAt i, a ≠ b ∧ ∀ r, Cross g S i r ↔ r = a ∨ r = b) :
    (∑ f : Faces h S, vertexAngle A f i) = 2 * π := by
  apply around_chart hh T (asc_order hh S i) (byHeight h S i) (byHeight_spec h S i) A symA
    (fun r => arccos (x (R r.1) * x (R r.2) + y (R r.1) * y (R r.2)))
    (fun r e => angle _ _ e.2)
  refine angle_sum R (fun e : {r : PairAt i // byHeight h S i r} => e.val.1)
    (fun e => e.val.2) ?_
  intro z lo hi nz
  obtain ⟨g,sgn,ht⟩ := lines z lo hi nz
  exact rotating_count hh T R z g sgn ht

end
end MO435078.HeightIndex

namespace MO435078.HeightIndex
open Real Finset MO435078.Sweep
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {i : V} {h : V → ℝ} {S : V → V → V → Prop}

def rotated (X Y : V → ℝ) (z : ℝ) (j : V) : ℝ := cos z * Y j - sin z * X j

 

theorem around_coordinates (hh : Function.Injective h) (T : SymmSupport S)
    (A : V → V → V → ℝ) (symA : ∀ a b, A i a b = A i b a)
    (X Y : V → ℝ) (hx : X i = 0) (hy : Y i = 0)
    (ρ : Nbr i → ℝ) (pos : ∀ j, 0 < ρ j)
    (sq : ∀ j : Nbr i, X j.val ^ 2 + Y j.val ^ 2 = ρ j ^ 2)
    (angle : ∀ j k : Nbr i, S i j.val k.val →
      A i j.val k.val =
        arccos ((X j.val * X k.val + Y j.val * Y k.val) / (ρ j * ρ k)))
    (lines : ∀ z : ℝ, 0 < z → z < π →
      (∀ j : Nbr i, rotated X Y z j.val ≠ rotated X Y z i) →
      ∃ a b : PairAt i, a ≠ b ∧ ∀ r, Cross (rotated X Y z) S i r ↔ r = a ∨ r = b) :
    (∑ f : Faces h S, vertexAngle A f i) = 2 * π := by
  have unit (j : Nbr i) : (X j.val / ρ j)^2 + (Y j.val / ρ j)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,sq j,div_self (pow_ne_zero _ (pos j).ne')]
  choose R rx ry using fun j => polar (unit j)
  apply around_sweep hh T A symA R
  · intro j k e
    rw [angle j k e,rx j,rx k,ry j,ry k,div_mul_div_comm,div_mul_div_comm,add_div]
  intro z lo hi nz
  have origin : rotated X Y z i = 0 := by simp [rotated,hx,hy]
  have scaled (j : Nbr i) : Sweep.cross (R j) z = rotated X Y z j.val / ρ j := by
    rw [Sweep.cross,rx j,ry j,rotated,sub_div,mul_div_assoc,mul_div_assoc]
  have valid (j : Nbr i) := cross_spec (R j) lo hi (nz j)
  have neq (j : Nbr i) : rotated X Y z j.val ≠ rotated X Y z i := by
    intro eq
    apply (valid j).1
    rw [scaled j,eq,origin,zero_div]
  refine ⟨rotated X Y z, ?_, lines z lo hi neq⟩
  intro j
  have above := (valid j).2
  rw [scaled j,lt_div_iff₀ (pos j),zero_mul,← origin] at above
  refine ⟨?_,above⟩
  rw [← above]
  exact ⟨fun lt => not_lt.mpr lt.le,
    fun n => lt_of_le_of_ne (le_of_not_gt n) (neq j)⟩

end
end MO435078.HeightIndex
end

-- Source module: G435078AngularFrameV2
section
namespace MO435078.AngularFrame
open OMA.S_mo_435078 MO435078.TangentPlane MO435078.HeightIndex Real
open scoped InnerProductSpace Classical
noncomputable section

def tangent (p q : Space) : Space := q - ⟪p,q⟫_ℝ • p
def angle (p q r : Space) : ℝ :=
  arccos (⟪tangent p q,tangent p r⟫_ℝ / (‖tangent p q‖ * ‖tangent p r‖))

theorem sym (p q r : Space) : angle p q r = angle p r q := by
  unfold angle
  rw [real_inner_comm (tangent p r) (tangent p q),mul_comm ‖tangent p q‖]

theorem tangent_nonzero {p q : Space} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ne : q ≠ p) (ant : q ≠ -p) : 0 < ‖tangent p q‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have eq : q = ⟪p,q⟫_ℝ • p := sub_eq_zero.mp hz
  have h := congrArg norm eq
  rw [hq,norm_smul,hp,mul_one,Real.norm_eq_abs] at h
  rcases le_total 0 ⟪p,q⟫_ℝ with s|s
  · rw [abs_of_nonneg s] at h
    rw [← h, one_smul] at eq
    exact ne eq
  · rw [abs_of_nonpos s] at h
    have u : ⟪p,q⟫_ℝ = -1 := by linarith
    rw [u,neg_one_smul] at eq
    exact ant eq

theorem unit_of_inner {v : Space} (hv : ⟪v,v⟫_ℝ = 1) : ‖v‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at hv
  nlinarith [norm_nonneg v]

variable {p e f : Space}
structure Frame (p e f : Space) : Prop where
  en : ‖e‖ = 1
  fn : ‖f‖ = 1
  ep : ⟪e,p⟫_ℝ = 0
  fp : ⟪f,p⟫_ℝ = 0
  ef : ⟪e,f⟫_ℝ = 0
  coord : ∀ v : Space, ⟪p,v⟫_ℝ = 0 → v = ⟪e,v⟫_ℝ • e + ⟪f,v⟫_ℝ • f

theorem Frame.expand (fr : Frame p e f) (hp : ‖p‖ = 1) (q : Space) :
    tangent p q = ⟪e,q⟫_ℝ • e + ⟪f,q⟫_ℝ • f := by
  have hz : ⟪p,tangent p q⟫_ℝ = 0 := by
    simp [tangent,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hp]
  have c := fr.coord _ hz
  have h (w : Space) (hw : ⟪w,p⟫_ℝ = 0) : ⟪w,tangent p q⟫_ℝ = ⟪w,q⟫_ℝ := by
    simp [tangent, inner_sub_right, real_inner_smul_right, hw]
  rw [h _ fr.ep,h _ fr.fp] at c
  exact c

theorem Frame.prod (fr : Frame p e f) (hp : ‖p‖ = 1) (q r : Space) :
    ⟪tangent p q,tangent p r⟫_ℝ = ⟪e,q⟫_ℝ * ⟪e,r⟫_ℝ + ⟪f,q⟫_ℝ * ⟪f,r⟫_ℝ := by
  rw [fr.expand hp q,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  simp [tangent, inner_sub_right,real_inner_smul_right,fr.ep,fr.fp]

def horiz (e f : Space) (z : ℝ) := cos z • e + sin z • f
def vert (e f : Space) (z : ℝ) := cos z • f - sin z • e

theorem Frame.rotate (fr : Frame p e f) (z : ℝ) :
    Frame p (horiz e f z) (vert e f z) := by
  have ee : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,fr.en,one_pow]
  have ff : ⟪f,f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,fr.fn,one_pow]
  have fe : ⟪f,e⟫_ℝ = 0 := (real_inner_comm e f).trans fr.ef
  constructor
  · apply unit_of_inner
    simp only [horiz,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,ee,ff,fr.ef,fe]
    linarith [sin_sq_add_cos_sq z]
  · apply unit_of_inner
    simp only [vert,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,ee,ff,fr.ef,fe]
    linarith [sin_sq_add_cos_sq z]
  · simp [horiz,inner_add_left,real_inner_smul_left,fr.ep,fr.fp]
  · simp [vert,inner_sub_left,real_inner_smul_left,fr.ep,fr.fp]
  · simp only [horiz,vert,inner_add_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,ee,ff,fr.ef,fe]
    ring
  · intro v hv
    calc
      v = ⟪e,v⟫_ℝ • e + ⟪f,v⟫_ℝ • f := fr.coord v hv
      _ = (sin z ^ 2 + cos z ^ 2) • (⟪e,v⟫_ℝ • e + ⟪f,v⟫_ℝ • f) := by
        rw [sin_sq_add_cos_sq,one_smul]
      _ = _ := by
        simp only [horiz,vert,inner_add_left,inner_sub_left,real_inner_smul_left]
        module

variable {V : Type*} [Fintype V]

def support (l : List Space) (X : V → Space) (i j k : V) :=
  SupportFaceAt l (X i) (X j) (X k)

 

theorem angle_around {h : V → ℝ} (hh : Function.Injective h)
    (X : V → Space) (l : List Space) (i : V) (fr : Frame (X i) e f)
    (hl : GenericCurve.GeneralPosition l)
    (hX : ∀ j, X j ∈ l) (hinj : Function.Injective X)
    (hthird : ∀ j k : Nbr i, ∃ n, n ≠ j ∧ n ≠ k)
    (hX1 : ∀ j, ‖X j‖ = 1) (hant : ∀ j : Nbr i, X j.val ≠ -X i)
    (hcover : ∀ q, q ∈ l → ∃ j, X j = q)
    (hpos : ∀ v : Space, ‖v‖ = 1 → ∃ j, 0 < ⟪v,X j⟫_ℝ)
    (T : SymmSupport (support l X)) :
    (∑ f' : Faces h (support l X),
      vertexAngle (fun a b c => angle (X a) (X b) (X c)) f' i) = 2 * π := by
  let x (j : V) := ⟪e,X j⟫_ℝ
  let y (j : V) := ⟪f,X j⟫_ℝ
  let ρ (j : Nbr i) := ‖tangent (X i) (X j.val)‖
  let Z (j : Nbr i) := X j.val
  have Zne (j : Nbr i) : Z j ≠ X i := fun h => j.property (hinj h)
  have Zinj : Function.Injective Z := fun _ _ h => Subtype.ext (hinj h)
  have Zcover : ∀ q, q ∈ l → q ≠ X i → ∃ j, Z j = q := by
    intro q hq hn
    obtain ⟨j,hj⟩ := hcover q hq
    exact ⟨⟨j,fun t => hn (hj.symm.trans (congrArg X t))⟩,hj⟩
  have hρ (j : Nbr i) : 0 < ρ j :=
    tangent_nonzero (hX1 i) (hX1 _) (Zne j) (hant j)
  have hs (j : Nbr i) : x j.val ^ 2 + y j.val ^ 2 = ρ j ^ 2 := by
    have m := fr.prod (hX1 i) (X j.val) (X j.val)
    rw [real_inner_self_eq_norm_sq] at m
    simpa only [x,y,ρ,pow_two] using m.symm
  refine around_coordinates hh T (fun a b c => angle (X a) (X b) (X c))
    (fun a b => sym _ _ _) x y fr.ep fr.fp ρ hρ hs ?_ ?_
  · intro j k _
    unfold angle
    rw [fr.prod (hX1 i)] <;> rfl
  intro z _ _ nz
  let w := vert e f z
  have rot := fr.rotate z
  have w0 : ⟪w,X i⟫_ℝ = 0 := rot.fp
  have eq (j : V) : rotated x y z j = ⟪w,X j⟫_ℝ := by
    simp only [w,vert,inner_sub_left,real_inner_smul_left,rotated,x,y]
  have wn (j : Nbr i) : ⟪w,Z j⟫_ℝ ≠ ⟪w,X i⟫_ℝ := by
    simpa only [eq] using nz j
  obtain ⟨a,ha⟩ := hpos (-w) (by rw [norm_neg]; exact rot.fn)
  rw [inner_neg_left,neg_pos] at ha
  obtain ⟨b,hb⟩ := hpos w rot.fn
  have ai : a ≠ i := by intro h; subst a; exact ha.ne w0
  have bi : b ≠ i := by intro h; subst b; exact hb.ne' w0
  have hboth : (∃ j, ⟪w,Z j⟫_ℝ < ⟪w,X i⟫_ℝ) ∧ (∃ j, ⟪w,X i⟫_ℝ < ⟪w,Z j⟫_ℝ) :=
    ⟨⟨⟨a,ai⟩,ha.trans_eq w0.symm⟩, ⟨⟨b,bi⟩,w0.trans_lt hb⟩⟩
  obtain ⟨s,t,st,H⟩ := two_support_faces_straddling_height Z l (X i) (horiz e f z)
    w w hl (hX i) (fun j => ⟨hX _,Zne j⟩) Zinj hthird (hX1 i) (fun j => hX1 _)
    rot.en rot.ep rot.fp rot.ef rot.coord Zcover (c := 1) zero_lt_one
    (fun _ _ => (one_mul _).symm) wn hboth
  refine ⟨s,t,st,fun r => ?_⟩
  simp only [Cross,eq,support]
  exact H r

end
end MO435078.AngularFrame
end

-- Source module: G435078WeightedV3
section
namespace MO435078

open Finset

 
theorem degreeCharge (a t : ℝ) (h5 : 5 * t ≤ 2 * a * Real.pi)
    (h6 : 2 * a * Real.pi ≤ 6 * t) (d : ℕ) :
    2 * Real.pi + (if d ≤ 5 then a * (2 * Real.pi) - t * (d : ℝ) else 0)
      ≥ 2 * Real.pi + (6 - (d : ℝ)) * (2 * a * Real.pi - 5 * t) := by
  by_cases hd : d ≤ 5
  · rw [if_pos hd]
    have hr : (d : ℝ) ≤ 5 := by exact_mod_cast hd
    have hx := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h6)
    linarith only [hx]
  · rw [if_neg hd]
    have hd6 : 6 ≤ d := by omega
    have hr : (6 : ℝ) ≤ d := by exact_mod_cast hd6
    have hx := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h5)
    linarith only [hx]

 

theorem noStrictImprovement {V F : Type*} [Fintype V] [Fintype F]
    (nv : Fintype.card V = 32) (nf : Fintype.card F = 60)
    (a t : ℝ) (h5 : 5 * t ≤ 2 * a * Real.pi) (h6 : 2 * a * Real.pi ≤ 6 * t)
    (d : V → ℕ) (inc ang : F → V → ℝ)
    (three : ∀ f, ∑ v, inc f v = 3)
    (degree : ∀ v, ∑ f, inc f v = (d v : ℝ))
    (around : ∀ v, ∑ f, ang f v = 2 * Real.pi)
    (bound : ∀ f, (∑ v, (ang f v +
      if d v ≤ 5 then a * ang f v - t * inc f v else 0))
       < Real.pi + (Real.pi / 15 + 2 * a * Real.pi / 5) - t) : False := by
  classical
  have ne : (univ : Finset F).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, nf]
    norm_num
  have totalD : (∑ v, (d v : ℝ)) = 180 := by
    simp_rw [← degree]
    rw [Finset.sum_comm]
    simp_rw [three]
    norm_num [Finset.sum_const, nsmul_eq_mul, nf]
  let pay : F → V → ℝ := fun f v =>
    ang f v + if d v ≤ 5 then a * ang f v - t * inc f v else 0
  have perVertex : ∀ v, 2 * Real.pi + (6 - (d v : ℝ)) * (2 * a * Real.pi - 5 * t)
      ≤ ∑ f, pay f v := by
    intro v
    have hv := degreeCharge a t h5 h6 (d v)
    by_cases hd : d v ≤ 5
    · simp only [pay, if_pos hd, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, around, degree]
      simpa only [if_pos hd] using hv
    · simp only [pay, if_neg hd, add_zero, around]
      simpa only [if_neg hd, add_zero] using hv
  have lower := Finset.sum_le_sum (s := (univ : Finset V)) (fun v _ => perVertex v)
  have upper : (∑ f, ∑ v, pay f v) <
      ∑ _f : F, (Real.pi + (Real.pi / 15 + 2 * a * Real.pi / 5) - t) :=
    Finset.sum_lt_sum_of_nonempty ne (fun f _ => bound f)
  rw [Finset.sum_comm] at upper
  have absurdBound := lt_of_le_of_lt lower upper
  have hdef : (∑ v : V, (6 - (d v : ℝ))) = 12 := by
    rw [Finset.sum_sub_distrib, totalD]
    norm_num [Finset.sum_const, nsmul_eq_mul, nv]
  have hbase : (∑ _v : V, (2 * Real.pi)) = 64 * Real.pi := by
    norm_num [Finset.sum_const, nsmul_eq_mul, nv] <;> ring
  have hsum : (∑ v : V, (2 * Real.pi + (6 - (d v : ℝ)) * (2 * a * Real.pi - 5 * t))) =
      64 * Real.pi + 12 * (2 * a * Real.pi - 5 * t) := by
    rw [Finset.sum_add_distrib, hbase, ← Finset.sum_mul, hdef]
  rw [hsum] at absurdBound
  norm_num [Finset.sum_const, nsmul_eq_mul, nv, nf] at absurdBound
  linarith only [absurdBound]

 

theorem faceCount {V F : Type*} [Fintype V] [Fintype F]
    (nv : Fintype.card V = 32) (extreme : V → ℕ)
    (two : ∑ v, extreme v = 2) (mid : F → V → ℕ)
    (one : ∀ f, ∑ v, mid f v = 1)
    (cross : ∀ v, (∑ f, mid f v) + 2 * extreme v = 2) :
    Fintype.card F = 60 := by
  classical
  have h : (∑ v, ((∑ f, mid f v) + 2 * extreme v)) = ∑ _v : V, (2 : ℕ) :=
    Finset.sum_congr rfl (fun v _ => cross v)
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, two] at h
  simp_rw [one] at h
  norm_num [Finset.sum_const, nv] at h
  omega

end MO435078
end

-- Source module: G435078Assembly
section
namespace MO435078.Assembly
open OMA.S_mo_435078 HeightIndex AngularFrame
open scoped Classical InnerProductSpace

theorem no_improvement_with_face_bound {V : Type*} [Fintype V]
    (nv : Fintype.card V = 32)
    (h : V → ℝ) (hh : Function.Injective h) (X : V → Space) (l : List Space)
    (hl : GenericCurve.GeneralPosition l)
    (hX : ∀ j, X j ∈ l) (hinj : Function.Injective X)
    (hthird : ∀ (i : V) (j k : Nbr i), ∃ n, n ≠ j ∧ n ≠ k)
    (hX1 : ∀ j, ‖X j‖ = 1)
    (hant : ∀ (i : V) (j : Nbr i), X j.val ≠ -X i)
    (hcover : ∀ q, q ∈ l → ∃ j, X j = q)
    (hpos : ∀ v : Space, ‖v‖ = 1 → ∃ j, 0 < ⟪v,X j⟫_ℝ)
    (T : SymmSupport (support l X))
    (frames : ∀ i, ∃ e f, Frame (X i) e f)
    (local_two : ∀ i : V,
      ((∃ a : Nbr i, h a.val < h i) ∧ (∃ b : Nbr i, h i < h b.val)) →
        ∃ a b : PairAt i, a ≠ b ∧ ∀ r, Cross h (support l X) i r ↔ r = a ∨ r = b)
    (w τ : ℝ) (h5 : 5*τ ≤ 2*w*Real.pi) (h6 : 2*w*Real.pi ≤ 6*τ)
    (bound : ∀ f : Faces h (support l X),
      (∑ i, (vertexAngle (fun j k m => angle (X j) (X k) (X m)) f i +
        if degree h (support l X) i ≤ 5 then
          w * vertexAngle (fun j k m => angle (X j) (X k) (X m)) f i - τ * inc f i
        else 0)) <
      Real.pi + (Real.pi/15 + 2*w*Real.pi/5) - τ) : False := by
  have nf : Fintype.card (Faces h (support l X)) = 60 := count_faces nv hh local_two
  let A := fun (j k m : V) => angle (X j) (X k) (X m)
  have hAround : ∀ i : V, (∑ f : Faces h (support l X), vertexAngle A f i) = 2*Real.pi := by
    intro i
    obtain ⟨e,f,fr⟩ := frames i
    exact angle_around hh X l i fr hl hX hinj (hthird i) hX1 (hant i) hcover hpos T
  exact MO435078.noStrictImprovement nv nf w τ h5 h6 (degree h (support l X))
    inc (vertexAngle A) inc_three inc_degree hAround bound

end MO435078.Assembly
end

-- Source module: G435078AlignedHeightV2
section
namespace MO435078.Assembly
open OMA.S_mo_435078 AngularFrame
open scoped Classical InnerProductSpace

theorem exists_unit_tangent (p : Space) (hp : ‖p‖ = 1) :
    ∃ v : Space, ‖v‖ = 1 ∧ ⟪v,p⟫_ℝ = 0 := by
  let I : Set (Fin 3) := {0}
  have hv : Orthonormal ℝ (I.domRestrict (fun _ : Fin 3 => p)) := by
    letI : Subsingleton I := ⟨fun a b => Subtype.ext
      ((show a.val = 0 from a.property).trans (show b.val = 0 from b.property).symm)⟩
    exact orthonormal_subsingleton_iff.mpr fun _ => hp
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ Space = Fintype.card (Fin 3) by simp [finrank_euclideanSpace_fin])
  have h0 : b 0 = p := hb 0 (by simp [I])
  refine ⟨b 1,b.orthonormal.norm_eq_one 1,?_⟩
  rw [←h0]
  exact b.orthonormal.inner_eq_zero (by decide)

theorem exists_frame_with_vertical {p f : Space} (hp : ‖p‖ = 1) (hf : ‖f‖ = 1)
    (hfp : ⟪f,p⟫_ℝ = 0) : ∃ e : Space, Frame p e f := by
  let I : Set (Fin 3) := {0,2}
  let P : Fin 3 → Space := fun i => if i = 0 then p else f
  have hfP : ⟪p,f⟫_ℝ = 0 := (real_inner_comm f p).trans hfp
  have hv : Orthonormal ℝ (I.domRestrict P) := by
    rw [orthonormal_iff_ite]
    intro i j
    have cases (a : I) : a.val = 0 ∨ a.val = 2 := by
      have hh := a.property
      exact Set.mem_insert_iff.mp hh
    rcases cases i with i0|i2 <;> rcases cases j with j0|j2
    · have h : i = j := Subtype.ext (i0.trans j0.symm)
      simp [Set.domRestrict,P,i0,j0,h,real_inner_self_eq_norm_sq,hp]
    · have h : i ≠ j := fun he => (by decide : (0:Fin 3) ≠ 2)
          (i0.symm.trans ((congrArg Subtype.val he).trans j2))
      simp [Set.domRestrict,P,i0,j2,h,hfP]
    · have h : i ≠ j := fun he => (by decide : (2:Fin 3) ≠ 0)
          (i2.symm.trans ((congrArg Subtype.val he).trans j0))
      simp [Set.domRestrict,P,i2,j0,h,hfp]
    · have h : i = j := Subtype.ext (i2.trans j2.symm)
      simp [Set.domRestrict,P,i2,j2,h,real_inner_self_eq_norm_sq,hf]
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ Space = Fintype.card (Fin 3) by simp [finrank_euclideanSpace_fin])
  have h0 : b 0 = p := by simpa [P] using hb 0 (by simp [I])
  have h2 : b 2 = f := by simpa [P] using hb 2 (by simp [I])
  refine ⟨b 1,b.orthonormal.norm_eq_one 1,hf,?_,hfp,?_,?_⟩
  · rw [←h0]
    exact b.orthonormal.inner_eq_zero (by decide)
  · rw [←h2]
    exact b.orthonormal.inner_eq_zero (by decide)
  · intro v hv'
    simpa [Fin.sum_univ_three,h0,h2,hv'] using (b.sum_repr' v).symm

end MO435078.Assembly

namespace MO435078.Assembly
open OMA.S_mo_435078 HeightIndex TangentPlane AngularFrame
open scoped Classical InnerProductSpace

theorem support_symmetric {V : Type*} (l : List Space) (X : V → Space) :
    SymmSupport (support l X) := by
  constructor
  · intro a b c hs
    obtain ⟨n,hn,hb,hc,hnear⟩ := hs
    refine ⟨n,hn,hb.symm,hc.trans hb.symm,?_⟩
    intro q hq qnb qna qnc
    exact (hnear q hq qna qnb qnc).trans_eq hb.symm
  · intro a b c hs
    obtain ⟨n,hn,hb,hc,hnear⟩ := hs
    refine ⟨n,hn,hb.trans hc.symm,hc.symm,?_⟩
    intro q hq qnc qnb qna
    exact (hnear q hq qna qnb qnc).trans_eq hc.symm

theorem exists_height_and_frames {V : Type*} [Fintype V] [Nonempty V]
    (X : V → Space) (hinj : Function.Injective X) (hX1 : ∀ j, ‖X j‖=1) :
    ∃ w : Space, Function.Injective (fun j => ⟪w,X j⟫_ℝ) ∧
      ∀ i, ∃ e f : Space, ∃ c : ℝ, Frame (X i) e f ∧ 0 < c ∧
        ∀ v : Space, ⟪X i,v⟫_ℝ = 0 → ⟪f,v⟫_ℝ = c*⟪w,v⟫_ℝ := by
  choose E hE hEP using fun j : V => exists_unit_tangent (X j) (hX1 j)
  let J := ({p : V × V // p.1 ≠ p.2}) ⊕ V
  let P : J → Space := Sum.elim (fun ij => X ij.val.1 - X ij.val.2) E
  have hP (j : J) : P j ≠ 0 := by
    cases j with
    | inl ij => exact sub_ne_zero.mpr (hinj.ne ij.property)
    | inr i =>
      have he : E i ≠ 0 := by
        intro h
        simpa [h] using hE i
      exact he
  let L : J → Space →ₗ[ℝ] ℝ := fun j => (innerSL ℝ (P j)).toLinearMap
  have hL (j : J) : L j ≠ 0 := by
    intro hz
    have h := LinearMap.congr_fun hz (P j)
    change ⟪P j,P j⟫_ℝ = 0 at h
    exact hP j (inner_self_eq_zero.mp h)
  let i₀ : V := Classical.choice inferInstance
  obtain ⟨w,_,_,hW⟩ := GenericCurve.sphere_avoids_finite_planes (X i₀) (hX1 i₀)
    L hL (show (0:ℝ) < 1 by norm_num)
  have hh : Function.Injective (fun j => ⟪w,X j⟫_ℝ) := by
    intro i j heq
    by_contra hne
    have W := hW (Sum.inl ⟨(i,j),hne⟩)
    apply W
    change ⟪X i-X j,w⟫_ℝ = 0
    change ⟪w,X i⟫_ℝ = ⟪w,X j⟫_ℝ at heq
    rw [inner_sub_left]
    exact sub_eq_zero.mpr ((real_inner_comm w (X i)).trans
      (heq.trans (real_inner_comm (X j) w)))
  refine ⟨w,hh,fun i => ?_⟩
  let u := tangent (X i) w
  have hi := hX1 i
  have hup : ⟪u,X i⟫_ℝ = 0 := by
    simp [u,tangent,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hi,
      real_inner_comm w (X i)]
  have hn : u ≠ 0 := by
    intro hu
    have he := hW (Sum.inr i)
    apply he
    change ⟪E i,w⟫_ℝ = 0
    have h : ⟪E i,u⟫_ℝ = ⟪E i,w⟫_ℝ := by
      simp [u,tangent,inner_sub_right,real_inner_smul_right,hEP i]
    rw [←h,hu,inner_zero_right]
  have hn0 : 0 < ‖u‖ := norm_pos_iff.mpr hn
  let c := ‖u‖⁻¹
  let f := c • u
  have hc : 0 < c := inv_pos.mpr hn0
  have hf : ‖f‖ = 1 := by
    rw [show f = c • u from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact inv_mul_cancel₀ hn0.ne'
  have hfp : ⟪f,X i⟫_ℝ = 0 := by
    simp [f,real_inner_smul_left,hup]
  obtain ⟨e,fr⟩ := exists_frame_with_vertical hi hf hfp
  refine ⟨e,f,c,fr,hc,fun v hv => ?_⟩
  simp [f,u,tangent,real_inner_smul_left,inner_sub_left,hv]

end MO435078.Assembly

namespace MO435078.Assembly
open OMA.S_mo_435078 HeightIndex TangentPlane AngularFrame
open scoped Classical InnerProductSpace

theorem local_two_from_aligned_height {V : Type*} [Fintype V]
    (X : V → Space) (l : List Space) (w : Space)
    (hh : Function.Injective (fun j => ⟪w,X j⟫_ℝ))
    (hl : GenericCurve.GeneralPosition l)
    (hX : ∀ j, X j ∈ l) (hinj : Function.Injective X)
    (hthird : ∀ (i : V) (j k : Nbr i), ∃ n, n ≠ j ∧ n ≠ k)
    (hX1 : ∀ j, ‖X j‖ = 1)
    (hcover : ∀ q, q ∈ l → ∃ j, X j = q)
    (frames : ∀ i, ∃ e f : Space, ∃ c : ℝ, Frame (X i) e f ∧ 0 < c ∧
        ∀ v : Space, ⟪X i,v⟫_ℝ = 0 → ⟪f,v⟫_ℝ = c*⟪w,v⟫_ℝ) :
    let h := fun j => ⟪w,X j⟫_ℝ
    ∀ i : V,
      ((∃ a : Nbr i, h a.val < h i) ∧ (∃ b : Nbr i, h i < h b.val)) →
      ∃ a b : PairAt i, a ≠ b ∧ ∀ r, Cross h (support l X) i r ↔ r = a ∨ r = b := by
  dsimp only
  intro i hboth
  obtain ⟨e,f,c,fr,hc,hfw⟩ := frames i
  have hi : ∀ j : Nbr i, X j.val ∈ l ∧ X j.val ≠ X i :=
    fun j => ⟨hX j.val,hinj.ne j.property⟩
  have hsub : Function.Injective (fun j : Nbr i => X j.val) :=
    fun _ _ eq => Subtype.ext (hinj eq)
  have HC : ∀ q, q ∈ l → q ≠ X i → ∃ j : Nbr i, X j.val = q := by
    intro q hq hne
    obtain ⟨j,he⟩ := hcover q hq
    exact ⟨⟨j,fun hji => hne (he.symm.trans (congrArg X hji))⟩,he⟩
  have hn : ∀ j : Nbr i, ⟪w,X j.val⟫_ℝ ≠ ⟪w,X i⟫_ℝ :=
    fun j => hh.ne j.property
  exact two_support_faces_straddling_height (fun j : Nbr i => X j.val) l
    (X i) e f w hl (hX i) hi hsub (hthird i) (hX1 i) (fun j => hX1 j.val)
    fr.en fr.ep fr.fp fr.ef fr.coord HC hc hfw hn hboth

end MO435078.Assembly
end

-- Source module: G435078IndexedGlobalV2
section
namespace MO435078.Assembly
open OMA.S_mo_435078 HeightIndex AngularFrame
open scoped Classical InnerProductSpace

theorem gp_nodup {l : List Space} (hl : GenericCurve.GeneralPosition l) : l.Nodup := by
  induction hl with
  | nil => simp
  | @cons l q _ _ hd _ ih =>
    exact List.nodup_cons.mpr ⟨fun hq => (hd q hq).1 rfl,ih⟩

theorem gp_no_antipodes {l : List Space} (hl : GenericCurve.GeneralPosition l) :
    ∀ p ∈ l, ∀ q ∈ l, p ≠ q → q ≠ -p := by
  induction hl with
  | nil => simp
  | @cons l a _ _ hd _ ih =>
    intro p hp q hq hne
    rcases List.mem_cons.mp hp with hpa | hpL
    · subst p
      rcases List.mem_cons.mp hq with hqa | hqL
      · subst q
        exact (hne rfl).elim
      · intro e
        apply (hd q hqL).2
        rw [e, neg_neg]
    · rcases List.mem_cons.mp hq with hqa | hqL
      · subst q
        exact (hd p hpL).2
      · exact ih p hpL q hqL hne

theorem combine_exact_local_bound
    (l : List Space) (hl : GenericCurve.GeneralPosition l) (hlen : l.length = 32)
    (g : ℝ) (hg : 0 < g)
    (hcov : ∀ v : Space, ‖v‖ = 1 → ∃ p ∈ l, g < ⟪v,p⟫_ℝ)
    (weight τ : ℝ) (h5 : 5*τ ≤ 2*weight*Real.pi) (h6 : 2*weight*Real.pi ≤ 6*τ)
    (bound : let V := {x : Space // x ∈ l.toFinset}
      let X : V → Space := Subtype.val
      ∀ (z : Space) (f : Faces (fun j : V => ⟪z,X j⟫_ℝ) (support l X)),
      (∑ i, (vertexAngle (fun j k m => angle (X j) (X k) (X m)) f i +
        if degree (fun j : V => ⟪z,X j⟫_ℝ) (support l X) i ≤ 5 then
          weight * vertexAngle (fun j k m => angle (X j) (X k) (X m)) f i - τ * inc f i
        else 0)) <
      Real.pi + (Real.pi/15 + 2*weight*Real.pi/5) - τ) : False := by
  let V := {x : Space // x ∈ l.toFinset}
  let X : V → Space := Subtype.val
  have nh := gp_nodup hl
  have nv : Fintype.card V = 32 := by
    change Fintype.card {x : Space // x ∈ l.toFinset} = 32
    rw [Fintype.card_coe,List.card_toFinset, List.dedup_eq_self.mpr nh,hlen]
  letI : Nonempty V := Fintype.card_pos_iff.mp (by rw [nv]; decide)
  have hX (j : V) : X j ∈ l := List.mem_toFinset.mp j.property
  have hX1 (j : V) : ‖X j‖ = 1 := hl.unit _ (hX j)
  have hinj : Function.Injective X := Subtype.val_injective
  have hant (i : V) (j : Nbr i) : X j.val ≠ -X i :=
    gp_no_antipodes hl _ (hX i) _ (hX j.val) (hinj.ne (Ne.symm j.property))
  have hthird (i : V) (j k : Nbr i) : ∃ n, n ≠ j ∧ n ≠ k := by
    let B : Finset V := {i,j.val,k.val}
    have hb : B.card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ,nv]
      exact lt_of_le_of_lt Finset.card_le_three (by decide)
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
    have hs : a ≠ i ∧ a ≠ j.val ∧ a ≠ k.val := by
      simpa [B] using ha
    exact ⟨⟨a,hs.1⟩,fun h => hs.2.1 (congrArg Subtype.val h),
      fun h => hs.2.2 (congrArg Subtype.val h)⟩
  have hcover (q : Space) (hq : q ∈ l) : ∃ j : V, X j = q :=
    ⟨⟨q,List.mem_toFinset.mpr hq⟩,rfl⟩
  have hp (v : Space) (hv : ‖v‖ = 1) : ∃ j : V, 0 < ⟪v,X j⟫_ℝ := by
    obtain ⟨p,hp,hv⟩ := hcov v hv
    obtain ⟨j,hj⟩ := hcover p hp
    exact ⟨j, by rw [hj]; exact hg.trans hv⟩
  obtain ⟨z,hz,H⟩ := exists_height_and_frames X hinj hX1
  have frames (i : V) : ∃ e f, Frame (X i) e f := by
    obtain ⟨e,f,_,fr,_,_⟩ := H i
    exact ⟨e,f,fr⟩
  exact no_improvement_with_face_bound nv _ hz X l hl hX hinj hthird hX1
    hant hcover hp (support_symmetric l X) frames
    (local_two_from_aligned_height X l z hz hl hX hinj hthird hX1 hcover H)
    weight τ h5 h6 (bound z)

end MO435078.Assembly
end

-- Source module: G435078FaceArcTrig
section
namespace MO435078.FaceArc
open OMA.S_mo_435078 Real
open scoped InnerProductSpace
noncomputable section

def D (c t : ℝ) : ℝ := √(cos t ^ 2 + (c * sin t)^2)
def phase (c t : ℝ) : ℝ := arccos (cos t / D c t)
def chord (c t : ℝ) : ℝ := 1 - 2 * (1-c^2) * sin t ^ 2

theorem d_sq (c t : ℝ) : D c t ^ 2 = cos t ^ 2 + (c * sin t)^2 :=
  Real.sq_sqrt (by positivity)

theorem d_sq' (c t : ℝ) : D c t ^ 2 = 1 - (1-c^2) * sin t ^ 2 := by
  rw [d_sq]
  linarith [sin_sq_add_cos_sq t]

theorem d_pos {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hp : t < π) :
    0 < D c t := by
  have hs := sin_pos_of_pos_of_lt_pi ht hp
  unfold D
  positivity

theorem phase_reflect (c t : ℝ) : phase c (π-t) = π - phase c t := by
  unfold phase D
  rw [cos_pi_sub,sin_pi_sub,neg_sq,neg_div,arccos_neg]

theorem phase_cs {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hp : t < π) :
    cos (phase c t) = cos t / D c t ∧ sin (phase c t) = c * sin t / D c t := by
  have hd := d_pos hc ht hp
  have hs := sin_pos_of_pos_of_lt_pi ht hp
  have hu : (cos t / D c t)^2 + (c * sin t / D c t)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,← d_sq,div_self (pow_ne_zero _ hd.ne')]
  have lo : -1 ≤ cos t / D c t := by
    nlinarith [sq_nonneg (cos t / D c t + 1), sq_nonneg (c * sin t / D c t)]
  have hi : cos t / D c t ≤ 1 := by
    nlinarith [sq_nonneg (cos t / D c t - 1), sq_nonneg (c * sin t / D c t)]
  refine ⟨cos_arccos lo hi, ?_⟩
  unfold phase
  rw [sin_arccos,show 1 - (cos t / D c t)^2 = (c * sin t / D c t)^2 by linarith,
      sqrt_sq (by positivity : 0 ≤ c * sin t / D c t)]

theorem phase_acute {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hp : t < π/2) :
    phase c t = MO435078.Angle.L c t := by
  have hp' : t < π := by linarith
  have hd := d_pos hc ht hp'
  have hcos : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, hp⟩
  have hlt : phase c t < π / 2 := arccos_lt_pi_div_two.mpr (div_pos hcos hd)
  have hlo : -(π / 2) < phase c t :=
    lt_of_lt_of_le (by linarith [pi_pos]) (arccos_nonneg _)
  have cs := phase_cs hc ht hp'
  change phase c t = arctan (c * tan t)
  rw [← arctan_tan hlo hlt]
  congr 1
  rw [tan_eq_sin_div_cos,cs.2,cs.1,tan_eq_sin_div_cos]
  field_simp

theorem phase_sum_lt {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hp : x+y < π) : phase c x + phase c y < π := by
  have xπ : x < π := by linarith
  have yπ : y < π := by linarith
  have a := phase_cs hc hx xπ
  have b := phase_cs hc hy yπ
  have dx := d_pos hc hx xπ
  have dy := d_pos hc hy yπ
  have hs : 0 < sin (phase c x + phase c y) := by
    calc
      0 < c * sin (x+y) / (D c x * D c y) :=
        div_pos (mul_pos hc (sin_pos_of_pos_of_lt_pi (add_pos hx hy) hp)) (mul_pos dx dy)
      _ = sin (phase c x + phase c y) := by
        simp only [sin_add]
        rw [a.1,a.2,b.1,b.2]
        field_simp
        <;> ring
  by_contra! H
  have ex : phase c x ≤ π := arccos_le_pi _
  have ey : phase c y ≤ π := arccos_le_pi _
  have h0 : sin (π - (phase c x + phase c y)) ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  rw [sin_pi_sub] at h0
  exact hs.not_ge h0

theorem chord_eq (c t : ℝ) : chord c t = c^2 + (1-c^2) * cos (2*t) := by
  have hh : cos (2*t) = 1 - 2 * sin t ^ 2 := by
    rw [cos_two_mul]
    linarith [sin_sq_add_cos_sq t]
  rw [hh]
  unfold chord
  ring

theorem chord_num (c x y : ℝ) :
    chord c (x+y) - chord c x * chord c y =
      4*(1-c^2)*sin x*sin y * ((c*sin x)*(c*sin y)-cos x*cos y) := by
  unfold chord
  rw [sin_add]
  linear_combination -2*(1-c^2)*sin x^2 * (sin_sq_add_cos_sq y)
                     -2*(1-c^2)*sin y^2 * (sin_sq_add_cos_sq x)

theorem chord_den {c x : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hx : 0 < x) (hp : x < π) {n : ℝ} (hn : 0 ≤ n)
    (hs : n^2 = 1 - chord c x ^ 2) :
    n = 2 * √(1-c^2) * sin x * D c x := by
  have d : 0 < 1-c^2 := by nlinarith
  have ds := d_pos hc hx hp
  have sn := sin_pos_of_pos_of_lt_pi hx hp
  have sq : (2 * √(1-c^2) * sin x * D c x)^2 = n^2 := by
    rw [mul_pow,mul_pow,mul_pow,d_sq',Real.sq_sqrt d.le,hs]
    unfold chord
    ring
  have hn' : 0 < 2 * √(1-c^2) * sin x * D c x := by positivity
  nlinarith

theorem angle_eq_phase {c x y : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hx : 0 < x) (hy : 0 < y) (hp : x+y < π)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sa : a^2 = 1 - chord c x ^ 2) (sb : b^2 = 1 - chord c y ^ 2) :
    arccos ((chord c (x+y) - chord c x * chord c y) / (a*b)) =
      π - phase c x - phase c y := by
  have xπ : x < π := by linarith
  have yπ : y < π := by linarith
  have d : 0 < 1-c^2 := by nlinarith
  have dx := d_pos hc hx xπ
  have dy := d_pos hc hy yπ
  have sx := sin_pos_of_pos_of_lt_pi hx xπ
  have sy := sin_pos_of_pos_of_lt_pi hy yπ
  have csx := phase_cs hc hx xπ
  have csy := phase_cs hc hy yπ
  have htrig : (chord c (x+y) - chord c x * chord c y) / (a*b) =
      cos (π - (phase c x + phase c y)) := by
    have hden : a*b = (4*(1-c^2)*sin x*sin y)*(D c x*D c y) := by
      rw [chord_den hc hc1 hx xπ ha sa,chord_den hc hc1 hy yπ hb sb]
      linear_combination (4*sin x*sin y*D c x*D c y) * (Real.sq_sqrt d.le)
    rw [chord_num,hden,mul_div_mul_left _ _ (by positivity : 4*(1-c^2)*sin x*sin y ≠ 0),
      cos_pi_sub,cos_add,csx.1,csx.2,csy.1,csy.2]
    field_simp
    <;> ring
  have x0 : 0 ≤ phase c x := arccos_nonneg _
  have y0 : 0 ≤ phase c y := arccos_nonneg _
  rw [htrig, arccos_cos (sub_nonneg.mpr (phase_sum_lt hc hx hy hp).le)
    (sub_le_self _ (add_nonneg x0 y0))]
  ring

end
end MO435078.FaceArc
end

-- Source module: G435078FaceArcGeom
section
namespace MO435078.FaceArc
open OMA.S_mo_435078 Real
open scoped InnerProductSpace
noncomputable section
variable {p q r n e f : Space} {c : ℝ}

theorem tangent_prod (hp : ‖p‖ = 1) (q r : Space) :
    ⟪AngularFrame.tangent p q,AngularFrame.tangent p r⟫_ℝ =
      ⟪q,r⟫_ℝ - ⟪p,q⟫_ℝ * ⟪p,r⟫_ℝ := by
  have pp : ⟪p,p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hp,one_pow]
  simp only [AngularFrame.tangent,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,pp]
  rw [real_inner_comm p q]
  ring

theorem tangent_sq (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖AngularFrame.tangent p q‖ ^ 2 = 1 - ⟪p,q⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,tangent_prod hp,real_inner_self_eq_norm_sq,hq,one_pow,pow_two]

theorem angle_from_dots (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hc : 0 < c) (hc1 : c < 1)
    {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (sum : u+v+w=π)
    (pq : ⟪p,q⟫_ℝ = chord c v) (pr : ⟪p,r⟫_ℝ = chord c w) (qr : ⟪q,r⟫_ℝ = chord c u) :
    AngularFrame.angle p q r = π - phase c v - phase c w := by
  have opp : chord c u = chord c (v+w) := by
    have h : u = π - (v+w) := by linarith
    unfold chord
    rw [h,sin_pi_sub]
  have a := tangent_sq hp hq
  have b := tangent_sq hp hr
  rw [pq] at a
  rw [pr] at b
  unfold AngularFrame.angle
  rw [tangent_prod hp,pq,pr,qr,opp]
  exact angle_eq_phase hc hc1 hv hw (by linarith) (norm_nonneg _) (norm_nonneg _) a b

theorem neq_one (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (pq : p ≠ q) : ⟪p,q⟫_ℝ ≠ 1 := by
  intro h
  have pos : 0 < ‖p-q‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr pq)) _
  rw [norm_sub_sq_real,hp,hq,h] at pos
  norm_num at pos

theorem polar2 {a b : ℝ} (hu : a^2+b^2=1) (hne : a ≠ 1) :
    ∃ t : ℝ, 0 < t ∧ t < 2*π ∧ cos t = a ∧ sin t = b := by
  have lo : -1 ≤ a := by nlinarith [sq_nonneg b,sq_nonneg (a+1)]
  have hi : a ≤ 1 := by nlinarith [sq_nonneg b,sq_nonneg (a-1)]
  have lt := arccos_pos.mpr (lt_of_le_of_ne hi hne)
  have up := arccos_le_pi a
  by_cases hb : 0 ≤ b
  · refine ⟨arccos a,lt,by linarith [pi_pos],cos_arccos lo hi,?_⟩
    rw [sin_arccos,show 1-a^2=b^2 by linarith,sqrt_sq hb]
  · refine ⟨2*π-arccos a,by linarith [pi_pos],by linarith,?_,?_⟩
    · rw [cos_two_pi_sub,cos_arccos lo hi]
    · rw [sin_two_pi_sub,sin_arccos,show 1-a^2=(-b)^2 by nlinarith,
        sqrt_sq (by linarith : 0 ≤ -b),neg_neg]

 

theorem plane_dot (fr : AngularFrame.Frame n e f) (hn : ‖n‖ = 1)
    (np : ⟪n,p⟫_ℝ = c) (nq : ⟪n,q⟫_ℝ = c) :
    ⟪p,q⟫_ℝ = c^2 + (⟪e,p⟫_ℝ * ⟪e,q⟫_ℝ + ⟪f,p⟫_ℝ * ⟪f,q⟫_ℝ) := by
  have h := fr.prod hn p q
  rw [tangent_prod hn,np,nq] at h
  linarith

theorem plane_sq (fr : AngularFrame.Frame n e f) (hn : ‖n‖ = 1)
    (hp : ‖p‖ = 1) (np : ⟪n,p⟫_ℝ = c) :
    ⟪e,p⟫_ℝ^2 + ⟪f,p⟫_ℝ^2=1-c^2 := by
  have h := plane_dot fr hn np np
  rw [real_inner_self_eq_norm_sq,hp] at h
  linarith

def relX (a b x y d : ℝ) := (a*x+b*y)/d
def relY (a b x y d : ℝ) := (a*y-b*x)/d

theorem rel_prod {a b x y u v d : ℝ} (hp : a^2+b^2=d) (hd : 0<d) :
    d*(relX a b x y d * relX a b u v d + relY a b x y d * relY a b u v d) = x*u+y*v := by
  unfold relX relY
  rw [div_mul_div_comm,div_mul_div_comm,← add_div]
  have eq : (a*x+b*y)*(a*u+b*v)+(a*y-b*x)*(a*v-b*u) = d*(x*u+y*v) := by
    rw [← hp]
    ring
  rw [eq]
  field_simp

theorem rel_unit {a b x y d : ℝ} (hp : a^2+b^2=d) (hq : x^2+y^2=d) (hd : 0<d) :
    relX a b x y d ^ 2 + relY a b x y d ^ 2 = 1 := by
  apply mul_left_cancel₀ hd.ne'
  rw [mul_one,pow_two,pow_two,rel_prod hp hd]
  simpa only [pow_two] using hq

theorem phase_about (fr : AngularFrame.Frame n e f) (hn : ‖n‖ = 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (np : ⟪n,p⟫_ℝ = c) (nq : ⟪n,q⟫_ℝ = c) (pq : p ≠ q) (hd : 0 < 1-c^2) :
    ∃ a : ℝ, 0 < a ∧ a < 2*π ∧
       cos a = relX ⟪e,p⟫_ℝ ⟪f,p⟫_ℝ ⟪e,q⟫_ℝ ⟪f,q⟫_ℝ (1-c^2) ∧
       sin a = relY ⟪e,p⟫_ℝ ⟪f,p⟫_ℝ ⟪e,q⟫_ℝ ⟪f,q⟫_ℝ (1-c^2) ∧
       ⟪p,q⟫_ℝ = c^2+(1-c^2)*cos a := by
  have unit := rel_unit (plane_sq fr hn hp np) (plane_sq fr hn hq nq) hd
  have dot := plane_dot fr hn np nq
  have nx : relX ⟪e,p⟫_ℝ ⟪f,p⟫_ℝ ⟪e,q⟫_ℝ ⟪f,q⟫_ℝ (1-c^2) ≠ 1 := by
    intro h
    unfold relX at h
    have eq := (div_eq_iff hd.ne').mp h
    exact neq_one hp hq pq (by linarith)
  obtain ⟨a,lo,hi,xx,yy⟩ := polar2 unit nx
  refine ⟨a,lo,hi,xx,yy,?_⟩
  rw [xx,relX,← mul_div_assoc,mul_div_cancel_left₀ _ hd.ne']
  exact dot

theorem gaps (fr : AngularFrame.Frame n e f) (hn : ‖n‖ = 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (np : ⟪n,p⟫_ℝ = c) (nq : ⟪n,q⟫_ℝ = c) (nr : ⟪n,r⟫_ℝ = c)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (hd : 0 < 1-c^2) :
    ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u+v+w=π ∧
      ⟪q,r⟫_ℝ = chord c u ∧ ⟪p,r⟫_ℝ = chord c v ∧ ⟪p,q⟫_ℝ = chord c w := by
  obtain ⟨a,a0,a2,ax,ay,da⟩ := phase_about fr hn hp hq np nq pq hd
  obtain ⟨b,b0,b2,bx,by',db⟩ := phase_about fr hn hp hr np nr pr hd
  have dab : ⟪q,r⟫_ℝ = c^2+(1-c^2)*cos (a-b) := by
    rw [cos_sub,ax,ay,bx,by',rel_prod (plane_sq fr hn hp np) hd]
    exact plane_dot fr hn nq nr
  have ne : a ≠ b := by
    intro eq
    rw [eq,sub_self,cos_zero] at dab
    exact neq_one hq hr qr (by linarith)
  rcases lt_or_gt_of_ne ne with h|h
  · refine ⟨(b-a)/2,(2*π-b)/2,a/2,by linarith,by linarith,by linarith,by ring,?_,?_,?_⟩
    · rw [chord_eq,show 2*((b-a)/2)= -(a-b) by ring,cos_neg]
      exact dab
    · rw [chord_eq,show 2*((2*π-b)/2)=2*π-b by ring,cos_two_pi_sub]
      exact db
    · rw [chord_eq,show 2*(a/2)=a by ring]
      exact da
  · refine ⟨(a-b)/2,b/2,(2*π-a)/2,by linarith,by linarith,by linarith,by ring,?_,?_,?_⟩
    · rw [chord_eq,show 2*((a-b)/2)=a-b by ring]
      exact dab
    · rw [chord_eq,show 2*(b/2)=b by ring]
      exact db
    · rw [chord_eq,show 2*((2*π-a)/2)=2*π-a by ring,cos_two_pi_sub]
      exact da

 

theorem face_angles (fr : AngularFrame.Frame n e f) (hn : ‖n‖ = 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (np : ⟪n,p⟫_ℝ = c) (nq : ⟪n,q⟫_ℝ = c) (nr : ⟪n,r⟫_ℝ = c)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (hc : 0<c) (hc1 : c<1) :
    ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u+v+w=π ∧
      AngularFrame.angle p q r = π - phase c v - phase c w ∧
      AngularFrame.angle q p r = π - phase c u - phase c w ∧
      AngularFrame.angle r p q = π - phase c u - phase c v := by
  obtain ⟨u,v,w,hu,hv,hw,sum,a,b,d⟩ :=
    gaps fr hn hp hq hr np nq nr pq pr qr (by nlinarith)
  have qp := (real_inner_comm p q).trans d
  have rp := (real_inner_comm p r).trans b
  have rq := (real_inner_comm q r).trans a
  refine ⟨u,v,w,hu,hv,hw,sum,?_,?_,?_⟩
  · rw [AngularFrame.sym p q r]
    exact angle_from_dots hp hr hq hc hc1 hu hv hw sum b d rq
  · rw [AngularFrame.sym q p r]
    exact angle_from_dots hq hr hp hc hc1 hv hu hw (by linarith) a qp rp
  · rw [AngularFrame.sym r p q]
    exact angle_from_dots hr hq hp hc hc1 hw hu hv (by linarith) rq rp qp

end
end MO435078.FaceArc
end

-- Source module: G435078FaceCharge
section
namespace MO435078.Assembly
open OMA.S_mo_435078 HeightIndex AngularFrame
open scoped Classical

lemma sum_on_three {V : Type*} [Fintype V] (p q r : V)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (B : V → ℝ) (off : ∀ i, i ≠ p → i ≠ q → i ≠ r → B i = 0) :
    (∑ i, B i) = B p + B q + B r := by
  classical
  calc
    (∑ i, B i) = ∑ i ∈ ({p,q,r} : Finset V), B i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hs : i ≠ p ∧ i ≠ q ∧ i ≠ r := by simpa using hi
      exact off i hs.1 hs.2.1 hs.2.2
    _ = _ := by
      simp [hpq,hpr,hqr,add_assoc]

theorem face_charge_three {V : Type*} [Fintype V]
    {h : V → ℝ} {S : V → V → V → Prop}
    (f : Faces h S) (A : V → V → V → ℝ)
    (w τ : ℝ) (Dec : V → Prop) [DecidablePred Dec]
    (hpq : f.1 ≠ lo f) (hpr : f.1 ≠ hi f) (hqr : lo f ≠ hi f) :
    let p := f.1
    let q := lo f
    let r := hi f
    let g := fun i x => x + if Dec i then w*x-τ else 0
    (∑ i, (vertexAngle A f i + if Dec i then w * vertexAngle A f i - τ * inc f i else 0)) =
      g p (A p q r) + g q (A q p r) + g r (A r q p) := by
  dsimp only
  let B (i : V) := vertexAngle A f i + if Dec i then w * vertexAngle A f i - τ * inc f i else 0
  change (∑ i, B i) = _
  rw [sum_on_three f.1 (lo f) (hi f) hpq hpr hqr B]
  · simp [B,vertexAngle,Incident,other,inc,incN,hpq,hpr,hqr,hpq.symm,hpr.symm,hqr.symm]
  · intro i hp hq hr
    simp [B,vertexAngle,Incident,inc,incN,hp,hq,hr]

end MO435078.Assembly
end

-- Source module: G435078AcuteCharge
section
namespace MO435078.FaceBound
open Real
open MO435078.Angle

def penaltyTerm (w A : ℝ) (flag : Bool) := if flag then w*A-0.065 else 0

theorem acute_charge {h c a b w x y z : ℝ}
    (hlo : 0.9226 ≤ h) (hhi : h ≤ 0.92261) (hc : h < c)
    (wl : 0.05649 ≤ w) (wu : w ≤ 0.056492)
    (ha : acute a) (hb : acute b) (hab : b + 2*a = π)
    (hla : L h a = 3*π/10) (hlb : L h b = 11*π/30)
    (hbal : 2*D h b = (2+w)*D h a)
    (hx : acute x) (hy : acute y) (hz : acute z)
    (hxp : 0 < x) (hyp : 0 < y) (hzp : 0 < z) (hxyz : x+y+z=π)
    (i j k : Bool) :
    let A := π-L c y-L c z
    let B := π-L c x-L c z
    let C := π-L c x-L c y
    A+B+C+penaltyTerm w A i+penaltyTerm w B j+penaltyTerm w C k
      < π + (π/15+2*w*π/5)-0.065 := by
  have hh : 0 < h := by linarith
  have hhu : h < 1 := by linarith
  have hw : 0 < w := by linarith
  have ev := acute_even_cert hh hhu hc wl wu hlo hx hy hz hxp hyp hzp hxyz
  have oX := oneMarked hh hhu hc hw ha hb hab hla hlb hbal hx hy hz hxp hyp hzp hxyz
  have oY := oneMarked hh hhu hc hw ha hb hab hla hlb hbal hy hx hz hyp hxp hzp
    (show y+x+z=π by linarith)
  have oZ := oneMarked hh hhu hc hw ha hb hab hla hlb hbal hz hx hy hzp hxp hyp
    (show z+x+y=π by linarith)
  have tXY := acute_two_cert hh hhu hc wl wu hlo hhi hx hy hz hxp hyp hzp hxyz
  have tXZ := acute_two_cert hh hhu hc wl wu hlo hhi hx hz hy hxp hzp hyp
    (show x+z+y=π by linarith)
  have tYZ := acute_two_cert hh hhu hc wl wu hlo hhi hy hz hx hyp hzp hxp
    (show y+z+x=π by linarith)
  dsimp only at ev ⊢
  cases i <;> cases j <;> cases k <;> simp only [penaltyTerm,Bool.false_eq_true, if_false,if_true]
  · nlinarith only [ev.1]
  · nlinarith only [oZ]
  · nlinarith only [oY]
  · nlinarith only [tYZ]
  · nlinarith only [oX]
  · nlinarith only [tXZ]
  · nlinarith only [tXY]
  · nlinarith only [ev.2]

end MO435078.FaceBound
end

-- Source module: G435078LargeV2
section
namespace MO435078.Large
open Real Set

noncomputable def Z (u v : ℝ) := 2 * u * v / (u + v)

noncomputable def gap (c u v : ℝ) :=
  Real.pi / 2 + Real.arctan ((1 - u * v) / (c * (u + v)))

noncomputable def excess (c u v : ℝ) :=
  2 * Real.pi - 2 * (gap c u v + Real.arctan (c*u) + Real.arctan (c*v))

theorem atan_slope {a b : ℝ} (hab : a ≤ b) :
    Real.arctan b - Real.arctan a ≤ b-a := by
  rcases hab.eq_or_lt with he | h
  · subst b
    simp
  obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_slope Real.arctan
    (fun x => 1 / (1 + x^2)) h Real.continuous_arctan.continuousOn
    (fun x _ => Real.hasDerivAt_arctan x)
  have hp : 0 < 1 + x^2 := by positivity
  have hm : (1 : ℝ) / (1 + x^2) ≤ 1 := by
    rw [div_le_iff₀ hp]
    nlinarith [sq_nonneg x]
  rw [hx, div_le_iff₀ (sub_pos.mpr h)] at hm
  simpa using hm

theorem atan_lower {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    2*r/3 ≤ Real.arctan r := by
  have hs := Real.sin_le (Real.arctan_pos.mpr hr).le
  rw [Real.sin_arctan] at hs
  apply le_trans _ hs
  have hp : 0 < Real.sqrt (1+r^2) := Real.sqrt_pos.2 (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ 1+r^2 by positivity)
  have hbound : Real.sqrt (1+r^2) ≤ 3/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+r by linarith)]
  rw [le_div_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left hbound hr.le]

theorem z_bounds {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hm : u*v ≤ 1) :
    0 < Z u v ∧ Z u v ≤ 1 ∧ Z u v ^ 2 ≤ u*v ∧ 2*Z u v ≤ u+v := by
  have hs : 0 < u+v := by linarith
  have hp : 0 < Z u v := by unfold Z; positivity
  have he : Z u v * (u+v) = 2*u*v := (div_mul_cancel₀ _ hs.ne')
  have ht : 2*Z u v ≤ u+v := by
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [he, sq_nonneg (u-v)]
  have hz : Z u v ^ 2 ≤ u*v := by
    nlinarith only [he, mul_le_mul_of_nonneg_left ht hp.le]
  exact ⟨hp, by nlinarith, hz, ht⟩

theorem acute_sum {c u v : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hu : 0 < u) (hv : 0 < v) (hm : u*v ≤ 1) :
    Real.arctan (c*u) + Real.arctan (c*v) =
      Real.pi/2 - Real.arctan ((1 - c^2*u*v) / (c*(u+v))) := by
  have hm' : c*u*(c*v) < 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg c),
      mul_pos (sub_pos.mpr hc1) (show 0 < 1+c by linarith)]
  have hp := div_pos (add_pos (mul_pos hc hu) (mul_pos hc hv)) (sub_pos.mpr hm')
  rw [Real.arctan_add hm']
  have he : ((c*u+c*v)/(1-c*u*(c*v)))⁻¹ = (1-c^2*u*v)/(c*(u+v)) := by
    rw [inv_div]
    congr 1 <;> ring
  rw [← he, Real.arctan_inv_of_pos hp]
  ring

theorem excess_upper {c u v : ℝ} (hc : 0.9226 ≤ c) (hc1 : c < 1)
    (hu : 0 < u) (hv : 0 < v) (hm : u*v ≤ 1) :
    excess c u v ≤ 0.162 * Z u v := by
  have hp : 0 < c := by linarith
  have hs : 0 < u+v := by linarith
  have hdiff : (1-u*v)/(c*(u+v)) ≤ (1-c^2*u*v)/(c*(u+v)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg (show 0 ≤ 1-c^2 by nlinarith) (mul_pos hu hv).le]
  have he : excess c u v = 2*(Real.arctan ((1-c^2*u*v)/(c*(u+v))) -
      Real.arctan ((1-u*v)/(c*(u+v)))) := by
    unfold excess gap
    rw [add_assoc (Real.pi / 2 + _), acute_sum hp hc1 hu hv hm]
    ring
  have hz := (z_bounds hu hv hm).1
  have bound : (1-c^2)/c ≤ 0.162 := by
    rw [div_le_iff₀ hp]
    nlinarith
  calc
    excess c u v = _ := he
    _ ≤ 2 * ((1-c^2*u*v)/(c*(u+v)) - (1-u*v)/(c*(u+v))) :=
      mul_le_mul_of_nonneg_left (atan_slope hdiff) (by norm_num)
    _ = (1-c^2)/c * Z u v := by unfold Z; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right bound hz.le

theorem sum_lower {c u v : ℝ} (hc : 0.9226 ≤ c) (hc1 : c < 1)
    (hu : 0 < u) (hv : 0 < v) (hm : u*v ≤ 1) :
    1.22 * Z u v ≤ Real.arctan (c*u) + Real.arctan (c*v) := by
  obtain ⟨hz, hz1, hz2, hzz⟩ := z_bounds hu hv hm
  have hp : 0 < c := by linarith
  have hcz : c * Z u v ≤ 1 := by nlinarith
  have H := atan_lower (mul_pos hp hz) hcz
  have hz' : Z u v * Z u v ≤ 1 := by nlinarith only [hz2, hm]
  have hr : (1 - c^2*u*v)/(c*(u+v)) ≤
      (1 - c^2*Z u v*Z u v)/(c*(Z u v + Z u v)) := by
    have hpoly : 0 ≤ 1 - c^2*u*v := by
      nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg c),
        mul_pos (sub_pos.mpr hc1) (show 0 < 1+c by linarith)]
    apply le_trans (div_le_div_of_nonneg_right
      (show 1 - c^2*u*v ≤ 1 - c^2*Z u v*Z u v by
        nlinarith only [mul_le_mul_of_nonneg_left hz2 (sq_nonneg c)])
      (show 0 ≤ c*(u+v) by positivity))
    apply div_le_div_of_nonneg_left
    · nlinarith only [hpoly, mul_le_mul_of_nonneg_left hz2 (sq_nonneg c)]
    · positivity
    · apply mul_le_mul_of_nonneg_left _ hp.le
      linarith only [hzz]
  have H' : Real.arctan (c*Z u v) + Real.arctan (c*Z u v) ≤
      Real.arctan (c*u) + Real.arctan (c*v) := by
    rw [acute_sum hp hc1 hz hz hz', acute_sum hp hc1 hu hv hm]
    exact sub_le_sub_left (Real.arctan_le_arctan_iff.mpr hr) _
  nlinarith only [H, H', mul_le_mul_of_nonneg_right hc hz.le, hz]

 

theorem large_targets {c u v w : ℝ} (hc : 0.9226 ≤ c) (hc1 : c < 1)
    (hu : 0 < u) (hv : 0 < v) (hm : u*v ≤ 1)
    (wl : 0.05649 ≤ w) (wu : w ≤ 0.056492) :
    let E := excess c u v
    let A₁ := Real.pi - Real.arctan (c*u) - Real.arctan (c*v)
    let B := Real.pi/15 + 2*w*Real.pi/5
    E < B - 0.065 ∧ E+w*A₁ < B ∧
    E+w*(Real.pi+E/2) < B+0.065 ∧ E+w*(Real.pi+E) < B+0.13 := by
  dsimp only
  have h0 : 0 ≤ w := by linarith
  have e := excess_upper hc hc1 hu hv hm
  have s := sum_lower hc hc1 hu hv hm
  obtain ⟨hz, hz1, _, _⟩ := z_bounds hu hv hm
  have e' : excess c u v ≤ 0.162 := by linarith only [e,hz1]
  have ew := mul_le_mul_of_nonneg_left e' h0
  have sw := mul_le_mul_of_nonneg_left s h0
  have zw := mul_le_mul_of_nonneg_right wl hz.le
  have pl := mul_le_mul_of_nonneg_right wl Real.pi_pos.le
  have pu := mul_le_mul_of_nonneg_left Real.pi_lt_d4.le h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [e', pl, Real.pi_gt_d4]
  · linarith only [e, sw, zw, hz1, pu, wu, Real.pi_gt_d4]
  · linarith only [e', ew, pu, wu, Real.pi_gt_d4]
  · linarith only [e', ew, pu, wu, Real.pi_gt_d4]

 

theorem cotangentChart {c s t : ℝ} (hc : 0 < c)
    (hs : 0 < s) (ht : 0 < t) (hst : s + t ≤ Real.pi/2) :
    (Real.tan s * Real.tan t ≤ 1) ∧
    gap c (Real.tan s) (Real.tan t) =
      Real.pi / 2 - Real.arctan (Real.cos (Real.pi-(s+t)) /
        (c * Real.sin (Real.pi-(s+t)))) := by
  have hx : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hy : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin : 0 < Real.sin (s+t) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hcos : 0 ≤ Real.cos (s+t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hst⟩
  constructor
  · rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    rw [Real.cos_add] at hcos
    field_simp
    linarith
  · unfold gap
    rw [Real.cos_pi_sub, Real.sin_pi_sub, neg_div, Real.arctan_neg, sub_neg_eq_add]
    have hp : 0 < Real.tan s + Real.tan t :=
      add_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hs (by linarith))
        (Real.tan_pos_of_pos_of_lt_pi_div_two ht (by linarith))
    congr 2
    rw [div_eq_div_iff (mul_pos hc hp).ne' (mul_pos hc hsin).ne',
      Real.sin_add, Real.cos_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp
    <;> ring

end MO435078.Large
end

-- Source module: G435078CotangentPhase
section
namespace MO435078.FaceArc
open Real

theorem phase_cotangent {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hp : t < π) :
    phase c t = π/2-arctan (cos t/(c*sin t)) := by
  let k := c*sin t
  have hk : 0 < k := mul_pos hc (sin_pos_of_pos_of_lt_pi ht hp)
  have hD : D c t = k * √(1 + (cos t / k)^2) := by
    calc
      D c t = √(k^2 * (1 + (cos t/k)^2)) := by
        unfold D
        congr 1
        change cos t ^ 2 + k ^ 2 = _
        field_simp [hk.ne']
        <;> ring
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  have hr : cos t / D c t = sin (arctan (cos t/k)) := by
    rw [Real.sin_arctan,hD,div_mul_eq_div_div]
  change arccos (cos t / D c t) = _
  rw [hr,Real.arccos_eq_pi_div_two_sub_arcsin,Real.arcsin_sin
    (Real.neg_pi_div_two_lt_arctan _).le (Real.arctan_lt_pi_div_two _).le]

theorem large_gap_bridge {c x y z : ℝ} (hc : 0 < c)
    (hxp : 0 < x) (hyp : 0 < y) (hzp : 0 < z) (hsum : x+y+z=π)
    (hlarge : π/2 ≤ x) :
    let u := tan y
    let v := tan z
    (0 < u ∧ 0 < v ∧ u*v ≤ 1) ∧
    phase c x = Large.gap c u v ∧ phase c y = arctan (c*u) ∧ phase c z = arctan (c*v) := by
  dsimp only
  have hyz : y+z ≤ π/2 := by linarith
  have hy : y < π/2 := by linarith
  have hz : z < π/2 := by linarith
  have cx := Large.cotangentChart hc hyp hzp hyz
  refine ⟨⟨tan_pos_of_pos_of_lt_pi_div_two hyp hy,
    tan_pos_of_pos_of_lt_pi_div_two hzp hz,cx.1⟩,?_,
    phase_acute hc hyp hy,phase_acute hc hzp hz⟩
  rw [cx.2,show π-(y+z)=x by linarith]
  exact phase_cotangent hc hxp (by linarith)

end MO435078.FaceArc
end

-- Source module: G435078ObtuseCharge
section
namespace MO435078.FaceBound
open Real
open MO435078.FaceArc

theorem charge_from_obtuse_bounds {w E A B C T : ℝ}
    (hw : 0 ≤ w) (hE : E = A+B+C-π)
    (hA : E/2 ≤ A) (hB : E/2 ≤ B) (hC : E/2 ≤ C)
    (mA : A ≤ T) (mB : B ≤ T) (mC : C ≤ T)
    (bound : E < π/15+2*w*π/5-0.065 ∧
      E+w*T < π/15+2*w*π/5 ∧
      E+w*(π+E/2) < π/15+2*w*π/5+0.065 ∧
      E+w*(π+E) < π/15+2*w*π/5+0.13)
    (i j k : Bool) :
    A+B+C+penaltyTerm w A i+penaltyTerm w B j+penaltyTerm w C k
      < π+(π/15+2*w*π/5)-0.065 := by
  have sA := mul_le_mul_of_nonneg_left mA hw
  have sB := mul_le_mul_of_nonneg_left mB hw
  have sC := mul_le_mul_of_nonneg_left mC hw
  have pAB : A+B ≤ π+E/2 := by linarith
  have pAC : A+C ≤ π+E/2 := by linarith
  have pBC : B+C ≤ π+E/2 := by linarith
  have sAB := mul_le_mul_of_nonneg_left pAB hw
  have sAC := mul_le_mul_of_nonneg_left pAC hw
  have sBC := mul_le_mul_of_nonneg_left pBC hw
  have sABC := congrArg (fun q : ℝ => w*q) (show A+B+C=π+E by linarith)
  rcases bound with ⟨b0,b1,b2,b3⟩
  cases i <;> cases j <;> cases k <;> simp only [penaltyTerm,Bool.false_eq_true,if_false,if_true]
  · linarith only [hE,b0]
  · nlinarith only [hE,sC,b1]
  · nlinarith only [hE,sB,b1]
  · nlinarith only [hE,sBC,b2]
  · nlinarith only [hE,sA,b1]
  · nlinarith only [hE,sAC,b2]
  · nlinarith only [hE,sAB,b2]
  · nlinarith only [hE,sABC,b3]

theorem obtuse_charge_ordered {c w x y z : ℝ}
    (hc : 0.9226 ≤ c) (hc1 : c < 1)
    (wl : 0.05649 ≤ w) (wu : w ≤ 0.056492)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : x+y+z=π) (hn : π/2 ≤ x)
    (i j k : Bool) :
    let A := π-phase c y-phase c z
    let B := π-phase c x-phase c z
    let C := π-phase c x-phase c y
    A+B+C+penaltyTerm w A i+penaltyTerm w B j+penaltyTerm w C k
      < π+(π/15+2*w*π/5)-0.065 := by
  dsimp only
  have c0 : 0 < c := by linarith
  have w0 : 0 ≤ w := by linarith
  obtain ⟨⟨u0,v0,uv⟩,px,py,pz⟩ := large_gap_bridge c0 hx hy hz hs hn
  let E := 2 * π - 2 * (phase c x + phase c y + phase c z)
  have Eeq : E = Large.excess c (tan y) (tan z) := by
    dsimp [E,Large.excess]
    rw [px,py,pz]
  have bx : π/2 ≤ phase c x := by
    rw [phase_cotangent c0 hx (by linarith)]
    have hcs : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hn (by linarith [pi_pos])
    have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith)
    have harg := div_nonpos_of_nonpos_of_nonneg hcs (mul_nonneg c0.le hsx.le)
    have hatan : arctan (cos x / (c*sin x)) ≤ 0 := by
      simpa using (Real.arctan_le_arctan_iff.mpr harg)
    linarith
  have by' : phase c y ≤ π/2 := by rw [py]; exact (arctan_lt_pi_div_two _).le
  have bz : phase c z ≤ π/2 := by rw [pz]; exact (arctan_lt_pi_div_two _).le
  have rx : 0 ≤ phase c x := arccos_nonneg _
  have ry : 0 ≤ phase c y := arccos_nonneg _
  have rz : 0 ≤ phase c z := arccos_nonneg _
  refine charge_from_obtuse_bounds w0 (E := E) (T := π-phase c y-phase c z)
    (by dsimp [E]; ring) (by dsimp [E]; linarith)
    (by dsimp [E]; linarith) (by dsimp [E]; linarith)
    le_rfl (by linarith only [bx,by']) (by linarith only [bx,bz]) ?_ i j k
  rw [Eeq,py,pz]
  exact Large.large_targets hc hc1 u0 v0 uv wl wu

end MO435078.FaceBound
end

-- Source module: G435078AnyGapCharge
section
namespace MO435078.FaceBound
open Real
open MO435078.FaceArc

theorem any_gap_charge {h c a b w x y z : ℝ}
    (hlo : 0.9226 ≤ h) (hhi : h ≤ 0.92261) (hc : h < c) (hc1 : c < 1)
    (wl : 0.05649 ≤ w) (wu : w ≤ 0.056492)
    (ha : Angle.acute a) (hb : Angle.acute b) (hab : b+2*a=π)
    (hla : Angle.L h a=3*π/10) (hlb : Angle.L h b=11*π/30)
    (hbal : 2*Angle.D h b=(2+w)*Angle.D h a)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x+y+z=π)
    (i j k : Bool) :
    let A := π-phase c y-phase c z
    let B := π-phase c x-phase c z
    let C := π-phase c x-phase c y
    A+B+C+penaltyTerm w A i+penaltyTerm w B j+penaltyTerm w C k
      < π+(π/15+2*w*π/5)-0.065 := by
  dsimp only
  have c0 : 0 < c := by linarith
  have cl : 0.9226 ≤ c := hlo.trans hc.le
  by_cases ax : π/2 ≤ x
  · exact obtuse_charge_ordered cl hc1 wl wu hx hy hz hs ax i j k
  by_cases ay : π/2 ≤ y
  · have t := obtuse_charge_ordered cl hc1 wl wu hy hz hx
        (show y+z+x=π by linarith) ay j k i
    dsimp only at t
    have comm (u v : ℝ) : π-u-v=π-v-u := by ring
    rw [comm (phase c z) (phase c x),comm (phase c y) (phase c x)] at t
    
    simpa only [add_assoc,add_left_comm,add_comm] using t
  by_cases az : π/2 ≤ z
  · have t := obtuse_charge_ordered cl hc1 wl wu hz hx hy
        (show z+x+y=π by linarith) az k i j
    dsimp only at t
    have comm (u v : ℝ) : π-u-v=π-v-u := by ring
    rw [comm (phase c z) (phase c y),comm (phase c z) (phase c x)] at t
    simpa only [add_assoc,add_left_comm,add_comm] using t
  rw [phase_acute c0 hx (lt_of_not_ge ax),phase_acute c0 hy (lt_of_not_ge ay),
      phase_acute c0 hz (lt_of_not_ge az)]
  exact acute_charge hlo hhi hc wl wu ha hb hab hla hlb hbal
    ⟨hx.le,lt_of_not_ge ax⟩ ⟨hy.le,lt_of_not_ge ay⟩ ⟨hz.le,lt_of_not_ge az⟩
    hx hy hz hs i j k

end MO435078.FaceBound
end

-- Source module: G435078UnitSupportHeight
section
namespace MO435078.Assembly
open OMA.S_mo_435078 HeightIndex AngularFrame TangentPlane
open scoped Classical InnerProductSpace

theorem normal_of_strict_cover (l : List Space) {p q r : Space} {g : ℝ}
    (hp : ‖p‖=1) (hq : ‖q‖=1) (hpq : p ≠ q)
    (face : SupportFaceAt l p q r)
    (cover : ∀ v : Space, ‖v‖=1 → ∃ t∈l, g < ⟪v,t⟫_ℝ) :
    ∃ n : Space, ‖n‖=1 ∧ ∃ c : ℝ, g<c ∧ c<1 ∧
      ⟪n,p⟫_ℝ=c ∧ ⟪n,q⟫_ℝ=c ∧ ⟪n,r⟫_ℝ=c := by
  obtain ⟨N,hN,Hq,Hr,H⟩ := face
  let t : ℝ := ‖N‖⁻¹
  let n : Space := t • N
  let c : ℝ := ⟪n,p⟫_ℝ
  have N0 : 0 < ‖N‖ := norm_pos_iff.mpr hN
  have t0 : 0 < t := inv_pos.mpr N0
  have nu : ‖n‖=1 := by
    rw [show n=t • N from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos t0]
    exact inv_mul_cancel₀ N0.ne'
  have nq : ⟪n,q⟫_ℝ = c := by simp [n,c,real_inner_smul_left,Hq]
  have nr : ⟪n,r⟫_ℝ = c := by simp [n,c,real_inner_smul_left,Hr]
  obtain ⟨x,hx,Hx⟩ := cover n nu
  have cg : g < c := by
    by_cases e : x=p
    · simpa [e,c] using Hx
    by_cases e' : x=q
    · simpa only [e',nq] using Hx
    by_cases e'' : x=r
    · simpa only [e'',nr] using Hx
    exact Hx.trans (by
      simpa [n,c,real_inner_smul_left] using mul_lt_mul_of_pos_left (H x hx e e' e'') t0)
  have c1 : c < 1 := by
    have cle : c ≤ 1 := by simpa [c,nu,hp] using real_inner_le_norm n p
    apply lt_of_le_of_ne cle
    intro ce
    have np' : n=p := by by_contra hn; exact FaceArc.neq_one nu hp hn ce
    have nq' : n=q := by by_contra hn; exact FaceArc.neq_one nu hq hn (nq.trans ce)
    exact hpq (np'.symm.trans nq')
  exact ⟨n,nu,c,cg,c1,rfl,nq,nr⟩

end MO435078.Assembly
end

-- Source module: G435078ActualFaceCertificate
section
namespace MO435078.Assembly
open OMA.S_mo_435078 HeightIndex AngularFrame
open scoped Classical InnerProductSpace

set_option maxHeartbeats 1200000 in
theorem face_certificate {V : Type*} [Fintype V] (X : V → Space) (l : List Space)
    (u : V → ℝ) (f : Faces u (support l X)) (hinj : Function.Injective X)
    (hunit : ∀ i, ‖X i‖ = 1)
    {h a b w g : ℝ} (hlo : 0.9226 ≤ h) (hhi : h ≤ 0.92261) (hg : h < g)
    (wl : 0.05649 ≤ w) (wu : w ≤ 0.056492)
    (ha : Angle.acute a) (hb : Angle.acute b) (hab : b+2*a=Real.pi)
    (hla : Angle.L h a=3*Real.pi/10) (hlb : Angle.L h b=11*Real.pi/30)
    (hbal : 2*Angle.D h b=(2+w)*Angle.D h a)
    (cover : ∀ v : Space, ‖v‖=1 → ∃ p∈l, g < ⟪v,p⟫_ℝ) :
    (∑ i, (vertexAngle (fun j k m => angle (X j) (X k) (X m)) f i +
        if degree u (support l X) i ≤ 5 then
          w * vertexAngle (fun j k m => angle (X j) (X k) (X m)) f i - 0.065 * inc f i
        else 0)) <
      Real.pi + (Real.pi/15 + 2*w*Real.pi/5) - 0.065 := by
  let i := f.1
  let j := lo f
  let k := hi f
  have ij : i ≠ j := fun e => (ne_of_gt f.2.property.1.1) (congrArg u e)
  have ik : i ≠ k := fun e => (ne_of_lt f.2.property.1.2) (congrArg u e)
  have jk : j ≠ k := fun e => (ne_of_lt (f.2.property.1.1.trans f.2.property.1.2)) (congrArg u e)
  have sf : TangentPlane.SupportFaceAt l (X i) (X j) (X k) := f.2.property.2
  obtain ⟨z,zu,c,cg,c1,hzi,hzj,hzk⟩ :=
    normal_of_strict_cover l (hunit i) (hunit j) (hinj.ne ij) sf cover
  have c0 : 0 < c := by linarith only [hlo,hg,cg]
  obtain ⟨u',ue,hperp⟩ := exists_unit_tangent z zu
  obtain ⟨d,fr⟩ := exists_frame_with_vertical zu ue hperp
  obtain ⟨x,y,t,xp,yp,tp,hxyt,A,B,C⟩ := FaceArc.face_angles fr zu
    (hunit i) (hunit j) (hunit k) hzi hzj hzk (hinj.ne ij) (hinj.ne ik) (hinj.ne jk) c0 c1
  let P (v : V) : Prop := degree u (support l X) v ≤ 5
  let W (v : V) (a : ℝ) : ℝ := a + if P v then w*a-0.065 else 0
  let ang (p q r : V) := angle (X p) (X q) (X r)
  let A' := Real.pi-FaceArc.phase c y-FaceArc.phase c t
  let B' := Real.pi-FaceArc.phase c x-FaceArc.phase c t
  let C' := Real.pi-FaceArc.phase c x-FaceArc.phase c y
  have hA : ang i j k = A' := A
  have hB : ang j i k = B' := B
  have hC : ang k j i = C' := (AngularFrame.sym (X k) (X j) (X i)).trans C
  have hW (v : V) (angleValue : ℝ) :
      W v angleValue = angleValue + FaceBound.penaltyTerm w angleValue (decide (P v)) := by
    by_cases m : P v <;> simp [W,FaceBound.penaltyTerm,m]
  have hx : (∑ v, (vertexAngle ang f v +
      if P v then w * vertexAngle ang f v - 0.065 * inc f v else 0)) =
      W i (ang i j k) + W j (ang j i k) + W k (ang k j i) :=
    face_charge_three f ang w 0.065 P ij ik jk
  have charge : A'+B'+C'+FaceBound.penaltyTerm w A' (decide (P i))+
      FaceBound.penaltyTerm w B' (decide (P j))+FaceBound.penaltyTerm w C' (decide (P k)) <
      Real.pi+(Real.pi/15+2*w*Real.pi/5)-0.065 :=
    FaceBound.any_gap_charge hlo hhi (hg.trans cg) c1 wl wu ha hb hab hla hlb hbal
      xp yp tp hxyt (decide (P i)) (decide (P j)) (decide (P k))
  change (∑ v, (vertexAngle ang f v + if P v then w*vertexAngle ang f v-0.065*inc f v else 0)) < _
  rw [hx,hA,hB,hC,hW i A',hW j B',hW k C']
  linarith only [charge]

set_option maxHeartbeats 800000 in
theorem exact_no_better_cover :
    ¬ ∃ C : Finset Space, C.card = 32 ∧ (↑C : Set Space) ⊆ Metric.sphere (0 : Space) 1 ∧
      coveringRadius (↑C : Set Space) < coveringRadius centers := by
  rintro ⟨C,hcard,hs,hbetter⟩
  obtain ⟨h,a,b,w,g,l,hlo,hhi,wl,wu,hg,ha,hb,hab,hla,hlb,hbal,hl,hlen,hc⟩ :=
    MO435078.better_cover_generic_data C hcard hs hbetter
  have hg0 : 0 < g := by linarith
  have pL := mul_le_mul_of_nonneg_right wl Real.pi_pos.le
  have pU := mul_le_mul_of_nonneg_right wu Real.pi_pos.le
  have nL := mul_le_mul_of_nonneg_left Real.pi_gt_d4.le (by norm_num : (0:ℝ) ≤ 0.05649)
  have nU := mul_le_mul_of_nonneg_left Real.pi_lt_d4.le (by norm_num : (0:ℝ) ≤ 0.056492)
  have h5 : 5*(0.065:ℝ) ≤ 2*w*Real.pi := by nlinarith only [pL,nL]
  have h6 : 2*w*Real.pi ≤ 6*(0.065:ℝ) := by nlinarith only [pU,nU]
  apply combine_exact_local_bound l hl hlen g hg0 hc w 0.065 h5 h6
  dsimp only
  intro z f
  exact face_certificate Subtype.val l _ f Subtype.val_injective
    (fun j => hl.unit _ (List.mem_toFinset.mp j.property))
    hlo hhi hg wl wu ha hb hab hla hlb hbal hc

end MO435078.Assembly
end
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435078.main) := by
  exact MO435078.Assembly.exact_no_better_cover
