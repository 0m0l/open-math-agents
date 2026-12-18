import OMAReductions.R_oeis_a258021_R1
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic

/-!
# Positive integer fixed points of floor-tangent

Credit to @Air-crypto for the parent reduction and to the OEIS A249836
contributors for the continued-fraction approach to large values of tangent.

A positive fixed point gives an odd denominator and a narrow approximation
window below π/2. Integer determinants and exact rational bounds on π rule
out all denominators through a billion. A fraction in lowest terms is handled
by H1. A nonprimitive fraction reduces to a convergent by Legendre’s theorem.
H2 needs to test only the unique possible scale for each convergent.
-/


namespace TangentWindow

private theorem arctan_le_arg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  let g (t : ℝ) := t - Real.arctan t
  have hg (t : ℝ) : HasDerivAt g (1 - 1 / (1 + t^2)) t :=
    (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  have hm : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hg t).deriv, sub_nonneg, div_le_iff₀ (by positivity : 0 < 1+t^2)]
      nlinarith [sq_nonneg t]
  have he := hm (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show x ∈ Set.Ici 0 from hx) hx
  simpa [g, sub_nonneg] using he

private theorem arctan_cubic_lower {x : ℝ} (hx : 0 ≤ x) : x - x^3/3 ≤ Real.arctan x := by
  let g (t : ℝ) := Real.arctan t - (t - t^3/3)
  have hg (t : ℝ) : HasDerivAt g (1 / (1+t^2) - (1-t^2)) t := by
    have hc : HasDerivAt (fun x : ℝ => x^3/3) (t^2) t := by
      convert ((hasDerivAt_pow 3 t).div_const 3) using 1 <;> first | rfl | ring
    exact (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).sub hc)
  have hm : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hg t).deriv, sub_nonneg, le_div_iff₀ (by positivity : 0 < 1+t^2)]
      nlinarith only [sq_nonneg (t^2)]
  have he := hm (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show x ∈ Set.Ici 0 from hx) hx
  simpa [g, sub_nonneg] using he

private theorem arctan_inv_lower {x : ℝ} (hx : 1 ≤ x) : (x+1)⁻¹ < Real.arctan x⁻¹ := by
  have hx0 : 0 < x := by positivity
  have h1 : (x+1)⁻¹ < x⁻¹-(x⁻¹)^3/3 := by
    field_simp [hx0.ne', (show x+1 ≠ 0 by positivity)]
    nlinarith only [hx, sq_nonneg (x-1), mul_nonneg (show 0 ≤ x-1 by linarith) (sq_nonneg x)]
  exact h1.trans_le (arctan_cubic_lower (by positivity))

private theorem near_pole {x : ℝ} (hx : 0 < Real.tan x) :
    ∃ q : ℤ, q % 2 = 1 ∧ (q : ℝ) * (Real.pi/2) - x = Real.arctan (Real.tan x)⁻¹ := by
  let k : ℤ := ⌊x/Real.pi + 1/2⌋
  let r : ℝ := x - (k : ℝ)*Real.pi
  have hk1 : (k : ℝ) ≤ x/Real.pi+1/2 := Int.floor_le _
  have hk2 : x/Real.pi+1/2 < (k : ℝ)+1 := Int.lt_floor_add_one _
  have hπ := Real.pi_pos
  have hm : -(Real.pi/2) ≤ r ∧ r < Real.pi/2 := by
    have h := (le_div_iff₀ hπ).mp (show (k : ℝ)-1/2 ≤ x/Real.pi by linarith)
    have h' := (div_lt_iff₀ hπ).mp (show x/Real.pi < (k : ℝ)+1/2 by linarith)
    dsimp [r]
    constructor <;> linarith
  have htan : Real.tan r = Real.tan x := Real.tan_sub_int_mul_pi x k
  have hrlo : -(Real.pi/2) < r := by
    refine lt_of_le_of_ne hm.1 ?_
    intro h
    rw [← h, Real.tan_neg, Real.tan_pi_div_two, neg_zero] at htan
    linarith
  refine ⟨2*k+1, by omega, ?_⟩
  rw [Real.arctan_inv_of_pos hx, ← htan, Real.arctan_tan hrlo hm.2]
  push_cast
  dsimp [r]
  ring

private theorem fixed_window {n : ℤ} (hn : 2 ≤ n) (h : ⌊Real.tan (n : ℝ)⌋ = n) :
    ∃ q : ℤ, 1 ≤ q ∧ q < n ∧ q % 2 = 1 ∧
      let δ := (q : ℝ)*(Real.pi/2) - n
      0 < δ ∧ δ*q < 1 ∧ 1 < δ*((n : ℝ)+2) ∧ δ*n ≤ 1 := by
  obtain ⟨htl, htu⟩ := Int.floor_eq_iff.mp h
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ht0 : 0 < Real.tan (n : ℝ) := hn0.trans_le htl
  obtain ⟨q, hqOdd, he⟩ := near_pole ht0
  let δ := (q : ℝ)*(Real.pi/2) - (n : ℝ)
  change δ = Real.arctan _ at he
  have hδ : 0 < δ := he ▸ (Real.arctan_pos.mpr (inv_pos.mpr ht0))
  have hδhi : δ ≤ (n : ℝ)⁻¹ := by
    rw [he]
    exact (arctan_le_arg (by positivity)).trans (inv_anti₀ hn0 htl)
  have hδlo : ((n : ℝ)+2)⁻¹ < δ := by
    rw [he]
    have he' := (arctan_inv_lower (x := (n : ℝ)+1) (by linarith)).trans_le
      (Real.arctan_le_arctan_iff.mpr (inv_anti₀ ht0 htu.le))
    simpa only [add_assoc, one_add_one_eq_two] using he'
  have hd1 : δ*(n : ℝ) ≤ 1 := (le_div_iff₀ hn0).mp (by simpa [one_div] using hδhi)
  have hd2 : 1 < δ*((n : ℝ)+2) := (div_lt_iff₀ (by linarith)).mp (by simpa [one_div] using hδlo)
  have hq0 : (0 : ℝ) < q := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ Real.pi/2 by positivity)
    dsimp [δ] at hδ
    linarith
  have hq1 : (0 : ℤ) < q := by exact_mod_cast hq0
  have hqlim : (q : ℝ) < n := by
    have hδhalf : δ ≤ 1/2 := hδhi.trans (by simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hnR)
    have hπ : 3/2 < Real.pi/2 := by linarith [Real.pi_gt_three]
    by_contra! h
    have hprod := mul_lt_mul_of_pos_left hπ hn0
    have hprod' := mul_le_mul_of_nonneg_right h (show 0 ≤ Real.pi/2 by positivity)
    dsimp [δ] at hδhalf
    linarith
  exact ⟨q, by omega, by exact_mod_cast hqlim, hqOdd, hδ,
    (mul_lt_mul_of_pos_left hqlim hδ).trans_le hd1, hd2, hd1⟩

end TangentWindow

namespace TangentWindow

private noncomputable abbrev alpha : ℝ := Real.pi / 2
private def lo : ℚ := 314159265358979323846 / 200000000000000000000
private def hi : ℚ := 314159265358979323847 / 200000000000000000000

private theorem lo_lt_alpha : (lo : ℝ) < alpha := by
  unfold lo alpha
  push_cast
  linarith [Real.pi_gt_d20]

private theorem alpha_lt_hi : alpha < (hi : ℝ) := by
  unfold hi alpha
  push_cast
  linarith [Real.pi_lt_d20]

private def rationalTest (q n : ℤ) : Bool := decide
  (2 ≤ n ∧ q % 2 = 1 ∧
    1 < ((q : ℚ)*hi-n)*((n : ℚ)+2) ∧ ((q : ℚ)*lo-n)*n ≤ 1)

private theorem rationalTest_sound {q n : ℤ} (hq : 1 ≤ q) (hn : 2 ≤ n) (hodd : q % 2 = 1)
    (hl : 1 < ((q : ℝ)*alpha-n)*((n : ℝ)+2))
    (hu : ((q : ℝ)*alpha-n)*n ≤ 1) : rationalTest q n = true := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl' := hl.trans (mul_lt_mul_of_pos_right
    (sub_lt_sub_right (mul_lt_mul_of_pos_left alpha_lt_hi hqR) (n : ℝ)) (by positivity : 0 < (n : ℝ)+2))
  have hu' := (mul_lt_mul_of_pos_right
    (sub_lt_sub_right (mul_lt_mul_of_pos_left lo_lt_alpha hqR) (n : ℝ)) hnR).le.trans hu
  apply decide_eq_true
  refine ⟨hn, hodd, ?_, ?_⟩
  · exact_mod_cast hl'
  · exact_mod_cast hu'

private theorem det_bit {u v w q n : ℤ} {b : Bool}
    (hv : 0 < v) (hvq : v ≤ q) (hqw : q < w)
    (hcloseL : -(1/(w : ℝ)) < (u : ℝ)-v*alpha)
    (hcloseU : (u : ℝ)-v*alpha < 1/(w : ℝ))
    (hside : if b then 0 < (u : ℝ)-v*alpha else (u : ℝ)-v*alpha ≤ 0)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    u*q-v*n = (if b then 1 else 0) := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hvqR : (v : ℝ) ≤ q := by exact_mod_cast hvq
  have hqwR : (q : ℝ) < w := by exact_mod_cast hqw
  have hqR : (0 : ℝ) < q := hvR.trans_le hvqR
  have hwR : (0 : ℝ) < w := hqR.trans hqwR
  have h1 : (q : ℝ)*(1/(w : ℝ)) < 1 := by
    rw [mul_one_div]
    exact (div_lt_one hwR).mpr hqwR
  have hleft := mul_lt_mul_of_pos_left hcloseL hqR
  have hright := mul_lt_mul_of_pos_left hcloseU hqR
  have hs : (v : ℝ)*((q : ℝ)*alpha-n) < 1 :=
    ((mul_le_mul_of_nonneg_right hvqR hpos.le).trans_lt (by simpa [mul_comm] using hsmall))
  have hp := mul_pos hvR hpos
  have hid : (u : ℝ)*q - (v : ℝ)*n =
      (q : ℝ)*((u : ℝ)-v*alpha)+(v : ℝ)*((q : ℝ)*alpha-n) := by ring
  have hmi : (-1 : ℤ) < u*q-v*n := by
    exact_mod_cast (show (-1 : ℝ) < (u : ℝ)*q-(v : ℝ)*n by linarith [hid, hp, hleft, h1])
  have hma : u*q-v*n < 2 := by
    exact_mod_cast (show (u : ℝ)*q-(v : ℝ)*n < 2 by linarith [hid, hs, hright, h1])
  cases b
  · simp only [Bool.false_eq_true, if_false] at hside ⊢
    have hz := mul_nonpos_of_nonneg_of_nonpos hqR.le hside
    have hh : u*q-v*n < 1 := by
      exact_mod_cast (show (u : ℝ)*q-(v : ℝ)*n < 1 by linarith [hid, hs, hz])
    omega
  · simp only [if_true] at hside ⊢
    have hz := mul_pos hqR hside
    have hh : (0 : ℤ) < u*q-v*n := by
      exact_mod_cast (show (0 : ℝ) < (u : ℝ)*q-(v : ℝ)*n by linarith [hid, hp, hz])
    omega

private def checkBand (u v w inverse digit : ℤ) : Bool :=
  (List.range ((w/v).toNat+1)).all fun t =>
    let q := (inverse*digit)%v + v*(t : ℤ)
    let n := (u*q-digit)/v
    decide (q < v ∨ w ≤ q) || !(rationalTest q n)

private theorem checkBand_sound {u v w inverse other digit q n : ℤ}
    (hv : 0 < v) (hvq : v ≤ q) (hqw : q < w)
    (hinv : inverse*u + other*v = 1) (hdet : u*q-v*n = digit)
    (hcheck : checkBand u v w inverse digit = true) : rationalTest q n = false := by
  have hmodeq : inverse*digit ≡ q [ZMOD v] := Int.modEq_of_dvd
    ⟨other*q + inverse*n, by linear_combination inverse*hdet - q*hinv⟩
  let t := (q/v).toNat
  have htc : (t : ℤ) = q/v := Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hv.le)
  have hqEq : (inverse*digit)%v+v*(t : ℤ) = q := by
    rw [hmodeq.eq, htc, Int.emod_add_mul_ediv]
  have hnEq : (u*q-digit)/v = n := Int.ediv_eq_of_eq_mul_left hv.ne' (by linarith [hdet])
  have ht : t ∈ List.range ((w/v).toNat+1) := by
    apply List.mem_range.mpr
    have h := Int.toNat_le_toNat (Int.ediv_le_ediv hv hqw.le)
    omega
  have h := List.all_eq_true.mp hcheck t ht
  dsimp only at h
  rw [hqEq, hnEq] at h
  simp [hvq.not_gt, hqw.not_ge] at h
  exact h

private theorem band_excludes {u v w inverse other : ℤ} (b : Bool)
    (hv : 0 < v) (hinv : inverse*u+other*v=1)
    (hcloseL : -(1/(w : ℝ)) < (u : ℝ)-v*alpha)
    (hcloseU : (u : ℝ)-v*alpha < 1/(w : ℝ))
    (hside : if b then 0 < (u : ℝ)-v*alpha else (u : ℝ)-v*alpha ≤ 0)
    (hcheck : checkBand u v w inverse (if b then 1 else 0) = true)
    {q n : ℤ} (hvq : v ≤ q) (hqw : q < w)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false :=
  checkBand_sound hv hvq hqw hinv (det_bit hv hvq hqw hcloseL hcloseU hside hpos hsmall) hcheck

end TangentWindow

namespace TangentWindow

set_option maxRecDepth 20000 in
private theorem band0 {q n : ℤ} (hlo : 1 ≤ q) (hhi : q < 2)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 1)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 1)
  apply band_excludes (u:=2) (v:=1) (w:=2) (inverse:=0)
    (other:=(1)) true (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(2 : ℝ)) ≤ 2-1*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (2 : ℝ)-1*(lo : ℝ) ≤ 1/2 := by norm_num [lo]
    linarith only [h, hl]
  · have h : 1*(hi : ℝ) ≤ (2 : ℝ) := by norm_num [hi]
    simp only [if_true]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hu]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band1 {q n : ℤ} (hlo : 2 ≤ q) (hhi : q < 7)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 2)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 2)
  apply band_excludes (u:=3) (v:=2) (w:=7) (inverse:=1)
    (other:=(-1)) false (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(7 : ℝ)) ≤ 3-2*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (3 : ℝ)-2*(lo : ℝ) ≤ 1/7 := by norm_num [lo]
    linarith only [h, hl]
  · have h : (3 : ℝ) ≤ 2*(lo : ℝ) := by norm_num [lo]
    simp only [Bool.false_eq_true, if_false]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hl]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band2 {q n : ℤ} (hlo : 7 ≤ q) (hhi : q < 219)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 7)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 7)
  apply band_excludes (u:=11) (v:=7) (w:=219) (inverse:=2)
    (other:=(-3)) true (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(219 : ℝ)) ≤ 11-7*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (11 : ℝ)-7*(lo : ℝ) ≤ 1/219 := by norm_num [lo]
    linarith only [h, hl]
  · have h : 7*(hi : ℝ) ≤ (11 : ℝ) := by norm_num [hi]
    simp only [if_true]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hu]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band3 {q n : ℤ} (hlo : 219 ≤ q) (hhi : q < 226)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 219)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 219)
  apply band_excludes (u:=344) (v:=219) (w:=226) (inverse:=212)
    (other:=(-333)) false (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(226 : ℝ)) ≤ 344-219*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (344 : ℝ)-219*(lo : ℝ) ≤ 1/226 := by norm_num [lo]
    linarith only [h, hl]
  · have h : (344 : ℝ) ≤ 219*(lo : ℝ) := by norm_num [lo]
    simp only [Bool.false_eq_true, if_false]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hl]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band4 {q n : ℤ} (hlo : 226 ≤ q) (hhi : q < 32989)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 226)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 226)
  apply band_excludes (u:=355) (v:=226) (w:=32989) (inverse:=219)
    (other:=(-344)) true (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(32989 : ℝ)) ≤ 355-226*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (355 : ℝ)-226*(lo : ℝ) ≤ 1/32989 := by norm_num [lo]
    linarith only [h, hl]
  · have h : 226*(hi : ℝ) ≤ (355 : ℝ) := by norm_num [hi]
    simp only [if_true]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hu]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band5 {q n : ℤ} (hlo : 32989 ≤ q) (hhi : q < 33215)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 32989)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 32989)
  apply band_excludes (u:=51819) (v:=32989) (w:=33215) (inverse:=32763)
    (other:=(-51464)) false (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(33215 : ℝ)) ≤ 51819-32989*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (51819 : ℝ)-32989*(lo : ℝ) ≤ 1/33215 := by norm_num [lo]
    linarith only [h, hl]
  · have h : (51819 : ℝ) ≤ 32989*(lo : ℝ) := by norm_num [lo]
    simp only [Bool.false_eq_true, if_false]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hl]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band6 {q n : ℤ} (hlo : 33215 ≤ q) (hhi : q < 165849)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 33215)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 33215)
  apply band_excludes (u:=52174) (v:=33215) (w:=165849) (inverse:=32989)
    (other:=(-51819)) true (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(165849 : ℝ)) ≤ 52174-33215*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (52174 : ℝ)-33215*(lo : ℝ) ≤ 1/165849 := by norm_num [lo]
    linarith only [h, hl]
  · have h : 33215*(hi : ℝ) ≤ (52174 : ℝ) := by norm_num [hi]
    simp only [if_true]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hu]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band7 {q n : ℤ} (hlo : 165849 ≤ q) (hhi : q < 364913)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 165849)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 165849)
  apply band_excludes (u:=260515) (v:=165849) (w:=364913) (inverse:=132634)
    (other:=(-208341)) false (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(364913 : ℝ)) ≤ 260515-165849*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (260515 : ℝ)-165849*(lo : ℝ) ≤ 1/364913 := by norm_num [lo]
    linarith only [h, hl]
  · have h : (260515 : ℝ) ≤ 165849*(lo : ℝ) := by norm_num [lo]
    simp only [Bool.false_eq_true, if_false]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hl]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band8 {q n : ℤ} (hlo : 364913 ≤ q) (hhi : q < 3085153)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 364913)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 364913)
  apply band_excludes (u:=573204) (v:=364913) (w:=3085153) (inverse:=165849)
    (other:=(-260515)) true (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(3085153 : ℝ)) ≤ 573204-364913*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (573204 : ℝ)-364913*(lo : ℝ) ≤ 1/3085153 := by norm_num [lo]
    linarith only [h, hl]
  · have h : 364913*(hi : ℝ) ≤ (573204 : ℝ) := by norm_num [hi]
    simp only [if_true]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hu]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band9 {q n : ℤ} (hlo : 3085153 ≤ q) (hhi : q < 3450066)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 3085153)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 3085153)
  apply band_excludes (u:=4846147) (v:=3085153) (w:=3450066) (inverse:=2720240)
    (other:=(-4272943)) false (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(3450066 : ℝ)) ≤ 4846147-3085153*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (4846147 : ℝ)-3085153*(lo : ℝ) ≤ 1/3450066 := by norm_num [lo]
    linarith only [h, hl]
  · have h : (4846147 : ℝ) ≤ 3085153*(lo : ℝ) := by norm_num [lo]
    simp only [Bool.false_eq_true, if_false]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hl]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band10 {q n : ℤ} (hlo : 3450066 ≤ q) (hhi : q < 23785549)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 3450066)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 3450066)
  apply band_excludes (u:=5419351) (v:=3450066) (w:=23785549) (inverse:=3085153)
    (other:=(-4846147)) true (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(23785549 : ℝ)) ≤ 5419351-3450066*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (5419351 : ℝ)-3450066*(lo : ℝ) ≤ 1/23785549 := by norm_num [lo]
    linarith only [h, hl]
  · have h : 3450066*(hi : ℝ) ≤ (5419351 : ℝ) := by norm_num [hi]
    simp only [if_true]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hu]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band11 {q n : ℤ} (hlo : 23785549 ≤ q) (hhi : q < 27235615)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 23785549)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 23785549)
  apply band_excludes (u:=37362253) (v:=23785549) (w:=27235615) (inverse:=20335483)
    (other:=(-31942902)) false (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(27235615 : ℝ)) ≤ 37362253-23785549*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (37362253 : ℝ)-23785549*(lo : ℝ) ≤ 1/27235615 := by norm_num [lo]
    linarith only [h, hl]
  · have h : (37362253 : ℝ) ≤ 23785549*(lo : ℝ) := by norm_num [lo]
    simp only [Bool.false_eq_true, if_false]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hl]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band12 {q n : ℤ} (hlo : 27235615 ≤ q) (hhi : q < 78256779)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 27235615)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 27235615)
  apply band_excludes (u:=42781604) (v:=27235615) (w:=78256779) (inverse:=23785549)
    (other:=(-37362253)) true (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(78256779 : ℝ)) ≤ 42781604-27235615*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (42781604 : ℝ)-27235615*(lo : ℝ) ≤ 1/78256779 := by norm_num [lo]
    linarith only [h, hl]
  · have h : 27235615*(hi : ℝ) ≤ (42781604 : ℝ) := by norm_num [hi]
    simp only [if_true]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hu]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band13 {q n : ℤ} (hlo : 78256779 ≤ q) (hhi : q < 262005952)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 78256779)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 78256779)
  apply band_excludes (u:=122925461) (v:=78256779) (w:=262005952) (inverse:=51021164)
    (other:=(-80143857)) false (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(262005952 : ℝ)) ≤ 122925461-78256779*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (122925461 : ℝ)-78256779*(lo : ℝ) ≤ 1/262005952 := by norm_num [lo]
    linarith only [h, hl]
  · have h : (122925461 : ℝ) ≤ 78256779*(lo : ℝ) := by norm_num [lo]
    simp only [Bool.false_eq_true, if_false]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hl]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band14 {q n : ℤ} (hlo : 262005952 ≤ q) (hhi : q < 340262731)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 262005952)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 262005952)
  apply band_excludes (u:=411557987) (v:=262005952) (w:=340262731) (inverse:=78256779)
    (other:=(-122925461)) true (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(340262731 : ℝ)) ≤ 411557987-262005952*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (411557987 : ℝ)-262005952*(lo : ℝ) ≤ 1/340262731 := by norm_num [lo]
    linarith only [h, hl]
  · have h : 262005952*(hi : ℝ) ≤ (411557987 : ℝ) := by norm_num [hi]
    simp only [if_true]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hu]
  · decide +kernel

set_option maxRecDepth 20000 in
private theorem band15 {q n : ℤ} (hlo : 340262731 ≤ q) (hhi : q < 1000000001)
    (hpos : 0 < (q : ℝ)*alpha-n) (hsmall : ((q : ℝ)*alpha-n)*q < 1) :
    rationalTest q n = false := by
  have hl := mul_lt_mul_of_pos_left lo_lt_alpha (by norm_num : (0 : ℝ) < 340262731)
  have hu := mul_lt_mul_of_pos_left alpha_lt_hi (by norm_num : (0 : ℝ) < 340262731)
  apply band_excludes (u:=534483448) (v:=340262731) (w:=1000000001) (inverse:=78256779)
    (other:=(-122925461)) false (by decide) (by decide) _ _ _ _ hlo hhi hpos hsmall
  · have h : -(1/(1000000001 : ℝ)) ≤ 534483448-340262731*(hi : ℝ) := by norm_num [hi]
    linarith only [h, hu]
  · have h : (534483448 : ℝ)-340262731*(lo : ℝ) ≤ 1/1000000001 := by norm_num [lo]
    linarith only [h, hl]
  · have h : (534483448 : ℝ) ≤ 340262731*(lo : ℝ) := by norm_num [lo]
    simp only [Bool.false_eq_true, if_false]
    norm_num only [Int.cast_ofNat, Int.cast_one]
    linarith only [h, hl]
  · decide +kernel

private theorem no_candidates_up_to_billion {q n : ℤ} (hq : 1 ≤ q)
    (hcap : q < 1000000001) (hpos : 0 < (q : ℝ)*alpha-n)
    (hsmall : ((q : ℝ)*alpha-n)*q < 1) : rationalTest q n = false := by
  by_cases hb : q < 2
  · exact band0 (by omega) hb hpos hsmall
  by_cases hb : q < 7
  · exact band1 (by omega) hb hpos hsmall
  by_cases hb : q < 219
  · exact band2 (by omega) hb hpos hsmall
  by_cases hb : q < 226
  · exact band3 (by omega) hb hpos hsmall
  by_cases hb : q < 32989
  · exact band4 (by omega) hb hpos hsmall
  by_cases hb : q < 33215
  · exact band5 (by omega) hb hpos hsmall
  by_cases hb : q < 165849
  · exact band6 (by omega) hb hpos hsmall
  by_cases hb : q < 364913
  · exact band7 (by omega) hb hpos hsmall
  by_cases hb : q < 3085153
  · exact band8 (by omega) hb hpos hsmall
  by_cases hb : q < 3450066
  · exact band9 (by omega) hb hpos hsmall
  by_cases hb : q < 23785549
  · exact band10 (by omega) hb hpos hsmall
  by_cases hb : q < 27235615
  · exact band11 (by omega) hb hpos hsmall
  by_cases hb : q < 78256779
  · exact band12 (by omega) hb hpos hsmall
  by_cases hb : q < 262005952
  · exact band13 (by omega) hb hpos hsmall
  by_cases hb : q < 340262731
  · exact band14 (by omega) hb hpos hsmall
  exact band15 (by omega) hcap hpos hsmall

private theorem fixed_point_odd_denominator_gt_billion {n : ℤ}
    (hn : 2 ≤ n) (h : ⌊Real.tan (n : ℝ)⌋ = n) :
    ∃ q : ℤ, 1000000000 < q ∧ q < n ∧ q % 2 = 1 ∧
      let δ := (q : ℝ)*alpha - n
      0 < δ ∧ δ*q < 1 ∧ 1 < δ*((n : ℝ)+2) ∧ δ*n ≤ 1 := by
  obtain ⟨q,hq,hnq,hodd,hpos,hsmall,hl,hu⟩ := fixed_window hn h
  have hb : 1000000000 < q := by
    by_contra! hcap
    have hf := no_candidates_up_to_billion hq (by omega : q < 1000000001) hpos hsmall
    rw [rationalTest_sound hq hn hodd hl hu] at hf
    contradiction
  exact ⟨q,hb,hnq,hodd,hpos,hsmall,hl,hu⟩

theorem no_positive_fixed_point_up_to_billion {n : ℤ} (h₂ : 2 ≤ n) (hB : n ≤ 1000000000) :
    ⌊Real.tan (n : ℝ)⌋ ≠ n := by
  intro hf
  obtain ⟨q,hq,hnq,_⟩ := fixed_point_odd_denominator_gt_billion h₂ hf
  omega

end TangentWindow

namespace TangentWindow

private theorem scaled_ratio_is_convergent {q n d : ℤ} {r : ℚ}
    (hq : 0 < q) (hd : 2 ≤ d) (hqden : q = d*(r.den : ℤ))
    (hr : r = Rat.divInt n q) (hpos : 0 < (q : ℝ)*alpha-n)
    (hsmall : ((q : ℝ)*alpha-n)*q < 1) : ∃ j : ℕ, r = Real.convergent alpha j := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hbR : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hqR' : (q : ℝ) = (d : ℝ)*(r.den : ℝ) := by exact_mod_cast hqden
  have hrR : (r : ℝ) = (n : ℝ)/(q : ℝ) := by
    rw [hr, Rat.divInt_eq_div]
    push_cast
    rfl
  have herr : alpha-(r : ℝ) = ((q : ℝ)*alpha-n)/(q : ℝ) := by
    rw [hrR]
    field_simp
  have hden : (2 : ℝ)*(r.den : ℝ)^2 ≤ (q : ℝ)^2 := by
    rw [hqR', mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hdR, sq_nonneg ((d : ℝ)-2)]) (sq_nonneg _)
  apply Real.exists_rat_eq_convergent
  rw [herr, abs_of_pos (div_pos hpos hqR)]
  calc
    _ < 1 / (q : ℝ)^2 := by
      apply (div_lt_iff₀ hqR).mpr
      have heq : 1/(q : ℝ)^2*(q : ℝ) = 1/(q : ℝ) := by field_simp
      rw [heq]
      exact (lt_div_iff₀ hqR).mpr hsmall
    _ ≤ 1 / (2 * (r.den : ℝ)^2) := one_div_le_one_div_of_le (by positivity) hden

private theorem unique_scale_interval {a d : ℤ} {ε : ℝ}
    (ha : 0 < a) (hd : 0 < d) (he : 0 < ε)
    (hl : 1 < ((d : ℝ)*(a : ℝ)+2)*(d : ℝ)*ε)
    (hu : ((d : ℝ)*(a : ℝ))*(d : ℝ)*ε ≤ 1) :
      ((d : ℝ)^2 * ((a : ℝ)*ε) ≤ 1) ∧ 1 < ((d : ℝ)+1)^2 * ((a : ℝ)*ε) := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : ((d : ℝ)*(a : ℝ)+2)*(d : ℝ) ≤ ((d : ℝ)+1)^2*(a : ℝ) := by
    nlinarith only [haR, mul_nonneg (sub_nonneg.mpr haR) hdR.le]
  exact ⟨by nlinarith only [hu], hl.trans_le (by nlinarith only [mul_le_mul_of_nonneg_right hm he.le])⟩

end TangentWindow

namespace OMA.R_oeis_a258021_R1_H1_R1

open TangentWindow

/-- A necessary rational-approximation window for a positive fixed point. -/
private def PoleWindow (q n : ℤ) : Prop :=
  1000000000 < q ∧ q < n ∧ q % 2 = 1 ∧
    let δ := (q : ℝ)*(Real.pi/2)-n
    0 < δ ∧ δ*q < 1 ∧ 1 < δ*((n : ℝ)+2) ∧ δ*n ≤ 1

/-- Exclude fractions already in lowest terms. -/
def H1 : Prop := ∀ r : ℚ, ¬ PoleWindow (r.den : ℤ) r.num

/-- A fraction that has a common factor in its numerator and denominator must
reduce to a convergent of π/2. The scale is determined by the two consecutive
square bounds, so no search over multiples of that convergent is required. -/
def H2 : Prop := ∀ (j : ℕ) (d : ℤ), 2 ≤ d →
    let r := Real.convergent (Real.pi/2) j
    let ε := (r.den : ℝ)*(Real.pi/2) - r.num
    (d : ℝ)^2 * ((r.num : ℝ)*ε) ≤ 1 →
    1 < ((d : ℝ)+1)^2 * ((r.num : ℝ)*ε) →
    ¬ PoleWindow (d*(r.den : ℤ)) (d*r.num)

theorem main : H1 → H2 → OMA.R_oeis_a258021_R1.H1 := by
  intro hprimitive hconvergent n hn hf
  change ⌊Real.tan (n : ℝ)⌋ = n at hf
  obtain ⟨q,hlarge,hlt,hodd,hpos,hsmall,hl,hu⟩ := fixed_point_odd_denominator_gt_billion hn hf
  let r : ℚ := Rat.divInt n q
  have hq : 0 < q := by omega
  obtain ⟨d, hnnum, hqden⟩ := Rat.num_den_mk hq.ne' (rfl : r = Rat.divInt n q)
  have hd : 0 < d := by
    by_contra! he
    have := mul_nonpos_of_nonpos_of_nonneg he (Int.natCast_nonneg r.den)
    omega
  have hwindow : PoleWindow q n := ⟨hlarge,hlt,hodd,hpos,hsmall,hl,hu⟩
  by_cases he : d = 1
  · apply hprimitive r
    simp only [he, one_mul] at hnnum hqden
    simpa only [hqden, hnnum] using hwindow
  · have hd₂ : 2 ≤ d := by omega
    obtain ⟨j, hj⟩ := scaled_ratio_is_convergent hq hd₂ hqden (rfl : r = Rat.divInt n q) hpos hsmall
    let ε := (r.den : ℝ)*(Real.pi/2) - (r.num : ℝ)
    have hnR : (n : ℝ) = (d : ℝ)*r.num := by exact_mod_cast hnnum
    have hqR : (q : ℝ) = (d : ℝ)*r.den := by exact_mod_cast hqden
    have hscale : (q : ℝ)*(Real.pi/2)-n = (d : ℝ)*ε := by
      rw [hnR,hqR]
      dsimp [ε]
      ring
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hepos : 0 < ε := by
      change 0 < (q : ℝ)*(Real.pi/2)-n at hpos
      rw [hscale] at hpos
      exact (mul_pos_iff_of_pos_left hdR).mp hpos
    have ha : 0 < r.num := by
      by_contra! ha
      have hh := mul_nonpos_of_nonneg_of_nonpos hd.le ha
      omega
    change 1 < ((q : ℝ)*(Real.pi/2)-n)*((n : ℝ)+2) at hl
    change ((q : ℝ)*(Real.pi/2)-n)*(n : ℝ) ≤ 1 at hu
    rw [hscale, hnR] at hl hu
    have hl' : 1 < ((d : ℝ)*(r.num : ℝ)+2)*(d : ℝ)*ε := by nlinarith only [hl]
    have hu' : ((d : ℝ)*(r.num : ℝ))*(d : ℝ)*ε ≤ 1 := by nlinarith only [hu]
    obtain ⟨hlo, hhi⟩ := unique_scale_interval ha hd hepos hl' hu'
    apply hconvergent j d hd₂
    · simpa only [← hj] using hlo
    · simpa only [← hj] using hhi
    · simpa only [← hj, ← hqden, ← hnnum] using hwindow

end OMA.R_oeis_a258021_R1_H1_R1
