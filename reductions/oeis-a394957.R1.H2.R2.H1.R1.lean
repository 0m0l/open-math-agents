import OMAReductions.R_oeis_a394957_R1_H2_R2
import Mathlib.Tactic.LinearCombination

-- Reduction oeis-a394957.R1.H2.R2.H1.R1
-- Credit: @neurofoo

/-!
Short collisions in Pascal's triangle, continuing @parton69's reduction.
The span-three quotient was also used by @SubLebOw in #259354. Here only
two discriminants survive the large-t restriction. For each of the three
quartics a different certificate gives an explicit finite search region.

Shift the parameter by writing u = t+c so the coefficient of n³ is −u.
Choose Q so FQ modulo u⁴ has total degree at most three, by cancelling
the higher monomials successively in ascending powers of u. The resulting
cubic has a strict sign. At a zero of F its absolute value is at least u⁴,
whereas n < 18u gives an upper bound of order u³. We retain the stronger
cubic divisibility test for use inside the finite region.
-/

namespace OMA.R_oeis_a394957_R1_H2_R2_H1_R1

private theorem gap (x k : ℤ) (hk : 0 ≤ k) (lo : k^2 < x^2) (hi : x^2 < (k+1)^2) : False := by
  by_cases a : x < -k
  · nlinarith only [hi, mul_nonneg (show 0 ≤ -x-(k+1) by omega) (show 0 ≤ -x+(k+1) by omega)]
  by_cases b : k < x
  · nlinarith only [hi, mul_nonneg (show 0 ≤ x-(k+1) by omega) (show 0 ≤ x+(k+1) by omega)]
  nlinarith only [lo, mul_nonneg (show 0 ≤ k-x by omega) (show 0 ≤ k+x by omega)]

set_option maxHeartbeats 900000 in
private theorem span_three (n t : ℤ) (ht : 1000 < t) (hn : 3*t+2 < n)
    (eq : -n^2*t - 7*n^2 + 4*n*t^2 + 18*n*t + 2*n + t^3 + 13*t^2 + 42*t + 24 = 0) :
    False := by
  let u := t+7
  have hu : 1008 ≤ u := by unfold u; omega
  obtain ⟨h, hh⟩ : ∃ h : ℤ, h = n^2 - (4*u-38)*n - u^2 + 8*u - 7 := ⟨_, rfl⟩
  have rel : h*u = 72*n+24 := by
    rw [hh]
    unfold u
    linear_combination (-1 : ℤ)*eq
  have hg : 200 ≤ h := by
    have hb : 200*u < 72*n+24 := by unfold u; omega
    by_contra! bad
    nlinarith only [rel, hb, mul_nonneg (show 0 ≤ 200-h by omega) (show 0 ≤ u by omega)]
  have e : (h^2-288*h-5184)*u^2 + (2688*h+48384)*u - 101376 - 5184*h = 0 := by
    linear_combination (h*u + 72*n - 24 - 72*(4*u-38))*rel - 5184*hh
  have low : 302 < h := by
    by_contra! bad
    have a : h^2-288*h-5184 ≤ -956 := by
      nlinarith [mul_nonneg (show 0 ≤ 302-h by omega) (show 0 ≤ h+14 by omega)]
    have b : (2688*h+48384)*u ≤ 860160*u :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith only [e, hg, hu, b, mul_le_mul_of_nonneg_right a (sq_nonneg u),
      mul_nonneg (show 0 ≤ u-1008 by omega) (show 0 ≤ u by omega)]
  have high : h < 305 := by
    by_contra! bad
    have a : 1 ≤ h^2-288*h-5184 := by
      nlinarith [mul_nonneg (show 0 ≤ h-305 by omega) (show 0 ≤ h+17 by omega)]
    nlinarith only [e, hu, mul_nonneg (show 0 ≤ h-305 by omega) (show 0 ≤ 2688*u-5184 by omega),
      mul_nonneg (show 0 ≤ h^2-288*h-5184 by omega) (sq_nonneg u)]
  rcases (show h = 303 ∨ h = 304 by omega) with rfl | rfl
  · have w : (-1278*u + 862848)^2 = 740232711936 := by linear_combination (-2556)*e
    apply gap (-1278*u + 862848) 860367 (by norm_num) <;> rw [w] <;> norm_num
  · have w : (-640*u + 865536)^2 = 747005607936 := by linear_combination (-1280)*e
    apply gap (-640*u + 865536) 864294 (by norm_num) <;> rw [w] <;> norm_num

private theorem cutoff {u p K : ℤ} (hu : 1000 ≤ u) (hp : 0 < p)
    (upper : p ≤ K*u^3) (dv : u^4 ∣ p) : u ≤ K := by
  obtain ⟨v, hv⟩ := dv
  have hu3 : 0 < u^3 := pow_pos (by omega) _
  have hu4 : 0 < u^4 := pow_pos (by omega) _
  have hv1 : 1 ≤ v := by
    by_contra! bad
    have h := mul_nonpos_of_nonneg_of_nonpos hu4.le (show v ≤ 0 by omega)
    omega
  have hle := mul_le_mul_of_nonneg_left hv1 hu4.le
  apply le_of_mul_le_mul_right _ hu3
  rw [← pow_succ']
  rw [mul_one, ← hv] at hle
  exact hle.trans upper

set_option maxHeartbeats 1600000 in
private theorem cert1 (n u : ℤ) (hn : 0 ≤ n) (hu : 1000 ≤ u) (hn' : n ≤ 18*u)
    (e : -u*n^3 + 3*u^2*n^2 + u^3*n + u^4 - 27*u*n^2 - 6*u^2*n - 11*u^3 + 36*n^2 - 15*u*n + 35*u^2 + 48*n - 37*u + 12 = 0) :
    u ≤ 224554511232 ∧ u^4 ∣ (668860416*u*n^2 + 263078784*u^2*n + 192504960*u^3 - 1486460160*n^2 + 84354048*u*n - 1087519104*u^2 - 1981946880*n + 1397440512*u - 495486720) := by
  have dv : u^4 ∣ (668860416*u*n^2 + 263078784*u^2*n + 192504960*u^3 - 1486460160*n^2 + 84354048*u*n - 1087519104*u^2 - 1981946880*n + 1397440512*u - 495486720) := by
    refine ⟨-885*n^6 + 2655*u*n^5 + 885*u^2*n^4 + 885*u^3*n^3 - 77704*n^5 + 156117*u*n^4 + 44074*u^2*n^3 + 53809*u^3*n^2 - 2157905*n^4 + 2102082*u*n^3 + 227328*u^2*n^2 + 787367*u^3*n - 20408128*n^3 + 2357030*u*n^2 - 6065322*u^2*n + 1476331*u^3 - 47081791*n^2 + 11211871*u*n - 12561365*u^2 - 35926136*n + 22069733*u - 4045051, ?_⟩
    linear_combination (-885*u^3*n^3 - 53809*u^3*n^2 - 31860*u^2*n^2 - 787367*u^3*n - 1119384*u^2*n - 1476331*u^3 - 1146960*u*n - 3678276*u^2 - 10859184*u - 41290560) * e
  refine ⟨cutoff hu ?_ ?_ dv, dv⟩
  · have pu : 0 ≤ u := by omega
    have pn := sq_nonneg n
    have a : 1000*u ≤ u^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hu pu
    have b : 1000*u^2 ≤ u^3 := by simpa only [pow_succ' u 2] using mul_le_mul_of_nonneg_right hu (sq_nonneg u)
    nlinarith only [hu, hn, pn, a, b, mul_le_mul_of_nonneg_right hu hn,
      mul_le_mul_of_nonneg_right a hn, mul_le_mul_of_nonneg_right hu pn]
  · have pu : 0 ≤ u := by omega
    have a : u ≤ u^3 := by
      have x := pow_le_pow_right₀ (show 1 ≤ u by omega) (show 1 ≤ (3:ℕ) by decide)
      simpa using x
    have b : u^2 ≤ u^3 := pow_le_pow_right₀ (show 1 ≤ u by omega) (by decide : (2:ℕ) ≤ 3)
    have c : u*n ≤ 18*u^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hn' pu]
    have d : u^2*n ≤ 18*u^3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hn' (sq_nonneg u)]
    have f : u*n^2 ≤ 324*u^3 := by
      have r : n^2 ≤ 324*u^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ 18*u-n by omega) (show 0 ≤ 18*u+n by omega)]
      nlinarith only [mul_le_mul_of_nonneg_left r pu]
    nlinarith only [hu, hn, hn', a, b, c, d, f, sq_nonneg n, sq_nonneg u, mul_nonneg pu hn]

private theorem case1 (n t : ℕ) (ht : 1000 < t) (hi : n < 18*(t+6))
    (eq : (let n : ℤ := n; let t : ℤ := t; -n^3*t - 7*n^3 + 3*n^2*t^2 + 15*n^2*t - 6*n^2 + n*t^3 + 15*n*t^2 + 48*n*t - 8*n + t^4 + 17*t^3 + 98*t^2 + 208*t + 96) = 0) :
    let u : ℤ := (t : ℤ)+7
    let n : ℤ := n
    u ≤ 224554511232 ∧ u^4 ∣ (668860416*u*n^2 + 263078784*u^2*n + 192504960*u^3 - 1486460160*n^2 + 84354048*u*n - 1087519104*u^2 - 1981946880*n + 1397440512*u - 495486720) ∧ (-u*n^3 + 3*u^2*n^2 + u^3*n + u^4 - 27*u*n^2 - 6*u^2*n - 11*u^3 + 36*n^2 - 15*u*n + 35*u^2 + 48*n - 37*u + 12) = 0 := by
  have e : (let u : ℤ := (t : ℤ)+7; let n : ℤ := n; -u*n^3 + 3*u^2*n^2 + u^3*n + u^4 - 27*u*n^2 - 6*u^2*n - 11*u^3 + 36*n^2 - 15*u*n + 35*u^2 + 48*n - 37*u + 12) = 0 := by
    dsimp only at eq ⊢
    linear_combination eq
  have pair := cert1 (n : ℤ) ((t : ℤ)+7) (by omega) (by omega) (by omega) e
  exact ⟨pair.1, pair.2, e⟩

set_option maxHeartbeats 1600000 in
private theorem cert2 (n u : ℤ) (hn : 0 ≤ n) (hu : 1000 ≤ u) (hn' : n ≤ 18*u)
    (e : -u*n^3 + 7*u^2*n^2 + u^3*n + u^4 - 107*u*n^2 - 6*u^2*n - 27*u^3 + 360*n^2 - 87*u*n + 271*u^2 + 480*n - 1213*u + 2040 = 0) :
    u ≤ 96024779627520 ∧ u^4 ∣ (271351296000*u*n^2 + 42821683200*u^2*n + 38424529920*u^3 - 3376028160000*n^2 - 196701696000*u*n - 932899276800*u^2 - 4501370880000*n + 7297744896000*u - 19130826240000) := by
  have dv : u^4 ∣ (271351296000*u*n^2 + 42821683200*u^2*n + 38424529920*u^3 - 3376028160000*n^2 - 196701696000*u*n - 932899276800*u^2 - 4501370880000*n + 7297744896000*u - 19130826240000) := by
    refine ⟨-201*n^6 + 1407*u*n^5 + 201*u^2*n^4 + 201*u^3*n^3 - 79408*n^5 + 404101*u*n^4 + 52474*u^2*n^3 + 57901*u^3*n^2 - 10173041*n^4 + 31046094*u*n^3 + 2975700*u^2*n^2 + 4466667*u^3*n - 468877512*n^3 + 543454930*u*n^2 - 29784666*u^2*n + 77617023*u^3 - 5997146203*n^2 + 814493859*u*n - 1695625341*u^2 - 9698727432*n + 12232108473*u - 30330464619, ?_⟩
    linear_combination (-201*u^3*n^3 - 57901*u^3*n^2 - 72360*u^2*n^2 - 4466667*u^3*n - 13198320*u^2*n - 77617023*u^3 - 26049600*u*n - 400034280*u^2 - 1998820800*u - 9377856000) * e
  refine ⟨cutoff hu ?_ ?_ dv, dv⟩
  · have pu : 0 ≤ u := by omega
    have pn := sq_nonneg n
    have a : 1000*u ≤ u^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hu pu
    have b : 1000*u^2 ≤ u^3 := by simpa only [pow_succ' u 2] using mul_le_mul_of_nonneg_right hu (sq_nonneg u)
    nlinarith only [hu, hn, pn, a, b, mul_le_mul_of_nonneg_right hu hn,
      mul_le_mul_of_nonneg_right a hn, mul_le_mul_of_nonneg_right hu pn]
  · have pu : 0 ≤ u := by omega
    have a : u ≤ u^3 := by
      have x := pow_le_pow_right₀ (show 1 ≤ u by omega) (show 1 ≤ (3:ℕ) by decide)
      simpa using x
    have b : u^2 ≤ u^3 := pow_le_pow_right₀ (show 1 ≤ u by omega) (by decide : (2:ℕ) ≤ 3)
    have c : u*n ≤ 18*u^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hn' pu]
    have d : u^2*n ≤ 18*u^3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hn' (sq_nonneg u)]
    have f : u*n^2 ≤ 324*u^3 := by
      have r : n^2 ≤ 324*u^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ 18*u-n by omega) (show 0 ≤ 18*u+n by omega)]
      nlinarith only [mul_le_mul_of_nonneg_left r pu]
    nlinarith only [hu, hn, hn', a, b, c, d, f, sq_nonneg n, sq_nonneg u, mul_nonneg pu hn]

private theorem case2 (n t : ℕ) (ht : 1000 < t) (hi : n < 18*(t+6))
    (eq : (let n : ℤ := n; let t : ℤ := t; -n^3*t - 11*n^3 + 7*n^2*t^2 + 47*n^2*t + 30*n^2 + n*t^3 + 27*n*t^2 + 144*n*t + 128*n + t^4 + 17*t^3 + 106*t^2 + 272*t + 192) = 0) :
    let u : ℤ := (t : ℤ)+11
    let n : ℤ := n
    u ≤ 96024779627520 ∧ u^4 ∣ (271351296000*u*n^2 + 42821683200*u^2*n + 38424529920*u^3 - 3376028160000*n^2 - 196701696000*u*n - 932899276800*u^2 - 4501370880000*n + 7297744896000*u - 19130826240000) ∧ (-u*n^3 + 7*u^2*n^2 + u^3*n + u^4 - 107*u*n^2 - 6*u^2*n - 27*u^3 + 360*n^2 - 87*u*n + 271*u^2 + 480*n - 1213*u + 2040) = 0 := by
  have e : (let u : ℤ := (t : ℤ)+11; let n : ℤ := n; -u*n^3 + 7*u^2*n^2 + u^3*n + u^4 - 107*u*n^2 - 6*u^2*n - 27*u^3 + 360*n^2 - 87*u*n + 271*u^2 + 480*n - 1213*u + 2040) = 0 := by
    dsimp only at eq ⊢
    linear_combination eq
  have pair := cert2 (n : ℤ) ((t : ℤ)+11) (by omega) (by omega) (by omega) e
  exact ⟨pair.1, pair.2, e⟩

set_option maxHeartbeats 1600000 in
private theorem cert3 (n u : ℤ) (hn : 0 ≤ n) (hu : 1000 ≤ u) (hn' : n ≤ 18*u)
    (e : -u*n^3 + 5*u^2*n^2 + u^3*n + 3*u^4 - 62*u*n^2 - 8*u^2*n - 58*u^3 + 144*n^2 - 40*u*n + 384*u^2 + 192*n - 1040*u + 960 = 0) :
    u ≤ 1983489735168 ∧ u^4 ∣ (3801157632*u*n^2 + 679320576*u^2*n + 2686321152*u^3 - 161243136000*n^2 - 48181837824*u*n - 107148810240*u^2 - 214990848000*n + 737000570880*u - 1074954240000) := by
  have dv : u^4 ∣ (3801157632*u*n^2 + 679320576*u^2*n + 2686321152*u^3 - 161243136000*n^2 - 48181837824*u*n - 107148810240*u^2 - 214990848000*n + 737000570880*u - 1074954240000) := by
    refine ⟨-375*n^6 + 1875*u*n^5 + 375*u^2*n^4 + 1125*u^3*n^3 - 90227*n^5 + 331885*u*n^4 + 45227*u^2*n^3 + 200931*u^3*n^2 - 7307950*n^4 + 16714064*u*n^3 - 312290*u^2*n^2 + 10231128*u^3*n - 228171400*n^3 + 227025088*u*n^2 - 133625296*u^2*n + 135211344*u^3 - 2292001040*n^2 + 749139968*u*n - 2175560768*u^2 - 4079094272*n + 10164939072*u - 13212936448, ?_⟩
    linear_combination (-375*u^3*n^3 - 66977*u^3*n^2 - 54000*u^2*n^2 - 3410376*u^3*n - 6368688*u^2*n - 45070448*u^3 - 7776000*u*n - 146175072*u^2 - 445347072*u - 1119744000) * e
  refine ⟨cutoff hu ?_ ?_ dv, dv⟩
  · have pu : 0 ≤ u := by omega
    have pn := sq_nonneg n
    have a : 1000*u ≤ u^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hu pu
    have b : 1000*u^2 ≤ u^3 := by simpa only [pow_succ' u 2] using mul_le_mul_of_nonneg_right hu (sq_nonneg u)
    nlinarith only [hu, hn, pn, a, b, mul_le_mul_of_nonneg_right hu hn,
      mul_le_mul_of_nonneg_right a hn, mul_le_mul_of_nonneg_right hu pn]
  · have pu : 0 ≤ u := by omega
    have a : u ≤ u^3 := by
      have x := pow_le_pow_right₀ (show 1 ≤ u by omega) (show 1 ≤ (3:ℕ) by decide)
      simpa using x
    have b : u^2 ≤ u^3 := pow_le_pow_right₀ (show 1 ≤ u by omega) (by decide : (2:ℕ) ≤ 3)
    have c : u*n ≤ 18*u^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hn' pu]
    have d : u^2*n ≤ 18*u^3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hn' (sq_nonneg u)]
    have f : u*n^2 ≤ 324*u^3 := by
      have r : n^2 ≤ 324*u^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ 18*u-n by omega) (show 0 ≤ 18*u+n by omega)]
      nlinarith only [mul_le_mul_of_nonneg_left r pu]
    nlinarith only [hu, hn, hn', a, b, c, d, f, sq_nonneg n, sq_nonneg u, mul_nonneg pu hn]

private theorem case3 (n t : ℕ) (ht : 1000 < t) (hi : n < 18*(t+6))
    (eq : (let n : ℤ := n; let t : ℤ := t; -n^3*t - 10*n^3 + 5*n^2*t^2 + 38*n^2*t + 24*n^2 + n*t^3 + 22*n*t^2 + 100*n*t - 8*n + 3*t^4 + 62*t^3 + 444*t^2 + 1240*t + 960) = 0) :
    let u : ℤ := (t : ℤ)+10
    let n : ℤ := n
    u ≤ 1983489735168 ∧ u^4 ∣ (3801157632*u*n^2 + 679320576*u^2*n + 2686321152*u^3 - 161243136000*n^2 - 48181837824*u*n - 107148810240*u^2 - 214990848000*n + 737000570880*u - 1074954240000) ∧ (-u*n^3 + 5*u^2*n^2 + u^3*n + 3*u^4 - 62*u*n^2 - 8*u^2*n - 58*u^3 + 144*n^2 - 40*u*n + 384*u^2 + 192*n - 1040*u + 960) = 0 := by
  have e : (let u : ℤ := (t : ℤ)+10; let n : ℤ := n; -u*n^3 + 5*u^2*n^2 + u^3*n + 3*u^4 - 62*u*n^2 - 8*u^2*n - 58*u^3 + 144*n^2 - 40*u*n + 384*u^2 + 192*n - 1040*u + 960) = 0 := by
    dsimp only at eq ⊢
    linear_combination eq
  have pair := cert3 (n : ℤ) ((t : ℤ)+10) (by omega) (by omega) (by omega) e
  exact ⟨pair.1, pair.2, e⟩

/-- Three finite quartic cases, each with its own cubic divisibility condition. -/
def H1 : Prop :=
  (∀ n t : ℕ, 1000 < t → 3*t+2 < n → n < 18*(t+6) → n % 2 = t % 2 →
    let u : ℤ := (t : ℤ)+7
    let x : ℤ := n
    u ≤ 224554511232 → u^4 ∣ (668860416*u*x^2 + 263078784*u^2*x + 192504960*u^3 - 1486460160*x^2 + 84354048*u*x - 1087519104*u^2 - 1981946880*x + 1397440512*u - 495486720) →
    (-u*x^3 + 3*u^2*x^2 + u^3*x + u^4 - 27*u*x^2 - 6*u^2*x - 11*u^3 + 36*x^2 - 15*u*x + 35*u^2 + 48*x - 37*u + 12) = 0 →
    (∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2))) ∧
  (∀ n t : ℕ, 1000 < t → 3*t+2 < n → n < 18*(t+6) → n % 2 = t % 2 →
    let u : ℤ := (t : ℤ)+11
    let x : ℤ := n
    u ≤ 96024779627520 → u^4 ∣ (271351296000*u*x^2 + 42821683200*u^2*x + 38424529920*u^3 - 3376028160000*x^2 - 196701696000*u*x - 932899276800*u^2 - 4501370880000*x + 7297744896000*u - 19130826240000) →
    (-u*x^3 + 7*u^2*x^2 + u^3*x + u^4 - 107*u*x^2 - 6*u^2*x - 27*u^3 + 360*x^2 - 87*u*x + 271*u^2 + 480*x - 1213*u + 2040) = 0 →
    (∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2))) ∧
  (∀ n t : ℕ, 1000 < t → 3*t+2 < n → n < 18*(t+6) → n % 2 = t % 2 →
    let u : ℤ := (t : ℤ)+10
    let x : ℤ := n
    u ≤ 1983489735168 → u^4 ∣ (3801157632*u*x^2 + 679320576*u^2*x + 2686321152*u^3 - 161243136000*x^2 - 48181837824*u*x - 107148810240*u^2 - 214990848000*x + 737000570880*u - 1074954240000) →
    (-u*x^3 + 5*u^2*x^2 + u^3*x + 3*u^4 - 62*u*x^2 - 8*u^2*x - 58*u^3 + 144*x^2 - 40*u*x + 384*u^2 + 192*x - 1040*u + 960) = 0 →
    (∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2)))

/-- The four quintic shapes. -/
def H2 : Prop :=
  ∀ n t d a b : ℕ, 1000 < t → 3*t+2 < n → n < 18*(t+6) → n % 2 = t % 2 →
    5 ≤ d → d ≤ 6 → 0 < a → a ≤ b → a+b < d →
    let x : ℤ := n
    let y : ℤ := t
    (match d, a, b with
     | 5, 1, 1 => -3*x^4*y - 23*x^4 + 8*x^3*y^2 + 44*x^3*y - 44*x^3 + 2*x^2*y^3 + 30*x^2*y^2 + 16*x^2*y - 532*x^2 + 8*x*y^4 + 156*x*y^3 + 1004*x*y^2 + 2200*x*y + 464*x + y^5 + 33*y^4 + 384*y^3 + 1932*y^2 + 3920*y + 1920
     | 5, 1, 3 => -x^4*y - 15*x^4 + 10*x^3*y^2 + 90*x^3*y + 108*x^3 + 24*x^2*y^2 + 220*x^2*y + 252*x^2 + 6*x*y^4 + 110*x*y^3 + 692*x*y^2 + 1720*x*y + 1104*x + y^5 + 31*y^4 + 340*y^3 + 1628*y^2 + 3280*y + 1920
     | 5, 2, 2 => -x^4*y - 17*x^4 + 12*x^3*y^2 + 104*x^3*y + 100*x^3 + 2*x^2*y^3 + 78*x^2*y^2 + 536*x^2*y + 596*x^2 + 4*x*y^4 + 96*x*y^3 + 860*x*y^2 + 3160*x*y + 3344*x - y^5 - 21*y^4 - 136*y^3 - 156*y^2 + 1040*y + 1920
     | 6, 2, 2 => -x^4*y - 14*x^4 + 8*x^3*y^2 + 76*x^3*y + 72*x^3 + 2*x^2*y^3 + 60*x^2*y^2 + 356*x^2*y + 56*x^2 + 8*x*y^4 + 212*x*y^3 + 1976*x*y^2 + 7248*x*y + 7392*x - y^5 - 14*y^4 + 76*y^3 + 1976*y^2 + 9312*y + 11520
     | _, _, _ => 1) = 0 →
    (∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2))

/-- The sextic shapes with b at most three and a equal to one. -/
def H3 : Prop :=
  ∀ n t d a b : ℕ, 1000 < t → 3*t+2 < n → n < 18*(t+6) → n % 2 = t % 2 →
    5 ≤ d → d ≤ 6 → 0 < a → a ≤ b → a+b < d →
    let x : ℤ := n
    let y : ℤ := t
    (match d, a, b with
     | 6, 1, 1 => -2*x^5*y - 17*x^5 + 5*x^4*y^2 + 30*x^4*y - 50*x^4 - 10*x^3*y^2 - 260*x^3*y - 1300*x^3 + 10*x^2*y^4 + 220*x^2*y^3 + 1560*x^2*y^2 + 3440*x^2*y - 760*x^2 + 2*x*y^5 + 75*x*y^4 + 980*x*y^3 + 5380*x*y^2 + 10800*x*y + 1632*x + y^6 + 38*y^5 + 570*y^4 + 4240*y^3 + 15944*y^2 + 26592*y + 11520
     | 6, 1, 2 => -3*x^5*y - 31*x^5 + 13*x^4*y^2 + 105*x^4*y + 8*x^4 + 2*x^3*y^3 + 58*x^3*y^2 + 172*x^3*y - 1172*x^3 + 18*x^2*y^4 + 434*x^2*y^3 + 3596*x^2*y^2 + 11044*x^2*y + 6688*x^2 + x*y^5 + 69*x*y^4 + 1268*x*y^3 + 9332*x*y^2 + 27360*x*y + 20544*x + y^6 + 37*y^5 + 556*y^4 + 4316*y^3 + 17920*y^2 + 35904*y + 23040
     | 6, 1, 3 => -x^5*y - 13*x^5 + 7*x^4*y^2 + 69*x^4*y + 74*x^4 + 22*x^3*y^2 + 194*x^3*y + 4*x^3 + 8*x^2*y^4 + 182*x^2*y^3 + 1470*x^2*y^2 + 4816*x^2*y + 4264*x^2 + x*y^5 + 39*x*y^4 + 526*x*y^3 + 3116*x*y^2 + 7920*x*y + 5472*x + y^6 + 37*y^5 + 536*y^4 + 3824*y^3 + 13800*y^2 + 22752*y + 11520
     | _, _, _ => 1) = 0 →
    (∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2))

/-- The two remaining sextic shapes. -/
def H4 : Prop :=
  ∀ n t d a b : ℕ, 1000 < t → 3*t+2 < n → n < 18*(t+6) → n % 2 = t % 2 →
    5 ≤ d → d ≤ 6 → 0 < a → a ≤ b → a+b < d →
    let x : ℤ := n
    let y : ℤ := t
    (match d, a, b with
     | 6, 1, 4 => -x^5*y - 19*x^5 + 13*x^4*y^2 + 147*x^4*y + 260*x^4 - 2*x^3*y^3 - 14*x^3*y^2 + 76*x^3*y - 20*x^3 + 18*x^2*y^4 + 390*x^2*y^3 + 2804*x^2*y^2 + 7548*x^2*y + 4720*x^2 + 3*x*y^5 + 129*x*y^4 + 1844*x*y^3 + 11060*x*y^2 + 26880*x*y + 17664*x + y^6 + 39*y^5 + 616*y^4 + 4932*y^3 + 20368*y^2 + 38784*y + 23040
     | 6, 2, 3 => -x^5*y - 23*x^5 + 17*x^4*y^2 + 183*x^4*y + 256*x^4 + 2*x^3*y^3 + 122*x^3*y^2 + 1080*x^3*y + 1436*x^3 + 14*x^2*y^4 + 358*x^2*y^3 + 3416*x^2*y^2 + 13796*x^2*y + 16736*x^2 - x*y^5 - 3*x*y^4 + 360*x*y^3 + 4804*x*y^2 + 21600*x*y + 28224*x + y^6 + 35*y^5 + 488*y^4 + 3484*y^3 + 13632*y^2 + 28224*y + 23040
     | _, _, _ => 1) = 0 →
    (∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2))

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a394957_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 n t d a b _ _ hn parity ht hi hd ha hab hs eq
  have shapes :
      (d = 3 ∧ a = 1 ∧ b = 1) ∨
      (d = 4 ∧ a = 1 ∧ b = 1) ∨
      (d = 4 ∧ a = 1 ∧ b = 2) ∨
      (d = 5 ∧ a = 1 ∧ b = 2) ∨
      (d = 5 ∧ a = 1 ∧ b = 1) ∨
      (d = 5 ∧ a = 1 ∧ b = 3) ∨
      (d = 5 ∧ a = 2 ∧ b = 2) ∨
      (d = 6 ∧ a = 1 ∧ b = 1) ∨
      (d = 6 ∧ a = 1 ∧ b = 2) ∨
      (d = 6 ∧ a = 1 ∧ b = 3) ∨
      (d = 6 ∧ a = 1 ∧ b = 4) ∨
      (d = 6 ∧ a = 2 ∧ b = 2) ∨
      (d = 6 ∧ a = 2 ∧ b = 3) := by
    have al : 1 ≤ a := by omega
    have au : a ≤ 2 := by omega
    have bl : 1 ≤ b := by omega
    have bu : b ≤ 4 := by omega
    have dl : 3 ≤ d := by omega
    interval_cases d <;> interval_cases a <;> interval_cases b <;> first | decide | omega
  rcases shapes with
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · exact (span_three n t (by omega) (by omega) eq).elim
  · obtain ⟨bd, dv, e⟩ := case1 n t ht hi eq
    exact h1.1 n t ht hn hi parity bd dv e
  · obtain ⟨bd, dv, e⟩ := case2 n t ht hi eq
    exact h1.2.1 n t ht hn hi parity bd dv e
  · obtain ⟨bd, dv, e⟩ := case3 n t ht hi eq
    exact h1.2.2 n t ht hn hi parity bd dv e
  · exact h2 n t 5 1 1 ht hn hi parity (by decide) hd ha hab hs eq
  · exact h2 n t 5 1 3 ht hn hi parity (by decide) hd ha hab hs eq
  · exact h2 n t 5 2 2 ht hn hi parity (by decide) hd ha hab hs eq
  · exact h3 n t 6 1 1 ht hn hi parity (by decide) hd ha hab hs eq
  · exact h3 n t 6 1 2 ht hn hi parity (by decide) hd ha hab hs eq
  · exact h3 n t 6 1 3 ht hn hi parity (by decide) hd ha hab hs eq
  · exact h4 n t 6 1 4 ht hn hi parity (by decide) hd ha hab hs eq
  · exact h2 n t 6 2 2 ht hn hi parity (by decide) hd ha hab hs eq
  · exact h4 n t 6 2 3 ht hn hi parity (by decide) hd ha hab hs eq

end OMA.R_oeis_a394957_R1_H2_R2_H1_R1
