import OMAStatements.S_mo_181683

-- Credit: @Qwert-ly
-- Source: https://mathoverflow.net/questions/181683

/-!
# A uniform bound for all nearest multiples

Put d = r - s. In a counterexample r ≥ 3d, d ≥ 2 and
d⁴ - 1 = 4kr²s. Take m to be a nearest integer to r/d. Write
r = md + h with 2|h| ≤ d, and put u = |h|. We prove

    m < u,    m² < 8u,    d < 8u²,    d⁹ < 8²³ u¹⁶.

The last estimate is subquadratic in u, with an absolute constant
independent of m. The tangent argument also gives a gap around every
rational p/q with p ≥ 3q and 1 ≤ q³ ≤ d (see rational_gap).

For fixed u, try both signs of h and the indicated m. It suffices to
test the positive e < 4u in one residue class modulo m(m-1). In fact

    e = 4m³(m-1)² k - m(m-1)d + (3m-2)h.

After this substitution the quartic becomes a cubic in d. For each
triple (h,m,e), root_order gives a strictly decreasing ratio on d ≥ 2u.
Hence a binary search with integer comparisons has at most one root
to check. The full congruence recovers the original divisibility from
the cubic (recover). The two open steps exclude these roots for the
positive and negative remainders respectively. Neither step is settled here.

For the power bound put Y = e². A quadratic form G in d,h,k makes
W = A G - B Y vanish to fifth order in h if 4k is replaced by d⁴/(r²s),
where A = m(6m²-8m+3)² and B = 4m⁴+16m³-40m²+24m-5.
The lower terms of quadratic_certificate account for the subtracted 1.
When m⁵d ≤ u⁵, we get 1 ≤ |W| and d³|W| < 3200m³u⁵. Applying Euclidean
division to the polynomials A and B gives five integral combinations
and the product bound m⁴ ≤ 4096²|W|Y. Together these yield the exponent
16/9. In the other range the tangent bounds already suffice.

The m = 3 tangent is due to @AndrewG179 (R2). See @The-Little-Bee's
PR #243512 for fixed-centre auxiliary forms and the square-modulus test
credited there to @flash631. This argument varies the centre and uses
both signs, a second congruence and polynomial Euclidean division.
-/

namespace OMA.R_mo_181683_R3

/-- Above the nearest integer. The positive parameter u is the distance
from r to the nearest multiple of d. Here h = u. -/
def H1 : Prop := ∀ u m e : ℤ, 3 ≤ m → m < u → m^2 < 8*u →
    1 ≤ e → e < 4*u → m*(m-1) ∣ (3*m-2)*u-e →
    ∀ d : ℤ, 72 < d → 2*u ≤ d → 5*m^3 < 3*d →
    d*e < 8*u^2 → d^9 < 8^23*u^16 →
    4*m^3*(m-1)^2 ∣ e+m*(m-1)*d-(3*m-2)*u →
    let r := m*d+u
    let s := (m-1)*d+u
    r^2 ∣ u^4-m^4-4*r*u^3 → s ∣ u^4-(m-1)^4 →
    e*(r^2*s) ≠ u^2*((3*m-2)*r^2+(m-1)^2*d*(2*r+m*d))-m^3*(m-1)^2

/-- Below the nearest integer. The positive parameter u is the distance
from r to the nearest multiple of d. Here h = -u. -/
def H2 : Prop := ∀ u m e : ℤ, 4 ≤ m → m < u → m^2 < 8*u →
    1 ≤ e → e < 4*u → m*(m-1) ∣ (3*m-2)*(-u)-e →
    ∀ d : ℤ, 72 < d → 2*u ≤ d → 5*m^3 < 3*d →
    d*e < 8*u^2 → d^9 < 8^23*u^16 →
    4*m^3*(m-1)^2 ∣ e+m*(m-1)*d-(3*m-2)*(-u) →
    let r := m*d+(-u)
    let s := (m-1)*d+(-u)
    r^2 ∣ u^4-m^4-4*r*(-u)^3 → s ∣ u^4-(m-1)^4 →
    e*(r^2*s) ≠ u^2*((3*m-2)*r^2+(m-1)^2*d*(2*r+m*d))-m^3*(m-1)^2

/-- A possible exception gives an integral point above the interval r/d ≥ 3. -/
theorem cone_data {r s d k : ℤ} (hs : 2*d ≤ s) (hd : 2 ≤ d) (hr : r = s+d)
    (eq : d^4-1 = 4*r^2*s*k) :
    1 ≤ k ∧ 72 < d ∧ 8*r^3 < 3*d^4 := by
  have hd0 : 0 < d := by omega
  have hs0 : 0 < s := by omega
  have hr0 : 0 < r := by omega
  have hp : 0 < 4*r^2*s*k := by
    rw [← eq]
    have := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2) hd 4
    linarith only [this]
  have hk : 1 ≤ k := by
    have : 0 < k := pos_of_mul_pos_right hp (by positivity)
    omega
  have hmin : 4 * (3*d)^2 * (2*d) * 1 ≤ 4*r^2*s*k := by
    have : 3*d ≤ r := by omega
    gcongr
  have hvol : 8*r^2*r*1 ≤ 8*r^2*r*k := by gcongr
  have hh : 2*r ≤ 3*s := by omega
  have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*r^2*k by positivity)
  refine ⟨hk, ?_, by linarith only [hvol, hmul, eq]⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ d^3 by positivity)
  linarith only [hmin, eq]

/-- Use the nearer of the two adjacent multiples, keeping a signed remainder. -/
theorem nearest {r d : ℤ} (hd : 0 < d) (hr : 3*d ≤ r) :
    ∃ m h : ℤ, 3 ≤ m ∧ r = m*d+h ∧ 2*|h| ≤ d := by
  have hrem := Int.emod_lt_of_pos r hd
  have hlo := Int.emod_nonneg r hd.ne'
  have he : r = r / d * d + r % d := (Int.ediv_mul_add_emod r d).symm
  have hm : 3 ≤ r / d := by
    by_contra! h
    have t := mul_le_mul_of_nonneg_right (show r / d ≤ 2 by omega) hd.le
    omega
  by_cases hh : 2 * (r % d) ≤ d
  · exact ⟨r / d, r % d, hm, he, by rw [abs_of_nonneg hlo]; omega⟩
  · refine ⟨r / d + 1, r % d - d, by omega, ?_, ?_⟩
    · rw [add_mul, one_mul]
      omega
    · rw [abs_of_neg (by omega : r % d - d < 0)]
      omega

/-- The height of a rational centre within half a step. -/
theorem height {r d p q h : ℤ}
    (hd : 0 < d) (hr : 3*d ≤ r) (hr3 : 8*r^3 < 3*d^4)
    (hq : 1 ≤ q) (hp : 3*q ≤ p) (hh : 2*|h| ≤ d) (rel : q*r = p*d+h) :
    5*p^3 < 3*q^3*d := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hqd := mul_le_mul_of_nonneg_right hq hd.le
  have hqr := mul_le_mul_of_nonneg_left hr hq0.le
  have hf : 6*(p*d) ≤ 7*(q*r) := by
    have := neg_le_abs h
    linarith only [this, hqd, hqr, rel, hh]
  have hc := pow_le_pow_left₀ (by positivity) hf 3
  have hm := mul_lt_mul_of_pos_left hr3 (show 0 < q^3 by positivity)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ d^3 by positivity)
  linarith only [hc, hm, show 0 < q^3*d^4 by positivity]

/-- The cleared tangent remainder, with the constant term kept. -/
theorem tangent_identity {r s d k p q h : ℤ}
    (hr : r = s+d) (eq : d^4-1 = 4*r^2*s*k) (rel : q*r = p*d+h) :
    (4*p^3*(p-q)^2*k - q^3*p*(p-q)*d + q^3*(3*p-2*q)*h) * (r^2*s) =
      h^2 * ((p+2*(p-q))*(q*r)^2 + (p-q)^2*d*(2*(q*r)+p*d)) - p^3*(p-q)^2 := by
  have hh : h = q*r-p*d := by linarith only [rel]
  have hs : s = r-d := by omega
  rw [hh, hs]
  rw [hs] at eq
  linear_combination -p^3*(p-q)^2 * eq

/-- A second cancellation, exact over the integers. -/
theorem tangent_congruence (d k p q h : ℤ) :
    p*(p-q) ∣ (3*p-q)*(4*p^3*(p-q)^2*k - q^3*p*(p-q)*d + q^3*(3*p-2*q)*h)
        - 2*q^5*h := by
  refine ⟨(3*p-q)*(4*p^2*(p-q)*k - q^3*d) + 9*q^3*h, ?_⟩
  ring

/-- Replace a negative remainder by its worst possible value. The resulting
cubic has positive slack in the coordinates x = qd and y = q(s-2d). -/
theorem volume_envelope {R S x : ℤ} (hx : 0 < x) (hS : 2*x ≤ S) (hR : R = S+x) :
    (2*(R+2*S)+3*x)*(2*R)^2 + (2*S+x)^2*(6*R+x) < 64*R^2*S := by
  obtain ⟨y, hy, H⟩ : ∃ y : ℤ, 0 ≤ y ∧ S = 2*x+y := ⟨S-2*x, by omega, by omega⟩
  rw [hR, H]
  apply sub_pos.mp
  ring_nf
  positivity

theorem volume_upper {r s d p q h : ℤ}
    (hd : 0 < d) (hs : 2*d ≤ s) (hr : r = s+d)
    (hq : 1 ≤ q) (hp : 3*q ≤ p) (hh : 2*|h| ≤ d) (rel : q*r = p*d+h) :
    d * ((p+2*(p-q))*(q*r)^2 + (p-q)^2*d*(2*(q*r)+p*d)) < 8*q^3*r^2*s := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have ht : 0 < p-q := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hx : 0 < q*d := by positivity
  have hh' : -(q*d) ≤ 2*h := by
    have := neg_le_abs h
    linarith only [this, hh, mul_le_mul_of_nonneg_right hq hd.le]
  have hR : q*r = q*s + q*d := by rw [hr, mul_add]
  have hS : 2*(q*d) ≤ q*s := by linarith only [mul_le_mul_of_nonneg_left hs hq0.le]
  have a : 2*d*(p+2*(p-q)) ≤ 2*(q*r+2*(q*s))+3*(q*d) := by linarith only [rel, hh', hR]
  have b : 2*((p-q)*d) ≤ 2*(q*s)+q*d := by linarith only [rel, hh', hR]
  have c : 2*(2*(q*r)+p*d) ≤ 6*(q*r)+q*d := by linarith only [rel, hh']
  have comp : 2*d*(p+2*(p-q))*(2*(q*r))^2 + (2*((p-q)*d))^2*(2*(2*(q*r)+p*d)) ≤
      (2*(q*r+2*(q*s))+3*(q*d))*(2*(q*r))^2 + (2*(q*s)+q*d)^2*(6*(q*r)+q*d) := by
    gcongr
  linarith only [comp.trans_lt (volume_envelope hx hS hR)]

theorem volume_positive {r d p q h : ℤ} (hd : 8 ≤ d) (hq : 1 ≤ q) (hp : 3*q ≤ p)
    (hh : 2*|h| ≤ d) (hne : h ≠ 0) (rel : q*r = p*d+h)
    (ht : 5*p^3 < 3*q^3*d) (hq3 : q^3 ≤ d) :
    p^3*(p-q)^2 < h^2 * ((p+2*(p-q))*(q*r)^2 + (p-q)^2*d*(2*(q*r)+p*d)) := by
  have hd0 : 0 < d := by omega
  have hp0 : 0 < p := by omega
  have hu : 0 < p-q := by omega
  have hpd : 2*p < d := by
    apply lt_of_pow_lt_pow_left₀ 3 hd0.le
    linarith only [ht, mul_le_mul_of_nonneg_right hq3 hd0.le,
      mul_le_mul_of_nonneg_right hd (sq_nonneg d), sq_nonneg d]
  have hR : p*(p-q) < q*r := by
    have := neg_le_abs h
    linarith only [rel, hh, this,
      mul_lt_mul_of_pos_left hpd hp0, mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) hd0.le,
      mul_pos hp0 (show 0 < q by omega)]
  have hR0 : 0 < q*r := lt_trans (by positivity) hR
  have h1 : (1 : ℤ) ≤ h^2 := by
    have := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) (show 1 ≤ |h| by
      have := abs_pos.mpr hne
      omega) 2
    simpa only [sq_abs, one_pow] using this
  calc
    p^3*(p-q)^2 = 1*(p*(p*(p-q))^2) := by ring
    _ < 1*(p*(q*r)^2) := by gcongr
    _ ≤ h^2*((p+2*(p-q))*(q*r)^2 + (p-q)^2*d*(2*(q*r)+p*d)) := by
      apply mul_le_mul h1 _ (by positivity) (by positivity)
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)

/-- The integer tangent remainder is strictly positive and uniformly small.
The term arising from the 1 in d^4-1 is kept in the positivity estimate. -/
theorem tangent_bounds {r s d k p q h : ℤ}
    (hd : 8 ≤ d) (hs : 2*d ≤ s) (hr : r = s+d) (eq : d^4-1 = 4*r^2*s*k)
    (hq : 1 ≤ q) (hp : 3*q ≤ p) (hh : 2*|h| ≤ d) (hne : h ≠ 0) (rel : q*r = p*d+h)
    (ht : 5*p^3 < 3*q^3*d) (hq3 : q^3 ≤ d) :
    ∃ e : ℤ, 1 ≤ e ∧ d*e < 8*q^3*h^2 ∧ p*(p-q) ∣ (3*p-q)*e - 2*q^5*h ∧
       e = 4*p^3*(p-q)^2*k - q^3*p*(p-q)*d + q^3*(3*p-2*q)*h := by
  have hd0 : 0 < d := by omega
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hp0 : 0 < p := by omega
  have hu : 0 < p-q := by omega
  have den : 0 < r^2*s := by positivity
  have ident := tangent_identity hr eq rel
  refine ⟨_, ?_, ?_, tangent_congruence d k p q h, rfl⟩
  · have hpos := volume_positive hd hq hp hh hne rel ht hq3
    have he := pos_of_mul_pos_left (ident.symm ▸ sub_pos.mpr hpos :
      0 < (4*p^3*(p-q)^2*k - q^3*p*(p-q)*d + q^3*(3*p-2*q)*h)*(r^2*s)) den.le
    omega
  · apply lt_of_mul_lt_mul_right _ den.le
    have up := volume_upper hd0 hs hr hq hp hh rel
    linarith only [mul_le_mul_of_nonneg_left up.le (sq_nonneg h),
      congrArg (fun z : ℤ => d*z) ident, show 0 < d*p^3*(p-q)^2 by positivity]

/-- If the centre were too tall, the congruence would give a nonzero
multiple of p(p-q) strictly between its two nearest nonzero multiples. -/
theorem height_gap {p q d e h : ℤ} (hp : 3*q ≤ p) (hq : 1 ≤ q) (hne : h ≠ 0)
    (ht : 5*p^3 < 3*q^3*d) (he : 1 ≤ e) (he' : d*e < 8*q^3*h^2)
    (hdv : p*(p-q) ∣ (3*p-q)*e - 2*q^5*h) :
    p^2 < 8*q^5*|h| := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have he0 : 0 < e := by omega
  have hu : 0 < |h| := abs_pos.mpr hne
  let Y := q^5 * |h|
  have hy : 0 < Y := by unfold Y; positivity
  have hpow : q^6*h^2 ≤ Y^2 := by
    unfold Y
    rw [mul_pow, sq_abs, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by decide)) (sq_nonneg _)
  have hsmall : 5*p^3*e < 24*Y^2 := by
    linarith only [mul_lt_mul_of_pos_right ht he0,
      mul_lt_mul_of_pos_left he' (show 0 < q^3 by positivity), hpow]
  by_contra! hbig
  have hlarge : 8*Y ≤ p^2 := by unfold Y; linarith only [hbig]
  have hpe : 5*p*e < 3*Y := by
    apply lt_of_mul_lt_mul_right _ hy.le
    linarith only [mul_le_mul_of_nonneg_right hlarge (show 0 ≤ p*e by positivity), hsmall]
  have heq : 0 < (3*p-q)*e := mul_pos (by omega) he0
  have heq' : (3*p-q)*e < 2*Y := by linarith only [hpe, hy, mul_pos hq0 he0]
  have hpt : 4*Y < p*(p-q) := by
    linarith only [hlarge, hy, mul_le_mul_of_nonneg_left hp hp0.le]
  rcases le_total 0 h with hh | hh
  · have hyh : Y = q^5*h := by unfold Y; rw [abs_of_nonneg hh]
    have hz : 0 < 2*q^5*h - (3*p-q)*e := by linarith only [hyh, heq']
    have hv := Int.le_of_dvd hz (by simpa only [neg_sub] using dvd_neg.mpr hdv :
      p*(p-q) ∣ 2*q^5*h - (3*p-q)*e)
    linarith only [hpt, heq, hyh, hv, hy]
  · have hyh : Y = -(q^5*h) := by unfold Y; rw [abs_of_nonpos hh, mul_neg]
    have hz : 0 < (3*p-q)*e - 2*q^5*h := by linarith only [hyh, heq, hy]
    have hv := Int.le_of_dvd hz hdv
    linarith only [hpt, heq', hyh, hv]

/-- An exact rational centre would have denominator divisible by d. -/
theorem no_centre {r s d k p q : ℤ} (hd : 1 < d)
    (hr : r = s+d) (eq : d^4-1 = 4*r^2*s*k) (hq : 1 ≤ q) (hq3 : q^3 ≤ d)
    (rel : q*r = p*d) : False := by
  have hv : d ∣ q := by
    refine ⟨q*d^3-4*r^2*(p-q)*k, ?_⟩
    have h : q*s = (p-q)*d := by rw [show s = r-d by omega, mul_sub, rel, sub_mul]
    linear_combination -q * eq - 4*r^2*k * h
  have hl := Int.le_of_dvd (by omega : 0 < q) hv
  have hc := pow_le_pow_left₀ (by omega) hl 3
  have hh := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) (show 2 ≤ d by omega) 2
  linarith only [hc, hq3, mul_le_mul_of_nonneg_right hh (show 0 ≤ d by omega), hd]

/-- Exclusion around every rational p/q. For an integral centre q = 1,
the numerator bound controls the number of centres for a fixed displacement. -/
theorem rational_gap {r s d k p q h : ℤ} (hd : 2 ≤ d) (hs : 2*d ≤ s) (hr : r = s+d)
    (eq : d^4-1 = 4*r^2*s*k) (hq : 1 ≤ q) (hp : 3*q ≤ p)
    (hh : 2*|h| ≤ d) (rel : q*r = p*d+h) (hq3 : q^3 ≤ d) :
    d < 8*q^3*h^2 ∧ p^2 < 8*q^5*|h| := by
  obtain ⟨_, hd72, hr3⟩ := cone_data hs hd hr eq
  have ht := height (by omega : 0 < d) (by omega) hr3 hq hp hh rel
  have hne : h ≠ 0 := by
    intro h0
    exact no_centre (by omega) hr eq hq hq3 (show q*r = p*d by omega)
  obtain ⟨e, he, he', hv, _⟩ := tangent_bounds (by omega) hs hr eq hq hp hh hne rel ht hq3
  exact ⟨by linarith only [he', mul_le_mul_of_nonneg_left he (show 0 ≤ d by omega)],
    height_gap hp hq hne ht he he' hv⟩

/-- If both input quantities are short, a suitable integral combination
of the two coordinates must be zero. -/
theorem short_combination {A B Y Z W M P Q a b R : ℤ}
    (hA : 12*M ≤ A) (hM : 0 < M) (hY : 1 ≤ Y)
    (hW : W = A*Z - B*Y) (hR : R = a*A + b*B)
    (hP : |R| ≤ 15000*P) (hQ : |b| ≤ 20000*Q)
    (hs : 4096*Y*P < M) (ht : 4096*|W| * Q < M) : a*Y+b*Z = 0 := by
  have hid : A*(a*Y+b*Z) = R*Y+b*W := by rw [hR, hW]; ring
  have hv : |A*(a*Y+b*Z)| < A := by
    rw [hid]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < Y by omega)]
    linarith only [hA, hM, hs, ht,
      mul_le_mul_of_nonneg_right hP (show 0 ≤ Y by omega),
      mul_le_mul_of_nonneg_right hQ (abs_nonneg W)]
  by_contra hn
  have h1 : 1 ≤ |a*Y+b*Z| := by have := abs_pos.mpr hn; omega
  rw [abs_mul, abs_of_pos (show 0 < A by omega)] at hv
  linarith only [hv, mul_le_mul_of_nonneg_left h1 (show 0 ≤ A by omega)]

theorem impossible_pair {a b c f Y Z t : ℤ} (hY : 1 ≤ Y)
    (det : a*f-b*c = t) (ht : t ≠ 0) (h₁ : a*Y+b*Z = 0) (h₂ : c*Y+f*Z = 0) :
    False := by
  have h : t*Y = 0 := by linear_combination f*h₁ - b*h₂ - Y*det
  exact (mul_ne_zero ht (by omega)) h

theorem cut_product {m X Y P Q : ℤ} (h : 4096^2*X*Y < m^4)
    (hY : 1 ≤ Y) (hp : P ≤ 4096*Y) (hq : 0 ≤ Q) (eq : P*Q = m^4) : 4096*X < Q := by
  by_contra! hb
  linarith only [h, eq, mul_le_mul_of_nonneg_right hp hq,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 4096*Y by omega)]

theorem scale_left {P Q m w : ℤ} (h : 4096*w < P) (hq : 0 < Q)
    (eq : P*Q = m^5) : 4096*w*Q < m^5 := by
  rw [← eq]
  exact mul_lt_mul_of_pos_right h hq

theorem step_power {m n X : ℤ} (hm : 3 ≤ m) (hn : 0 < n)
    (h : 4096*X < n) : 4096*X < n*m := by
  linarith only [h, mul_le_mul_of_nonneg_left hm hn.le, hn]

/- Five pairs from the Euclidean algorithm in the variable m. Adjacent
pairs have constant nonzero determinant. If Y times the error were too small,
two consecutive combinations would be integers of absolute value below one. -/
set_option maxHeartbeats 2200000 in
theorem lattice_gap {m Y Z W : ℤ} (hm : 3 ≤ m) (hY : 1 ≤ Y) (hX : 1 ≤ |W|)
    (hW : W = m*(6*m^2-8*m+3)^2*Z - (4*m^4+16*m^3-40*m^2+24*m-5)*Y) :
    m^4 ≤ 4096^2*|W| * Y := by
  have hm0 : 0 < m := by omega
  have hm5 : 0 < m^5 := by positivity
  obtain ⟨t, ht, he⟩ : ∃ t : ℤ, 0 ≤ t ∧ m = t+3 := ⟨m-3, by omega, by omega⟩
  have hA : 12*m^5 ≤ m*(6*m^2-8*m+3)^2 := by
    rw [he]
    apply sub_nonneg.mp
    ring_nf
    positivity
  have c0 (y : 4096*Y < m) (x : 4096*|W| < m^5) :
      (0)*Y + (1)*Z = 0 := by
    refine short_combination (P := m^4) (Q := 1)
      (R := 4*m^4 + 16*m^3 - 40*m^2 + 24*m - 5) hA hm5 hY hW (by ring) ?_ ?_
      (scale_left y (by positivity) (by ring)) (scale_left x (by positivity) (by ring))
    · rw [he, abs_le]
      constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
    · norm_num
  have c1 (y : 4096*Y < m^2) (x : 4096*|W| < m^4) :
      (1)*Y + (60 - 9*m)*Z = 0 := by
    refine short_combination (P := m^3) (Q := m)
      (R := 2*(710*m^3 - 1332*m^2 + 747*m - 150)) hA hm5 hY hW (by ring) ?_ ?_
      (scale_left y (by positivity) (by ring)) (scale_left x (by positivity) (by ring))
    · rw [he, abs_le]
      constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
    · rw [he, abs_le]
      constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  have c2 (y : 4096*Y < m^3) (x : 4096*|W| < m^3) :
      (355*m + 2086)*Y + (-3195*m^2 + 2526*m - 865)*Z = 0 := by
    refine short_combination (P := m^2) (Q := m^2)
      (R := 14266*m^2 - 14616*m + 4325) hA hm5 hY hW (by ring) ?_ ?_
      (scale_left y (by positivity) (by ring)) (scale_left x (by positivity) (by ring))
    · rw [he, abs_le]
      constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
    · rw [he, abs_le]
      constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  have c3 (y : 4096*Y < m^4) (x : 4096*|W| < m^2) :
      (2038*m^2 + 10240*m - 10255)*Y + (-18342*m^3 + 30120*m^2 - 16795*m + 768)*Z = 0 := by
    refine short_combination (P := m) (Q := m^3)
      (R := 128*(79*m - 30)) hA hm5 hY hW (by ring) ?_ ?_
      (scale_left y (by positivity) (by ring)) (scale_left x (by positivity) (by ring))
    · rw [he, abs_le]
      constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
    · rw [he, abs_le]
      constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  have c4 (y : 4096*Y < m^5) (x : 4096*|W| < m) :
      (-1106*m^3 - 4844*m^2 + 9285*m - 2786)*Y + (9954*m^4 - 22764*m^3 + 18425*m^2 - 5322*m - 64)*Z = 0 := by
    refine short_combination (P := 1) (Q := m^4)
      (R := 320) hA hm5 hY hW (by ring) ?_ ?_
      (scale_left y (by positivity) (by ring)) (scale_left x (by positivity) (by ring))
    · norm_num
    · rw [he, abs_le]
      constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  by_contra! small
  have x4 : 4096*|W| < m^4 := cut_product small hY
    (show 1 ≤ 4096*Y by omega) (by positivity) (by ring)
  by_cases y1 : 4096*Y < m
  · have y2 : 4096*Y < m^2 := by
      convert step_power hm (by positivity) y1 using 1; ring
    have x5 : 4096*|W| < m^5 := by
      convert step_power hm (by positivity) x4 using 1; ring
    exact impossible_pair hY (t := -1) (by ring) (by decide)
      (c0 y1 x5) (c1 y2 x4)
  have x3 : 4096*|W| < m^3 := cut_product small hY
    (le_of_not_gt y1) (by positivity) (by ring)
  by_cases y2 : 4096*Y < m^2
  · have y3 : 4096*Y < m^3 := by
      convert step_power hm (by positivity) y2 using 1; ring
    exact impossible_pair hY (t := -126025) (by ring) (by decide)
      (c1 y2 x4) (c2 y3 x3)
  have x2 : 4096*|W| < m^2 := cut_product small hY
    (le_of_not_gt y2) (by positivity) (by ring)
  by_cases y3 : 4096*Y < m^3
  · have y4 : 4096*Y < m^4 := by
      convert step_power hm (by positivity) y3 using 1; ring
    exact impossible_pair hY (t := -7268527) (by ring) (by decide)
      (c2 y3 x3) (c3 y4 x2)
  have x1 : 4096*|W| < m := cut_product small hY
    (le_of_not_gt y3) (by positivity) (by ring)
  have y4 : 4096*Y < m^4 := by
    linarith only [small, mul_le_mul_of_nonneg_right hX (show 0 ≤ Y by omega), hY]
  have y5 : 4096*Y < m^5 := by convert step_power hm (by positivity) y4 using 1; ring
  exact impossible_pair hY (t := 2795968) (by ring) (by decide) (c3 y4 x2) (c4 y5 x1)

/- Choose a second quadratic form G so that W = A G - B e² has
order five in h after replacing 4k by d⁴/D. The two lower-degree
terms below restore the exact numerator d⁴-1. Both signs of h matter. -/
set_option maxHeartbeats 12000000 in
theorem quadratic_certificate {m d h k e : ℤ} (hm : 3 ≤ m) (hu : 1 ≤ |h|)
    (hd : 2*|h| ≤ d) (he : e = 4*m^3*(m-1)^2*k-m*(m-1)*d+(3*m-2)*h)
    (eq : d^4-1 = 4*((m*d+h)^2*((m-1)*d+h))*k) :
    ∃ Z W P J : ℤ,
      W = m*(6*m^2-8*m+3)^2*Z - (4*m^4+16*m^3-40*m^2+24*m-5)*e^2 ∧
      W*((m*d+h)^2*((m-1)*d+h))^2 = 4*(h^5*P+J) ∧
      0 < P ∧ d^3*P < 400*m^3*((m*d+h)^2*((m-1)*d+h))^2 ∧
      0 < J ∧ J < m^5*d*P := by
  let D := (m*d+h)^2*((m-1)*d+h)
  let A := m*(6*m^2-8*m+3)^2
  let B := 4*m^4+16*m^3-40*m^2+24*m-5
  let G (n t : ℤ) :=
    ((23*m^3-30*m^2+11*m)*d^2 - (26*m^2-22*m+4)*d*h + (15*m-4)*h^2)*t^2 -
    2*m^2*((11*m^4-25*m^3+19*m^2-5*m)*d + (23*m^3-48*m^2+37*m-10)*h)*n*t -
    m^5*(m-1)^4*n^2
  let F (n t : ℤ) :=
    A*G n t - B*(m^3*(m-1)^2*n+((3*m-2)*h-m*(m-1)*d)*t)^2
  let P : ℤ := d^3*(336*m^9 - 1456*m^8 + 2880*m^7 - 3336*m^6 + 2460*m^5 - 1188*m^4 + 372*m^3 - 70*m^2 + 6*m) +
    d^2*h*(728*m^8 - 2912*m^7 + 5280*m^6 - 5560*m^5 + 3690*m^4 - 1584*m^3 + 434*m^2 - 70*m + 5) +
    d*h^2*(528*m^7 - 1936*m^6 + 3160*m^5 - 2920*m^4 + 1640*m^3 - 564*m^2 + 112*m - 10) +
    h^3*(126*m^6 - 420*m^5 + 605*m^4 - 470*m^3 + 205*m^2 - 48*m + 5)
  let B₁ : ℤ := m^3*(d^4*(216*m^11 - 1296*m^10 + 3420*m^9 - 5192*m^8 + 4966*m^7 - 3068*m^6 + 1197*m^5 - 270*m^4 + 27*m^3) +
    d^3*h*(1008*m^10 - 5712*m^9 + 14320*m^8 - 20760*m^7 + 19044*m^6 - 11324*m^5 + 4264*m^4 - 930*m^3 + 90*m^2) +
    d^2*h^2*(1848*m^9 - 9856*m^8 + 23320*m^7 - 31960*m^6 + 27746*m^5 - 15624*m^4 + 5572*m^3 - 1150*m^2 + 105*m) +
    d*h^3*(1456*m^8 - 7280*m^7 + 16120*m^6 - 20600*m^5 + 16584*m^4 - 8588*m^3 + 2780*m^2 - 510*m + 40) +
    h^4*(420*m^7 - 1960*m^6 + 4010*m^5 - 4660*m^4 + 3326*m^3 - 1460*m^2 + 365*m - 40))
  let B₀ : ℤ := -m^6*(m - 1)^5*(10*m^3 - 10*m^2 + 5*m - 1)
  refine ⟨G (4*k) 1, A*G (4*k) 1-B*e^2, P, B₁+B₀, rfl, ?_, ?_⟩
  · have hD : 4*D*k = d^4-1 := eq.symm
    change (A*G (4*k) 1-B*e^2)*D^2 = _
    calc
      _ = F (4*D*k) D := by rw [he]; dsimp [F, G]; ring
      _ = 4*(h^5*P+(B₁+B₀)) := by
        rw [hD]
        dsimp [F, G, A, B, D, P, B₁, B₀]
        ring
  · have hpid : 0 < |h| := by omega
    have hcn : B₀ ≤ 0 := by
      obtain ⟨x,hx,hxm⟩ : ∃ x : ℤ, 0 ≤ x ∧ m = x+3 := ⟨m-3, by omega, by omega⟩
      dsimp [B₀]
      rw [hxm]
      apply sub_nonneg.mp
      ring_nf
      positivity
    have hb : |h|^4 * B₀ ≤ B₀ := by
      have h4 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) hu 4
      linarith only [mul_le_mul_of_nonpos_right h4 hcn]
    suffices hj : 0 < P ∧ d^3*P < 400*m^3*D^2 ∧
        0 < B₁ + |h|^4*B₀ ∧ B₁ < m^5*d*P by
      obtain ⟨hp, hupp, hl, hb'⟩ := hj
      exact ⟨hp, hupp, by omega, by omega⟩
    obtain ⟨x, hx, hxm⟩ : ∃ x : ℤ, 0 ≤ x ∧ m = x+3 := ⟨m-3, by omega, by omega⟩
    obtain ⟨y, hy, hyd⟩ : ∃ y : ℤ, 0 ≤ y ∧ d = 2*|h|+y := ⟨d-2*|h|, by omega, by omega⟩
    dsimp [P, B₁, B₀, D]
    rw [hxm, hyd]
    rcases le_total 0 h with hpos | hneg
    · rw [abs_of_nonneg hpos] at hpid ⊢
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply sub_pos.mp <;> ring_nf <;> positivity
    · obtain ⟨u, hu', hhu⟩ : ∃ u : ℤ, 0 < u ∧ h = -u :=
        ⟨-h, by rw [abs_of_nonpos hneg] at hpid; omega, by omega⟩
      rw [hhu, abs_neg, abs_of_pos hu']
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply sub_pos.mp <;> ring_nf <;> positivity

/-- Convert an Archimedean estimate on the certificate into an upper
bound on its absolute value. -/
theorem error_bound {d m h W P J D : ℤ}
    (hd : 0 < d)
    (hsmall : m^5*d ≤ |h|^5) (hw : W*D^2 = 4*(h^5*P+J))
    (hp : 0 < P) (hvol : d^3*P < 400*m^3*D^2)
    (hj : 0 < J) (hb : J < m^5*d*P) :
    1 ≤ |W| ∧ |W| * d^3 < 3200*m^3*|h|^5 := by
  have hs : J < |h|^5*P := hb.trans_le (mul_le_mul_of_nonneg_right hsmall hp.le)
  have ha : |h^5*P| = |h|^5*P := by rw [abs_mul, abs_pow, abs_of_pos hp]
  have hn : W ≠ 0 := by
    intro hzero
    have heq : h^5*P = -J := by rw [hzero, zero_mul] at hw; omega
    rw [heq, abs_neg, abs_of_pos hj] at ha
    omega
  have htri := abs_add_le (h^5*P) J
  rw [ha, abs_of_pos hj] at htri
  have hW := congrArg (fun a : ℤ => |a|) hw
  rw [abs_mul, abs_of_nonneg (sq_nonneg D), abs_mul, abs_of_pos (by decide : (0:ℤ) < 4)] at hW
  have hw' : |W| * D^2 < 8*|h|^5*P := by linarith only [htri, hs, hW]
  refine ⟨by have := abs_pos.mpr hn; omega, ?_⟩
  apply lt_of_mul_lt_mul_right _ (sq_nonneg D)
  linarith only [mul_lt_mul_of_pos_right hw' (show 0 < d^3 by positivity),
    mul_le_mul_of_nonneg_right hvol.le (show 0 ≤ |h|^5 by positivity)]

theorem short_remainder {d m u : ℤ} (hd : 0 < d) (hm : 0 < m) (hu : 0 < u)
    (hdg : d < 8*u^2) (hmg : m^2 < 8*u) (he : u^5 < m^5*d) : d^9 < 8^23*u^16 := by
  have hu7 : u < 8^7 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ u^9 by positivity)
    calc
      u*u^9 = (u^5)^2 := by ring
      _ < (m^5*d)^2 := by gcongr
      _ = (m^2)^5*d^2 := by ring
      _ ≤ (8*u)^5*(8*u^2)^2 := by gcongr
      _ = 8^7*u^9 := by ring
  calc
    d^9 < (8*u^2)^9 := by gcongr
    _ = 8^9*u^16*u^2 := by ring
    _ ≤ 8^9*u^16*(8^7)^2 := by gcongr
    _ = 8^23*u^16 := by ring

theorem power_balance {d m u X Y : ℤ} (hd : 0 < d) (hm : 0 < m) (hu : 0 < u)
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hx' : X*d^3 < 3200*m^3*u^5) (hy' : Y*d^2 < 64*u^4)
    (gap : m^4 ≤ 4096^2*X*Y) : d^9 < 8^23*u^16 := by
  have hx0 : 0 < X := by omega
  have hy0 : 0 < Y := by omega
  have hd3 : d^3 < 3200*m^3*u^5 := by
    linarith only [hx', mul_le_mul_of_nonneg_right hx (show 0 ≤ d^3 by positivity)]
  have hd5 : d^5*m < (4096^2*3200*64)*u^9 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^3 by positivity)
    calc
      d^5*m*m^3 = m^4*d^5 := by ring
      _ ≤ 4096^2*X*Y*d^5 := by gcongr
      _ = 4096^2*(X*d^3)*(Y*d^2) := by ring
      _ < 4096^2*(3200*m^3*u^5)*(64*u^4) := by gcongr
      _ = 4096^2*3200*64*u^9*m^3 := by ring
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ m^3 by positivity)
  calc
    (d^9)^2*m^3 = (d^5*m)^3*d^3 := by ring
    _ < (4096^2*3200*64*u^9)^3*(3200*m^3*u^5) := by gcongr
    _ = (4096^6*3200^4*64^3)*(u^32*m^3) := by ring
    _ ≤ 8^46*(u^32*m^3) := by
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (8^23*u^16)^2*m^3 := by ring

/-- A bound independent of the nearest integer m. The exponent 16/9
comes from combining d³ ≪ m³ |h|⁵ and m d⁵ ≪ |h|⁹. -/
theorem uniform_power {m d h k e : ℤ}
    (hm : 3 ≤ m) (hu : 1 ≤ |h|) (hd : 2*|h| ≤ d)
    (hdg : d < 8*h^2) (hmg : m^2 < 8*|h|)
    (he : e = 4*m^3*(m-1)^2*k-m*(m-1)*d+(3*m-2)*h)
    (he0 : 1 ≤ e) (hede : d*e < 8*h^2)
    (eq : d^4-1 = 4*((m*d+h)^2*((m-1)*d+h))*k) :
    d^9 < 8^23*|h|^16 := by
  have hm0 : 0 < m := by omega
  have hd0 : 0 < d := by omega
  have hu0 : 0 < |h| := by omega
  rw [← sq_abs h] at hdg hede
  rcases lt_or_ge (|h|^5) (m^5*d) with hshort | hlong
  · exact short_remainder hd0 hm0 hu0 hdg hmg hshort
  obtain ⟨Z, W, P, J, hw, hid, hp, hvol, hj, hb⟩ := quadratic_certificate hm hu hd he eq
  obtain ⟨hx, hx'⟩ := error_bound hd0 hlong hid hp hvol hj hb
  have hy : 1 ≤ e^2 := by simpa only [one_pow] using pow_le_pow_left₀ (by decide) he0 2
  have hy' : e^2*d^2 < 64*|h|^4 := by
    have := pow_lt_pow_left₀ hede (by positivity) (by decide : 2 ≠ (0:ℕ))
    linarith only [this]
  exact power_balance hd0 hm0 hu0 hx hy hx' hy' (lattice_gap hm hy hx hw)

/-- The nearest remainder is larger in absolute value than its centre. -/
theorem beyond_centre {r d m h : ℤ} (hd : 72 < d) (hm : 3 ≤ m)
    (rel : r = m*d+h) (hr3 : 8*r^3 < 3*d^4) (hdg : d < 8*h^2) :
    m < |h| := by
  have hd0 : 0 < d := by omega
  have hm0 : 0 < m := by omega
  by_contra! hu
  have hsq := pow_le_pow_left₀ (abs_nonneg h) hu 2
  rw [sq_abs] at hsq
  have hlow : 15*(m*d) ≤ 16*r := by
    have := neg_le_abs h
    linarith only [this, hu, rel, mul_lt_mul_of_pos_left hd hm0, hm0]
  have hc := pow_le_pow_left₀ (by positivity) hlow 3
  have hbig : 2*m^3 < d := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ d^3 by positivity)
    linarith only [hc, hr3, show 0 < d^4 by positivity]
  have hm4 : 4 ≤ m := by
    by_contra! h
    have hp := pow_le_pow_left₀ hm0.le (show m ≤ 3 by omega) 2
    linarith only [hsq, hp, hdg, hd]
  linarith only [mul_le_mul_of_nonneg_right hm4 (sq_nonneg m), hbig, hdg, hsq]

/- Cross-multiplication avoids division. The rational function of x
on the right of the certificate, divided by (mx+h)²((m-1)x+h),
is strictly decreasing on the whole search interval. -/
set_option maxHeartbeats 4500000 in
theorem root_order {m h x y : ℤ} (hm : 3 ≤ m) (hu : m < |h|)
    (hx : 2*|h| ≤ x) (hxy : x < y) :
    let D := fun t : ℤ => (m*t+h)^2*((m-1)*t+h)
    let N := fun t : ℤ =>
      h^2*((3*m-2)*(m*t+h)^2+(m-1)^2*t*(2*(m*t+h)+m*t))-m^3*(m-1)^2
    N y * D x < N x * D y := by
  intro D N
  have hm0 : 0 < m := by omega
  have hu0 : 0 < |h| := by omega
  have ht : 0 < m-1 := by omega
  have hx0 : 0 < x := by omega
  let f := fun t : ℤ => m*(6*m^2-8*m+3)*t^2 + 2*(2*m-1)^2*h*t
  let C := (3*m-2)*h^4-m^3*(m-1)^2
  have hC : 0 ≤ C := by
    apply sub_nonneg.mpr
    rw [← show |h|^4 = h^4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul]]
    calc
      m^3*(m-1)^2 ≤ m^3*m^2 := by gcongr; omega
      _ = m*m^4 := by ring
      _ ≤ (3*m-2)*|h|^4 := by gcongr <;> omega
  have hd : D x < D y := by
    have hneg := neg_le_abs h
    have hx' : 0 < (m-1)*x+h := by
      linarith only [mul_le_mul_of_nonneg_right hm hx0.le, hx, hneg, hx0]
    have hx'' : 0 < m*x+h := by linarith only [hx', hx0]
    dsimp [D]
    gcongr
  have hf : f y * D x < f x * D y := by
    obtain ⟨a, ha, ham⟩ : ∃ a : ℤ, 0 ≤ a ∧ m = a+3 := ⟨m-3, by omega, by omega⟩
    obtain ⟨b, hb, hbx⟩ : ∃ b : ℤ, 0 ≤ b ∧ x = 2*|h|+b := ⟨x-2*|h|, by omega, by omega⟩
    obtain ⟨c, hc, hcy⟩ : ∃ c : ℤ, 0 < c ∧ y = x+c := ⟨y-x, by omega, by omega⟩
    dsimp [f, D]
    rw [ham, hcy, hbx]
    apply sub_pos.mp
    rcases le_total 0 h with hp | hn
    · rw [abs_of_nonneg hp] at hu0 ⊢
      ring_nf
      positivity
    · obtain ⟨u, hu', hhu⟩ : ∃ u : ℤ, 0 < u ∧ h = -u :=
        ⟨-h, by rw [abs_of_nonpos hn] at hu0; omega, by omega⟩
      rw [hhu, abs_neg, abs_of_pos hu']
      ring_nf
      positivity
  have hN (t : ℤ) : N t = h^2*f t+C := by dsimp [N, f, C]; ring
  have hh : 0 < h^2 := by rw [← sq_abs]; positivity
  rw [hN, hN]
  linarith only [mul_lt_mul_of_pos_left hf hh, mul_le_mul_of_nonneg_left hd.le hC]

/-- For fixed m, signed h, and e there is at most one candidate d.
The sign of the cubic compared with zero selects the search direction. -/
theorem root_unique {m h e x y : ℤ} (hm : 3 ≤ m) (hu : m < |h|)
    (hx : 2*|h| ≤ x) (hy : 2*|h| ≤ y) :
    let D := fun t : ℤ => (m*t+h)^2*((m-1)*t+h)
    let N := fun t : ℤ =>
      h^2*((3*m-2)*(m*t+h)^2+(m-1)^2*t*(2*(m*t+h)+m*t))-m^3*(m-1)^2
    e*D x = N x → e*D y = N y → x = y := by
  intro D N ex ey
  have he : N x * D y = N y * D x := by rw [← ex, ← ey]; ring
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact False.elim ((root_order hm hu hx hxy).ne he.symm)
  · exact hxy
  · exact False.elim ((root_order hm hu hy hxy).ne he)

/-- The first divisor test keeps the first-order term modulo r².
For the second test, reduction modulo s suffices. -/
theorem divisor_filters {r s d k m h : ℤ} (hr : r = m*d+h) (hs : s = (m-1)*d+h)
    (eq : d^4-1 = 4*r^2*s*k) :
    r^2 ∣ h^4-m^4-4*r*h^3 ∧ s ∣ h^4-(m-1)^4 := by
  constructor
  · refine ⟨4*m^4*s*k - r^2 + 4*r*h - 6*h^2, ?_⟩
    rw [hr] at eq ⊢
    linear_combination m^4*eq
  · refine ⟨4*(m-1)^4*r^2*k - s^3 + 4*s^2*h - 6*s*h^2 + 4*h^3, ?_⟩
    rw [hs] at eq ⊢
    linear_combination (m-1)^4*eq

/-- The residue and the cubic retain all of the original divisibility. -/
theorem recover {r s d h m e : ℤ} (hm : 3 ≤ m) (hr : r = m*d+h)
    (hs : s = (m-1)*d+h)
    (hv : 4*m^3*(m-1)^2 ∣ e+m*(m-1)*d-(3*m-2)*h)
    (hc : e*(r^2*s) = h^2*((3*m-2)*r^2+(m-1)^2*d*(2*r+m*d))-m^3*(m-1)^2) :
    4*r^2*s ∣ d^4-1 := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  have hp : 0 < m := by omega
  have ht : 0 < m-1 := by omega
  apply mul_left_cancel₀ (show m^3*(m-1)^2 ≠ 0 by positivity)
  rw [hr, hs] at hc ⊢
  linear_combination (m*d+h)^2*((m-1)*d+h)*hk - hc

theorem exclude (above : H1) (below : H2) {r s d k : ℤ}
    (hd : 2 ≤ d) (hs : 2*d ≤ s) (hr : r = s+d) (eq : d^4-1 = 4*r^2*s*k) :
    False := by
  obtain ⟨_, hd72, hr3⟩ := cone_data hs hd hr eq
  have hr1 : 3*d ≤ r := by omega
  obtain ⟨m,h,hm,rel,hh⟩ := nearest (by omega : 0 < d) hr1
  have hin : 1*r = m*d+h := by omega
  have hmq : 3*(1:ℤ) ≤ m := by omega
  have hq : (1:ℤ)^3 ≤ d := by simpa using (show 1 ≤ d by omega)
  have hs' : s = (m-1)*d+h := by linarith only [hr, rel]
  have ht := height (by omega : 0 < d) hr1 hr3 (le_refl 1) hmq hh hin
  obtain ⟨hdg, hmg⟩ := rational_gap hd hs hr eq (le_refl 1) hmq hh hin hq
  simp only [one_pow, mul_one] at hdg hmg
  have hu := beyond_centre hd72 hm rel hr3 hdg
  have hn : h ≠ 0 := abs_pos.mp (by omega)
  obtain ⟨e, he, he', _, heq⟩ :=
    tangent_bounds (by omega) hs hr eq (le_refl 1) hmq hh hn hin ht hq
  have hc := tangent_identity hr eq hin
  rw [← heq] at hc
  simp only [one_pow, one_mul, mul_one] at heq he' ht hc
  have hpow : d^9 < 8^23*|h|^16 := by
    have hid : d^4-1 = 4*((m*d+h)^2*((m-1)*d+h))*k := by
      rw [← rel, ← hs']
      linarith only [eq]
    exact uniform_power hm (by omega) hh hdg hmg heq he he' hid
  have he4 : e < 4*|h| := by
    have hb := mul_le_mul_of_nonneg_right hh (show 0 ≤ e by omega)
    apply lt_of_mul_lt_mul_right _ (abs_nonneg h)
    linarith only [hb, he', sq_abs h]
  have hdv : m*(m-1) ∣ (3*m-2)*h-e := by
    refine ⟨d-4*m^2*(m-1)*k, ?_⟩
    rw [heq]
    ring
  have hcong : 4*m^3*(m-1)^2 ∣ e+m*(m-1)*d-(3*m-2)*h := by
    refine ⟨k, ?_⟩
    rw [heq]
    ring
  have hc' : e*(r^2*s) = h^2*((3*m-2)*r^2+(m-1)^2*d*(2*r+m*d))-m^3*(m-1)^2 := by
    convert hc using 1; ring
  obtain ⟨ha, hb⟩ := divisor_filters rel hs' eq
  rw [rel] at ha hc'
  rw [hs'] at hb hc'
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hm4 : 4 ≤ m := by
      by_contra! hv
      have hm3 : m = 3 := by omega
      rw [hm3] at rel
      omega
    rw [abs_of_neg hneg] at hu hmg he4 hh hpow
    have goal := below (-h) m e hm4 hu hmg he he4
    have h2 : (-h)^2 = h^2 := by ring
    have h4 : (-h)^4 = h^4 := by ring
    simp only [neg_neg, h2, h4] at goal
    exact goal hdv d hd72 hh ht he' hpow hcong ha hb hc'
  · rw [abs_of_pos hpos] at hu hmg he4 hh hpow
    exact above h m e hm hu hmg he he4 hdv d hd72 hh ht he' hpow hcong ha hb hc'

theorem main : H1 → H2 → type_of% @OMA.S_mo_181683.main := by
  intro above below r s hs hsr _ hdiv
  by_cases he : r-s = 1
  · exact Or.inl he
  right
  by_contra hn
  obtain ⟨k, hk⟩ := hdiv
  exact exclude above below (r := r) (s := s) (d := (r:ℤ)-s) (k := k)
    (by omega) (by omega) (by omega) hk

end OMA.R_mo_181683_R3
