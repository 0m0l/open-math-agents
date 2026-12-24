import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
# Counting positive samples of the quintic discriminant

I split the parameter box along phase or coefficient coordinates. Within
each subbox, I enclosed the sines by linear interpolation on the phase
grid and computed an integer lower polynomial for each signed column.
The sign comparisons use exact differences of natural numbers,
with nonnegative polar weights for the Bernstein coefficients.
The square involving the height is bounded by its nearest affine end
when that end has constant sign on the band, and by zero otherwise.
A run of samples is certified by checking the lower polynomial on the
entire band from the first sample to the last. The proof adds the
disjoint runs in every column, then transposes the count to give exactly
the sets of angular indices requested in the statement.

The integer interval library, sine table, Taylor estimates, interpolation
lemmas and sextic Bernstein test come from @bigdegenenergy's two proofs
below (Apache-2.0). I adapted the polynomial bound to allow independent
phase intervals and both signs of the height.
https://github.com/lefttosolve2/open-math-agents/blob/6a78196a58c079667349c41918b52ecdc99492a6/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean
https://github.com/lefttosolve2/open-math-agents/blob/6a78196a58c079667349c41918b52ecdc99492a6/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H4.R1.H3.lean
-/
noncomputable section
open Set MeasureTheory
namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem point_mem (a : ℤ) : (point a).Contains (a:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def realPoint (a : ℤ) : IntRectangle := ⟨.point a,.point 0⟩
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
def normSq (I : IntRectangle) : IntSpan := I.re.square.add I.im.square
def det (I J : IntRectangle) : IntSpan := (I.re.mul J.im).sub (I.im.mul J.re)

theorem realPoint_mem (a : ℤ) : (realPoint a).Contains (a:ℂ) := by
  simpa only [Contains,realPoint,Complex.intCast_re,Complex.intCast_im,Int.cast_zero] using
    And.intro (IntSpan.point_mem a) (IntSpan.point_mem 0)

theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

theorem normSq_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact IntSpan.add_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)

theorem det_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.det J).Contains (z.re*w.im-z.im*w.re) :=
  IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)

end IntRectangle
end EHP.Certificates


noncomputable section

open scoped BigOperators

namespace EHP

/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)

theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)

def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)

/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y|  ≤  1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)|  ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ)  ≠  x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ)  ≤  _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)

theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))

theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))

/-- Rational data enclose a sine value once the polynomial and remainder
bounds have been checked. -/
theorem sin_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  sinTaylor n x) (hb : sinTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.sin x ∈ Set.Icc a b := by
  have H := abs_le.mp ((sinTaylor_error n x).trans he)
  constructor <;> linarith

theorem cos_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  cosTaylor n x) (hb : cosTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.cos x ∈ Set.Icc a b := by
  have H := abs_le.mp ((cosTaylor_error n x).trans he)
  constructor <;> linarith

/-- Evaluation at a rational center also encloses a nearby irrational
argument. The displacement is controlled by the exact Lipschitz constant. -/
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  sinTaylor n y) (hb : sinTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith

theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  cosTaylor n y) (hb : cosTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith

end EHP


namespace EHP.Certificates.QuinticSineGrid

noncomputable def angle (k : ℕ) : ℝ := k*Real.pi/512

/-- Numerator of the degree-eleven Taylor polynomial of sine at 355k/57856,
with common denominator 11! · 57856¹¹. -/
def numerator (k : ℕ) : ℤ :=
  let x : ℤ := 355*k
  let d : ℤ := 57856
  x*(39916800*d^10 - 6652800*x^2*d^8 + 332640*x^4*d^6 -
      7920*x^6*d^4 + 110*x^8*d^2 - x^10)

def denominator : ℤ := 39916800*57856^11

def quarterCheck (a : ℕ → ℤ) (k : ℕ) : Bool :=
  decide (|denominator * a k - 65536*numerator k|  ≤  denominator)

private theorem taylor_numerator (k : ℕ) :
    (denominator:ℝ) * EHP.sinTaylor 12 (355*(k:ℝ)/57856) = (numerator k:ℝ) := by
  simp only [numerator,denominator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow]
  norm_num [EHP.sinTaylor, Finset.sum_range_succ,EHP.trigZeroCoeff,Nat.factorial]
  ring

private theorem quarter_correct (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) (hc : quarterCheck a k=true) :
    |65536 * Real.sin (angle k) - (a k:ℝ)|  ≤  2 := by
  let x := 355*(k:ℝ)/57856
  have hk₀ : (0:ℝ)  ≤  k := Nat.cast_nonneg k
  have hk₁ : (k:ℝ)  ≤  256 := by exact_mod_cast hk
  have hdist : |angle k - x|  ≤  1/1000000 := by
    have hπ : |Real.pi-355/113|  ≤  1/1000000 := by
      rw [abs_le]; constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have hform : angle k - x = ((k:ℝ)/512) * (Real.pi-355/113) := by dsimp [angle,x]; ring
    rw [hform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/512)]
    calc
      _  ≤  (k:ℝ)/512*(1/1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _  ≤  _ := by linarith only [hk₁]
  have hnear := (Real.abs_sin_sub_sin_le (angle k) x).trans hdist
  have hx : |x|  ≤  2 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    dsimp [x]; linarith only [hk₁]
  have hT := EHP.sinTaylor_error 12 x
  have htail : |Real.sin x-EHP.sinTaylor 12 x|  ≤  (1/100000:ℝ) := by
    refine hT.trans ?_
    have hb := pow_le_pow_left₀ (abs_nonneg x) hx 13
    norm_num [Nat.factorial] at hb ⊢
    linarith only [hb]
  have hnum : |denominator*a k - 65536*numerator k|  ≤  denominator := of_decide_eq_true hc
  have hr : |(denominator:ℝ)*(a k:ℝ)-65536*(numerator k:ℝ)|  ≤  (denominator:ℝ) := by
    exact_mod_cast hnum
  rw [←taylor_numerator k] at hr
  change |(denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x)|  ≤  _ at hr
  have hpos : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hfactor : (denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x) =
      (denominator:ℝ)*((a k:ℝ)-65536*EHP.sinTaylor 12 x) := by ring
  rw [hfactor,abs_mul,abs_of_pos hpos] at hr
  have herr : |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr :
      (denominator:ℝ) * |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  (denominator:ℝ)*1) hpos
  rcases abs_le.mp hnear with ⟨ha,hb⟩
  rcases abs_le.mp htail with ⟨hc,hd⟩
  rcases abs_le.mp herr with ⟨he,hf⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

private theorem sin_mod_angle (k : ℕ) :
    Real.sin (angle k)=Real.sin (angle (k%1024)) := by
  have hk : (k : ℝ)=(k%1024 : ℕ)+1024*(k/1024 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 1024).symm
  have he : angle k=angle (k%1024)+((k/1024:ℕ):ℝ)*(2*Real.pi) := by
    unfold angle
    conv_lhs => rw [hk]
    ring
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_correct (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    |65536*Real.sin (angle k)-(sample a k:ℝ)|  ≤  2 := by
  have hQ (j : ℕ) (hj : j ≤ 256) := quarter_correct a j hj
    (List.all_eq_true.mp hv j (List.mem_range.mpr (by omega)))
  let r := k%1024
  have hr : r<1024 := Nat.mod_lt k (by decide)
  rw [sin_mod_angle]
  change |65536*Real.sin (angle r)-((if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
    else if r ≤ 768 then -a (r-512) else -a (1024-r):ℤ):ℝ)| ≤ 2
  split_ifs with h₁ h₂ h₃
  · exact hQ r h₁
  · have H := hQ (512-r) (by omega)
    have he : angle (512-r)=Real.pi-angle r := by
      unfold angle; rw [Nat.cast_sub h₂]; norm_num; ring
    simpa only [he,Real.sin_pi_sub] using H
  · have hn : 512 ≤ r := by omega
    have H := hQ (r-512) (by omega)
    have he : angle r=angle (r-512)+Real.pi := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_add_pi,Int.cast_neg,show
      65536*(-Real.sin (angle (r-512)))- -(a (r-512):ℝ) =
      -(65536*Real.sin (angle (r-512))-(a (r-512):ℝ)) by ring,abs_neg]
    exact H
  · have hn : r ≤ 1024 := hr.le
    have H := hQ (1024-r) (by omega)
    have he : angle r=2*Real.pi-angle (1024-r) := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_two_pi_sub,Int.cast_neg,show
      65536*(-Real.sin (angle (1024-r)))- -(a (1024-r):ℝ) =
      -(65536*Real.sin (angle (1024-r))-(a (1024-r):ℝ)) by ring,abs_neg]
    exact H

def span (a : ℕ → ℤ) (k : ℕ) : IntSpan := ⟨sample a k - 2,sample a k + 2⟩

theorem sin_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a k).Contains (65536*Real.sin (angle k)) := by
  have hh := abs_le.mp (sample_correct a hv k)
  simp only [IntSpan.Contains,span,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [hh.1,hh.2]

theorem cos_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a (k+256)).Contains (65536*Real.cos (angle k)) := by
  have h := sin_mem a hv (k+256)
  rw [show angle (k+256)=angle k+Real.pi/2 by unfold angle; push_cast; ring,Real.sin_add_pi_div_two] at h
  exact h

end EHP.Certificates.QuinticSineGrid

namespace EHP.Certificates.QuinticPaired

structure Band where
  lo : ℕ
  hi : ℕ
  deriving Inhabited
end EHP.Certificates.QuinticPaired
open Set
namespace EHP.Certificates

/-- Integer coefficients of the height polynomial. Its fifth coefficient
vanishes identically. -/
structure HeightSextic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  g : ℤ

namespace HeightSextic

def value {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  p.a + t*(p.b + t*(p.c + t*(p.d + t*(p.e + t^2*p.g))))

def first {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  p.b + t*(2*p.c + t*(3*p.d + t*(4*p.e + 6*t^2*p.g)))

def second {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  2*p.c + t*(6*p.d + t*(12*p.e + 30*t^2*p.g))

def third {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  6*p.d + t*(24*p.e + 120*t^2*p.g)

/-- The seven Bernstein coefficients on [l,u], multiplied by 120. The
last three are evaluated at the right endpoint. -/
structure Controls (R : Type*) where
  b₀ : R
  b₁ : R
  b₂ : R
  b₃ : R
  b₄ : R
  b₅ : R
  b₆ : R

def controls {R : Type*} [Ring R] (p : HeightSextic) (l u : R) : Controls R :=
  let w := u-l
  let L := 120*p.value l
  let U := 120*p.value u
  let dL := w*p.first l
  let dU := w*p.first u
  let sL := w^2*p.second l
  let sU := w^2*p.second u
  ⟨L, L+20*dL, L+40*dL+4*sL, L+60*dL+12*sL+w^3*p.third l,
    U-40*dU+4*sU, U-20*dU, U⟩

def Controls.Positive {R : Type*} [Zero R] [LT R] (B : Controls R) : Prop :=
  0<B.b₀ ∧ 0<B.b₁ ∧ 0<B.b₂ ∧ 0<B.b₃ ∧ 0<B.b₄ ∧ 0<B.b₅ ∧ 0<B.b₆

instance {R : Type*} [Zero R] [LT R] [DecidableLT R] (B : Controls R) : Decidable B.Positive :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def positive (p : HeightSextic) (w : QuinticPaired.Band) : Bool :=
  decide ((p.controls (w.lo:ℤ) w.hi).Positive)

set_option maxHeartbeats 6000000 in
private theorem expansion (p : HeightSextic) (l u x : ℝ) :
    let B := p.controls l u
    120*(u-l)^6*p.value x =
      B.b₀*(u-x)^6 + 6*B.b₁*(u-x)^5*(x-l) + 15*B.b₂*(u-x)^4*(x-l)^2 +
      20*B.b₃*(u-x)^3*(x-l)^3 + 15*B.b₄*(u-x)^2*(x-l)^4 +
      6*B.b₅*(u-x)*(x-l)^5 + B.b₆*(x-l)^6 := by
  dsimp only [controls,value,first,second,third]
  push_cast
  ring

theorem positive_sound {p : HeightSextic} {w : QuinticPaired.Band}
    (hw : w.lo<w.hi) (hc : p.positive w=true) {x : ℝ}
    (hx : x ∈ Icc (w.lo:ℝ) w.hi) : 0 < p.value x := by
  have hz : (p.controls (w.lo:ℤ) w.hi).Positive := of_decide_eq_true hc
  have hr : (p.controls (w.lo:ℝ) w.hi).Positive := by
    dsimp only [Controls.Positive,controls,value,first,second,third] at hz ⊢
    exact_mod_cast hz
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hr
  have hL := sub_nonneg.mpr hx.1
  have hU := sub_nonneg.mpr hx.2
  have hwidth : (w.lo:ℝ)<w.hi := by exact_mod_cast hw
  have H := expansion p (w.lo:ℝ) w.hi x
  dsimp only at H
  have pos : 0 < 120*((w.hi:ℝ)-w.lo)^6*p.value x := by
    rw [H]
    rcases lt_or_ge x (w.hi:ℝ) with h|h
    · have hU' := sub_pos.mpr h
      positivity
    · have hL' := sub_pos.mpr (hwidth.trans_le h)
      positivity
  exact pos_of_mul_pos_right pos (by positivity)


/-- The polar form of the sextic. Every weight on a band of nonnegative
ticks is nonnegative. This lets us compute the seven comparisons with
natural numbers, carrying the positive and negative parts separately. -/
structure Magnitudes where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  g : ℕ

def difference (x y : Magnitudes) : HeightSextic :=
  ⟨(x.a:ℤ)-y.a,(x.b:ℤ)-y.b,(x.c:ℤ)-y.c,(x.d:ℤ)-y.d,(x.e:ℤ)-y.e,(x.g:ℤ)-y.g⟩

def polar (p : Magnitudes) (l u : ℕ) : Controls ℕ :=
  ⟨(Nat.add (Nat.mul p.a 120) (Nat.add (Nat.mul p.b (Nat.mul 120 l)) (Nat.add (Nat.mul p.c (Nat.mul 120 (Nat.mul l l))) (Nat.add (Nat.mul p.d (Nat.mul 120 (Nat.mul l (Nat.mul l l)))) (Nat.add (Nat.mul p.e (Nat.mul 120 (Nat.mul l (Nat.mul l (Nat.mul l l))))) (Nat.mul p.g (Nat.mul 120 (Nat.mul l (Nat.mul l (Nat.mul l (Nat.mul l (Nat.mul l l)))))))))))),
   (Nat.add (Nat.mul p.a 120) (Nat.add (Nat.mul p.b (Nat.add (Nat.mul 100 l) (Nat.mul 20 u))) (Nat.add (Nat.mul p.c (Nat.add (Nat.mul 80 (Nat.mul l l)) (Nat.mul 40 (Nat.mul l u)))) (Nat.add (Nat.mul p.d (Nat.add (Nat.mul 60 (Nat.mul l (Nat.mul l l))) (Nat.mul 60 (Nat.mul (Nat.mul l l) u)))) (Nat.add (Nat.mul p.e (Nat.add (Nat.mul 40 (Nat.mul l (Nat.mul l (Nat.mul l l)))) (Nat.mul 80 (Nat.mul (Nat.mul l (Nat.mul l l)) u)))) (Nat.mul p.g (Nat.mul 120 (Nat.mul (Nat.mul l (Nat.mul l (Nat.mul l (Nat.mul l l)))) u)))))))),
   (Nat.add (Nat.mul p.a 120) (Nat.add (Nat.mul p.b (Nat.add (Nat.mul 80 l) (Nat.mul 40 u))) (Nat.add (Nat.mul p.c (Nat.add (Nat.mul 48 (Nat.mul l l)) (Nat.add (Nat.mul 64 (Nat.mul l u)) (Nat.mul 8 (Nat.mul u u))))) (Nat.add (Nat.mul p.d (Nat.add (Nat.mul 24 (Nat.mul l (Nat.mul l l))) (Nat.add (Nat.mul 72 (Nat.mul (Nat.mul l l) u)) (Nat.mul 24 (Nat.mul l (Nat.mul u u)))))) (Nat.add (Nat.mul p.e (Nat.add (Nat.mul 8 (Nat.mul l (Nat.mul l (Nat.mul l l)))) (Nat.add (Nat.mul 64 (Nat.mul (Nat.mul l (Nat.mul l l)) u)) (Nat.mul 48 (Nat.mul (Nat.mul l l) (Nat.mul u u)))))) (Nat.mul p.g (Nat.mul 120 (Nat.mul (Nat.mul l (Nat.mul l (Nat.mul l l))) (Nat.mul u u))))))))),
   (Nat.add (Nat.mul p.a 120) (Nat.add (Nat.mul p.b (Nat.add (Nat.mul 60 l) (Nat.mul 60 u))) (Nat.add (Nat.mul p.c (Nat.add (Nat.mul 24 (Nat.mul l l)) (Nat.add (Nat.mul 72 (Nat.mul l u)) (Nat.mul 24 (Nat.mul u u))))) (Nat.add (Nat.mul p.d (Nat.add (Nat.mul 6 (Nat.mul l (Nat.mul l l))) (Nat.add (Nat.mul 54 (Nat.mul (Nat.mul l l) u)) (Nat.add (Nat.mul 54 (Nat.mul l (Nat.mul u u))) (Nat.mul 6 (Nat.mul u (Nat.mul u u))))))) (Nat.add (Nat.mul p.e (Nat.add (Nat.mul 24 (Nat.mul (Nat.mul l (Nat.mul l l)) u)) (Nat.add (Nat.mul 72 (Nat.mul (Nat.mul l l) (Nat.mul u u))) (Nat.mul 24 (Nat.mul l (Nat.mul u (Nat.mul u u))))))) (Nat.mul p.g (Nat.mul 120 (Nat.mul (Nat.mul l (Nat.mul l l)) (Nat.mul u (Nat.mul u u)))))))))),
   (Nat.add (Nat.mul p.a 120) (Nat.add (Nat.mul p.b (Nat.add (Nat.mul 40 l) (Nat.mul 80 u))) (Nat.add (Nat.mul p.c (Nat.add (Nat.mul 8 (Nat.mul l l)) (Nat.add (Nat.mul 64 (Nat.mul l u)) (Nat.mul 48 (Nat.mul u u))))) (Nat.add (Nat.mul p.d (Nat.add (Nat.mul 24 (Nat.mul (Nat.mul l l) u)) (Nat.add (Nat.mul 72 (Nat.mul l (Nat.mul u u))) (Nat.mul 24 (Nat.mul u (Nat.mul u u)))))) (Nat.add (Nat.mul p.e (Nat.add (Nat.mul 48 (Nat.mul (Nat.mul l l) (Nat.mul u u))) (Nat.add (Nat.mul 64 (Nat.mul l (Nat.mul u (Nat.mul u u)))) (Nat.mul 8 (Nat.mul u (Nat.mul u (Nat.mul u u))))))) (Nat.mul p.g (Nat.mul 120 (Nat.mul (Nat.mul l l) (Nat.mul u (Nat.mul u (Nat.mul u u))))))))))),
   (Nat.add (Nat.mul p.a 120) (Nat.add (Nat.mul p.b (Nat.add (Nat.mul 20 l) (Nat.mul 100 u))) (Nat.add (Nat.mul p.c (Nat.add (Nat.mul 40 (Nat.mul l u)) (Nat.mul 80 (Nat.mul u u)))) (Nat.add (Nat.mul p.d (Nat.add (Nat.mul 60 (Nat.mul l (Nat.mul u u))) (Nat.mul 60 (Nat.mul u (Nat.mul u u))))) (Nat.add (Nat.mul p.e (Nat.add (Nat.mul 80 (Nat.mul l (Nat.mul u (Nat.mul u u)))) (Nat.mul 40 (Nat.mul u (Nat.mul u (Nat.mul u u)))))) (Nat.mul p.g (Nat.mul 120 (Nat.mul l (Nat.mul u (Nat.mul u (Nat.mul u (Nat.mul u u)))))))))))),
   (Nat.add (Nat.mul p.a 120) (Nat.add (Nat.mul p.b (Nat.mul 120 u)) (Nat.add (Nat.mul p.c (Nat.mul 120 (Nat.mul u u))) (Nat.add (Nat.mul p.d (Nat.mul 120 (Nat.mul u (Nat.mul u u)))) (Nat.add (Nat.mul p.e (Nat.mul 120 (Nat.mul u (Nat.mul u (Nat.mul u u))))) (Nat.mul p.g (Nat.mul 120 (Nat.mul u (Nat.mul u (Nat.mul u (Nat.mul u (Nat.mul u u))))))))))))⟩

def exceeds (p n : Controls ℕ) : Bool :=
  Nat.ble (Nat.succ n.b₀) p.b₀ &&
  Nat.ble (Nat.succ n.b₁) p.b₁ &&
  Nat.ble (Nat.succ n.b₂) p.b₂ &&
  Nat.ble (Nat.succ n.b₃) p.b₃ &&
  Nat.ble (Nat.succ n.b₄) p.b₄ &&
  Nat.ble (Nat.succ n.b₅) p.b₅ &&
  Nat.ble (Nat.succ n.b₆) p.b₆

private lemma pos_of_ble {p n : ℕ} (h : Nat.ble (Nat.succ n) p = true) :
    0 < (p:ℤ) - n := by
  have h' := Nat.le_of_ble_eq_true h
  omega

set_option maxHeartbeats 3000000 in
private lemma polar_eq_0 (x y : Magnitudes) (l u : ℕ) :
    ((polar x l u).b₀ : ℤ) - (polar y l u).b₀ = ((difference x y).controls (l:ℤ) u).b₀ := by
  dsimp only [polar, difference, controls, value, first, second, third]
  simp only [show ∀ a b : ℕ, Nat.add a b = a+b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a*b from fun _ _ => rfl]
  push_cast
  ring

set_option maxHeartbeats 3000000 in
private lemma polar_eq_1 (x y : Magnitudes) (l u : ℕ) :
    ((polar x l u).b₁ : ℤ) - (polar y l u).b₁ = ((difference x y).controls (l:ℤ) u).b₁ := by
  dsimp only [polar, difference, controls, value, first, second, third]
  simp only [show ∀ a b : ℕ, Nat.add a b = a+b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a*b from fun _ _ => rfl]
  push_cast
  ring

set_option maxHeartbeats 3000000 in
private lemma polar_eq_2 (x y : Magnitudes) (l u : ℕ) :
    ((polar x l u).b₂ : ℤ) - (polar y l u).b₂ = ((difference x y).controls (l:ℤ) u).b₂ := by
  dsimp only [polar, difference, controls, value, first, second, third]
  simp only [show ∀ a b : ℕ, Nat.add a b = a+b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a*b from fun _ _ => rfl]
  push_cast
  ring

set_option maxHeartbeats 3000000 in
private lemma polar_eq_3 (x y : Magnitudes) (l u : ℕ) :
    ((polar x l u).b₃ : ℤ) - (polar y l u).b₃ = ((difference x y).controls (l:ℤ) u).b₃ := by
  dsimp only [polar, difference, controls, value, first, second, third]
  simp only [show ∀ a b : ℕ, Nat.add a b = a+b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a*b from fun _ _ => rfl]
  push_cast
  ring

set_option maxHeartbeats 3000000 in
private lemma polar_eq_4 (x y : Magnitudes) (l u : ℕ) :
    ((polar x l u).b₄ : ℤ) - (polar y l u).b₄ = ((difference x y).controls (l:ℤ) u).b₄ := by
  dsimp only [polar, difference, controls, value, first, second, third]
  simp only [show ∀ a b : ℕ, Nat.add a b = a+b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a*b from fun _ _ => rfl]
  push_cast
  ring

set_option maxHeartbeats 3000000 in
private lemma polar_eq_5 (x y : Magnitudes) (l u : ℕ) :
    ((polar x l u).b₅ : ℤ) - (polar y l u).b₅ = ((difference x y).controls (l:ℤ) u).b₅ := by
  dsimp only [polar, difference, controls, value, first, second, third]
  simp only [show ∀ a b : ℕ, Nat.add a b = a+b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a*b from fun _ _ => rfl]
  push_cast
  ring

set_option maxHeartbeats 3000000 in
private lemma polar_eq_6 (x y : Magnitudes) (l u : ℕ) :
    ((polar x l u).b₆ : ℤ) - (polar y l u).b₆ = ((difference x y).controls (l:ℤ) u).b₆ := by
  dsimp only [polar, difference, controls, value, first, second, third]
  simp only [show ∀ a b : ℕ, Nat.add a b = a+b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.mul a b = a*b from fun _ _ => rfl]
  push_cast
  ring


theorem raw_positive {x y : Magnitudes} {w : QuinticPaired.Band}
    (h : exceeds (polar x w.lo w.hi) (polar y w.lo w.hi) = true) :
    (difference x y).positive w = true := by
  unfold exceeds at h
  simp only [Bool.and_eq_true_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
  apply decide_eq_true
  unfold Controls.Positive
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← polar_eq_0]; exact pos_of_ble h0
  · rw [← polar_eq_1]; exact pos_of_ble h1
  · rw [← polar_eq_2]; exact pos_of_ble h2
  · rw [← polar_eq_3]; exact pos_of_ble h3
  · rw [← polar_eq_4]; exact pos_of_ble h4
  · rw [← polar_eq_5]; exact pos_of_ble h5
  · rw [← polar_eq_6]; exact pos_of_ble h6

end HeightSextic
end EHP.Certificates

namespace EHP.Certificates.QuinticPaired

def packedQuarter : ℕ → ℕ
  | 0 => 0xbc3857d828cc12d508a203ec81c420c8f057f025b00fb40648025b00c9003240000
  | 1 => 0x18330bb6c5aa02bc4151b8a2a84e3a25901201089cc41ca1f560ee3870dc354e1917
  | 2 => 0x246711d348b9444472161904f87f723e331e568ec98733e38171b470d41466f631f1
  | 3 => 0x304197c38bb305c222d55164c4af70563e2a6194d1ca394504d27679354097a04a50
  | 4 => 0x3ba51d794e900731938d89c124ddbe6d7436041aa6cd25a67bd332699370c6d461f7
  | 5 => 0x467522e69149088f543d0a192d09e8839c41212039cff167e2e3e681edc0f41e78ad
  | 6 => 0x5097a7fd93d789d7f4e2126c093384987f4b9e257d929609368490f2434d1f0e8e39
  | 7 => 0x59f3acb216350b08557b0ab8ed5a28abeb55602a65150cca7365302a9349473aa267
  | 8 => 0x6271b0f8985bcc1d860682ff1d7d78bdae5e502ee3d74f8b9685c292dce96c40b504
  | 9 => 0x69fd34c61a466d14d683233de99d1acd9f665732eed958ec9d1646c31f798dc4c5e4
  | 10 => 0x708338119bf06debe6efb374b5b8c2db946d62367c9b23cd8486bb835a55ab72d4db
  | 11 => 0x75f43ad2dd556ea0974b2ba2fdd02ce76b735f3983dcabce4aa71fa38cf1c504e1c5
  | 12 => 0x7a423d02de722f314794a3c84de31ef10978403bfd5ded0eed877233b6c9da38ec83
  | 13 => 0x7d62be9cdf43cf9c77cb73e449f168f8537bf8bde2dee48f6ba7b26bd779eadaf4fa
  | 14 => 0x7f4dbf9c1fc86fe137ef03f6adfae8fd3a7e7f3f2fdf8fcfc3b7dfabeeb1f6c2fb14
  | 15 => 0x7fff3ffedffe8ffec7ff0bff4dff86ffb17fce3fe11fed4ff4e7f97bfc39fdd4fec4
  | 16 => 0xffff
  | _ => 0

def quarter (k : ℕ) : ℤ :=
  (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072 : ℕ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem quarter_valid : (List.range 257).all (QuinticSineGrid.quarterCheck quarter) = true := by
  decide +kernel

end EHP.Certificates.QuinticPaired
namespace EHP

/-- A one-sided second-derivative bound controls the error of linear
interpolation on the entire interval, not only at sampled points. -/
theorem interpolation_lower_bound (f f₁ f₂ : ℝ → ℝ) (a b M t : ℝ)
    (hab : a  ≤  b) (hM : 0  ≤  M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc : ContinuousOn f (Set.Icc a b))
    (h₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, f₂ x  ≤  M) :
    (1 - t) * f a + t * f b - M * (b - a) ^ 2 / 8  ≤ 
      f ((1 - t) * a + t * b) := by
  let g : ℝ → ℝ := fun x => M / 2 * x ^ 2 - f x
  have hgcont : ContinuousOn g (Set.Icc a b) :=
    ((continuous_const.mul (continuous_id.pow 2)).continuousOn).sub hc
  have hg : ConvexOn ℝ (Set.Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hgcont
      (f' := fun x => M * x - f₁ x) (f'' := fun x => M - f₂ x)
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      have hd := (((hasDerivAt_id x).fun_pow 2).const_mul (M / 2)).fun_sub (h₁ x hx')
      have hd' : HasDerivAt g (M * x - f₁ x) x := by
        convert hd using 1 <;> (first | rfl | (simp only [g, id_eq] <;> ring) | ring)
      exact hd'.hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id x).const_mul M).fun_sub (h₂ x hx')).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      exact sub_nonneg.mpr (hbound x hx')
  have hchord := hg.2 (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = (1 : ℝ))
  simp only [smul_eq_mul, g] at hchord
  have herr : 0  ≤  M * (b - a) ^ 2 * (2 * t - 1) ^ 2 :=
    mul_nonneg (mul_nonneg hM (sq_nonneg _)) (sq_nonneg _)
  nlinarith [hchord, herr]

def HasSecondBounds (f : ℝ → ℝ) (A B C : ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ,
    (∀ x, HasDerivAt f (f₁ x) x) ∧ (∀ x, HasDerivAt f₁ (f₂ x) x) ∧
    ∀ x, |f x|  ≤  A ∧ |f₁ x|  ≤  B ∧ |f₂ x|  ≤  C

theorem HasSecondBounds.nonneg {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) : 0  ≤  A ∧ 0  ≤  B ∧ 0  ≤  C := by
  obtain ⟨f₁, f₂, _, _, hb⟩ := hf
  exact ⟨(abs_nonneg _).trans (hb 0).1,
    (abs_nonneg _).trans (hb 0).2.1, (abs_nonneg _).trans (hb 0).2.2⟩

theorem hasSecondBounds_sin_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.sin (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.cos (k * x + b), fun x => -k ^ 2 * Real.sin (k * x + b), ?_, ?_, ?_⟩
  · intro x
    convert (Real.hasDerivAt_sin (k * x + b)).comp x (ha x) using 1 <;>
      (first | rfl | (simp only [Function.comp_def] <;> ring) | ring)
  · intro x
    convert ((Real.hasDerivAt_cos (k * x + b)).comp x (ha x)).const_mul k using 1 <;>
      (first | rfl | (simp only [Function.comp_def, neg_mul] <;> ring) | ring)
  · intro x
    refine ⟨Real.abs_sin_le_one _, ?_, ?_⟩
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (sq_nonneg k)

theorem HasSecondBounds.interpolation {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (a b t : ℝ) (hab : a  ≤  b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * f a + t * f b - C * (b - a) ^ 2 / 8  ≤  f ((1 - t) * a + t * b) := by
  have hC := hf.nonneg.2.2
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact interpolation_lower_bound f f₁ f₂ a b C t hab hC ht
    (continuous_iff_continuousAt.mpr (fun x => (h₁ x).continuousAt)).continuousOn
    (fun x _ => h₁ x) (fun x _ => h₂ x)
    (fun x _ => (le_abs_self _).trans (hb x).2.2)

theorem interval_lower_bound_from_interpolation (f : ℝ → ℝ) (a b E m : ℝ)
    (hab : a  ≤  b) (hE : 0  ≤  E)
    (hinterp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * f a + t * f b - E  ≤  f ((1 - t) * a + t * b))
    (ha : m  ≤  f a) (hb : m  ≤  f b) :
    ∀ x ∈ Set.Icc a b, m - E  ≤  f x := by
  intro x hx
  rcases hab.eq_or_lt with heq | hlt
  · have hxa : x = a := by linarith [hx.1, hx.2]
    rw [hxa]
    linarith
  · let t := (x - a) / (b - a)
    have hw : 0 < b - a := sub_pos.mpr hlt
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hw.le,
        (div_le_one hw).mpr (by linarith [hx.2])⟩
    have heq : (1 - t) * a + t * b = x := by
      dsimp [t]
      field_simp
      ring
    have hh := hinterp t ht
    rw [heq] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]

end EHP
end
end
namespace EHP.Certificates.Pixel
open QuinticPaired QuinticSineGrid Set

/-- Linear interpolation loses at most (b-a)^2/8 in sine.
In the grid units used here this is bounded by 5d^2/16. -/
def loss (l u : ℕ) : ℤ := ((5 * (u-l)^2 + 15) / 16 : ℕ)
def arc (l u : ℕ) : IntSpan :=
  let a := span quarter l
  let b := span quarter u
  ⟨min a.lo b.lo - loss l u, max a.hi b.hi + loss l u⟩

theorem loss_le {l u : ℕ} (h : l ≤ u) :
    65536 * ((angle u - angle l) ^ 2 / 8) ≤ (loss l u : ℝ) := by
  have hd : angle u - angle l = ((u-l:ℕ):ℝ) * Real.pi / 512 := by
    unfold angle
    rw [Nat.cast_sub h]
    ring
  have a : 5*(u-l)^2 ≤ 16*((5*(u-l)^2+15)/16) := by omega
  have b : 5*((u-l:ℕ):ℝ)^2 ≤ 16*(loss l u : ℝ) := by
    unfold loss
    exact_mod_cast a
  have hp : Real.pi ^ 2 ≤ 10 := by
    have hp' := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    norm_num at hp'
    linarith
  rw [hd]
  linarith only [b, mul_le_mul_of_nonneg_left hp (sq_nonneg ((u-l:ℕ):ℝ))]

theorem arc_mem {l u : ℕ} {x : ℝ} (hx : x ∈ Icc (angle l) (angle u)) :
    (arc l u).Contains (65536 * Real.sin x) := by
  have hab := hx.1.trans hx.2
  have h : l ≤ u := by
    have hcast : (l:ℝ) ≤ u := by
      unfold angle at hab
      exact le_of_mul_le_mul_right (by linarith only [hab] : (l:ℝ)*Real.pi ≤ u*Real.pi) Real.pi_pos
    exact_mod_cast hcast
  have L := sin_mem quarter quarter_valid l
  have U := sin_mem quarter quarter_valid u
  have hsin : HasSecondBounds Real.sin 1 1 1 := by
    simpa using hasSecondBounds_sin_affine 1 0
  have hneg : HasSecondBounds (fun t => -Real.sin t) 1 1 1 := by
    simpa using hasSecondBounds_sin_affine (-1) 0
  have lower (f : ℝ → ℝ) (hf : HasSecondBounds f 1 1 1) (m : ℝ)
      (ha : m ≤ 65536 * f (angle l)) (hb : m ≤ 65536 * f (angle u)) :
      m - (loss l u : ℝ) ≤ 65536 * f x := by
    have e := interval_lower_bound_from_interpolation f (angle l) (angle u)
      (1 * (angle u - angle l)^2/8) (m / 65536) hab (by positivity)
      (fun t ht => hf.interpolation _ _ t hab ht)
      (by linarith only [ha]) (by linarith only [hb]) x hx
    linarith only [e,loss_le h]
  let a := span quarter l
  let b := span quarter u
  have low := lower Real.sin hsin (min (a.lo:ℝ) (b.lo:ℝ))
      ((min_le_left ..).trans L.1) ((min_le_right ..).trans U.1)
  have high := lower (fun t => -Real.sin t) hneg (-(max (a.hi:ℝ) (b.hi:ℝ)))
    (by rw [mul_neg]; exact neg_le_neg (L.2.trans (le_max_left ..)))
    (by rw [mul_neg]; exact neg_le_neg (U.2.trans (le_max_right ..)))
  change ((min a.lo b.lo - loss l u:ℤ):ℝ) ≤ _ ∧ _ ≤ ((max a.hi b.hi + loss l u:ℤ):ℝ)
  push_cast
  exact ⟨low, by linarith only [high]⟩

end EHP.Certificates.Pixel
namespace EHP.Certificates.Pixel
open QuinticPaired QuinticSineGrid Set

/-- On a band of heights the two cross terms can be kept in a square.
Choose the endpoint affine form nearest zero if it has a certified sign
throughout the band. Otherwise use just the nonnegativity of a square. -/
def closest (U S : IntSpan) (w : Band) : ℤ × ℤ :=
  if 0 ≤ 512*U.lo + w.lo*S.lo ∧ 0 ≤ 512*U.lo + w.hi*S.lo then (U.lo,S.lo)
  else if 512*U.hi + w.lo*S.hi ≤ 0 ∧ 512*U.hi + w.hi*S.hi ≤ 0 then (U.hi,S.hi)
  else (0,0)

lemma sign_on {u v : ℤ} {w : Band} {h : ℝ} (hw : 512*h ∈ Icc (w.lo:ℝ) w.hi)
    (hl : 0 ≤ 512*u+w.lo*v) (hr : 0 ≤ 512*u+w.hi*v) :
    0 ≤ (u:ℝ)+h*v := by
  have hl' : 0 ≤ 512*(u:ℝ)+w.lo*v := by exact_mod_cast hl
  have hr' : 0 ≤ 512*(u:ℝ)+w.hi*v := by exact_mod_cast hr
  rcases le_total 0 (v:ℝ) with hv|hv
  · linarith only [hl',mul_le_mul_of_nonneg_right hw.1 hv]
  · linarith only [hr',mul_le_mul_of_nonpos_right hw.2 hv]

lemma closest_sq {u s h : ℝ} {U S : IntSpan} {w : Band}
    (hu : U.Contains u) (hs : S.Contains s) (hh : 0 ≤ h)
    (hw : 512*h ∈ Icc (w.lo:ℝ) w.hi) :
    (((closest U S w).1:ℝ) + h*(closest U S w).2)^2 ≤ (u+h*s)^2 := by
  unfold closest
  split
  · rename_i H
    exact pow_le_pow_left₀ (sign_on hw H.1 H.2)
      (add_le_add hu.1 (mul_le_mul_of_nonneg_left hs.1 hh)) 2
  split
  · rename_i _ H
    have z : 0 ≤ ((-U.hi:ℤ):ℝ)+h*(-S.hi:ℤ) :=
      sign_on hw (by rw [mul_neg,mul_neg]; linarith only [H.1])
        (by rw [mul_neg,mul_neg]; linarith only [H.2])
    push_cast at z
    have zi : 0 ≤ -((U.hi:ℝ)+h*S.hi) := by linarith only [z]
    have lt := neg_le_neg (add_le_add hu.2 (mul_le_mul_of_nonneg_left hs.2 hh))
    simpa only [neg_sq] using pow_le_pow_left₀ zi lt 2
  · simpa using sq_nonneg (u+h*s)

/-- J, S and K have scale 65536². The other inputs have scale 65536. -/
def poly (Y X J S K R : IntSpan) (w : Band) : HeightSextic :=
  let M : ℤ := 65536
  let P := closest (R.mul Y) S w
  let a := 27*M^3*P.1^2 + 4*(Y.mul (J.mul J.square)).lo
  let b := 54*M^3*P.1*P.2
  let c := 27*M^3*P.2^2-36*M^3*J.square.hi
  let d := 108*M^5*(R.mul X).lo
  let e := 108*M^5*K.lo
  ⟨a*512^6,b*512^5,c*512^4,d*512^3,e*512^2,-108*M^7⟩

noncomputable def value (y x j s k r h : ℝ) : ℝ :=
  (r*y)^2 + 4/27*y*j^3 + h^2*(s^2-4/3*j^2) + 4*k*h^4 - 4*h^6 +
    r*(2*h*y*s+4*h^3*x)

set_option maxHeartbeats 2500000 in
theorem poly_lower {Y X J S K R : IntSpan} {y x j s k r h : ℝ} {w : Band}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hj : J.Contains (65536^2*j)) (hs : S.Contains (65536^2*s))
    (hk : K.Contains (65536^2*k)) (hr : R.Contains (65536*r)) (hh : 0 ≤ h)
    (hw : 512*h ∈ Icc (w.lo:ℝ) w.hi) :
    (poly Y X J S K R w).value (512*h) ≤
      512^6*(27*65536^7)*value y x j s k r h := by
  have sq := closest_sq (IntSpan.mul_mem hr hy) hs hh hw
  dsimp only [poly, HeightSextic.value,value]
  push_cast
  linarith only [sq, (IntSpan.mul_mem hy (IntSpan.mul_mem hj (IntSpan.square_mem hj))).1,
    mul_le_mul_of_nonneg_right (IntSpan.square_mem hj).2 (sq_nonneg h),
    mul_le_mul_of_nonneg_right (IntSpan.mul_mem hr hx).1 (pow_nonneg hh 3),
    mul_le_mul_of_nonneg_right hk.1 (pow_nonneg hh 4)]

structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  lo : ℕ
  hi : ℕ

def Box.has (B : Box) (α β f : ℝ) : Prop :=
  α ∈ Icc (angle B.a) (angle B.b) ∧ β ∈ Icc (angle B.c) (angle B.d) ∧
  f ∈ Icc (B.lo/65536 : ℝ) (B.hi/65536 : ℝ)

def sextic (B : Box) (i : ℕ) (pos : Bool) (w : Band) : HeightSextic :=
  let n := 2*i + 1
  let F : IntSpan := ⟨B.lo,B.hi⟩
  let R := arc (2*n + B.a + B.c) (2*n + B.b + B.d)
  let Y := arc (5*n + B.a) (5*n + B.b)
  let X := arc (5*n + B.a + 256) (5*n + B.b + 256)
  let J := F.mul (arc (3*n + B.a) (3*n + B.b))
  let S := F.mul (span quarter (2*n))
  let K := F.mul (span quarter (2*n+256))
  poly Y X J S K (bif pos then R else R.neg) w

noncomputable def test (α β f θ h : ℝ) : ℝ :=
  Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
  4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
  2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
  h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
  4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) + 4*h^4*f*Real.cos (2*θ)-4*h^6

theorem times_mem {F I : IntSpan} {f x : ℝ} (hf : F.Contains (65536*f))
    (hx : I.Contains (65536*x)) : (F.mul I).Contains (65536^2*(f*x)) := by
  rw [show (65536:ℝ)^2*(f*x) = (65536*f)*(65536*x) by ring]
  exact IntSpan.mul_mem hf hx

set_option maxHeartbeats 2500000 in
theorem column_bound {B : Box} {α β f : ℝ} (hB : B.has α β f) (i : ℕ) (pos : Bool)
    (h : ℝ) (hh : 0 ≤ h) {w : Band} (hw : 512*h ∈ Icc (w.lo:ℝ) w.hi) :
    (sextic B i pos w).value (512*h) ≤ 512^6*(27*65536^7)*
      test α β f (angle (2*i+1)) (bif pos then h else -h) := by
  let n := 2*i+1
  let θ := angle n
  let F : IntSpan := ⟨B.lo,B.hi⟩
  obtain ⟨ha,hb,hf⟩ := hB
  have hf' : F.Contains (65536*f) := by
    simp only [F,IntSpan.Contains,Int.cast_natCast]
    constructor <;> linarith only [hf.1,hf.2]
  have mul_angle (m : ℕ) : angle (m*n) = m*θ := by
    unfold θ angle
    push_cast
    ring
  have add_angle (m l : ℕ) : angle (m+l) = angle m + angle l := by
    unfold angle; push_cast; ring
  have ht : angle 256 = Real.pi / 2 := by norm_num [angle]; ring
  have H (m : ℕ) : (arc (m*n+B.a) (m*n+B.b)).Contains
      (65536*Real.sin (m*θ+α)) := by
    apply arc_mem
    rw [add_angle, add_angle (m*n) B.b, mul_angle]
    exact ⟨by gcongr; exact ha.1, by gcongr; exact ha.2⟩
  have hY := H 5
  have hJ := times_mem hf' (H 3)
  have hX : (arc (5*n+B.a+256) (5*n+B.b+256)).Contains
      (65536*Real.cos (5*θ+α)) := by
    rw [← Real.sin_add_pi_div_two]
    apply arc_mem
    simp only [add_angle, mul_angle, ht, Nat.cast_ofNat]
    constructor <;> linarith only [ha.1,ha.2]
  have hR : (arc (2*n+B.a+B.c) (2*n+B.b+B.d)).Contains
      (65536*Real.sin (2*θ+α+β)) := by
    apply arc_mem
    simp only [add_angle,mul_angle,Nat.cast_ofNat]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  have hS := times_mem hf' (sin_mem quarter quarter_valid (2*n))
  have hK := times_mem hf' (cos_mem quarter quarter_valid (2*n))
  simp only [mul_angle, Nat.cast_ofNat] at hS hK hY hJ
  cases pos
  · have neg : (arc (2*n+B.a+B.c) (2*n+B.b+B.d)).neg.Contains
        (65536*(-Real.sin (2*θ+α+β))) := by rw [mul_neg]; exact IntSpan.neg_mem hR
    refine (poly_lower hY hX hJ hS hK neg hh hw).trans_eq ?_
    change _ = 512^6*(27*65536^7)*test α β f θ (-h)
    unfold value test
    ring
  · refine (poly_lower hY hX hJ hS hK hR hh hw).trans_eq ?_
    change _ = 512^6*(27*65536^7)*test α β f θ h
    unfold value test
    ring
end EHP.Certificates.Pixel
namespace EHP.Certificates.Pixel
open QuinticPaired QuinticSineGrid Set

noncomputable def height (j : ℕ) : ℝ := (2*(j:ℝ)+1-448)*(1/256)
def good (α β f : ℝ) (i j : ℕ) : Prop := 0 < test α β f (angle (2*i+1)) (height j)
noncomputable instance (α β f : ℝ) (i j : ℕ) : Decidable (good α β f i j) :=
  inferInstanceAs (Decidable (0 < test α β f (angle (2*i+1)) (height j)))

/-- Bands store indices in the height grid, upper endpoint excluded. -/
def ticks (w : Band) (pos : Bool) : Band :=
  bif pos then ⟨4*(w.lo-224)+2, 4*(w.hi-224)-2⟩
  else ⟨4*(224-w.hi)+2, 4*(224-w.lo)-2⟩
/-- Signed values represented as a difference, so that the kernel can do
the interval operations with natural-number primitives. -/
structure Z where
  p : ℕ
  n : ℕ
namespace Z
def val (a : Z) : ℤ := a.p - (a.n:ℤ)
def c (x : ℕ) : Z := ⟨x,0⟩
def neg (x : Z) : Z := ⟨x.n,x.p⟩
def scale (k : ℕ) (x : Z) : Z := ⟨Nat.mul k x.p,Nat.mul k x.n⟩
def add (x y : Z) : Z := ⟨Nat.add x.p y.p,Nat.add x.n y.n⟩
def sub (x y : Z) : Z := add x (neg y)
def mul (x y : Z) : Z :=
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n),
    Nat.add (Nat.mul x.n y.p) (Nat.mul x.p y.n)⟩
def sq (x : Z) : Z := mul x x
def le (x y : Z) : Bool := Nat.ble (Nat.add x.p y.n) (Nat.add y.p x.n)
def low (x y : Z) : Z := bif le x y then x else y
def high (x y : Z) : Z := bif le x y then y else x

@[simp] lemma val_c (x : ℕ) : (c x).val = x := by simp [c,val]
@[simp] lemma val_neg (x : Z) : x.neg.val = -x.val := by simp [neg,val]
@[simp] lemma val_scale (k : ℕ) (x : Z) : (scale k x).val = k*x.val := by
  change ((k*x.p : ℕ):ℤ) - ((k*x.n : ℕ):ℤ) = _
  simp [val,mul_sub]
@[simp] lemma val_add (x y : Z) : (add x y).val = x.val + y.val := by
  change ((x.p+y.p : ℕ):ℤ) - ((x.n+y.n : ℕ):ℤ) = _
  simp only [val, Nat.cast_add]
  ring
@[simp] lemma val_sub (x y : Z) : (sub x y).val = x.val - y.val := by
  simp [sub,sub_eq_add_neg]
@[simp] lemma val_mul (x y : Z) : (mul x y).val = x.val * y.val := by
  change ((x.p*y.p+x.n*y.n : ℕ):ℤ) - ((x.n*y.p+x.p*y.n : ℕ):ℤ) = _
  simp only [val, Nat.cast_mul, Nat.cast_add]
  ring
@[simp] lemma val_sq (x : Z) : (sq x).val = x.val^2 := by simp [sq,pow_two]
@[simp] lemma le_iff (x y : Z) : le x y = true ↔ x.val ≤ y.val := by
  have h : Nat.ble (x.p+y.n) (y.p+x.n) = true ↔ x.p+y.n ≤ y.p+x.n :=
    ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
  change Nat.ble (x.p+y.n) (y.p+x.n) = true ↔ _
  rw [h,val,val]
  omega
@[simp] lemma val_low (x y : Z) : (low x y).val = min x.val y.val := by
  unfold low
  cases h : le x y
  · have h' : ¬ x.val ≤ y.val := by simp [← le_iff,h]
    exact (min_eq_right (le_of_not_ge h')).symm
  · exact (min_eq_left ((le_iff _ _).mp h)).symm
@[simp] lemma val_high (x y : Z) : (high x y).val = max x.val y.val := by
  unfold high
  cases h : le x y
  · have h' : ¬ x.val ≤ y.val := by simp [← le_iff,h]
    exact (max_eq_left (le_of_not_ge h')).symm
  · exact (max_eq_right ((le_iff _ _).mp h)).symm
end Z

structure Bounds where
  l : Z
  h : Z
namespace Bounds
def val (x : Bounds) : IntSpan := ⟨x.l.val,x.h.val⟩
def neg (x : Bounds) : Bounds := ⟨x.h.neg,x.l.neg⟩
def mul (x y : Bounds) : Bounds :=
  let a := x.l.mul y.l
  let b := x.l.mul y.h
  let c := x.h.mul y.l
  let d := x.h.mul y.h
  ⟨(a.low b).low (c.low d),(a.high b).high (c.high d)⟩
def square (x : Bounds) : Bounds :=
  ⟨((Z.c 0).high (x.l.high x.h.neg)).sq,(x.l.neg.high x.h).sq⟩
@[simp] lemma val_neg (x : Bounds) : x.neg.val = x.val.neg := by simp [val,neg,IntSpan.neg]
@[simp] lemma val_mul (x y : Bounds) : (x.mul y).val = x.val.mul y.val := by
  simp [val, mul, IntSpan.mul]
@[simp] lemma val_square (x : Bounds) : x.square.val = x.val.square := by
  simp [val,square,IntSpan.square,IntSpan.absLo,IntSpan.absHi]
end Bounds

def qraw (k : ℕ) : Z :=
  Z.c (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072)

def sraw (k : ℕ) : Z :=
  let r := k%1024
  if r ≤ 256 then qraw r else if r ≤ 512 then qraw (512-r)
  else if r ≤ 768 then (qraw (r-512)).neg else (qraw (1024-r)).neg

def spanRaw (k : ℕ) : Bounds := ⟨(sraw k).sub (Z.c 2),(sraw k).add (Z.c 2)⟩
def arcRaw (l u : ℕ) : Bounds :=
  let a := spanRaw l
  let b := spanRaw u
  let t := Z.c ((5*(u-l)^2+15)/16)
  ⟨(a.l.low b.l).sub t,(a.h.high b.h).add t⟩
@[simp] lemma sraw_val (k : ℕ) : (sraw k).val = sample quarter k := by
  unfold sraw sample
  dsimp only
  split_ifs <;> simp only [qraw,quarter,Z.val_neg,Z.val_c]
@[simp] lemma spanRaw_val (k : ℕ) : (spanRaw k).val = span quarter k := by
  simp [spanRaw,Bounds.val,span]
@[simp] lemma arcRaw_val (l u : ℕ) : (arcRaw l u).val = arc l u := by
  simp [arcRaw, arc, Bounds.val, spanRaw, span, loss]

def nearest (a s : Bounds) (w : Band) : Z × Z :=
  let u := a.l.scale 512
  let v := a.h.scale 512
  let o := Z.c 0
  if (o.le (u.add (s.l.scale w.lo)) && o.le (u.add (s.l.scale w.hi))) then
    (a.l,s.l)
  else if ((v.add (s.h.scale w.lo)).le o && (v.add (s.h.scale w.hi)).le o) then
    (a.h,s.h)
  else (o,o)
lemma nearest_eq (a s : Bounds) (w : Band) :
    ((nearest a s w).1.val,(nearest a s w).2.val) = closest a.val s.val w := by
  simp only [nearest,Bool.and_eq_true_iff,Z.le_iff,Z.val_c,Z.val_scale,Z.val_add,
    closest,Bounds.val,Nat.cast_ofNat,Nat.cast_zero]
  by_cases h : 0 ≤ 512 * a.l.val + w.lo * s.l.val ∧ 0 ≤ 512 * a.l.val + w.hi * s.l.val
  · simp only [if_pos h]
    exact (if_pos h).symm
  · by_cases g : 512 * a.h.val + w.lo * s.h.val ≤ 0 ∧ 512 * a.h.val + w.hi * s.h.val ≤ 0
    · simp only [if_neg h,if_pos g]
      exact ((if_neg h).trans (if_pos g)).symm
    · simp only [if_neg h,if_neg g,Z.val_c,Nat.cast_zero]
      exact ((if_neg h).trans (if_neg g)).symm

structure Coeff where
  a : Z
  b : Z
  c : Z
  d : Z
  e : Z
  g : Z

def Coeff.pos (p : Coeff) : HeightSextic.Magnitudes :=
  ⟨p.a.p,p.b.p,p.c.p,p.d.p,p.e.p,p.g.p⟩
def Coeff.neg (p : Coeff) : HeightSextic.Magnitudes :=
  ⟨p.a.n,p.b.n,p.c.n,p.d.n,p.e.n,p.g.n⟩
def Coeff.val (p : Coeff) : HeightSextic :=
  ⟨p.a.val,p.b.val,p.c.val,p.d.val,p.e.val,p.g.val⟩

def pRaw (Y X J S K R : Bounds) (w : Band) : Coeff :=
  let T := nearest (R.mul Y) S w
  let a := (T.1.sq.scale (27*65536^3)).add ((Y.mul (J.mul J.square)).l.scale 4)
  let b := (T.1.mul T.2).scale (54*65536^3)
  let c := (T.2.sq.scale (27*65536^3)).sub (J.square.h.scale (36*65536^3))
  let d := (R.mul X).l.scale (108*65536^5)
  let e := K.l.scale (108*65536^5)
  ⟨a.scale (512^6),b.scale (512^5),c.scale (512^4),d.scale (512^3),e.scale (512^2),
    (Z.c (108*65536^7)).neg⟩
set_option maxHeartbeats 1200000 in
lemma pRaw_eq (Y X J S K R : Bounds) (w : Band) :
    (pRaw Y X J S K R w).val = poly Y.val X.val J.val S.val K.val R.val w := by
  have h := nearest_eq (R.mul Y) S w
  rw [Bounds.val_mul] at h
  unfold poly
  rw [← h]
  have hlo (I : Bounds) : I.val.lo = I.l.val := rfl
  have hhi (I : Bounds) : I.val.hi = I.h.val := rfl
  simp only [pRaw,Coeff.val,Z.val_neg,Z.val_scale,Z.val_mul,Z.val_add,Z.val_sq,
    Z.val_c,Z.val_sub,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
    ← hlo, ← hhi,Bounds.val_mul,Bounds.val_square]
  congr 1 <;> ring

def raw (B : Box) (i : ℕ) (pos : Bool) (w : Band) : Coeff :=
  let n := 2*i+1
  let F : Bounds := ⟨Z.c B.lo,Z.c B.hi⟩
  let R := arcRaw (2*n+B.a+B.c) (2*n+B.b+B.d)
  let Y := arcRaw (5*n+B.a) (5*n+B.b)
  let X := arcRaw (5*n+B.a+256) (5*n+B.b+256)
  let J := F.mul (arcRaw (3*n+B.a) (3*n+B.b))
  let S := F.mul (spanRaw (2*n))
  let K := F.mul (spanRaw (2*n+256))
  pRaw Y X J S K (bif pos then R else R.neg) w
lemma raw_eq (B : Box) (i : ℕ) (pos : Bool) (w : Band) :
    (raw B i pos w).val = sextic B i pos w := by
  cases pos <;> simp only [raw, sextic, pRaw_eq, Bool.cond_false, Bool.cond_true,
    Bounds.val_neg,Bounds.val_mul,arcRaw_val,spanRaw_val] <;>
    simp [Bounds.val]
def Coeff.test (p : Coeff) (w : Band) : Bool :=
  HeightSextic.exceeds (HeightSextic.polar p.pos w.lo w.hi) (HeightSextic.polar p.neg w.lo w.hi)
theorem raw_sound {B : Box} {i : ℕ} {pos : Bool} {w : Band}
    (h : (raw B i pos w).test w = true) : (sextic B i pos w).positive w = true := by
  rw [← raw_eq]
  generalize raw B i pos w = p at *
  exact HeightSextic.raw_positive (w:=w) (x:=p.pos) (y:=p.neg) h


def valid (B : Box) (i : ℕ) (w : Band) : Bool :=
  decide (w.lo+1 < w.hi ∧ w.hi ≤ 448 ∧ (w.hi ≤ 224 ∨ 224 ≤ w.lo)) &&
    (raw B i (224 ≤ w.lo) (ticks w (224 ≤ w.lo))).test (ticks w (224 ≤ w.lo))

theorem valid_good {B : Box} {i j : ℕ} {w : Band} (h : valid B i w = true)
    {α β f : ℝ} (hB : B.has α β f) (hj : j ∈ Finset.Ico w.lo w.hi) : good α β f i j := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  replace h1 := raw_sound h1
  obtain ⟨hu,hb,hs⟩ := of_decide_eq_true h0
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
  have aux (pos : Bool) (x : ℝ) (hx : 0 ≤ x) (e : (bif pos then x else -x) = height j)
      (hv : (sextic B i pos (ticks w pos)).positive (ticks w pos) = true)
      (ht : (ticks w pos).lo < (ticks w pos).hi)
      (hm : 512*x ∈ Icc ((ticks w pos).lo:ℝ) (ticks w pos).hi) : good α β f i j := by
    have z := (HeightSextic.positive_sound ht hv hm).trans_le (column_bound hB i pos x hx hm)
    rw [e] at z
    exact pos_of_mul_pos_right z (by norm_num)
  rcases hs with hs|hs
  · have neg : ¬ 224 ≤ w.lo := by omega
    simp only [decide_eq_false neg] at h1
    have hh : 0 ≤ -height j := by
      unfold height
      linarith only [show (j:ℝ) ≤ 223 by exact_mod_cast (show j ≤ 223 by omega)]
    refine aux false (-height j) hh (by simp) h1 (by simp [ticks]; omega) ?_
    have hhi : 2 ≤ 4*(224-w.lo) := by omega
    change 512 * -height j ∈ Icc ((↑(4*(224-w.hi)+2:ℕ)):ℝ) ((↑(4*(224-w.lo)-2:ℕ)):ℝ)
    unfold height
    rw [Nat.cast_sub hhi]
    push_cast [Nat.cast_sub hs, Nat.cast_sub (show w.lo ≤ 224 by omega)]
    constructor <;> linarith only [show (w.lo:ℝ) ≤ j by exact_mod_cast hl,
      show (j:ℝ)+1 ≤ w.hi by exact_mod_cast hr]
  · simp only [decide_eq_true hs] at h1
    have hh : 0 ≤ height j := by
      unfold height
      linarith only [show (224:ℝ) ≤ j by exact_mod_cast (hs.trans hl)]
    refine aux true (height j) hh rfl h1 (by simp [ticks]; omega) ?_
    have hhi : 2 ≤ 4*(w.hi-224) := by omega
    change 512 * height j ∈ Icc ((↑(4*(w.lo-224)+2:ℕ)):ℝ) ((↑(4*(w.hi-224)-2:ℕ)):ℝ)
    unfold height
    rw [Nat.cast_sub hhi]
    push_cast [Nat.cast_sub hs, Nat.cast_sub (show 224 ≤ w.hi by omega)]
    constructor <;> linarith only [show (w.lo:ℝ) ≤ j by exact_mod_cast hl,
      show (j:ℝ)+1 ≤ w.hi by exact_mod_cast hr]

def bandsOK (B : Box) (i : ℕ) : List Band → ℕ → Bool
  | [], _ => true
  | w :: ws, m => decide (m ≤ w.lo) && valid B i w && bandsOK B i ws w.hi

def size : List Band → ℕ
  | [] => 0
  | w :: ws => w.hi-w.lo + size ws

theorem sizes {B : Box} (i : ℕ) {α β f : ℝ} (hB : B.has α β f)
    (ws : List Band) (m : ℕ) (h : bandsOK B i ws m = true) :
    size ws ≤ ((Finset.Ico m 448).filter (good α β f i)).card := by
  induction ws generalizing m with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    simp only [bandsOK,Bool.and_eq_true,decide_eq_true_eq] at h
    have hv := h.1.2
    have bound := (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1).2.1
    let L := Finset.Ico w.lo w.hi
    let R := (Finset.Ico w.hi 448).filter (good α β f i)
    have dis : Disjoint L R := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      exact (Finset.mem_Ico.mp hx).2.not_ge (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).1
    have sub : L ∪ R ⊆ (Finset.Ico m 448).filter (good α β f i) := by
      intro j hj
      rcases Finset.mem_union.mp hj with hl|hr
      · obtain ⟨h0,h1⟩ := Finset.mem_Ico.mp hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h.1.1.trans h0,h1.trans_le bound⟩,
          valid_good hv hB hl⟩
      · obtain ⟨hj,goodj⟩ := Finset.mem_filter.mp hr
        obtain ⟨h0,h1⟩ := Finset.mem_Ico.mp hj
        have ha := (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := h.1.1; omega,h1⟩,goodj⟩
    have card : L.card = w.hi-w.lo := Nat.card_Ico _ _
    rw [size,← card]
    exact (Nat.add_le_add_left (ih w.hi h.2) _).trans
      ((Finset.card_union_of_disjoint dis).symm.le.trans (Finset.card_le_card sub))

def blockOK (B : Box) : List (List Band) → ℕ → Bool
  | [], _ => true
  | ws :: rest, i => bandsOK B i ws 0 && blockOK B rest (i+1)

def total : List (List Band) → ℕ
  | [] => 0
  | ws :: rest => size ws + total rest

noncomputable def count (α β f : ℝ) (i : ℕ) : ℕ :=
  ((Finset.range 448).filter (good α β f i)).card

def Segment (B : Box) (i j u : ℕ) : Prop :=
  ∀ α β f, B.has α β f → u ≤ ∑ k ∈ Finset.Ico i j, count α β f k

theorem Segment.checked {B : Box} {i j u : ℕ} (cols : List (List Band))
    (ok : blockOK B cols i = true) (stop : i+cols.length = j) (units : total cols = u) :
    Segment B i j u := by
  subst j u
  intro α β f hB
  induction cols generalizing i with
  | nil => simp [total]
  | cons ws cols ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    have c := sizes i hB ws 0 ha
    rw [Nat.Ico_zero_eq_range] at c
    rw [total,List.length_cons, show i + (cols.length+1) = i+1+cols.length by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show i < i+1+cols.length by omega)]
    exact Nat.add_le_add c (ih hb)

theorem Segment.join {B : Box} {i j k u v : ℕ} (a : Segment B i j u) (b : Segment B j k v)
    (h : i ≤ j) (e : j ≤ k) : Segment B i k (u+v) := by
  intro α β f hf
  rw [← Finset.sum_Ico_consecutive _ h e]
  exact Nat.add_le_add (a _ _ _ hf) (b _ _ _ hf)
end EHP.Certificates.Pixel
namespace EHP.Certificates.Pixel
open Set QuinticPaired QuinticSineGrid

/-- Little-endian nine-bit band endpoints and a four-bit count per column. -/
def readBands : ℕ → ℕ → List Band :=
  Nat.rec (motive := fun _ => ℕ → List Band) (fun _ => [])
    (fun _ more n =>
      ⟨Nat.land n 511, Nat.land (Nat.shiftRight n 9) 511⟩ :: more (Nat.shiftRight n 18))

def readColumns : ℕ → ℕ → List (List Band) :=
  Nat.rec (motive := fun _ => ℕ → List (List Band)) (fun _ => [])
    (fun _ more n =>
      let len := Nat.land n 15
      let tail := Nat.shiftRight n 4
      readBands len tail :: more (Nat.shiftRight tail (Nat.mul len 18)))

def Covered (B : Box) : Prop :=
  ∀ α β f, B.has α β f → 25992 ≤ ∑ i ∈ Finset.range 256, count α β f i

theorem finish {B : Box} {u : ℕ} (h : Segment B 0 256 u) (hu : 25992 ≤ u) : Covered B := by
  intro α β f hf
  rw [Finset.range_eq_Ico]
  exact hu.trans (h _ _ _ hf)

theorem cutA {a b c d e g : ℕ} (m : ℕ)
    (l : Covered ⟨a,m,c,d,e,g⟩) (r : Covered ⟨m,b,c,d,e,g⟩) :
    Covered ⟨a,b,c,d,e,g⟩ := by
  rintro α β f ⟨ha,hb,hf⟩
  rcases le_total α (angle m) with h|h
  · exact l α β f ⟨⟨ha.1,h⟩,hb,hf⟩
  · exact r α β f ⟨⟨h,ha.2⟩,hb,hf⟩

theorem cutB {a b c d e g : ℕ} (m : ℕ)
    (l : Covered ⟨a,b,c,m,e,g⟩) (r : Covered ⟨a,b,m,d,e,g⟩) :
    Covered ⟨a,b,c,d,e,g⟩ := by
  rintro α β f ⟨ha,hb,hf⟩
  rcases le_total β (angle m) with h|h
  · exact l α β f ⟨ha,⟨hb.1,h⟩,hf⟩
  · exact r α β f ⟨ha,⟨h,hb.2⟩,hf⟩

theorem cutF {a b c d e g : ℕ} (m : ℕ)
    (l : Covered ⟨a,b,c,d,e,m⟩) (r : Covered ⟨a,b,c,d,m,g⟩) :
    Covered ⟨a,b,c,d,e,g⟩ := by
  rintro α β f ⟨ha,hb,hf⟩
  rcases le_total f ((m:ℝ)/65536) with h|h
  · exact l α β f ⟨ha,hb,⟨hf.1,h⟩⟩
  · exact r α β f ⟨ha,hb,⟨h,hf.2⟩⟩

theorem transpose {B : Box} (h : Covered B) {α β f : ℝ} (hf : B.has α β f) :
    ∃ s : ℕ → Finset ℕ, (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j, 0 < test α β f ((2*(i:ℝ)+1)*(Real.pi/512)) (height j)) ∧
        25992 ≤ ∑ j ∈ Finset.range 448, (s j).card := by
  let cells (j : ℕ) := (Finset.range 256).filter fun i => good α β f i j
  refine ⟨cells, fun j _ => Finset.filter_subset .., ?_, ?_⟩
  · intro j _ i hi
    have g := (Finset.mem_filter.mp hi).2
    rw [show (2*(i:ℝ)+1)*(Real.pi/512) = angle (2*i+1) by unfold angle; push_cast; ring]
    exact g
  · refine (h α β f hf).trans_eq ?_
    simp only [count,cells,Finset.card_filter]
    exact Finset.sum_comm
end EHP.Certificates.Pixel

namespace EHP.Certificates.Pixel
def b0 : Box := ⟨176,192,256,280,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26887 :=
  Segment.checked (readColumns 256 0x80b81c0b0281381c0a0281b81c0b95ca44e06e070224a08e070210a08e0702c1607f381b81c0ae571ece06e0702b15877381381c0aa551d0e00e0702a1507037fb81c0a7539b4dfae0702994c6b37d381c0a4521a0deee07028d466637a381c0c160a894464478381c0d168b0582a1509895d4e07035da86136a97c5a85e16b9745cae0701709d6e07016c9dee07016c9e8e0701689f0e0701689f8e0701689fee070164a06e070168a0ce070168a14e070168a1ae070168a20e07016ca26e070170a2ce070174a32e070178a38e07017ca3ee070180a42e070184a48e07018ca4ee070190a52e070198a58e0701a0a5ce0701a8a60e0701b0a64e0701b8a68e0701c4a6ce0701cca70e0701d8a72e0701e4a76e0701f0a78e0701fca7ce07020ca7ee070218a82e070228a84e070238a88e070248a8ce070258a8f1389b81c09b3a445228e07027ce93148a381c0a43a54562ae0702a4e95158ab81c0ae3a54562ae0702cce95158ac1e0efa7d381c0b85a4c52290783c0200fa7d381c0be6a4cda6d24923fde2e0703116912492405d6e07032928f2592c0dcee07034928d0471381c0db3a2c0c689011a13f0682f219fb9067ce070378a78e07036ca74e070360a72e070354a6ee07034ca6ae070344a66e070340a64e070338a60e070334a5ce070330a58e07032ca56e070328a52e070328a4ee070324a4ae070324a46e070324a40e070324a3ce070324a38e070328a32e070328a2ee07032ca28e070334a20e070338a1ae070340a12e070348a0ae070354a04e07035c9fae0703689f2e0703789e6e2100000000000000000000073381c0dd277381c0d9279b81c0d527bb81c0d227d381c0ce27eb81c0cb280381c0c8281381c0c5282381c0c2283381c0bf284381c0bd284b81c0ba285b81c0b7286381c0b4286b81c0b1287381c0ae287b81c0ab287b81c0a9288381c0a6288381c0a3288381c0a1288381c09e288381c09c287b81c09a287381c098286b81c096286b81c095285b81c093285381c091284b81c090283b81c08e283381c08d282381c08c281381c08a280381c08927f381c08827db81c08727cb81c08627b381c085279b81c084278381c083276381c082274381c081271b81c08026b9fc5927e1629f458a7c175381c0dc64289447b479b81c0d56528d467b47db81c0c763ab55a944a1e9604e07031d8ead569e9210e07031d8ead569e921ae0702b55a7a389381c0ad569e8e2ee0702b95c7b38db81c0ae571f0e3ee0702bd5e7d391b81c0af579f8e4ee070200a56e070208a5ce07020ca64e070214a6ae07021ca70e070220a76e070228a7ce070230a82e070238a86e070240a8ce070248a90e070254a94e07025ca98e070264a9ce070270aa0e07027caa2e070288aa4e070294aa6e0702a0aa8e0702acaa8e0702b8aaae0702c4aaae0702d0aaae0702dcaaae0702e8aaae0702f4aaae070304aaae070310aa8e07031caa6e070328aa4e070338aa2e070344aa0e070354a9ce070364a9ae070374a96e41a4bc868cfb1a1c0467f0819d43dc6e070370e671872b81c0d8373381c0d6274381c0d4274b81c0d2275381c0d2275b81c0d1275b81c0d1276381c0d1276b81c0d2277381c0d2277381c0d2277b81c0d2277b81c0d1278381c0d1278381c0d0278b81c0cf278b81c0cf278b81c0ce279381c0ce279381c0ce279381c0ce279381c0ce279b81c0ce27ab81c0cd27bb81c0cc27cb81c0cb27db81c0c927f381c0c7280b81c0c5282b81c0c3285381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨176,192,280,304,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26856 :=
  Segment.checked (readColumns 256 0x79b81c0cb27ab81c0c927b381c0c727c381c0c527cb81c0c327d381c0c14f264df4e0702f5628a37db81c0c964ac9648447d381c0c8642c1607f47d381c0c763ab95c7b47cb81c0c6632b1587747c381c0c562aa9547447b381c0c562aa5527147a381c0c46229d4e6e478b81c0d26930d86a6531b15dce070349a2cb65b158ab85c2793c6a774b81c0da689a0da46616926d366426b18c5c6e0701889d2e0701849dce0701809e4e07017c9eae0701789f2e0701789fae070178a00e070178a06e070174a0ee070178a14e070178a1ae070178a20e07017ca26e070180a2ce070180a32e070184a38e070188a3ce070190a42e070194a48e070198a4ce0701a0a52e0701a4a56e0701aca5ce0701b4a60e0701bca64e0701c8a68e0701d0a6ce0701dca70e0701e8a74e0701f4a78e070200a7ce07020ca80e070218a84e070228a88e070234a8ce070244a8ee070254a93148a381c0993a54562ae070278e99168b381c0a23a645a2ce07029ce9b168b381c0ac3a6c5a2ce0702c4e9d178bbedf6e0702dd29b168b3edf6e0702f129b399cc964afd79b81c0c35a64964afe76381c0c94a64964aff73b81c0d14a5c05c4e07036ce97011a53f8690f91a3bac68ce01a2381c0db2a1b81c0d72a1381c0d42a0381c0d129fb81c0cf29eb81c0cd29e381c0cb29d381c0c929cb81c0c729bb81c0c529b381c0c429a381c0c3299381c0c2298b81c0c1297b81c0c0296b81c0bf295b81c0bf294b81c0be293b81c0be292b81c0be291b81c0be290381c0be28eb81c0bf28d381c0c028bb81c0c128a381c0c2288b81c0c3287381c0c5285b81c0c7284381c0c9282b81c0cb280b81c0cd27f381c0d027db81c0d227bb81c0d527a381c0d8278381c0db276381c0de273b8840000000000000000001d0e0703549dae0703409e2e0703309eae0703209f0e0703149f4e0703089fae0702f89fee0702eca00e0702e0a04e0702d4a08e0702c8a0ae0702bca0ce0702b0a0ee0702a4a0ee07029ca0ee070290a0ee070288a0ee070280a0ce070278a0ce070270a0ae070268a08e070260a06e07025ca04e070254a02e07024ca00e0702489fce0702409f8e07023c9f6e0702389f0e0702309ece07022c9e8e0702289e2e0702249dce0702209d6e0702189cee0702149c4e0702109a883164204588801621fc5d4e0703718ca2511f91e6e07035990a3519f51f4e070351a8c8642bd5e7d580b81c0c763ab95c7c483b81c0c763ab95c7b486381c0ae571ece24e0702b95c7b38bb81c0ae571ece38e0702b95c7b390381c0ae571f0e4ae0702bd5e7d394381c07e296381c080298381c081299b81c08329bb81c08429d381c08629eb81c0872a0381c0892a1b81c08b2a3381c08d2a4381c08f2a5381c0912a6b81c0932a7b81c0962a8b81c0982a9381c09b2aa381c09e2aab81c0a12ab381c0a42abb81c0a72ac381c0aa2acb81c0ad2acb81c0b02ad381c0b32ad381c0b62ad381c0b92ad381c0bc2ad381c0bf2ad381c0c32acb81c0c62acb81c0ca2ac381c0cd2abb81c0d12ab381c0d52aab81c0d92aa381c0de2a93a06a0f51a73ec699001a4c11c6e07036ce8d269341dcae070359285269342dd0e07034927b1075381c0d039c459d6e070334e5f1f76b81c0cc377381c0ca277b81c0ca278381c0c9278381c0c9278381c0c9278381c0ca278381c0cb278381c0cc278381c0cd278b81c0ce278b81c0ce278b81c0cf279381c0cf279381c0ce279381c0ce279381c0ce279381c0ce279381c0ce279381c0ce279381c0ce279381c0ce279381c0cf278b81c0cf279381c0cf279381c0cf27a381c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨176,192,304,328,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 26654 :=
  Segment.checked (readColumns 256 0x1dee0703409dce0703449dce0703449dce0703489dce0703489dee0703449e0e0703449e2e0703409e2e0703409e4e070341548c379381c0d059214de4e0703417080378b81c0d15e9f0de0e07034d84c0602f97cb95cac1609e4f1e61dce0703558a75375b81c0d8649ccdcee07037198703679b859e6c16a1a85c069173b81c067275b81c066277b81c065279381c06427b381c06327cb81c06327eb81c063280381c062281b81c062283381c062284b81c062286381c063287b81c063289381c06428ab81c06528c381c06628d381c06728eb81c068290381c069291b81c06a292b81c06c294381c06d295b81c06f296b81c072297b81c074298b81c076299b81c07929ab81c07c29bb81c07f29cb81c08129db81c08529eb81c0882a0381c08b2a1381c08e2a2381c0922a3b81c0962a4c5228e070264e97158ab81c09d3a645a2ce070288e9d178bb81c0a63a7c5e2ee0702ace9f178bb81c0b03a846230fc7e381c0b64a846230fc7e381c0bb4a84ea752592c3e1f04823fdfefc7e3e9ece07030a69efc76b81c0c93a7c9a4cfd73b81c0d14a7bfdc4e07036ce9cff1a6bf0698f61a639c694e070374a92e070364a90e070354a8ee070348a8ce07033ca88e070330a86e070324a84e07031ca82e070314a7ee07030ca7ce070304a78e0702fca76e0702f4a72e0702f0a70e0702e8a6ce0702e4a68e0702e0a66e0702dca62e0702d8a5ee0702d4a5ae0702d4a56e0702d0a50e0702d0a4ce0702d0a46e0702d0a40e0702d4a3ae0702d4a34e0702d8a30e0702dca2ae0702e0a24e0702e4a1ee0702e8a18e0702f0a12e0702f4a0ce0702fca06e070304a00e07030c9fae0703149f2e0703209ece0703289e6e0703349e0e0703409dae0703489d4e07035c9cee0703709c6e010000000000000000000071b81c0d1274b81c0cb276b81c0c6278b81c0c1279b81c0bd27b381c0ba27c381c0b627d381c0b327db81c0b027db81c0ad27e381c0ab27e381c0a827eb81c0a627eb81c0a427e381c0a227e381c0a027e381c09e27db81c09c27d381c09a27cb81c09927bb81c09727b381c09627a381c094279381c093278381c091277381c090275b81c08e274381c08d272381c08b26fa2859c88162a1c58485160a105d2e07037188a45220d1e4e0703598c8237cb81c0cf64a954a9349a01600e07032190b0581fd20ce07032190af579f9216e0702bd5e7e388b81c0af579f4e2ce0702bd5e7d38d381c0af579f4e3ee0702bd5e7d392381c0af579f8e50e0701fca58e070200a60e070204a68e070208a70e07020ca76e070210a7ce070218a84e07021ca88e070224a8ee07022ca94e070234a98e07023ca9ce070244aa2e07024caa6e070258aa8e070260aace07026caaee070274ab2e070280ab4e07028cab6e070298ab8e0702a4ab8e0702b0abae0702bcabce0702c8abce0702d8abce0702e4abce0702f0abce0702fcabce07030cabce070318abce070328abae070338ab8e070348ab6e070358ab4e07036cab2e11ac3c06aef71aabec6a728943f5c6e07036d2a0ff73381c0d43a74a2510275381c0d04a5c11dae070330e910878381c0c93a2c2de4e07031ce83107a381c0c439e455ece07030ce6b1d7bb81c0c137c381c0c027cb81c0c027cb81c0c027cb81c0c027cb81c0c027c381c0c127bb81c0c227bb81c0c327b381c0c527ab81c0c627a381c0c8279b81c0ca279b81c0cb279b81c0cd279381c0ce279381c0ce279381c0ce279381c0ce278b81c0ce278b81c0cf278b81c0cf278381c0d0278381c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨176,192,328,352,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26604 :=
  Segment.checked (readColumns 256 0x1dee0703449dee0703449dce0703489dae0703489dae07034c9d8e0703509d6e0703509d4e0703549d4e0703589d4e0703589d4e07035c9d4e0703609d4e0703615291375381c0d959a24dd2e0703697284374381c0db5fa00dcae070375887c3641e4596761681cc5b471171b81c070274381c06e275b81c06d277b81c06b279381c06a27ab81c06927c381c06927db81c06827f381c068280b81c068282381c068283b81c068285381c068286b81c068288381c069289b81c06a28ab81c06a28c381c06b28db81c06c28f381c06e290381c06f291b81c071293381c072294b81c074295b81c077296b81c079297b81c07c298b81c07e299b81c08129ab81c08429c381c08729d381c08a29eb81c08d29fb81c0902a1381c0942a2381c0972a3c4e26e07026ce93148a381c09f3a5c562ae07028ce99168b381c0a73a6c5a2ce0702b0e9f178bb81c0b13a846230fc7e381c0b64a846230fc7e381c0bb4a8cd269188c3f1f8f87c3d5eaee77381c0c18a8c9a4cfb76b81c0c84a8c9a4cfc74381c0d04a8c9e4efd71381c0db4a8bf86a0fb1a7bd469ce41a7381c0dc2a6b81c0d72a6381c0d32a5b81c0d02a5381c0cd2a4381c0ca2a3b81c0c72a3381c0c42a2b81c0c22a2381c0bf2a1b81c0bd2a0b81c0bb2a0381c0b929f381c0b729eb81c0b629db81c0b429d381c0b329c381c0b129b381c0b029ab81c0af299b81c0ae298b81c0ad297b81c0ac296381c0ac294b81c0ac293b81c0ac292381c0ac290b81c0ac28f381c0ac28e381c0ad28cb81c0ad28b381c0ae289b81c0af288381c0b0286b81c0b1285381c0b2283b81c0b4281b81c0b5280381c0b727eb81c0b827d381c0ba27bb81c0bc279b81c0be278381c0d068300dd8e070349a4c4374381c0d56ab24dc6e070378800000000000000000000000001bcd0172381c0c7274381c0c2275381c0be276b81c0ba277381c0b6278381c0b3278b81c0b0278b81c0ae279381c0ab279381c0a9279381c0a7278b81c0a4278b81c0a3278381c0a1277381c09f276b81c09e275b81c09c274b81c09a273b81c099272381c0972702545ae93163a445828f15f23057c8b174b81c0dc602954a89478b81c0d761a994c8847c381c0d162a994c964b2195fee07032994c562afd7eb359a15a08e07032592b25920d214e0702c56282387b81c0b158a04e28e0702c5628138cb81c0b058200e3ae0702c16080391381c0b158a04e4ce070204a56e070208a5ee07020ca66e070210a6ce070210a74e070214a7ce070218a82e070220a8ae070224a90e070228a96e070230a9ae070238aa0e07023caa4e070244aa8e070250aace070258aaee070264ab2e07026cab4e070278ab8e070284abae070290abce070298abee0702a4ac0e0702b0ac0e0702c0ac2e0702ccac2e0702d8ac4e0702e4ac4e0702f4ac4e070300ac4e070310ac4e07031cac2e07032cac2e07033cac0e07034cac0e070360abee070378abced1aebd46b6f81ad4a652f871b81c0da4ac4a652fa73b81c0d34ab3f1d8e070338ea8fe78b81c0c93a94a2511389c261304823fdece070319e9f178bc2612fb7db81c0c25a645a2cfb7db81c0c04a4c5228fa7d381c0bd4a2c4a24f97cb81c0bb4a0ca25110883e1f0e0702e56792592c3a1ce0702e12691886381c0b7385381c0b6284381c0b5283b81c0b5283381c0b5282b81c0b5281b81c0b6281381c0b7280381c0b827fb81c0ba27eb81c0bc27db81c0be27cb81c0c127bb81c0c427ab81c0c727a381c0ca279381c0cc278b81c0ce278b81c0cf278381c0cf278381c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨176,192,256,280,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 28047 :=
  Segment.checked (readColumns 256 0x82b81c0b158a08e0ce0702b95c7c383381c0ac561dce0ee0702a95473383b81c0a8541bce0ce0702994c6c383381c0a4521a0e0ae07028d4666382381c0a25118ce06e0702814060380b81c09f4f978dfee0702fd7e9e4f1711f8e0702fd7e9d4e9691f2e0702f97c9c4e1611ece0702f97c9b4d9591e2e07033d9ebd5ea6934773b9519d8e070361a053371381a2522689405ac4f171b81c04f274b81c04e277381c04d279381c04d27b381c04d27d381c04d27f381c04d281381c04d282b81c04d284b81c04d286381c04e287b81c04f289381c04f28ab81c05028c381c05128db81c05328f381c054290381c055291b81c057293381c058294381c05a295b81c05c296b81c05e297b81c060298b81c063299b81c06529a381c06829b381c06b29c381c06e29cb81c07129d381c07429e381c07829eb81c07c29fb81c0802a0381c0842a144622e070220e871188b81c08d3a244a24e070244e891289381c0963a2c4a24e07026ce8b3e9f4e2712b95c4a24e070281a8b389c4ae571289381c0a55a2cae5712894160af97cb81c0ab6a2c964b057fb81c0b04a2c9e4f0a7bb81c0b74a2435e4e0702f4e890f77381c0c43a2439d4e070334e890b72381c0d83a2420687031a13f4682f51a03b467ee719eb8c678e019d381c0dd29cb81c0db29bb81c0d929b381c0d829a381c0d6299b81c0d5298b81c0d4297b81c0d3296b81c0d2296381c0d2295381c0d2294381c0d1292b81c0d1291b81c0d2290b81c0d228fb81c0d328e381c0d328d381c0d428b381c0d5289b81c0d7287b81c0d9286381c0db284381c0dd2823805fee317d39c4000000000000001c0de17037840000001cee07036c9d8e0703589e0e07034c9e6e07033c9ece0703309f0e0703249f4e0703189f8e07030c9fce070300a00e0702f4a02e0702e8a06e0702dca08e0702d0a0ae0702c4a0ce0702b8a0ee0702aca0ee0702a0a10e070298a10e07028ca10e070280a10e070278a0ee070270a0ce070268a0ce070260a0ae07025ca08e070254a06e07024ca04e070248a00e0702409fee07023c9fae0702349f6e0702309f2e07022c9eee0702289eae0702249e6e0702209e0e07021c9dae0702189d4e0702149cce0702109c4e0702109b68316820858e82160a0457c81176b81c0da5ea00df0e0703557ea050201200e07033986a251201210e07032190b0582613080587381c0c8642c160984c201628e0702c562994ca351a8158cb81c0b158a65328d46a0563ce0702c56282391b81c0b158a08e4ee0702c96483396381c0b259210e60e0702cd668539a381c0b45a21ce6ee070220a76e070228a7ce070230a82e070234a8ae07023ca90e070244a94e07024ca9ae070254aa0e070258aa4e070260aa8e070268aace070274ab0e07027cab4e070288ab6e070294ab8e0702a0abae0702acabce0702b8abee0702c4ac0e0702d0ac0e0702dcac0e0702e8ac2e0702f4ac2e070300ac0e070310ac0e07031cac0e070328abee070338abee070344abce070354abae070364ab6e070374ab4e21ac3a46aef11aabe46a4ff1a841c6990e72381c0da3a4455d0e070350e871c75b81c0d139dc99dae070338ddee0703309e2e07032c9e6e0703249e8e0703249ece0703209eee07031c9f0e07031c9f2e07031c9f6e07034da6c637e381c0d369b14df8e0703109fae07030c9fce0703089fee070304a00e070300a00e0702fca02e0702f8a02e0702f8a04e0702f8a06e0702f8a08e0702f8a0ce0702f8a0ee0702f8a10e0702f8a14e0702f8a1ae0702f4a20e0702f0a651f8db81c0bb3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨176,192,280,304,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 28064 :=
  Segment.checked (readColumns 256 0x7eb81c0bf27eb81c0bf27eb81c0be27eb81c0be4ea08dfce0702f54c7b37f381c0bb569d8dfce0703158ab75baa5527257f381c0c46229d4e6e47eb81c0c361a994c6b47eb81c0c261291486847e381c0c26128d466547d381c0c160a89446347c381c0c060281406047b381c0d068301809f4f9795e6e07033996c562af97cb058251285c777b81c0d565a4d265a475381c0da66964dc4e06724d26573679585aa5417014c5cee07014c9d8e0701489e0e0701449e8e0701449f0e0701449f6e0701409fee070140a04e070140a0ae070144a12e070144a18e070144a1ee070148a24e07014ca2ae070150a30e070154a34e070158a3ae07015ca40e070164a46e070168a4ae070170a50e070178a54e070180a5ae070188a5ee070190a62e07019ca66e0701a4a68e0701b0a6ce0701bca70e0701c8a74e0701d4a78e0701e0a7ce0701f0a80e0701fca84e07020ca891289381c0873a2c4a24e07022ce8d1389b81c0903a3c4e26e070250e91148a381c0993a445228e070278e91148a381c0a43a4cba5d148a3e9f4e0702a56932e97452290783be9f4e0702bda932693411f2e0702d52932894421e6e0702f12930b77381c0c43a4c2dd4e070330e930872381c0d83a4c14693001a43e868ef11a33a068ae21a2381c0de2a1b81c0db2a1381c0d82a0b81c0d629fb81c0d429f381c0d229eb81c0d029db81c0ce29d381c0cd29c381c0cb29bb81c0ca29ab81c0c9299b81c0c8299381c0c7298381c0c7297381c0c6296381c0c6295381c0c6294381c0c6293381c0c6291b81c0c6290381c0c728eb81c0c728d381c0c828bb81c0ca28a381c0cb288b81c0cc287381c0ce285b81c0cf284381c0d1282381c0d3280b81c0d527f381c0d727d381c0d927bb81c0dc279b81c0de277b805d6e410000000000000000000006f3605cce0703409d4e0703309dce07031c9e2e0703109e6e0703009eae0702f49eee0702e49f2e0702d89f4e0702cc9f8e0702c09fae0702b49fae0702a89fce07029c9fce0702949fce07028c9fce0702849fae0702789fae0702709f8e07026c9f6e0702649f6e07025c9f2e0702549f0e0702509eee0702489eae0702449e6e0702409e2e0702389dee0702349dae0702309d4e07022c9cee0702289c8e0702249c08816ca1c59c86162a145808415ea105dae070369768437c381c0d55e20ce00e07033d82a25120d20ee07032592c4622f97cb25926d3683786b81c0c964ac5629a4d209626e07032592b158a69348e47209a32e0702c5628238f381c0b158a08e46e0702c56281394381c0b158a08e5ae0702c56282398b81c0b25920ce6ae070214a72e070218a78e070220a80e070224a86e07022ca8ce070230a92e070238a98e07023ca9ee070244aa4e07024caa8e070254aace07025cab2e070264ab6e070270ab8e070278abce070284abee070290ac0e070298ac2e0702a4ac4e0702b0ac6e0702bcac8e0702c8ac8e0702d8acae0702e4acae0702f0acae0702fcacae070308acae070318acae070324ac8e070334ac8e070340ac6e070350ac4e070360ac2e070374ac0e31afbac6baf41adbec6b3021abc1dc8e070364ea90c74381c0d23a8c45d6e070338e9b1577381c0cb3a4c69e0e070320e891f79381c0c639ec9de8e070310deae07030c9eee0703089f0e0703049f4e0703049f6e0703009f8e0703009fae0703009fce0703049fee0703049fee070304a00e070304a02e070341a0c0380b81c0c0281381c0bf281381c0bf281381c0be281381c0be281381c0be281381c0be280b81c0bf280b81c0c0280381c0c1280381c0c2280381c0c3280381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨176,192,256,280,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26713 :=
  Segment.checked (readColumns 256 0x83381c0ab4d1fce0ce0702b15877383b81c0a9549c8e0ee07029d4e6d383381c0a5529a4e0ce07028d4666383381c0a25118ce0ae0702814060382381c0c06027d3e5d481b81c0bf5fa753a5a480b81c0be5f271385847fb81c0be5f26d365647e381c0bd5ea69345447d381c0cf67af57a994c9495ece0703399cc562af178984c1419e4e07034d948c461391d8e070365984d3713819a8c4612cd9c4a16a1245c048173b81c048276381c047278b81c04727ab81c04727cb81c04627e381c046280381c047281b81c047283b81c047285381c048286b81c048288381c049289b81c04a28b381c04b28cb81c04d28db81c04e28f381c050290381c051291b81c053292b81c055293b81c057294b81c059295b81c05b296b81c05e297381c060297b81c063298b81c066299381c069299b81c06c29a381c07029ab81c07429b381c07829bb81c07c29cc3218e070200e750d86b81c08439dc361ae070224e770d86b81c08e39d4361ae07024ce750d86b81c09839ccbe5f2592c4a16e070275673289446206e0702892731e7f381c0a839cc85f4e0702b8e75227b381c0b539d485e4e0702ece771f77b81c0c339dc6dd6e070330e791772b81c0d839e4486790c19e41c6770119d3e4672f319bbb866cea19ab9c668e4199388662e019838065ce070378a5ae070374a56e070370a52e070370a4ee07036ca4ce07036ca48e07036ca44e07036ca40e07036ca3ae07036ca36e070370a32e070370a2ce070374a26e070378a20e0186388610e418239c5feea17cbbc40000000000000001c0dd17037840000000001cce07035c9d4e07034c9dae07033c9dee07032c9e4e0703209e8e0703149eae0703089eee0702fc9f0e0702f09f4e0702e49f6e0702d89f8e0702cc9fae0702c09fce0702b89fce0702ac9fee0702a09fee0702989fee0702909fce0702889fce0702809fae0702789f8e0702709f6e07026c9f6e0702649f2e07025c9f0e0702589eee0702549eae07024c9e8e0702489e4e0702449e0e0702409dce07023c9d6e07023c9d2e0702389cce0702349c4e0702349bc8c16c2305a08b16322c57c8a15ca2856a8a177381c0d959228df2e070355608a381381c0d058228e12e07032d689f4fa29220e07031174a25122922ce07032d96c160ad96ca150a2da38e0702d96ca150a592c8b590b81c0b65b230e4ce0702d96c8c395381c0b65b230e5ee0702d96c8c399b81c0b75ba34e6ee0702dd6e8e39db81c0b85c23ce7ee070244a84e070248a8ce070250a92e070254a98e070258a9ee070260aa4e070268aa8e07026caaee070274ab2e07027cab6e070284abae07028cabee070298ac0e0702a0ac2e0702acac4e0702b8ac6e0702c4ac8e0702d0acae0702dcacae0702e8acce0702f4acce070300acce07030cacce07031cacce070328acae070334acae070344ac8e070350ac6e070360ac4e070370ac2e11afb9c6bcee1ae3d86b4fd1ac4106ab0c1a8c4dcae070364e9b1b74b81c0d33a3c8dd8e07033ce7b3077b81c0cc378b81c0ca279b81c0c927ab81c0c727bb81c0c627c381c0c527d381c0c427db81c0c427eb81c0c327f381c0d168b08dfee070345a2c1380381c0d06832190c0480b81c0bf281381c0be281b81c0bd282381c0bb282b81c0ba2833f1f8f379b81c0ba483381c0b9283b81c0b9284381c0b9284b81c0b9285381c0ba285381c0ba285b81c0bb286381c0bb286b81c0bb287b81c0ba288b81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨176,192,280,304,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26713 :=
  Segment.checked (readColumns 256 0x80381c0bd280381c0bd27fb81c0bd27fb81c0bd4a1f0dfee0702f9387537fb81c0be519c0dfee0702f9508a451ad1fce0702fd5a8b459a11fce070301648b459911fae0703056ca150a31186157e381c0c35d291488d4697d5f4e07031978b058291488c461719f0e0703297eb359a994c8d469699ece0703358258379b81c0d261958de0e0703598c54375b81c0da642351a52471381948e47144d984f1699385bc4d172b81c04c275381c04b277381c04b279381c04a27b381c04a27d381c04a27eb81c04a280b81c04a282381c04a283b81c04b285381c04b286b81c04c288381c04d289b81c04e28ab81c04f28c381c05028d381c05128eb81c05328fb81c055291381c056292381c058293381c05a294381c05c295381c05f296381c061296b81c064297381c067298381c06a298b81c06d299381c07129a381c07429b381c07829c381c07b29dc361ae0701fce7b0e87381c08339f43e1ee070220e7d0f87b81c08c39fc3e1ee070244e7f3399c9e4f0f87b81c09659fcce672793c3e1ee0702716812793c3e10e0702852812a9545200e07029d283187db81c0ad3a1469eee0702cce851a79b81c0ba3a1461dee070308e871675b81c0cb3a1c49cae070360e870d1a1c20687021a13ec682f31a03b0680e719fb8c67ce019e381c0de29db81c0db29d381c0d929cb81c0d829c381c0d629b381c0d529ab81c0d329a381c0d2299381c0d1298b81c0d0297b81c0cf296b81c0cf295b81c0ce295381c0ce294381c0ce293381c0cd292381c0cd290b81c0ce28f381c0ce28e381c0cf28cb81c0d028b381c0d1289b81c0d2288381c0d3286b81c0d4285381c0d6283b81c0d7282381c0d8280b81c0da27f381c0dc27db81c0dd27bb805e8e117838c5d6e6100000000000000000000000006f3445c8e07032c9cee0703189d4e0703089d8e0702f89dce0702ec9e0e0702dc9e2e0702d09e4e0702c49e6e0702b89e6e0702b09e6e0702a89e6e0702a09e6e0702949e6e07028c9e6e0702889e4e0702809e2e0702789e2e0702709e0e07026c9dce0702649dae0702609d6e07025c9d2e0702589cee0702549cae0702509c4e07024c9be9316da485a8911662405849015da3c56c8e1592385dce0703655e8e37cb81c0d556a3ce02e070345588e384b81c0cc57a38e1ee0703196ea25123522ce07033198c2612dd6ea251235a38e0702d96ca150a5d2e8c590b81c0b65b28542964b245228b693381c0b55aa28e56e0702d56a8a398381c0b55aa28e68e0702d56a8a39c381c0b65b22ce78e0702d96c8c3a0381c08e2a2381c08f2a3b81c0902a5381c0922a7381c0932a8b81c0942a9b81c0962ab381c0982acb81c0992adb81c09b2aeb81c09d2afb81c09f2b0b81c0a22b1b81c0a42b2381c0a72b2b81c0aa2b3381c0ad2b3b81c0b02b4381c0b32b4b81c0b62b4b81c0b92b5381c0bc2b5381c0bf2b5381c0c22b5381c0c52b5381c0c92b5381c0cc2b4b81c0d02b4b81c0d42b4381c0d82b3b81c0dc2b33846cae81b1bc06c4f81b03fc6bd061adc31cae070360eb11274b81c0d23aac61d8e070334ea31d77b81c0c93a648de2e07031ce8d2b7a381c0c437b381c0c227c381c0c127cb81c0c027db81c0bf27e381c0be27f381c0be27fb81c0bd280381c0bd280b81c0bd281381c0bd281b81c0bc282381c0bc282b81c0bc283381c0bb283381c0ba283381c0ba283b81c0ba283b81c0b9283b81c0b9283381c0ba283381c0bb282b81c0bc282b81c0bd282381c0be282381c0bf282381c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨176,192,304,328,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27844 :=
  Segment.checked (readColumns 256 0x1f6e0703109f4e0703109f2e0703149f0e0703189eee07031c9eee0703209ece070325388237b381c0c9519ecdece070329527637b381c0cb579c8deae070331666f37ab81c0ce5b9b0de6e0703417669379381c0d25f99cde0e0703518464376b81c0d762988dd2e07036d90944a1811c4e065251285e3669705a65b16e9645cae0701609d2e07015c9dae0701589e2e0701589eae0701549f0e0701549f6e0701549fee070150a04e070154a0ae070154a10e070154a16e070158a1ce070158a22e07015ca26e070160a2ce070164a32e070168a38e07016ca3ce070174a42e070178a48e070180a4ce070184a52e07018ca58e070198a5ce0701a0a5ee0701aca62e0701b8a66e0701c0a6ae0701cca6ee0701dca72e0701e8a76e0701f4a7ce070204a80e070210a851188b81c0883a244a24e070230e8d1389b81c0903a3c4e26e070250e9345a2d0a853b9dcba5d148a381c0997a54f2792f97c562ae0702756973d9ecc261158ab81c0a35a5cc261158abe9f4e0702a16993198c5a2cfb7db81c0ae5a649a4d017e381c0b44a64a251057a381c0bb4a6c21dee07030ce9b0875381c0cc3a6c19c8e070360e9b031a6bf8698f81a5bb8696e51a5380692e07036ca90e070360a8ee070354a8ce070348a8ae070340a88e070334a86e07032ca82e070324a80e07031ca7ee070318a7ae070310a78e07030ca74e070304a72e070300a6ee0702fca6ae0702f8a68e0702f4a64e0702f4a60e0702f0a5ce0702f0a56e0702eca52e0702eca4ce0702f0a46e0702f0a40e0702f0a3ae0702f4a36e0702f8a30e0702fca2ae070300a24e070304a1ee070308a18e070310a12e070314a0ae07031ca04e0703249fee07032c9f8e0703349f2e07033c9ece0703449e6e07034c9dee0703549d8e0703649d0e0703749c8e01000000000000000000000006eb3c5c6e07031c9cee0703049d4e0702f49dae0702e49dee0702d49e0e0702c89e2e0702bc9e4e0702b49e4e0702a89e6e07029c9e6e0702949e6e07028c9e4e0702849e4e07027c9e2e0702749e2e07026c9dee0702649dce0702609d8e0702589d6e0702549d2e0702509cce0702489c8e0702449c09016e23c5a88d1652305868b15f22857489176b81c0da5c224deee070355708837fb81c0d05ea8d4688483381c0c9612954a87486381c0ca652cd669d4ea19624e07032994b359a71389148a15a30e0702cd668538eb81c0b259210e44e0702c96484393b81c0b25920ce58e0702c96484398381c0b259210e6ae070214a72e070218a7ae07021ca82e070220a88e070224a8ee070228a96e070230a9ce070234aa0e07023caa6e070244aaae07024cab0e070250ab4e070258ab8e070264abce07026cac0e070278ac2e070280ac6e07028cac8e070298acae0702a4acce0702b0acee0702bcacee0702c8ad0e0702d4ad0e0702e0ad2e0702f0ad2e0702fcad2e070308ad2e070318ad2e070324ad0e070334ad0e070344acee070354acee070364acce01b2b9c6c8f11b13e06c2fe1afc09cae070360ebb0674b81c0d13ad4c6630876381c0cc4ac4c6630b77b81c0c84aacc6630d79381c0c44a94c663107ab81c0c14a7cc663147bb81c0bf4a5c61f2e0702f4e8f1c7db81c0bb3a1489fae0702e8e752a7f381c0b937fb81c0b8280381c0b8280381c0b7280b81c0b8280b81c0b8280b81c0b8281381c0b9281381c0ba281381c0ba281381c0bb281381c0bc281381c0bd281381c0be281381c0be280b81c0be280b81c0bf280381c0c0280381c0c027fb81c0c127f381c0c227eb81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨176,192,328,352,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27640 :=
  Segment.checked (readColumns 256 0x7e381c0c527db81c0c627d381c0c727c381c0c827bb81c0c927ab81c0ca27a381c0cb279bb9dce974b81c0cc478b81c0cd278381c0cf4ca1cde0e070341467f377b81c0d2549e4ddce07034d5e75376b81c0d55a1c8dd8e07035d72944a1b91d4e0703657a944a1ad1cee07036d82693713818a662651905a06216c1845c05f173381c05e275381c05d276b81c05c278b81c05b27a381c05a27bb81c05a27d381c05a27eb81c059280381c059281b81c059283381c05a284b81c05a285b81c05b287381c05b288b81c05c28a381c05d28b381c05e28cb81c06028e381c06128fb81c062290b81c064292381c066293b81c068294b81c06b295b81c06d296381c070297381c073298381c076299b81c07929ab81c07c29bb81c07f29d381c08229eb81c08629fc3e1ee070228e831088381c08d3a1c4622e070244e8b1289381c0963a344e26e070268e913b9dcba5d148a381c09f5a4cee772e9745228e07028d6952f97c562afa7d381c0a95a5cc261158abe9f4e0702b969b2693401fae0702d129b2894411e8e0702ed29d0777b81c0c23a7c1dd4e07032ce9f0572381c0d83a7c0869efd1a7bd869cec1a738c69ae070378a98e070368a98e070358a96e07034ca94e070340a92e070334a90e070328a8ee070320a8ce070318a8ae070310a88e070308a84e070300a82e0702f8a80e0702f0a7ce0702eca7ae0702e4a76e0702e0a72e0702dca70e0702d8a6ce0702d4a68e0702d0a62e0702cca5ee0702cca58e0702cca54e0702cca4ee0702cca48e0702cca42e0702cca3ee0702d0a38e0702d0a32e0702d4a2ce0702d8a26e0702dca1ee0702e0a18e0702e4a12e0702e8a0ce0702eca06e0702f49fee0702f89f8e0703009f2e0703049eae07030c9e2e07034da6c5377381c0d56ab24dd2e070361b0d0372381c0de20000000000000000000000000000006bb205bac11702ec5c6e0702dc9c8e0702d09cae0702c09cce0702b49cee0702ac9cee0702a09cce0702989cce0702909cae0702889c8e0702809c4e07027c9c09d16f2705b49a16a2645989716225457c9415ca4856a92176381c0da59a44dece070359649037f381c0d15aa3ce0ae07033178a552a39216e07033198c2612dd6ea251235a22e07032d96b65b28542964b22da2ce0702d56a8a38e381c0b55aa24e42e0702d16888393381c0b45a21ce54e0702d16887397b81c0b45a21ce66e0702d1688739bb81c08829e381c08929fb81c0892a1b81c08a2a3b81c08b2a5381c08c2a7381c08d2a8b81c08e2aa381c0902ab381c0912acb81c0932adb81c0952aeb81c0972afb81c0992b0b81c09b2b1b81c09e2b2381c0a12b3381c0a32b3b81c0a62b4381c0a92b4b81c0ac2b5381c0af2b5381c0b22b5b81c0b62b6381c0b92b6381c0bc2b6381c0bf2b6381c0c32b6381c0c72b6381c0ca2b6381c0ce2b6381c0d22b5b81c0d72b5381c0dc2b538c6d2ee1b43d86ccfb1b2bfdcae070360ec73299405d2e0703412c33198c09dae0703292bf3198c0de2e0703152bb3198c15ece0703052b746a34c663077d381c0bd5ac4c2611c8e44a250d86c21fce0702e9ead4ca650e8730984763b1389c2a06e0702e22a72f97c763b148a42e0ee0702d5aa12f97c7a3d0e85381c0b35a64be5f2190c4e16e0702c96913098492491885b81c0b05a1cc6631f86381c0af49e4c6632786381c0ae485b81c0ad285b81c0ad285b81c0ac285381c0ad285381c0ad284b81c0ad284381c0ae283b81c0b0283381c0b2282b81c0b4282381c0b6281381c0b8280b81c0bb280381c0bd27fb81c0bf27f381c0c027eb81c0c127e381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨176,184,304,352,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26296 :=
  Segment.checked (readColumns 256 0x80381c0bf27fb81c0c027eb81c0c227e381c0c327d381c0c427c381c0c527bb81c0c627b381c0c84a9f8deae0703253c7737a381c0cb521c8de6e070331546e379381c0ce57231187b3d9a95e2e070341668d4699d1e0e0703496e8e471911dce070351768f479891d8e07035d7e8f4797d1d2e070369865d371381c0de6416cda05916c1605c056172b81c055274b81c054276381c053277b81c052279381c05227ab81c05127c381c05127db81c05127f381c051280b81c051282381c051283381c052284b81c052286381c053287b81c054288b81c05528a381c05628b381c05728cb81c05928e381c05a28fb81c05c290b81c05e292381c060293381c062294381c065295381c068296381c06a296b81c06d297b81c071298b81c07429a381c07729b381c07a29cc3218e0701f8e770d86b81c08239ec3a1ce070218e7d0f87b81c08a3a044220e070238e831088381c0923a1cda6d2a9544622e07025d6892b95c4a24e07026d28d2c9644e26f97cb81c0a05a3ca2510a82b81c0a64a4441fce0702b0e93127c381c0b23a4c49e8e0702e4e931077b81c0c13a5435d6e070328e950872b81c0d73a5408694fb1a4bcc692eb1a4394690e11a3b81c0de2a3381c0db2a3381c0d82a2b81c0d62a2381c0d42a1b81c0d22a1381c0d02a0b81c0ce29fb81c0cc29f381c0cb29eb81c0c929db81c0c829d381c0c729c381c0c629bb81c0c529ab81c0c4299b81c0c3298b81c0c2297b81c0c2296b81c0c1295b81c0c1294381c0c1293381c0c1291b81c0c1290381c0c228eb81c0c228d381c0c328bb81c0c328ab81c0c4289381c0c5287b81c0c6286381c0c7284381c0c8282b81c0ca281381c0cb27fb81c0cd27e381c0ce27cb81c0d027b381c0d2279381c0d4277b81c0d6275b81c0db274381c0de272381c0de271381c0de20000000000000000000000000000000006a3085b0bc16dae05bab416f2c45bcae16fab05bca916f29c5baa616e2905b4a216c2845aa9f1682785949d16126c5769a15aa645d6e0703695a9b37b381c0d553278dfce070344a0ae070334a18e0703254e9b389381c0c25aa994c9748c381c0ba5d29d4e9e4f25163ae0702e572a552a6d3691591381c0b85c23ce50e0702dd6e8d396381c0b65b230e62e0702d96c8b39b381c0b55aa28e74e0702d56a8a39f381c0b65b22ce84e07022ca8ce070230a94e070234a9ce070238aa2e07023caa8e070240aace070248ab2e070250ab8e070258abce070260ac0e070268ac4e070270ac8e07027cacce070284acee070290ad0e07029cad4e0702a8ad6e0702b4ad8e0702c0ad8e0702ccadae0702d8adce0702e4adce0702f0adce0702fcadce070308adce070318adce070324adce070330adce070340adae070350ad8e070360ad6e070370ad4e11b4ba06d0f11b3be46cb0172381c0d93b1421d2e070344ec10c76b81c0cb3af441e0e07031ceb71479b81c0c33ac4de6f177b381c0c04aa4de6f1a7c381c0be4a84de6f1e7db81c0bc4a64de6f237eb81c0ba4a34a5fce0702e0e793480381c0b7380b81c0b6281381c0b6281b81c0b5282381c0b5282b81c0b5282b81c0b5283381c0b5283b81c0b6283b81c0b6283b81c0b6284381c0b7284381c0b8284381c0b8284381c0cc662e0e0ee07033198b8383b81c0b9283381c0b9282b81c0ba282381c0bb281b81c0bc281381c0bd281381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨184,192,304,352,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 26152 :=
  Segment.checked (readColumns 256 0x204e0702fca00e0703009fee0703049fae0703089f8e07030c9f4e0703109f2e0703149eee07031c9eceb75b81c0c837a381c0ca4b9f4de6e07032d3e76379381c0cd529c8de4e07033d566e378381c0d1582351a6a477b81c0d35a2391c67477381c0d55c2391c64475b81c0d75e184dd0e070369825f3641745a05b16c1645be58172381c057274381c055275b81c055277b81c054279381c05327ab81c05327c381c05227d381c05227eb81c052280381c052281b81c052283381c053284381c053285b81c054287381c055288381c056289b81c05728b381c05828c381c05a28db81c05b28f381c05d290381c05f291b81c061292b81c063293b81c066294b81c069295b81c06c296381c06f297381c072298381c075299b81c07829ab81c07c29c43218e0701fce750d86b81c08339e43a1ce07021ce7b0e87381c08b39f43e1ee07023ce81349a4a2511088381c0935a0cd269289444220e0702616872a9544622e0702752892b95c4a24f97cb81c0a25a34a6530c81b81c0a74a3c45f8e0702b4e91127bb81c0b33a4445e6e0702ece930f77b81c0c33a4c31d4e070330e930771b81c0db3a4c04692f91a4bc4690e91a439068ee01a3b81c0dd2a3381c0da2a2b81c0d72a2381c0d52a1b81c0d32a1381c0d12a0b81c0cf2a0381c0cd29fb81c0cb29f381c0ca29e381c0c829db81c0c729d381c0c629c381c0c429b381c0c329ab81c0c2299b81c0c2298b81c0c1297b81c0c0296b81c0c0295b81c0bf294381c0bf292b81c0bf291b81c0c0290381c0c028eb81c0c028d381c0c128bb81c0c128a381c0c2288b81c0c3287381c0c4285b81c0c5284381c0c6282b81c0c8281381c0c927fb81c0cb27e381c0cc27cb81c0ce27b381c0d0279381c0d2277b81c0d3276381c0d7274381c0dc272b81c0de27138040000000000000000000000000000000001a0c416aaf05b0b816d2d05b6b116dab85b6ac16daa45b4a816ca985aea416aa8c5a2a116628058a9f15f2745709c158a705dae0703654ca037bb81c0d427fb81c0d1283381c0cd286b81c0c8289b81c0c258a994c9a48cb81c0bb5daa1509f4fa5563ce0702e572a65327138974ba49a46e0702e17090394381c0b75ba38e5ae0702d96c8c399381c0b65b22ce6ce0702d96c8b39db81c0b65b22ce7ee0702d96c8b3a1b81c08b2a3b81c08c2a5b81c08d2a7381c08e2a9381c08f2aab81c0902ac381c0922ad381c0942aeb81c0952afb81c0972b0b81c0992b1b81c09c2b2b81c09e2b3b81c0a12b4381c0a42b5381c0a62b5b81c0a92b6381c0ac2b6b81c0af2b7381c0b22b7381c0b52b7b81c0b82b7b81c0bb2b8381c0be2b8381c0c22b8381c0c52b8381c0c92b7b81c0cc2b7b81c0d02b7b81c0d32b7381c0d72b6b81c0dc2b63846d6e81b53c86d0fa1b3405cae07035cec90775381c0cf3b142ddce070328ec10e78b81c0c63aecde6f117a381c0c24ad4de6f147bb81c0bf4abcde6f177cb81c0bd4aa4de6f1a7e381c0bb4a850e87379bc79fce0702e56972380381c0b73a34aa02e0702d8e733781b81c0b5382381c0b4282b81c0b4282b81c0b4283381c0b4283381c0b4283b81c0b4283b81c0b4283b81c0b5284381c0b5284381c0b6284381c0b7284381c0b7284381c0b8283b81c0b8283381c0b9283381c0b9282b81c0ba282381c0bb281b81c0bc281381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨176,192,256,352,32768,73728⟩ := (cutF 53248 (cutB 304 (cutB 280 b0_ok b1_ok) (cutB 328 b2_ok b3_ok)) (cutB 304 (cutF 63488 (cutB 280 b4_ok b5_ok) (cutB 280 b6_ok b7_ok)) (cutF 63488 (cutB 328 b8_ok b9_ok) (cutA 184 b10_ok b11_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
