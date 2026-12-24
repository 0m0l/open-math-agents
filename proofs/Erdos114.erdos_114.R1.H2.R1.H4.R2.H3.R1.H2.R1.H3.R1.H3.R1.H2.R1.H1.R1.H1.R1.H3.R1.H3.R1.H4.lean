import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
def b0 : Box := ⟨32,48,416,464,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26734 :=
  Segment.checked (readColumns 256 0x1c4e0703799689371381c0de68a14dac8216c9fc5b67c171381c07a272b81c078273b81c076275381c074276381c073277b81c072278b81c07127a381c07027bb81c07027d381c06f27e381c06f27fb81c06e281381c06e282b81c06e284381c06f285b81c06f287381c06f288b81c07028a381c07128c381c07228db81c07228fb81c074291381c075293381c076295381c078297381c07a298381c07d299b81c07f29ab81c08229c381c08529d381c08729eb81c08a2a0381c08d2a1381c0902a2b81c0922a4381c0952a5381c0992a6b81c09c2a7b81c09f2a8c6230e07028cea7198cb81c0a63aac6a34e0702a8ead1b8db81c0ae3ac47238e0702cceb31c8e3f9fce0702e12b51d8ebf9fce0702f52b71d8ebf9fce07030d2b91e8f3fdfef77bbcde6ef77b81c0ca7aeca250f473b81c0d34aeca652f52af3d46bcf01af3846bae070368abae070354ab8e070344ab6e070334ab6e070324ab4e070318ab2e07030cab0e070300aace0702f8aaae0702ecaa8e0702e4aa4e0702d8aa2e0702d0a9ee0702c8a9ae0702c0a98e0702bca94e0702b4a90e0702aca8ce0702a8a88e0702a4a84e07029ca80e070298a7ae070294a74e070290a6ee07028ca68e07028ca62e07028ca5ae07028ca54e07028ca4ee07028ca46e070290a40e070290a38e070294a32e070298a2ae07029ca22e0702a0a1ae0702a4a14e0702aca0ce07031d8ead381381c0c8642bcdfce07032994b337d381c0cc662dcdeee07033d9ebd379b81c0d2277b81c0d8275b81c0db273381c0dd2000000000000000000000000000000000703545d0e0703289d8e07030c9dce0702f89e0e0702e89e2e0702d89e2e0702cc9e2e0702c09e2e0702b49e2e0702a89e0e07029c9dee0702949dae0702889d6e0702809d2e0702749cce07026c9c4e0702609b096167a5059892171381a0b058240ddae070361a68f37a381c0cc662dd6e8d47d381c0cb65ad96c8b47fb81c0b55aa28e0ae0702d56a89384b81c0b45a220e1ce0702d16888389b81c0b45a21ce2ee07021ca36e070220a3ee070220a46e070220a4ee070220a56e070224a5ce070224a64e070228a6ae07022ca72e070230a78e070234a7ee070238a84e07023ca8ae070240a8ee070244a94e07024ca98e070250a9ce07025caa0e070264aa2e070270aa6e070278aa8e070284aaae070290aace07029caaee0702a8ab0e0702b4ab2e0702c0ab2e0702ccab4e0702d8ab4e0702e8ab4e0702f4ab4e070300ab4e070310ab4e07031cab4e07032cab4e07033cab2e07034cab0e07035cab0e070374aaee61ab3c86aaf81a9be86a326933edcae07035529f2592bedd4e07033d29afc77b81c0ca3a5c8e470f87c160b00803f9fcfc7a381c0c58a4c52290783c0200fa7d381c0c26a3c4e2706833e5f2e0702f968912894160af97cb81c0bb5a0c4220f87c381c0b949f43e1ee0702d8e770d86b81c0b439bc86430b85b81c0b2498c72390884381c0b149445a2d0482381c0af486381c0ae284b81c0ad283b81c0ac282b81c0ac282381c0ab281381c0ab280381c0ab27f381c0ab27e381c0ab27d381c0ac27c381c0ac27b381c0ad27a381c0b1279381c0bd278b81c0c5278381c0cb278381c0d76bb38ddee0703409dce0703449dae0703449dae0703489d8e07034c9d6e0703509d4e0703549d4e0703589d2e07035c9d0e0703609cee0703649cce0703689cce07036ca451172b81c0dc396411c8e070374e66fc71b81c0dd3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨32,48,416,440,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 28054 :=
  Segment.checked (readColumns 256 0x1d0e07030d86a6531b11cee07030d86a5529a91c8e070365b2d168b0984a4521a19b66616e1905c8e07018c9d0e0701889d6e0701849dee0701809e4e07017c9eae07017c9f0e0701789f6e0701789fce070178a02e070178a08e070178a0ce070178a12e07017ca18e07017ca1ee070180a24e070180a2ae070184a30e070188a36e07018ca3ae070194a40e070198a46e0701a0a4ce0701a4a52e0701aca5ae0701b4a5ee0701c0a64e0701c8a68e0701d4a6ce0701dca72e0701e8a76e0701f4a7ce070200a82e07020ca88e07021ca8ee070228a92e070234a98e070244a9f178bb81c0943a8c6230e070260ea7198cb81c09c3aac6a34e070280ead1b8db81c0a53ac47238e0702a8eb31c8e3f9fce0702b92b51d8ebf9fce0702d12b73c9e4763afe7f381c0ba5ae4b258fc7a381c0c04aecb65afe76b81c0c84af3fdcee070344ebcfe1af3f06bcf61af3b06bce11aeb81c0db2aeb81c0d62ae381c0d22ae381c0cf2adb81c0cc2ad381c0c92acb81c0c62ac381c0c32abb81c0c12ab381c0be2aa381c0bc2a9b81c0ba2a8b81c0b82a8381c0b62a7381c0b42a6381c0b22a5b81c0b12a4b81c0b02a3b81c0ae2a2b81c0ad2a1b81c0ac2a0381c0ab29f381c0aa29db81c0aa29c381c0a929ab81c0a9299381c0a9297b81c0a9296381c0aa294b81c0aa292b81c0aa291381c0ab28f381c0ac28db81c0ad28bb81c0ae28a381c0b0288381c0b2286381c0ca652d0e10e07033198b8382381c0cf67af4e00e0703249f6e0703449eee0703589e4e0703649dae07036c9d0e0703709c4e0100000000000000000000000000000072b81c0ce275381c0c7276b81c0c2277b81c0be278b81c0ba279381c0b7279381c0b4279b81c0b1279b81c0af279381c0ac278b81c0aa278381c0a8277b81c0a6277381c0a4276381c0a2275381c0a0273b81c09e271b81c09c26f2645a29716525458e94171b8192ae57248ddee0703659aaf57a451eee07033198b85c291488f57f381c0cc662dd6e8e482381c0cb65ad96c8c485381c0b65b22ce1ee0702d56a8a38a381c0b55aa28e32e0702d56a8938eb81c0b55aa24e42e070228a4ce070228a54e07022ca5ae07022ca62e070230a6ae070230a70e070234a78e070238a7ee07023ca84e070240a8ae070244a90e07024ca94e070250a9ae070258a9ee07025caa2e070264aa4e070270aa8e070278aace070284aaee07028cab0e070298ab2e0702a4ab4e0702b0ab6e0702bcab8e0702c8abae0702d4abae0702e0abce0702ecabce0702f8abce070308abce070314abce070324abae070330abae070340abae070350ab8e070360ab6e070374ab4e41acbc06b0f91abbfc6ab031a9c1dcce070350ea10a75381c0cd3a74b65b0c77381c0c74a5cb2590d78b81c0c24a44ae570f7a381c0be4a2cae57117bb81c0ba4a0c51f4e0702dce7b177eb81c0b439cc71fee0702c4e652380b81c0af381381c0ad281b81c0ab281b81c0a9281b81c0a8281b81c0a6281381c0a5281381c0a4280b81c0a4280381c0a327fb81c0a327f381c0a227eb81c0a227e381c0a327db81c0a327d381c0a427c381c0a827bb81c0b527bb81c0bd27b381c0c327ab81c0c827a381c0d56ab28de6e0703309e4e0703349e2e0703389e0e07033c9dee0703449dce070348a5d2077381c0d339c451d8e070350e7d0c75b81c0d63a1c15d6e07035ce8cff75b81c0d83a53e1dce070360e9b168b3edf6ed76b81c0d85a7c5e2efb7db81c0d74a946632fc7e381c0d74) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨32,48,440,464,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28408 :=
  Segment.checked (readColumns 256 0x1c6e0703759678371381c0de681d4dc4e06a1c89b07016d1b85c4e0701b09cae0701a89d0e0701a49d4e0701a09dae07019c9e0e0701989e4e0701949eae0701949f0e0701909f4e0701909fae070190a00e070190a04e070190a0ae070194a10e070194a14e070198a1ae070198a20e07019ca26e0701a0a2ce0701a4a32e0701a8a38e0701b0a3ee0701b4a44e0701bca4ae0701c4a50e0701cca54e0701d8a5ae0701e0a5ee0701eca64e0701f8a6ae070200a70e07020ca76e070218a7ee070224a84e070234a8ae070240a91148a381c0933a5c562ae07025ce9d178bb81c09a3a846230e070278ea5198cb81c0a23a9c6632e070298eab1a8d381c0ab3abce6731b8dbf5fae0702c16b13a9d47238fe7f381c0b55accea751c8e3f9fce0702ed6b72c963f5e6e0703052b92d96bfdd8e0703212bb0073b81c0d23af3fc6bcfc1afbd86beeb1afb806bee070368abce070358abce070348abce070338abae070328ab8e07031cab6e070310ab4e070304ab2e0702f8ab0e0702f0aaee0702e4aace0702dcaa8e0702d4aa6e0702ccaa2e0702c4aa0e0702bca9ce0702b4a98e0702aca94e0702a8a90e0702a0a8ce07029ca88e070298a84e070290a7ee070290a78e07028ca72e07028ca6ce070288a66e070288a60e070288a5ae070288a54e070288a4ce070288a46e070288a3ee07028ca38e070290a30e070294a28e070298a20e07031188a7386381c0c562aa4e10e0703198cab382381c0c8642bcdfee07032994b337db81c0cd66ae8dece0703509e0e0703609d4e0703709c4e010000000000000000000000000000000000000703305c6e0703149cae0703009cce0702f09cee0702e49cee0702d89cce0702cc9cae0702c49c6e0702b89c0ab16eaa45a8a616528c58aa01612785c6e061a709dce07036590b158a691ece0703499ab359a994c9857eb81c0ce672ed76a85427d3e95681b81c0cd66ae97493484381c0b95ca44e1ae0702e17090389381c0b85c23ce2ee0702dd6e8e38db81c0b75ba38e40e070238a48e070238a50e070238a58e070238a5ee07023ca66e07023ca6ee070240a74e070240a7ae070244a82e070248a86e07024ca8ce070250a92e070254a98e07025ca9ce070260aa2e070268aa6e070270aa8e070278aace070280ab0e070288ab2e070290ab6e07029cab8e0702a8abae0702b4abce0702c0abee0702ccabee0702d8ac0e0702e4ac0e0702f0ac2e0702fcac2e07030cac2e070318ac2e070328ac2e070338ac0e070348ac0e070358abee07036cabee11af3b06baf61ae3f46b7001acc0dcee07034ceaf2d96c11d6e0703312ab2d96c15dee0703152a72c96415e6e0703012a32b95c19f0e0702ed29f3d9ecae57077eb81c0b75a645a2d08843edf6e0702cd695158ac1e0efa7d381c0b05a3c4e26f97cb81c0ad4a244a24e0702a8e812894472391088381c0a759e4964b0e87381c0a449ac7e3f0a85381c0a2489b81c0a0288b81c09e288381c09c287b81c09a287381c098286381c096285b81c094285381c092284381c090283b81c08e282b81c08c281b81c089280b81c08727f381c08727e381c08627d381c08627c381c08627b381c0b359a14de8e0702cd6685379381c0b359a18de2e07030d6686378381c0ca57218ddee0703395887377381c0d155224ddae070349508b376381c0d453234dd6e0703554891375381c0d650258e5f1974381c0d839c43dcee070364e7b0773381c0da3a0c05cae07036ce8afb72381c0dc3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨32,48,464,512,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26606 :=
  Segment.checked (readColumns 256 0x1c4e070378800000162a715f26c5889517037990ac56240dc4e070375968d371b81c0dc68228dc8e0702d16887373381c085274381c084275b81c082277381c081278381c081279b81c08027b381c07f27cb81c07f27e381c07f27fb81c07f281381c07f282b81c080284381c080286381c081288381c08228a381c08428c381c08628db81c08928f381c08b290b81c08d292b81c090294381c092296381c094298381c09729a381c09929bb81c09c29db81c09e29fb81c0a12a144622e07028ce8b1289381c0a63a3c4e26e0702a4e95158ab81c0ac3a645a2ce0702c0e9d178bb81c0b33a846230fc7e381c0b74a8c6230fc7e381c0bb4a9d1289369b46632fc7e381c0c06aa46a34fd7ebd5eaee77381c0c66aac964af676381c0cc4abc9e4ef773381c0d44ac4a250f82acbdc6b4f11ad3906b4e07036cab6e070358ab6e070344ab6e070334ab6e070324ab6e070314ab6e070308ab4e0702f8ab4e0702ecab2e0702e0ab0e0702d4aaee0702c8aace0702bcaa8e0702b4aa6e0702acaa2e0702a4aa0e070298a9ce070290a98e07028ca94e070284a90e07027ca8ce070274a88e070270a84e070268a7ee070264a78e070260a72e070260a6ce07025ca66e070258a60e070258a58e070258a52e070254a4ae070254a44e070254a3ce070254a36e070254a2ee070258a26e070258a1ee07025ca16e07025ca0ee0702f17898381b81c0bd5ea68dfce0702f97c9b37d381c0bf5fa74deae070341a0c0602811e0e070345a2c26128d1d4e070365a8a6371381a0ab264ab8596b2166ae05a8bf16eb185bccb16e3484000000000000000000000000000000000000000000001c4e05dad09d4e07036d8eab378381c0d666a94dece070345a2c160a851f6e070341a0bf5fa751fee0702f97c9b382381c0bc5e260e10e0702f17897386b81c0bb5da54e22e0702e9749438ab81c09428cb81c09328eb81c093290b81c093292b81c093294381c093296381c093298381c093299b81c09329bb81c09429d381c09429eb81c0952a0381c0962a1b81c0972a3381c0982a4b81c0992a5b81c09b2a6b81c09d2a7b81c09e2a8b81c0a02a9b81c0a22aab81c0a42abb81c0a62ac381c0a92ad381c0ab2adb81c0ad2ae381c0b02aeb81c0b32af381c0b62afb81c0b92afb81c0bd2b0381c0c02b0381c0c42b0381c0c82b0381c0cb2b0381c0d02b0381c0d42b0381c0d92afb846beef1af3d46bb2994bd4ab928943d5cce0703512b72793bd1dae0703312b31c8e3f9fcef77b81c0c65ac47238fe7f381c0c14ab46e36fd7eb81c0bc4aac6a34e0702e0ea7198cb81c0b43a8c6230e0702c4e9f178bb81c0ad3a6c5a2ce0702a8e95158ab81c0a73a3b81c0a52a2381c0a22a0b81c0a029eb81c09e29d381c09b29b381c099299381c097297381c095295381c093293381c090291b81c08e28fb81c08c28e381c08928bb81c087289381c085287381c084285b81c084283b81c083282381c083280b81c08327f381c08327db81c08327c381c08327ab81c084279381c084277b81c0b359a14ddae0702cd6686375381c0ca652d16888474381c0d062224dcee070359808b373381c0d95ea38dcae0703697691372381c0db5c254dc6e070371689b371b81c0dd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨32,48,464,512,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26302 :=
  Segment.checked (readColumns 256 0x26d0971b81c0dd399431c4e070378e5b1119146c5569a15ba4057e8a162218590831652954a80271381c0de659f8dc6e070375987c372381c0db689e8dcae0702b15878373381c077274381c076275b81c076276b81c075277b81c075279381c07527a381c07527bb81c07527cb81c07527e381c07527f381c076280b81c077281b81c078283381c079284b81c07a285b81c07c287381c07f288381c082289381c085289b81c08728ab81c08a28bb81c08d28c381c08f28db81c09228f381c095293b81c097298c2210e070268e71229143218e0702752792592c3a1ce0702812811088381c0a33a1c4622e070298e8d1389b81c0a93a445228e0702b4e95158ac1e0efa7d381c0b15a645a2d08843edf6e0702d569d037db81c0b93a84aa55047ab81c0be4a94ae570478381c0c44aa4b2590575b81c0ca4ab415cee07034ceaf021ac3f86b2f81ad3b86b4e31adb81c0dc2adb81c0d72adb81c0d32ae381c0cf2ae381c0cb2adb81c0c82adb81c0c42adb81c0c12ad381c0be2acb81c0bb2ac381c0b82abb81c0b62ab381c0b32aab81c0b12a9b81c0af2a9381c0ad2a8381c0ab2a7381c0a92a6b81c0a72a5b81c0a52a4b81c0a42a3b81c0a22a2381c0a12a1381c0a029fb81c09f29e381c09e29cb81c09e29b381c09d299b81c09d297b81c09c296381c09c294b81c09c292b81c09c290b81c09c28f381c09d28d381c09d28b381c09e289381c09e287381c0c06027ce12e07030582a1382b81c0c26128ce00e07030d86a537e381c0c4622a0deee07034da6c6632b11e2e0703559ab2375b81c0db27138040000000000000000000000000000000000000000000000000001c4e0175b81c0db279381c0d827c381c0d327eb81c0cd622c4e04e0703158aaa383b81c0c361a94e16e07030582a2388381c0c06027ce28e0702fd7e9d38c381c0be5f270e3ae07026ca42e070268a4ae070268a52e070268a58e070264a60e070264a68e070264a6ee070264a76e070268a7ce070268a82e07026ca88e070270a8ee070274a94e070278a9ae07027ca9ee070284aa2e070288aa6e070290aaae070298aaee0702a0ab2e0702a8ab4e0702b0ab8e0702b8abae0702c0abce0702ccac0e0702d4ac2e0702e0ac2e0702ecac4e0702f8ac4e070308ac4e070314ac6e070324ac6e070334ac4e070344ac4e070354ac4e070368ac4e01b0ba86c0f51b03ec6bcff1aec05cee07034ceb72e97405d6e07032d2b52d96c05e0e0703152b12c96405ece0702fd2ad1b8dc321904823f5fae0702e9aa91a8d42e16fd7eb81c0b65a9d3e9f4ba5d1289369b466330a853f1f8e0702ca6a3188c381c0ae3a745e2ee0702ace99168b381c0a83a4c5228e070294e8d1389b81c0a23a144622e07027ce7b0e87381c09d39bc2e16e070268e60e070260a50e070258a42e07024ca3ce070244a36e070238a30e070230a2ce070224a28e070218a24e07020ca1ee070200a18e0701f8a12e0701f4a0ce0701f0a06e0701eca02e0701e89fce0701e89f8e0701e49f2e0701e49eee0701e49e8e0701e49e4e0702b55a79378381c0ad569e4ddce07031d8ead569e91d8e07031d8ead569e91d4e0703417e7b374b81c0d45e9f0dd0e07035d787e373b81c0d85d9fcdcce0703697681372b81c0db5d210dc8e07037172863) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨32,48,416,440,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26952 :=
  Segment.checked (readColumns 256 0x1d0e070341a0c0602814060573381c0d06830180a05017d5c8e07036db2d26932994ba5d26d365d76d16c5b65a171b81c058274381c057275b81c057277381c056278b81c05527a381c05527bb81c05527d381c05527e381c05527fb81c055281381c055282381c055283b81c056285381c057286381c057287b81c058288b81c05928a381c05b28b381c05c28cb81c05d28db81c05f28f381c061290381c062291b81c064292b81c067294381c069294b81c06c295b81c06f296b81c072297b81c075298b81c07829a381c07b29c381c07f29e381c0822a0381c0862a244a24e070224e91148a381c08d3a5c562ae070244e9b168b381c0953a7c5e2ee070264ea3188c381c09d3a9d1289369b46632e0702896ab379bc6a350b85bf5fae07029daaf399cc6e370c863f5fae0702b1ab13098425fae0702c92b5329942deee0702e12b70c78b81c0bf3ae431dae07031cebb0974381c0d03aec186bd031af3f46bcf51aeba86bae21aeb81c0dd2aeb81c0d92ae381c0d52adb81c0d22adb81c0cf2ad381c0cc2acb81c0c92ac381c0c72abb81c0c52ab381c0c22aa381c0c02a9b81c0be2a8b81c0bc2a8381c0ba2a7381c0b92a6b81c0b72a5b81c0b62a4b81c0b52a3b81c0b32a2b81c0b22a1b81c0b12a0b81c0b029f381c0b029db81c0b029c381c0b029ab81c0b0299381c0b0297b81c0b0296381c0b0294b81c0b1292b81c0b1291381c0b228f381c0b328db81c0b528bb81c0b7289b81c0cd66ae4e1ee07033d9ebe385b81c0c4283b81c0cc281381c0d127f381c0d427cb81c0d727a381c0d9277b81c0da274b81c0dc2713804000000000000000000000000000000000001bccb171381c0c5272381c0c1272b81c0bd272b81c0ba272b81c0b8272381c0b6271b81c0b4271381c0b22702c05b8ae16b2b4594ab160aa057aa615d28c5c6e07037972a2378381c0d95da80df0e07035186b058275200e07033d9ec763af97cad56a91489b783381c0ce672f17898486381c0bb5da58e22e0702e9749438b381c0b95ca48e36e0702e57291390381c0b95ca44e4ae0702e57291394b81c091296b81c091298b81c09229ab81c09229c381c09329e381c09329fb81c0942a1b81c0952a3381c0962a4b81c0972a5b81c0982a7381c09a2a8381c09b2a9381c09d2aa381c09f2ab381c0a12ac381c0a42acb81c0a62adb81c0a92ae381c0ab2aeb81c0ae2af381c0b12afb81c0b42b0381c0b72b0381c0ba2b0381c0bd2b0b81c0c02b0b81c0c42b0b81c0c72b0b81c0cb2b0381c0ce2b0381c0d22afb81c0d62afb81c0da2af3806bae51ae3b86b6f81acc006b1061ab4306a71273b81c0d33a845dd6e070330e9b1b77b81c0c63a4c81e2e070304e89257a381c0bc39e4b5eee0702e0df2e0702d49f6e0702c89fae0702bc9fee0702b0a00e0702a8a02e0702a0a04e070298a04e070294a04e070290a04e070288a04e070284a04e070284a04e070280a02e070280a02e07027ca00e07027c9fee07027c9fee07027c9fce0702809fae0702949f8e0702c49f6e0702e09f4e0702f89f2e0703089f0e07034da6c537bb81c0c827b381c0c927ab81c0cb27a381c0cc279b81c0cd29d495e2e07033ce851b78381c0d13a4451dee070348e990d77381c0d43a841ddae070354ea70276b81c0d63ab3f1dae07035ceb2f677b81c0d73adc763afe7f3bddee07035d6bb1e8f3fdfeef77b81c0d85) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨32,48,440,464,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27376 :=
  Segment.checked (readColumns 256 0x25f2271b81c0dc649a91c6e0703759c68371381a46626b1905b2621701805cae07017c9cee0701789d4e0701749d8e0701709dee0701709e2e07016c9e8e07016c9ece07016c9f0e07016c9f6e07016c9fae07016ca00e07016ca04e070170a0ae070170a0ee070174a14e070178a18e07017ca1ce070180a22e070184a26e07018ca2ae070190a30e070198a34e0701a0a3ae0701a8a3ee0701b4a40e0701bca44e0701c8a46e0701d4a4ae0701e0a4ce0701eca50e0701f8a58e070208a62e070214a6f0b85b81c08839f49a4d0f87b81c08c4a14a6531188b81c08f4a344e26e07024ce93148a381c0973a5c562ae07026ce9b168b381c09f3a850a85349a46230fc7e381c0a46a94d66b198cc2a14fc7e381c0a86aa4be5f0b80b81c0ad4ab4c6630c7db81c0b34abcca650d7b381c0b94acc39e2e0702fceb50d76b81c0c73ae429d0e070344ebb071aec0c6bcfd1af3d06bee91afb846bee070370abce070360abce070350abce070344abae070334ab8e070328ab6e07031cab4e070314ab2e070308ab0e070300aaee0702f4aace0702ecaaae0702e4aa6e0702dcaa4e0702d4aa0e0702cca9ce0702c8a9ae0702c0a96e0702bca92e0702b4a8ee0702b0a88e0702aca84e0702a8a7ee0702a8a78e0702a4a72e0702a4a6ce0702a4a66e0702a0a60e0702a0a5ae0702a0a54e0702a4a4ce0702a4a46e0702a4a3ee0702a8a36e0702b0a2ee07031d8ead389b81c0c8642bce1ee07032592b2385b81c0cb65ad8e0ce0703399cbc380b81c0cc27e381c0d227bb81c0d6279381c0d9275b81c0db27138040000000000000000000000000000000000000000000000000001c6e0703789dee0703689eee0703549fce07033d82a8382b81c0d168b2592c160a89614e0702fd7e9e388381c0be5f26ce2ae0702f57a9938d381c0bc5e25ce3ce0702ed7696391b81c0bb5da54e4ee070254a56e070254a5ee070254a66e070254a6ee070254a74e070258a7ce070258a82e07025ca88e070260a8ee070264a94e070268a9ae07026caa0e070270aa4e070278aa8e07027caace070284ab0e07028cab4e070294ab8e07029cabae0702a8abce0702b4abee0702bcac0e0702c8ac2e0702d4ac4e0702e0ac4e0702ecac6e0702f8ac6e070304ac6e070314ac6e070320ac6e070330ac6e070340ac6e070350ac6e070360ac4e070370ac2e21b0ba86c0f51afbf46bb031ae4206b50d74381c0d23abc45d8e070328eab1577b81c0c43a945de6e0702f8e9f349a465ece0702e92993399c6df2e0702d52913299475f8e0702c52893299481fee0702b927f2481381c0aa39c4ae08e07029ce0ce070290a0ee070288a10e07027ca12e070274a12e07026ca12e070264a12e07025ca12e070254a10e070248a10e070240a0ee070238a0ce070230a0ae070224a08e070218a04e07020ca02e0702009fee0701fc9fae0701f89f8e0701f49f4e0702b95c7c37c381c0ae571ecdeee0702b55a7a37ab81c0c763ab55a7a47a381c0c0579e8de6e07031d5879379381c0cb551e4de2e070339527a377b81c0d0549e8ddce070345527b39a49ddae07034d527c49fc6dd8e070351527e4a244dd4e070359527f4a4c35d2e07035d52814a6c1dd0e07036550834a8405cce0703694c864a9bf1cae070371468b4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨32,48,416,464,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26793 :=
  Segment.checked (readColumns 256 0x1c8e070371925f371b81c0dd66974dc4e06916c9aa5916c1605c056172381c055273381c054274381c053275b81c053276b81c052277b81c052278b81c05127a381c05127b381c05127c381c05227db81c05227eb81c052280381c053281381c054282b81c054283b81c055284b81c056286381c058287381c059288b81c05a289b81c05c28b381c05e28cb81c06028db81c06228f381c06528fb81c068290b81c06b291381c06e291b81c072292b81c075293b81c078295b81c07c299381c07f29dc92490d86b81c0834a044220e070218e871188b81c08a3a344e26e070238e93148a381c0923a64fa7d3198c5a2ce07025969d329945e2ee0702692a3349a46230fc7e381c09e5a9cda6d198cc2a14fc7e381c0a36ab4ca650e82b81c0a84ac4d269117fb81c0ae4acc4df2e0702d0eb7127ab81c0bb3ae43de0e07030cebd0c75381c0cd3afc206c1031b03f46c0f51b03b46c0e71afb846bee070374abce070364abce070358abae07034cab8e070340ab8e070334ab6e07032cab4e070320ab0e070318aaee070310aace070308aaae070300aa6e0702f8aa4e0702f4aa0e0702eca9ce0702e8a9ae0702e0a96e0702dca92e0702d8a8ee0702d4a88e0702d0a82e0702d0a7ce0702cca76e0702cca70e0702cca6ae0702cca64e0702d0a5ce0702d0a56e0702d0a4ee0702d4a48e0702d8a40e0702dca38e0702e4a30e0702eca28e0702fca20e070310a18e070328a0ee07033ca06e0703489fce0703549f2e07035c9eae0703609e0e0703649d4e07036c9c6e07037880000000000000000000000000000000000000000000000000001c8e0703789e2e0703609f2e070354a00e070340a0ee07032978b4386381c0c4622a0e24e07030984a338bb81c0c06027ce38e0702fd7e9d390b81c0be5f26ce4ce0702f57a9a395381c0bd5ea64e5ce070264a66e070264a6ee070264a74e070264a7ce070264a84e070268a8ae070268a90e07026ca96e070270a9ce070274aa2e070278aa8e07027caace070284ab0e070288ab4e070290ab8e07029cabae0702a4abce0702b0ac0e0702bcac2e0702c4ac4e0702d0ac6e0702dcac6e0702e8ac8e0702f4ac8e070300ac8e070310acae07031cacae070328ac8e070338ac8e070348ac8e070354ac6e070364ac6e070378ac4e31b0ba46c0f01afbe06bcff1ae4186b50d1abc51d2e070340ea91977381c0c83a8c7de4e070308e99247b381c0bd3a3ca9f2e0702e4e7f337e381c0b537f381c0b1280b81c0ae281b81c0ab282b81c0a8283b81c0a6284381c0a4284b81c0a2284b81c0a0284b81c09e285381c09d285381c09b285381c09a285381c098284b81c096284b81c094284b81c091284381c08d284381c087283381c081282b81c0ae571f0e08e0702b95c7b381381c0ad569e8e02e0702b55a7937fb81c0cb65ad9487947f381c0ce672f1407847e381c0d06832190c04f1e15f6e07030d387837cb81c0c44e1e4df0e07031d367937b381c0c94d9e8deae07032d368b459e92812979b81c0cd4d9ed28f2179381c0cf4d9f52991a78381c0d04d1f92a11477381c0d24ca012a90f76b81c0d44ba112af0a75b81c0d64a2212b50574b81c0d83aec01d0e070364ebefc73381c0db3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨32,48,416,464,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26877 :=
  Segment.checked (readColumns 256 0x2772a72381c0db641651c6e0703759857371381a25526a1505ae5216f9445c8e0701409cce07013c9d0e0701389d4e0701389d8e0701349dee0701349e2e0701349e6e0701349eae0701349f0e0701349f4e0701389f8e0701389fee07013ca02e07013ca06e070140a0ce070144a10e07014ca14e070150a1ae070154a1ee07015ca22e070164a26e070168a2ce070170a30e07017ca34e070188a36e070194a38e0701a0a3ae0701aca3ae0701bca3ce0701c8a3ce0701d8a3ce0701e4a3ce0701f4a3ce070200a3ce070210a73278eb81c08839fcbe5f2793c8e47208e381c08c6a1ce673309847632e07024168f3c9e4c6631b8a381c0945a5cce671b87b81c0984a74d66b1c85b81c09d4a8cda6d1c83381c0a24aa47204e07029cead1b7f381c0ac3ac469f2e0702cceb5177ab81c0ba3ae451e0e070308ebb1075381c0cd3af42c6bf061b04006c0f91b03c86beeb1afb946bee11afb81c0dd2af381c0d92af381c0d62aeb81c0d32ae381c0d12adb81c0ce2ad381c0cc2acb81c0c92ac381c0c72abb81c0c52aab81c0c32aa381c0c12a9b81c0c02a8b81c0be2a7b81c0bd2a7381c0bb2a6381c0ba2a5381c0b92a4381c0b82a2b81c0b72a1381c0b72a0381c0b629eb81c0b629d381c0b629b381c0b6299b81c0b6298381c0b7296381c0b7294b81c0b8292b81c0b8291381c0b928f381c0bb28d381c0be28b381c0c3288b81c0c8286b81c0cd284b81c0d1282381c0d327fb81c0d527db81c0d727ab81c0d7278381c0d8275b81c0da271b81c0de2000000000000000000000000000000000000000000000000000072381c0de278b81c0d827d381c0d5280b81c0d1284381c0cc287381c0c6289b81c0c763ab4e32e07031188a738f381c0c26128ce46e07030180a0393b81c0bf5fa78e58e0702fd7e9d398381c09d29a381c09c29c381c09c29e381c09c2a0381c09c2a1b81c09d2a3b81c09d2a5381c09d2a6b81c09e2a8381c0a02a9b81c0a12aab81c0a22ac381c0a32ad381c0a52ae381c0a72af381c0a92afb81c0ac2b0381c0ae2b0b81c0b12b1b81c0b42b1b81c0b72b2381c0ba2b2b81c0bd2b2b81c0c02b3381c0c32b3381c0c62b3381c0ca2b3381c0cd2b3381c0d12b3381c0d42b2b81c0d82b2b81c0dc2b23846c6e61b13b46c2f41b03ec6bd021aec246b5111abc61d4e070340ea91e77b81c0c83a8495e6e070304e972b7b381c0bc3a14d5f4e0702dcdfae0702cc9fee0702c0a04e0702b0a08e0702a4a0ce070298a10e070290a12e070288a14e070280a16e070278a16e070270a16e07026ca18e070264a18e07025ca18e070258a16e070250a16e070244a16e070238a14e070224a14e07020ca12e0702bd5e7d383b81c0ac561e0e0ce0702b15877382381c0ab559d4e06e0702a95474380b81c0c964ac94a73480381c0cd66ae5407347f381c0cf67af93c7247eb81c0c14e1c8df6e07030d387237cb81c0c54e1c8df0e07031d38723a14bdece07032538724a5499e8e07032d3a734a7c7de6e0703353a88441f8fc736aa469e2e0703413c744abc51dee0703453c754adc3ddae07034d3c774af429d8e0703553a794b0415d4e07035d387b4b1c05d0e070365367d4b2bf1cce07036932814) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨32,48,464,488,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28140 :=
  Segment.checked (readColumns 256 0x2970371b81c0dd5d1e12930371381c0de601d528f04631c8a8904661bca8307689b0a7d0a6b9a8a752492439bc68399c59c067271b81c066272b81c065273b81c064275381c063276381c062277381c062278381c061279b81c06127ab81c06127bb81c06127d381c06227e381c06227f381c063280b81c063281b81c064282b81c065283b81c066285381c068286381c069287381c06b288381c06c289381c06e28a381c07128ab81c07428b381c07728bb81c07928c381c07c28cb81c07f28d381c08228d381c08528d381c08928db81c08c28e381c08f29b4ae57209042e16e07024d6792592c3a1ce0702592832894472391088381c09a5a24ae571e8f44a24e07027968f2c9647e3f188c44a1ce070289a953c9e4ba5d1283b81c0a65a6cbe5f1181381c0aa4a7cc261117f381c0af4a94c663117cb81c0b44aa4ca65117ab81c0ba4aac45e2e070300eaf0f76381c0c83acc31d0e070344eb5081adc106b8fe1aebd46baeb1af3886bce070374abce070360abce070350abce070340abce070334abae070324abae070318ab8e07030cab6e070304ab4e0702f8ab2e0702ecab0e0702e4aaee0702dcaaae0702d0aa8e0702c8aa6e0702c0aa2e0702b8a9ee0702b4a9ae0702aca98e0702a4a94e0702a0a8ee07029ca8ae070298a84e070294a7ee070290a7ae07028ca74e07028ca6ee070288a68e070288a60e070288a5ae070288a54e070288a4ce070288a44e070288a3ce07028ca34e070290a2ce07030d86a5389381c0c361a98e1ce07031188a8384b81c0c6632ace08e07032190af37fb81c0cb65ad8df4e0703489e8e07035c9dae07036c9c4e01000000000000000000000000000000000000000000000000000071b81c0de277381c0da27b381c0d627eb81c0d2281b81c0cd284381c0c6632ace1ce07030d86a5389b81c0c160a88e2ee070301809f38e381c0bf5fa74e42e0702f97c9b392b81c0be5f26ce52e070268a5ae070268a62e070268a6ae070268a70e070268a78e070268a7ee070268a86e07026ca8ce07026ca92e070270a96e070274a9ce070278aa2e070280aa6e070284aaae07028caaee070294ab2e070298ab6e0702a0ab8e0702acabce0702b4ac0e0702bcac2e0702c4ac4e0702d0ac6e0702dcac8e0702e8ac8e0702f4acae070300acae07030cacae07031cacce070328acce070338acae070348acae070358acae070368ac8e01b23a06c6f21b13ec6c5021b04186bf0a74381c0d23aec39d8e070324eb70f78381c0c33accd269107a381c0bd4abcd269117c381c0b74aa4ce67127e381c0b34a94ca651380381c0ae4a7d02813198c520ae0702a96991684b81c0a73a4cc2612391c763b1787381c0a36a2cbe5f249247e3f1a88b81c0a06a04c261289448226e0702756712a89b81c09a38a381c09728a381c09428a381c09228a381c08f289b81c08c289381c08a289381c087288b81c084288381c082287b81c07f286b81c07c286381c079285381c077283b81c075282b81c074281b81c073280b81c07227fb81c07127eb81c07027db81c06f27c381c0a7539b8dece07029d4e6e37a381c0a7539b4de4e07029d4e6d378381c0c46229d4e6d477381c0c46229d4e6d476381c0cc5f1b8dd6e070349786e375381c0d55d9bcdd0e07035d767039bc7dcee070361787149fc55cce07036978724a2435cae07036d7a744) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨32,48,488,512,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 28319 :=
  Segment.checked (readColumns 256 0xac3d5c8e070370eacf471381c0de522352aaf357a14aa6f25b9fcaa4f15f1ecaa0f2621e0a9af364a7d3e753a5c8642f8661cce8efd66a7d3e713a24924904669bce7f0a71381c0dd669b92752693449c8e070371a06d598c71cae07030d86a6531ad5cce0701ac9d0e0701a89d4e0701a89d8e0701a49dce0701a49e0e0701a49e6e0701a49eae0701a89eee0701a89f2e0701ac9f6e0701b09fce0701b4a00e0701b8a04e0701bca08e0701c0a0ce0701c8a10e0701d0a12e0701d8a16e0701e4a18e0701f0a18e0701fca1ae070208a1ce070214a1ce07021ca1ce070228a1ce070234a1ce070240a1ae07024ca18e07025ca16e070268a12e070274a692883b81c0a139dc8608e070290e812f97c7a02e0702a12892f97c6dfce0702b12913098465f6e0702c5297187bb81c0b63a745de8e0702ecea11578381c0c13a9c49d8e070320eab0f74381c0d13ab4286b1051acbfc6b4f71adbb46b6e41ae381c0de2ae381c0d92ae381c0d52aeb81c0d12aeb81c0ce2ae381c0ca2ae381c0c72ae381c0c42adb81c0c02adb81c0bd2ad381c0ba2acb81c0b82ac381c0b52abb81c0b32ab381c0b02aa381c0ae2a9b81c0ac2a8b81c0aa2a7b81c0a82a7381c0a72a6381c0a52a4b81c0a32a3b81c0a22a2b81c0a12a1381c0a029fb81c09f29e381c09f29cb81c09e29b381c09d299b81c09d298381c09c296381c09c294b81c09c292b81c09c290b81c09c28eb81c09d28cb81c0bf5fa74e2ae0702fd7e9e388381c0c06027ce16e07030582a1383b81c0c26128ce02e07030d86a637e381c0d369b198cab47ab81c0d4652c4ddce0703689c4e01000000000000000000000000000000000000000000000000000071b81c0de276b81c0da27a381c0d827db81c0d5280381c0d1283381c0cd285b81c0c6288381c0c964ac4e2ae0703198cab38cb81c0c46229ce3ce07030984a4391381c0c160a88e4ce070284a54e070280a5ce070280a64e07027ca6ce07027ca72e07027ca7ae07027ca80e07027ca86e07027ca8ce070280a92e070284a98e070288a9ee07028caa2e070290aa6e070294aaae07029caaee0702a4ab2e0702acab6e0702b4abae0702bcabce0702c4ac0e0702ccac2e0702d4ac4e0702e0ac6e0702e8ac8e0702f4acae070300acce07030cacce070318acee070324acee070334acee070344acee070354acee070364acee070378acce61b33c46cafa1b2c006c7051b1421d0e070344ec30b76381c0c93afcd66b0b78b81c0c14aecd2690b7ab81c0bb4ae4ce670b7d381c0b64ad4ca650b80381c0b14ac4ea751c8e4361afe7f381c0ac6aac6a350b85bf5fae0702a16a7198cb81c0a43a8c6230e070280e9d178bb81c09c3a5c562ae070264e8f2d96c4e26e0702552852994c4622e0702492750d86b81c08f397b81c08c293381c089291b81c086290b81c08328fb81c08128eb81c07e28e381c07b28d381c07828cb81c07528bb81c07328a381c070289381c06f287b81c06d286b81c06c285b81c06a284381c069283381c068282381c067280b81c06627fb81c06627e381c06527d381c06527c381c06427ab81c0a251190de6e0702894464378381c0a251190ddce07030984a3519951d8e07030984a3519951d4e070345a2c26128d4666573b81c0d466198dcae07036596673) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨32,48,464,512,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27825 :=
  Segment.checked (readColumns 256 0x2b30172381c0dc551e52af0071b81c0dd589d52ad005b9c4aa9005e9b8aa501611b0aa103639a4a9b056626934673a54259a662a3cae570f6726532644a1455c4e0703799a6349e475c6e0703759c62472381c0db67984dcce070371b8d86c341a0c0602814060773b81c05f274b81c05f275381c05f276381c05e277381c05e278381c05f279b81c05f27ab81c05f27bb81c06027cb81c06127e381c06227f381c063280381c064281381c065282381c066283b81c068284b81c06a285b81c06e286381c071286b81c074287381c077287b81c07b287b81c07e288381c081288381c084288381c088288381c08b287b81c08e287381c092286b81c095286381c098285381c09c284381c0a029f4a20ae070290e892581381c0a83a4c85fee0702b0e9b1f7e381c0b13a8471f0e0702dcea5197a381c0bd3aac55dee070314eaf1175381c0ce3acc2c6b5051adbfc6b8f81aebbc6bce81af3886bce070374abee070364abee070354abee070344abee070338abee070328abce07031cabce070310abae070308ab8e0702fcab6e0702f4ab4e0702e8ab0e0702e0aaee0702d8aace0702d0aa8e0702c8aa4e0702c0aa2e0702bca9ee0702b4a9ae0702aca94e0702a8a90e0702a4a8ae0702a0a84e0702a0a7ee07029ca78e07029ca72e070298a6ce070298a66e070298a5ee070294a58e070294a50e070298a48e070298a40e07029ca38e0702a0a30e0703158aa9389b81c0c6632ace1ee07031d8eae385381c0c964ac8e0ae0703359ab9380381c0cd27db81c0d327ab81c0d7276b81c0da271b81c0de2000000000000000000000000000000000000000000000000000071b81c0de277b81c0d927b381c0d627e381c0d4281381c0d1284381c0ce286b81c0c9289381c0c428bb81c0cc662e0e38e07032190b0390381c0c6632ace4ae07031188a8394b81c0c361a98e5ae070294a62e070290a6ae07028ca72e07028ca7ae070288a80e070288a88e070288a8ee07028ca94e07028ca9ae070290aa0e070294aa6e070298aaae07029cab0e0702a4ab4e0702a8ab6e0702b0abae0702b8abee0702c0ac2e0702c8ac4e0702d0ac6e0702d8acae0702e0acce0702ecacee0702f4ad0e070300ad0e07030cad2e070318ad2e070328ad2e070334ad2e070344ad2e070354ad2e070364ad2e070378ad0e31b43ac6cef31b33ec6cb021b24206c50d74b81c0cf3b0441dee070318ebf1379b81c0bf3ae455eee0702e4eb5167db81c0b43ac4de6f1680381c0af4aacd66b1682381c0aa4a94ce671584b81c0a64a7d02813198c521ee07028969b3f9fcc663168b3edf6e07027da93148a381c09b3a34b2591f8fc4e26e070261683238cb81c09539bcbe30e070248e30e07023ca2ee070230a2ee070224a2ce070218a2ce07020ca2ae070200a28e0701f4a26e0701e4a24e0701d8a20e0701c8a1ce0701bca18e0701b0a14e0701a8a0ee0701a4a0ae0701a0a06e070198a02e0701949fee0701909f8e0701909f4e070289446337c381c0a150988dece070285426237a381c0a150988de4e07030582a1509891e0e07030582a1509891dce0703218062376b81c0ce5e988dd6e0703497862375381c0d45e18cdd0e0703597a6439bca9cee0703617c654a0c79cae0703697c664) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨32,48,464,512,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 27892 :=
  Segment.checked (readColumns 256 0xafc05c8e0703715c704af401c6e070375686c4aebfd72692adbfd7e672ad3fd88642ac40192622ab4ae570166984ea7056725d2e5f3a84299c5e2a6cba5d0f71381c0de671756932f97c55c6e0703759c5c5a246dcae07036da05b49ec91cce070361b0d0682fd7e9d4e969dd0e0701689d2e0701689d6e0701649dae0701649dee0701689e2e0701689e6e0701689eae07016c9eee07016c9f4e0701709f8e0701749fce070178a00e070180a04e070184a08e07018ca0ce070190a10e07019ca14e0701a8a16e0701b4a18e0701c4a1ae0701d0a1ce0701e0a1ce0701eca1ce0701f8a1ee070208a1ce070214a1ce070224a1ce070230a1ae07023ca18e07024ca14e070258a12e070268a0ee070278a0ae070288a04e070298a892e7fb81c0ab3a4ca1f8e0702c0e9b237c381c0b63a8c7de8e0702f0ea71a78381c0c43ab455d4e070338eb10f1ad4246b7021ae3ec6baf41aebb06bce61afb846bee070370abee070360abee070354abee070344abee070338abee070328abce07031cabce070314abae070308ab8e070300ab6e0702f4ab2e0702ecab0e0702e4aaee0702dcaaae0702d4aa8e0702ccaa4e0702c8aa0e0702c0a9ce0702b8a98e0702b4a92e0702b0a8ee0702aca88e0702aca82e0702a8a7ce0702a4a76e0702a4a70e0702a4a68e0702a0a62e0702a0a5ae0702a0a54e0702a0a4ce0702a4a44e0702a8a3ae0703198cab38cb81c0c763ab4e2ae07032190b0388381c0ca652cce16e0703359ab9383381c0c9280b81c0d027db81c0d427ab81c0d7277381c0da271b81c0de2000000000000000000000000000000000000000000000000000072381c0de277b81c0d827bb81c0d627eb81c0d3281b81c0d1284b81c0cf287381c0cb289b81c0c728c381c0c228eb81c0bb291381c0ca652cce4ce07031d8eae395b81c0ab297b81c0a9299b81c0a729bb81c0a629db81c0a629fb81c0a52a1381c0a52a3381c0a52a4b81c0a52a6381c0a62a7b81c0a72a9381c0a72aab81c0a82abb81c0aa2acb81c0ab2adb81c0ad2aeb81c0af2afb81c0b02b0b81c0b22b1381c0b42b2381c0b62b2b81c0b92b3381c0bb2b3b81c0bd2b4381c0c02b4b81c0c32b5381c0c62b5381c0c92b5381c0cd2b5b81c0d02b5b81c0d42b5381c0d82b5381c0dc2b53846d2e71b4bb86d0f61b3bf86cd051b2c2c6c71075381c0cf3b0c55dee070314ebf197a381c0be3ae471f0e0702e0eb51e7e381c0b33abc81fee0702b8ea92281b81c0a93a8ce6732283b81c0a54a6ce2712485381c0a14a4cde6f2587381c09d4a24a620e070268e793189381c096389b81c09328a381c09028a381c08d28ab81c08a28ab81c08728a381c08428a381c081289b81c07d289b81c07a289381c076288b81c073288381c06f287381c06b286381c069285381c067284381c065283381c064281b81c063280b81c06127fb81c06027eb81c0a05017cdf6e07027d3e5e37cb81c09f4f978deee07027d3e5d37ab81c09f4f974de6e070301809f4f9751e2e0702fd7e9e4f1711dee0703217c5c377381c0ce5e174dd8e070365b2d15d9751d4e070351765d3a04a9d2e070359785e4a3c81cee0703617a5f4a6465cce0703697c604) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨32,48,416,512,32768,81920⟩ := (cutF 57344 (cutB 464 (cutF 45056 b0_ok (cutB 440 b1_ok b2_ok)) (cutF 45056 b3_ok b4_ok)) (cutB 464 (cutF 69632 (cutB 440 b5_ok b6_ok) (cutF 75776 b7_ok b8_ok)) (cutF 69632 (cutB 488 b9_ok b10_ok) (cutF 75776 b11_ok b12_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
