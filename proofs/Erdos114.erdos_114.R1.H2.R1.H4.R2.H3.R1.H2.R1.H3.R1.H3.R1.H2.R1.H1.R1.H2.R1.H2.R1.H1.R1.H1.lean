import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def b0 : Box := ⟨80,96,0,32,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26272 :=
  Segment.checked (readColumns 256 0x1fce0701a89f6e0701a89eee0701ac9e8e0702994c6b378381c0a6531b0ddae07030d86a6531b11d2e070349a4c46229d4e6d572381c0dd6c1b8db07016c1c45c073172b81c074273381c076273b81c078274381c07a273b81c07d273b81c080272b81c083271b81c086271381c08a271b81c0dc6523cdc8e0703717c95372b81c0db58280dcce0703689cee0703649cee0703649d0e0703609d2e07035c9d4e0703589d6e0703589d6e0703549d8e0703549e0e0703509f0e07034ca04e07034ca10e070348a18e070344a1ce070340a1ee07033ca20e070334a20e070330a20e07032ca20e070328a20e070328a1ee070324a1ce070324a1ae070324a18e070324a14e070324a10e070328a0ce07032ca08e070330a02e0703389fce0703409f6e0703489eee0703514098379b81c0d653a38ddce0703655888373b81c0dc58210d688115c9f857c7c1631ec5a8791701e05cae0701dc9d4e0701d89dce0701d89e2e0701d49eae0701d49f0e0701d49f8e0701d49fee0701d4a04e0701d4a0ae0701d4a10e0701d4a18e0701d4a1ce0701d8a22e0701d8a28e0701dca2ee0701e0a34e0701e4a38e0701e8a3ee0701eca42e0701f0a48e0701f8a4ce0701fca50e070204a52e07020ca56e070214a5ae07021ca5ce070228a5ee070234a60e07023ca62e070248a64e070254a66e070264a66e070270a68e07027ca6ae07028ca6ae07029ca6ae0702aca6ce0702bca6ce0702cca6ce0702dca6d0b85b81c0bc39ac2a14e070304e6b0a85381c0c739a42a14f57ab81c0cd49942612f47a3a9d4e070355662e7197bac65ce9196381c0da295381c0d5294381c0d1293381c0ce292381c0cb291381c0c9290381c0c628f381c0c428e381c0c328cb81c0c128bb81c0c028ab81c0bf289b81c0be288381c0be286b81c0be285381c0be283b81c0bf281b81c0c027fb81c0c127db81c0c327b381c0c6278381c0c9274381c0cf200000000000000000000000000071381c0de272381c0da272b81c0d7273381c0d4273b81c0d0274381c0cb275381c0c7276b81c0c3278381c0be27a381c0ba27cb81c0b627fb81c0b2283b81c0ad286b81c0a9288b81c0a528a381c0a128b381c09d28bb81c09928c381c09528cb81c09128d381c08e28d381c08a28db81c08628db81c08328d381c08028cb81c07c28c381c07a28bb81c07728b381c07528a381c073289b81c071288b81c06f288381c06d287381c06c286381c06a285381c069284381c067283381c066282381c065280b81c06327f381c06227e381c06127c381c06127ab81c060279381c05f277381c05e274b81c05e272381c05d26c1745985d1641745c4e064a4d265d376b81c0d964a4d265d47ab81c0d264978df8e070341a0c06027d3e5e581381c0c060281405f483b81c0c0602814060486381c0a150984e20e070289446338ab81c0a351994e32e07028d466638e381c069290381c06b291b81c06d293b81c070295381c073296b81c075298381c078299b81c07b29ab81c07d29c381c08029db81c08329eb81c0852a0381c0872a1381c08a2a2b81c08c2a3b81c08f2a4b81c0922a5381c0952a6381c0982a6b81c09b2a7b81c09e2a8381c0a12a8b81c0a42a9381c0a72a9b81c0aa2aa381c0ad2aa381c0b02aab81c0b32aab81c0b62ab381c0b92ab381c0bc2ab381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨80,96,32,64,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26621 :=
  Segment.checked (readColumns 256 0x82381c061280381c06127e381c06127cb81c06127a381c0a150988de0e0702854262375b81c0c160a894463472b81c0d96cb45a2c160a89446366d1905b465172381c066274381c068275b81c069276b81c06b277b81c06d278381c06f278b81c071278b81c073278b81c075278b81c078278381c07b277b81c07e276b81c081275b81c084274b81c088274381c08d274381c0ba5d24cdd2e070349749b374b81c0d6275381c0d5275b81c0d5276381c0d4276381c0d4276b81c0d3276b81c0d3277381c0d2277381c0d2277381c0d2277381c0d2277b9dcee070344de0e0703449e6e0703449ece0703449f0e0703449f4e0703449f8e0703449fae0703449fae0703449fae0703449fae0703449f8e0703489f6e0703489f4e07034c9f0e0703509ece0703549e6e0703589e0e0703609d8e0703689cce0703708154931592385728a161a1c5a68416fa0c5c8e0702049d0e0702009d8e0701fc9e0e0701f89e6e0701f49eee0701f09f4e0701ec9fae0701eca02e0701eca08e0701eca0ee0701eca14e0701eca1ae0701eca20e0701eca26e0701f0a2ce0701f0a30e0701f4a36e0701f8a3ce0701fca42e070200a46e070208a4ae07020ca4ee070214a52e07021ca56e070224a58e07022ca5ce070234a60e070240a62e070248a66e070254a68e07025ca6ae070268a6ee070278a6ee070284a70e070294a72e0702a4a72e0702b4a74e0702c4a74e0702d8a750d86b81c0bb39d4361ae070300e750d86b81c0c639d4361af67b381c0cc49cc3218f67b3add6e070351670e719bc4220ea29ab9c668e070364a64e07034ca62e07033ca5ee07032ca5ae070320a58e070314a54e070308a52e070300a4ee0702f4a4ae0702eca48e0702e4a44e0702e0a40e0702d8a3ce0702d4a38e0702d0a34e0702cca30e0702c8a2ae0702c8a24e0702c8a20e0702c8a1ae0702c8a14e0702cca0ce0702cca06e0702d09fee0702d89f6e0702e09ece0702ec9e2e0702fc9d8e0703109cae07032c800000000000000000001c4e0703789c8e0703709cae07036c9cce07036c9cce0703689cee0703609cee0703549cee0703449cee0703309d0e07031c9d2e07030c9d8e0702f89dee0702e49e4e0702d09ece0702c09f6e0702aca00e07029ca08e070288a10e070278a14e070268a18e070258a1ce070248a1ee070238a1ee070228a1ee07021ca1ee07020ca1ce070200a1ce0701f8a1ae0701f0a18e0701e4a16e0701dca14e0701d4a12e0701cca10e0701c8a0ce0701c0a0ae0701b8a06e0701b4a02e0701ac9fee0701a89fae0701a49f6e07019c9f0e0701989ece0701949e6e0701909dee07018c9d8e07018c9d0e0701889c4e0701849aa6116598058e6017138190944a180ddae0703658e944a1811e8e07034d90944a1811f6e070345a2c160a854261580b81c0c160a854261483381c0c160a854262485b81c0a150988e20e070289446338ab81c0a251190e32e07028d466638f381c067291381c069293381c06b294b81c06d296b81c06f298381c072299b81c07429b381c07729cb81c07929e381c07b29f381c07e2a0b81c0802a2381c0822a3381c0842a4b81c0862a5b81c0892a6b81c08c2a7b81c08f2a8b81c0912a9381c0942aa381c0972aab81c09a2abb81c09d2ac381c0a02acb81c0a32ad381c0a62adb81c0a92ae381c0ac2aeb81c0af2aeb81c0b22af381c0b52af381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨80,96,0,32,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28418 :=
  Segment.checked (readColumns 256 0x7f381c05a27db81c05a27c381c09d4e968de8e0702753a5a378b81c09e4f16cddae0702fd7e9e4f16d1d2e070361b0d0682fd7e9e4f1719c8e070375aa5d36b1785ae5f16f9805c8e0701849cce07018c9cee0701909cee0701989cee0701a09cce0701a89cae0701b09c6e0701bc9c8e0701c49cae070365aa74373b81c0d8651dcdd0e07035d847b375381c0d55d9fce5b1e76381c0d45a2112631b76b81c0d3562292691877b81c0d14fa5126d1578381c0d039bc49e4e07033ce710e79b81c0ce39cc21f0ec76381c0cd49cc3218f67b381c0cb49cc3218e070328e72e070324a6ce070320a64e07031ca5ee07031ca58e070318a52e070314a4ee070314a4ae070314a46e070310a42e070310a3ee070310a3ce07030ca38e07030ca34e070310a30e070310a2ce070310a26e070314a22e070318a1ce07031ca16e070324a0ee07032ca06e0703349fee07033c9f4e0703489e8e0703554289376381c0d954a0cd607f15c1f057c7a1631e059e7616b9d45bc74171b81c073273b81c072275b81c072277b81c071279381c07127b381c07027cb81c07027eb81c070280381c070281b81c070283381c071284b81c071286381c072287b81c072288b81c07328a381c07428bb81c07528cb81c07628e381c07728f381c079290381c07a291381c07c292381c07e292b81c080293b81c082294381c085294b81c088295381c08b295b81c08e296381c091296b81c094297381c097297381c09b297b81c09f297b81c0a2298381c0a7298381c0ab298381c0af29842210e0702d0e610884381c0b9397c1e0ee0702f8e5d0783b81c0c4396c1a0cf379b81c0cb495c160af2793a5d2e07034d6550a853aca50ef1933b0648e070378a44e070360a40e070350a3ce070344a38e070338a34e070330a30e070328a2ae070320a26e07031ca22e070318a1ce070314a18e070314a12e070310a0ae070314a04e0703149fce0703189f4e0703209eae0703289dce0703389cae0703508000000000000000000000000000001c6e07036c9cee0703589d2e0703449d4e0703349d6e0703209d8e0703109dae0702fc9dce0702e89e0e0702d89e4e0702c49eae0702b09f0e0702a09fae070290a04e07027ca0ee07026ca16e07025ca1ee07024ca22e07023ca26e07022ca28e07021ca2ae070210a2ce070200a2ce0701f4a2ce0701e4a2ce0701d8a2ae0701cca28e0701c4a24e0701bca22e0701b0a20e0701a8a1ee0701a0a1ae07019ca18e070194a14e07018ca10e070188a0ce070180a08e07017ca04e070178a00e0701709fae07016c9f4e0701689f0e0701649eae0701649e2e0701609dce07015c9d4e07015c9cae0701589be5616a958596551629545c6e0703798456378b81c0d761231185647d381c0d161a351a57480b81c0c862a391c57484381c0be5f2713858486b81c0bf5fa753a7b3d965626e0702fd7e9e4f16d22ee0702793c5c38e381c09f4f974e40e070281405f392b81c0a150984e50e0702894463396381c065298381c067299b81c06a29bb81c06d29d381c06f29eb81c0722a0381c0752a1b81c0782a3381c07b2a4b81c07e2a6381c0812a7381c0842a8b81c0872aa381c08b2ab381c08f2ac381c0922ad381c0962adb81c0992aeb81c09d2af381c0a02afb81c0a32b0b81c0a62b1381c0aa2b1b81c0ad2b2381c0b02b2381c0b32b2b81c0b62b2b81c0b92b3381c0bc2b3381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨80,96,0,32,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 28459 :=
  Segment.checked (readColumns 256 0x7eb81c05327d381c09a4d14cdeee070269345337a381c0bd5ea693453478381c0bd5ea693453476b81c0cf67af57a9a4d14d5d2e07035da454372381c0dd69954da6944a1549ac5616e95c5c6e0701649cae0701689cce07016c9cee0701749cce07017c9cae0701809c8e07018c9c6e070194a671d72b81c06739c469cce070365b2d26930d86a5529a9e771874381c0d7669b527d1675381c0d5629c12811575b81c0d45f1cd2831576b81c0d25b9dd2851477b81c0d1581ed2871278b81c0cf54a012871179b81c0ce5021d2890e7a381c0cd3a2425f0f2793b1d8e07032d68912893e5f2ec76381c0ca5a1c4622f87c381c0c94a1c4622e07031ce84e070318a7ee070314a76e070310a6ee07030ca68e07030ca62e070308a5ce070308a56e070304a50e070304a4ce070304a48e070304a44e070304a40e070304a3ce070304a36e070308a32e07030ca2ce07030ca28e070310a20e070318a1ae07031ca14e070324a0ce07032ca02e0703349f8e0703409eae0703509dae07036094a8615720456a7d15e1ec58a791669dc5aa7616d9d45c074172b81c073274381c072276381c071278381c071279b81c07027bb81c07027d381c07027eb81c070280381c070281b81c071283381c071284b81c071286381c072287b81c073288b81c07428a381c07528b381c07628cb81c07728db81c07928eb81c07b28f381c07d290381c07f291381c081291b81c084292381c086292b81c089293381c08c293b81c08f294381c092294381c096294b81c099295381c09d295381c0a1295381c0a5295381c0a92954160ae0702b8e550582b81c0b3394c1208e0702e0e510482381c0bd393c0e06f178b81c0c3492c0a04f178b81c0ca491ba9d2e070348e4508843bca40f418f3c0636e418cb81c0dc28bb81c0d828a381c0d5289381c0d2288381c0d0287381c0cf285b81c0cd284b81c0cc283381c0cc281b81c0cc280381c0cc27e381c0cd27c381c0ce279381c0d0275b81c0d52000000000000000000000000000000000072381c0db273b81c0d4275381c0d0275b81c0cb276b81c0c6276b81c0c1277381c0bc277b81c0b7277b81c0b2278b81c0ad279381c0a927ab81c0a427c381c0a027db81c09b27fb81c097281b81c093283b81c08f285b81c08b286b81c087287b81c083288381c07f288b81c07c289381c078289381c075288b81c072288381c06f287b81c06d287381c06a286b81c068286381c066285b81c064284b81c063284381c061283381c05f282381c05e281381c05d280381c05b27f381c05a27e381c05927cb81c05827b381c057279b81c056278381c056276b81c055274b81c054272b81c0542701505b25316794c58e5316094c5c8e0703797a54379381c0d75d150df6e0703497255381381c0cc5ca1d0e55484b81c0c65da251257487b81c0be5f271385848a381c0bf5fa753a7b3d965632e0702fd7e9e4f1f4fa5b58f381c09e4f1f4fa6d36971644e07027d3e5e393b81c0a050180e56e0702854262397b81c0a251190e64e070291486739b381c06a29cb81c06d29eb81c0702a0381c0742a1b81c0782a3381c07b2a4b81c07f2a6381c0832a7b81c0862a9381c0892aab81c08c2ac381c0902ad381c0932ae381c0972af381c09a2b0381c09d2b1381c0a02b1b81c0a32b2b81c0a62b3381c0a92b4381c0ac2b4b81c0af2b5381c0b12b5b81c0b42b5b81c0b72b6381c0ba2b6b81c0bd2b6b81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨80,96,32,64,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 28385 :=
  Segment.checked (readColumns 256 0x208e07014ca02e0701489fae0701489f2e070265325237ab81c0994c948de2e0702f57a9a4d14d1d8e0702f57a9a4d14d1cae07036db4d66b349a4ca652e572974b9521b0964b1509b255171b81c056274381c057275b81c059276b81c05a277b81c05b278381c05d278381c05f278b81c061278381c063278381c065277b81c067277381c06a276b81c06c275b81c06f275b81c072276381c075277381c078277b81c0ae571ecde2e070351a8c8642c16080579381c0d56ab29768547a381c0d66b345a2ce6732d5c8b67ab81c0cb4ea64dece0703289eee0703249f0e0703209f0e07031c9f2e07031c9f6f47a3b5dae07031d1faee77381c0c63803c1e0e070318e08e070318a0ce070314a12e070314a14e070314a16e070314a18e070318a18e070318a16e070318a14e07031ca12e070320a10e070320a0ce070324a08e07032ca04e0703309fee0703389f6e0703409eee0703489e4e0703549d6e07036481568f15a2285768616220c59a8116a9fc5b87d1701f05cae0701e89d2e0701e49dae0701e09e0e0701dc9e8e0701dc9eee0701d89f6e0701d89fce0701d8a02e0701d8a08e0701d8a0ee0701d8a14e0701d8a1ae0701dca20e0701dca26e0701e0a2ce0701e4a30e0701e8a36e0701eca3ae0701f4a3ee0701f8a42e070200a46e070208a4ae070210a4ee070218a50e070220a54e07022ca58e070234a5ae070240a5ce07024ca60e070258a62e070264a64e070274a66e070284a66e070294a68e0702a4a68e0702b8a690a85381c0b239a42a14e0702dce690a85381c0bd39a42a14e07030ce670984bd1e8e0703292651d8ec2612f47a3a9d4e070349a630d86ba4a60ee1973a865ae07036ca56e070358a54e070344a50e070338a4ce07032ca4ae070320a46e070314a42e07030ca40e070304a3ce0702fca38e0702f4a34e0702f0a30e0702eca2ce0702e8a26e0702e4a22e0702e0a1ce0702e0a16e0702e0a10e0702e0a0ae0702e0a04e0702e49fce0702e89f6e0702f09ece0702f49e2e0703009d6e0703149c6e07032c800000000000000000000001c6e0703749cce070375bad9374381c0dc6e35cdd4e07036db6d5375b81c0d96cb48dd6e07033c9d8e07032c9d8e0703189dae0703049dae0702f09dae0702dc9dae0702c89dce0702b49e0e0702a09e6e0702909ece07027c9f4e07026c9fce07025ca04e07024ca0ae07023ca0ee07022ca12e07021ca14e07020ca16e070200a16e0701f4a14e0701e4a14e0701dca12e0701d0a12e0701c8a10e0701c0a0ee0701b8a0ce0701b0a0ae0701a8a08e0701a4a04e07019ca02e0701949fee0701909fae07018c9f6e0701849f2e0701809eee07017c9e8e0701789e2e0701749dce0701709d6e07016c9cee07016c9c6e0701689ba59169964594591621605c6e0703798259378381c0d860164df2e070349828d46965200e07032d848e4716920ce0702fd7e9d4e9f0f85a586381c0bf5fa793c5b489381c0bf5fa793c7d3e96d62ee0702793c5c38e381c09f4f974e42e07027d3e5e393381c0a05017ce56e0702854261397b81c063299b81c06529b381c06729d381c06929eb81c06c2a0381c06f2a1b81c0712a3381c0742a4b81c0772a6381c0792a7b81c07c2a9381c07e2aab81c0812ac381c0842ad381c0872ae381c08b2af381c08e2b0381c0912b0b81c0952b1b81c0982b2381c09b2b3381c09e2b3b81c0a12b4381c0a52b4b81c0a82b5381c0ab2b5b81c0ae2b6381c0b22b6b81c0b52b6b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨80,96,32,64,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 28074 :=
  Segment.checked (readColumns 256 0x82381c04c280381c04c27e381c0964b130df2e0702592c4b37ab81c0964b12cde2e0702ed76964b1311d8e0703399cbb5da592c4c572b81c0dc6ba49244c46b9345ae4e171381c04f273b81c050275381c051276381c052277381c053277b81c055277b81c057277b81c058277b81c05a277b81c05c277381c05f276b81c061276381c063276381c066276381c069277381c06b278381c06e278b81c072279b81c0d369b198cab559d55eae070351a8c763ab55a7a57b381c0d369b359ac65a9fd5f0e070351a8ce6731d528557cb81c0c74d244df4e0703189f6e0703149f8e0703109fcf67b3bddee070311202f078381c0c33823c9e4e07030ce10f47a381c0c3385b81c0c2286b81c0c2287b81c0c2288381c0c2288381c0c2288381c0c3288381c0c3287b81c0c3287381c0c4286b81c0c5285b81c0c6284b81c0c7283b81c0c8282381c0ca280b81c0cc27f381c0ce27cb81c0d127a381c0d4276381c0d82005125855c8d15ba20582851652085a28016c1f85ba7c171381c07a273381c079275381c078276b81c077278b81c07627a381c07627c381c07627db81c07527f381c075280b81c075282381c075283b81c076285381c076286b81c077288381c078289b81c07928ab81c07a28c381c07b28d381c07d28e381c07f28f381c081290381c083290b81c085291b81c087292b81c089293381c08c294381c08e294b81c091295381c094296381c098296b81c09b296b81c09f297381c0a3297381c0a7297c1e0ee0702b0e5f0783b81c0b139741e0ee0702d8e5d0783b81c0bc396c1a0ce070308e5906833cde6e070325257188c4160af2793a5d2e070349a530b85bb4a50f2193bb864ae0191b81c0d9290b81c0d4290381c0d128f381c0ce28e381c0cb28d381c0c928cb81c0c728bb81c0c528ab81c0c3289b81c0c2288b81c0c1287381c0c0286381c0c0284b81c0bf283b81c0bf281b81c0bf280381c0c027e381c0c127c381c0c227a381c0c4277b81c0c7274b81c0cb26fb4c400000000000000000000000001c8e0703709cee070371b8d8374b81c0db6db54dd6e070365b2d2376381c0d86c33cddae07032c9dae07031c9dce0703089dce0702f49dce0702dc9dce0702c89dce0702b49dce0702a09dee07028c9e0e07027c9e6e0702689ece0702589f2e0702489fae070238a00e070228a06e070218a0ae070208a0ce0701fca0ee0701eca0ee0701e0a0ce0701d4a0ce0701c8a0ae0701c0a0ae0701b8a08e0701b0a06e0701a8a04e0701a0a02e070198a00e0701949fce07018c9fae0701889f6e0701809f2e07017c9eee0701789eae0701749e6e0701709e0e07016c9dae0701689d4e0701649cee0701609c6e0701609bc5716b95c59a5616295857e56172381c0de5d958de2e07035d705737d381c0d25b95ce02e0703356e8844161210e07031d70894496521ce0702fd7eb75bab95c9d4e9ecf659789b81c0bf5fa753a7c3e169632e0702fd7e9e4f1f4fa5b58f381c09e4f1f4fa6d36971646e07027d3e5d394381c0a05017ce5ae0702814060398b81c0a150988e6ae070289446439cb81c06729e381c0692a0381c06c2a1b81c06f2a3b81c0732a5381c0762a6b81c0792a8381c07c2a9b81c07f2ab381c0822acb81c0842ae381c0872af381c08b2b0381c08e2b1381c0912b2381c0942b3381c0972b4381c09b2b5381c09e2b5b81c0a12b6b81c0a42b7381c0a62b7b81c0aa2b8381c0ad2b8b81c0b02b9381c0b32b9b81c0b62b9b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨80,96,64,96,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26806 :=
  Segment.checked (readColumns 256 0x210e07016ca08e07016ca00e07016c9f8e0701689eee0701689e6e0702793c5b376b81c0bf5fa793c5b473381c0d0682fd7e9e4f16d5b65c16d9745cce0701789d6e07017c9dce0701809e4e0701849e8e07018c9ece0701909f0e0701989f2e0701a09f4e0701a89f6e0701b09f8e0701b89f8e0701c49f6e0701cc9f6e0701d89f4e0701e49f2e0701f09eee0701fc9eae07020c9e6e07021c9e2e07022c9dee0702409dce0702589d8e07027c9dae0702d49dae0703249dce0703409dce0703489dce0703489dce0703489dce0703489dce0703489dce0703489dce0703489dce0703489dce0703489dce0703489dce0703489dce773b81c0d2377b81c0d2277b81c0d3278381c0d3278381c0d4278381c0d4278381c0d5277b81c0d6277381c0d7276381c0d8274b81c0da272b81c0dc200000060a645aa9416fa405c8e0702349d0e07022c9d8e0702249dee07021c9e6e0702189ece0702109f4e07020c9fae07020ca00e070208a06e070208a0ce070204a14e070204a1ae070204a20e070208a26e070208a2ce07020ca32e07020ca36e070210a3ce070214a40e07021ca44e070224a48e070228a4ee070230a50e070238a54e070240a58e070248a5ce070250a60e07025ca62e070268a66e070270a68e07027ca6ce070288a6ee070294a72e0702a4a74e0702b4a76e0702c4a78e0702d4a7b0e87381c0ba39ec3a1ce0702fce7b0e87381c0c539ec3a1cf77bb81c0cb49e43a1cf77bbadd6e07034d678e619dc4a24ea29d398672e070360a70e070348a6ce070334a6ae070324a68e070314a66e070308a62e0702fca60e0702f0a5ee0702e4a5ae0702dca58e0702d4a56e0702cca52e0702c4a50e0702bca4ce0702b4a48e0702b0a44e0702aca40e0702a8a3ce0702a4a38e0702a0a32e07029ca2ee07029ca28e07029ca24e070298a1ee07029ca18e07029ca10e0702a0a0ae0702a8a04e0702ac9fce0702b49f4e0702bc9eee0702c89e4e0702d49dce0702e49d2e0702f89c8e0703149b2d31000000000000071381c0de272381c0dc272b81c0db272b81c0da273381c0da273381c0da273b81c0d9273b81c0d9273b81c0d9273b81c0d9273b81c0da273b81c0da273381c0da273381c0d1273381c0c6273381c0be274381c0b8275b81c0b2277b81c0ac279b81c0a727bb81c0a227db81c09d27eb81c09927fb81c095280381c091280381c08d280b81c08a280b81c087280b81c084280b81c082280b81c080280381c07e280381c07c27fb81c07a27f381c07827eb81c07627e381c07527db81c07327cb81c07127c381c07027b381c06f27a381c06d278b81c06c277b81c06b276381c06a274b81c069272b81c06827019c5a26616499858a651713818a954a994dd8e0703698a954a9951e6e0703558a954a9951f2e0703358a6537fb81c0c26128d4665482381c0c26128d4665484b81c0a351998e1ce07028d4666389b81c0a45219ce2ee070291486838db81c06a290381c06b292381c06d294381c06f296381c070298381c072299b81c07429bb81c07629d381c07729f381c0792a0b81c07b2a2381c07d2a3381c07f2a4b81c0812a6381c0832a7381c0852a8381c0882a9381c08a2aa381c08d2ab381c08f2ac381c0922acb81c0952adb81c0982ae381c09b2af381c09d2afb81c0a02b0381c0a42b0b81c0a72b1381c0aa2b1b81c0ad2b2381c0b12b2381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨80,96,96,128,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26596 :=
  Segment.checked (readColumns 256 0x86381c057283b81c056281b81c05627fb81c05527d381c05527a381c09b4d954ddce07026d3655373b81c0cf67af97c9b4d9555b65616d9585cee07015c9dae0701609e2e0701649eae0701689f0e07016c9f6e0701749fae0701789fee070180a02e070188a04e07018ca08e070194a0ae0701a0a0ae0701a8a0ce0701b0a0ce0701bca0ce0701c4a0ce0701d0a0ae0701dca08e0701e8a06e0701f4a02e0702009fee0702109fae0702209f6e0702309f2e07024c9ece0702689e8e07028c9e4e0702b49e0e0702d89dee0702f89dee0703149dee0703289dee0703349dee0703409dee070365b2d1377381c0d2277381c0d2277381c0d3276b81c0d3276b81c0d3276381c0d4276381c0d4275b81c0d5275381c0d6275395cae070358dd2e472381c0d7374381c0d9273b81c0da272381c0dc200000000006a29c5bc9f171b81c09a274381c096276381c093277b81c091279b81c08f27bb81c08d27d381c08c27eb81c08b280b81c08a282381c08a283b81c089285381c089287381c089288b81c08928a381c08a28bb81c08b28cb81c08c28e381c08e28f381c08f290381c090291381c092292b81c094293b81c096294b81c098295b81c09a296381c09c297381c09f298381c0a2299381c0a5299b81c0a829ab81c0ab29b381c0ae29c381c0b229cb81c0b629d4361ae0702ece770d86b81c0c039dc361ae070314e790e873ddeee07032d2790e873ddeeeb75b81c0d359e398678ea19e394676e07035ca74e070344a74e070330a72e070320a70e070310a6ee070300a6ce0702f4a6ae0702e8a68e0702dca66e0702d0a64e0702c4a60e0702bca5ee0702b4a5ce0702aca5ae0702a4a56e07029ca52e070294a50e070290a4ce070288a48e070284a44e070280a40e07027ca3ae070278a36e070278a30e070274a2ce070274a26e070274a20e070278a1ae070278a14e07027ca0ee070280a08e070284a00e07028c9fae0702909f4e0702989ece0702a49e6e0702b09dee0702bc9d6e0702cc9cee0702e09c6e0702fc9b6cb10000000071b81c0de273b81c0dc274b81c0db275b81c0da276b81c0da276b81c0d9276b81c0d9276381c0d9275381c0d9273b95cae371b81c0d9473381c0d9273381c0d9273381c0da273381c0da272b81c0db272b81c0db272381c0dc271b81c0dd271381c0de206ab045beb4171b81c0ac273381c0a6274b81c0a0276381c09b276b81c097277b81c094278381c091279381c08e279381c08c279b81c08a279b81c08727a381c085279b81c083279b81c081279b81c07f279381c07e278b81c07c278381c07a277b81c079276b81c077276381c076274b81c074273b81c073272381c0722701c45ae701659bc58a6e1609b45c4e0601b49d6e07036d80964b1b11e2e07035980964b1b11eee070345806c37eb81c0ca60af178b75bab158974b9b1e04e07030d86b55aa994c6c583381c0c361a994c6c485b81c0a6531b0e1ee07029d4e6d38a381c0a7539b8e30e0702a1506f38e381c070290381c071292b81c073294b81c074296381c076298381c07729a381c07929c381c07a29db81c07c29fb81c07d2a1381c07f2a3381c0802a4b81c0812a6381c0832a7b81c0842a8b81c0862aa381c0882ab381c08a2ac381c08c2ad381c08f2ae381c0922af381c0942afb81c0972b0b81c09a2b1381c09d2b2381c0a02b2b81c0a32b3381c0a62b3b81c0aa2b4381c0ad2b4b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨80,96,64,96,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28505 :=
  Segment.checked (readColumns 256 0x84b81c04d282b81c04d280b81c04c27eb81c04c27c381c0964b130de6e0702592c4c377381c0bb5da592c4c473381c0d76bb399cbc5e25d2e4d66d1345b24e172b81c04f275381c050277381c051278b81c05227a381c05327b381c05527bb81c05627cb81c05827d381c05a27d381c05c27d381c05e27d381c06027d381c06227cb81c06427c381c06727bb81c06a27b381c06c27ab81c06f27a381c072279b81c075279b81c07927a381c07d27b381c08127bb81c08527c381c08d27cb81c0bf5fa74df2e07033d9ebd37d381c0d26930cdf4e07034da6cc663151f4e07034da6cd66b191f4e07031c9f4e07031c9f2e07031c9f2e07031c9f4f379bb5dae07031d1f4ed76b81c0c737dbb5dae07031cdf8ee77381c0c837eb81c0c827eb81c0c927eb81c0ca27eb81c0cb27e381c0cc27db81c0cd27cb81c0cf27bb81c0d027a381c0d3278381c0d5275381c0d92000005b260584921662345a88a16d21c5c085172381c083274381c082276381c080278381c07f279b81c07e27bb81c07d27d381c07d27eb81c07c280b81c07c282381c07c283b81c07c285381c07c286b81c07d288381c07d289b81c07e28b381c07f28c381c08028d381c08228eb81c08328fb81c085290b81c087291b81c089292b81c08b293381c08d294381c090295381c092296381c095296b81c098297b81c09b298381c09e299381c0a1299b81c0a529a381c0a929ab81c0ad29b42e16e0702c4e6f0b85b81c0b639bc2e16e0702f0e6f0b85b81c0c239b42e16f57ab81c0c949b482410b85bd5eaea75381c0d269ac3e1ee929a3b4666e9199381c0da298b81c0d4298381c0d0297b81c0cc296b81c0c8296381c0c5295b81c0c2294b81c0bf294381c0bd293381c0ba292b81c0b8291b81c0b6291381c0b5290381c0b328f381c0b128e381c0b028d381c0af28c381c0ae28b381c0ae289b81c0ad288b81c0ad287381c0ac286381c0ac284b81c0ac283381c0ad281381c0ae27fb81c0af27db81c0b127bb81c0b3279b81c0b5277381c0b8274b81c0bc271b81c0c226cb3040000000000000001c8e0703749d0e472381c0d9375395cae070360dd4e572b81c0d6375ba1d0e572b81c0d6475b81c0d5275b81c0d5275b81c0d5276381c0d5276381c0d5275b81c0d5275b81c0d96cb48dd6e070365b2d26930d1d4e0702e89d4e0702cc9d2e0702b49d0e07029c9d4e0702889dae0702749e0e0702649e6e0702509eee0702409f2e0702309f6e0702209f8e0702149f8e0702049fae0701fc9fae0701f09fae0701e89fae0701e09fae0701d89f8e0701d09f8e0701c89f6e0701c09f4e0701b89f2e0701b49f0e0701ac9eee0701a49eae0701a09e8e07019c9e4e0701949dee0701909dae07018c9d4e0701889cee0701849c8e0701809c05f16c97c5a05e1641785845d171b81c0de5f974de0e0703617a5d37c381c0d35ea391c5e47fb81c0cd5f2391c5e482b81c0c4612fd7ebc5e2d96ca954a41205e885381c0c06027d3e7f3f979620e07030180a05017d22ae0702814080401c0e05f58d381c0a050180e3ee0702854261391b81c0a150988e50e0702894463396b81c064298b81c06629ab81c06829cb81c06a29eb81c06c2a0b81c06e2a2b81c0702a4381c0722a6381c0742a7b81c0772a9381c0792aa381c07b2abb81c07e2ad381c0802ae381c0832af381c0862b0381c0892b1381c08c2b2381c08f2b3381c0922b4381c0952b4b81c0982b5b81c09c2b6381c09f2b7381c0a22b7b81c0a52b8381c0a92b8b81c0ac2b9381c0b02b9381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨80,96,64,96,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28128 :=
  Segment.checked (readColumns 256 0x84381c047282b81c046280b81c04627e381c09349918df0e07024d2646379b81c0ba5d24d2646477381c0ba5d24d2646473381c0dc6e35daecd66ae9749349919db08f479189b047172381c048275381c049276b81c04a278381c04b279b81c04c27ab81c04d27b381c04f27c381c05027c381c05227cb81c05427cb81c05627cb81c05827c381c05a27bb81c05d27bb81c05f27b381c06227ab81c06427a381c06727a381c06a27a381c06d27b381c07127bb81c07427cb81c07827d381c07c27db81c08327e381c08e27e381c0c763ab8dfae0703399cbb37eb81c0d0682fcdfae070345a2c137eb81c0d168b2994c247eb81c0c327eb81c0c327f3d9ecef77b81c0c347fbbddee070349a4cb65b1d8ec562b0de00f078381c0c4380bc1e0e070310e02f078381c0c5381381c0c5281381c0c6281381c0c7280b81c0c8280381c0c927f381c0cb27e381c0cd27d381c0cf27b381c0d1279381c0d4275b81c0d9200000056a7457a94163a3859e8b16b2205b88517020c5cae0702049d2e0702009d8e0701f89e0e0701f49e8e0701f49eee0701f09f6e0701f09fce0701eca02e0701eca08e0701eca0ee0701f0a14e0701f0a1ae0701f4a20e0701f8a26e0701fca2ae070200a2ee070208a32e070210a36e070214a3ae07021ca3ee070224a42e070230a46e070238a4ae070240a4ce07024ca50e070258a52e070264a56e070270a58e070280a5ae07028ca5ee07029ca60e0702b0a610884381c0b0398c2210e0702d4e630884381c0bb39842210e070304e6126934723908843d1e8e070321a5f1b8dc1e0ef379ba5d2e070345a5d0d86bb0a5af01963b0656e070374a52e07035ca50e070348a4ee070338a4ae07032ca48e070320a46e070314a42e07030ca40e070300a3ce0702f8a3ae0702f0a36e0702eca32e0702e4a30e0702e0a2ce0702dca28e0702d8a22e0702d4a1ee0702d0a1ae0702d0a14e0702d0a0ee0702d0a08e0702d0a02e0702d09fce0702d49f6e0702d89eee0702e09e4e0702e89dae0702f49d0e0703049c0c710000000000000000000072b81c0dc275395cae070364dd8e673381c0d7376b99cce070354ddae673381c0d4376ba5d2e673381c0d4476b81c0d3276b81c0d3276b81c0d3276b81c0d96cb59acd2476b81c0d86c340ddae070365b2d2693111d8e07035daecd66ae51d8e0702c89d6e0702ac9d4e0702989d0e0702809d2e0702709d6e07025c9dce07024c9e2e0702389e8e0702289ece07021c9f0e07020c9f2e0702009f2e0701f09f2e0701e89f4e0701dc9f4e0701d49f2e0701cc9f2e0701c49f2e0701bc9f0e0701b49eee0701b09ece0701a89eae0701a09e8e07019c9e6e0701989e2e0701909dee07018c9dae0701889d6e0701849d0e0701809cce07017c9c6e0701789be5d16d1745a45c1651705865b15e96c5c8e070379725b378381c0d75a96cdf2e07034d665c380381c0ce59a21105c483381c0c95a225125d486381c0c35aa25125d488b81c0c0602e170b05827d3e7f3f979e2ee07030180a05017d238e07030180a05020100703817da42e0702814060392b81c0a150984e54e0702854262397b81c0a251190e68e07028d466539c381c06729e381c06a2a0381c06c2a2381c06f2a4381c0712a6381c0732a7b81c0762a9381c0792aab81c07b2ac381c07e2adb81c0802af381c0832b0b81c0862b1b81c0892b2b81c08b2b3b81c08e2b4b81c0912b5b81c0942b6b81c0972b7b81c09a2b8381c09d2b9381c0a02b9b81c0a32bab81c0a72bb381c0aa2bbb81c0ad2bc381c0b12bc381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨80,96,96,128,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 28213 :=
  Segment.checked (readColumns 256 0x218e070124a10e070124a08e0701209fee0701209f6e070251284837ab81c0944a11cddee0702e974944a11d1cee07035daecd66ae974944a1219b44816d1205cce0701249d8e0701289e0e07012c9e8e0701309eee0701349f4e0701389fae0701409fee070144a00e07014ca04e070154a06e070158a08e070160a08e070168a0ae070174a0ae07017ca08e070184a08e070190a06e070198a04e0701a4a02e0701b0a00e0701bc9fce0701c89fae0701d49f8e0701e49f6e0701f89f4e07020c9f4e0702289f4e0702449f4e0702689f6e0702909f6e0702b89f6e0702d49f4e0702ec9f4e0702fc9f4e070345a2c237cb81c0d269310df2e07034da6c637c381c0d46a31cdeee070351a8ce673211ece070355aacf67b251ecf0783add6e070355aad0683359aca77abbddeea75381c0d66b345a2ce6732ddeaea75381c0cd37a3a9d4e070338de6e974b81c0cf3793a5d2e070344de2e07034c9dce0703589d2e070364800000000176a5164a705a49616ca485be8f172381c08c274381c08a276381c089278381c087279b81c08627bb81c08527d381c08427f381c084280b81c083282381c083284381c083285b81c084287381c084288b81c085289b81c08728b381c08828c381c08928d381c08b28eb81c08d28fb81c08f290b81c091291b81c093292b81c095293b81c098294b81c09a295381c09d296381c0a0297381c0a3297b81c0a7298381c0ab299381c0af299c2612e0702cce690a85381c0b839ac2a14e0702f4e6b0a85381c0c339ac2a14f57ab81c0c949ac2a14f57aba9d4e07034966d0f87ba4a6ced19aba066ae070364a68e07034ca66e070338a64e070328a62e070318a60e07030ca5ee070300a5ce0702f4a5ae0702e8a58e0702dca56e0702d4a52e0702cca50e0702c0a4ee0702b8a4ae0702b4a48e0702aca44e0702a4a40e0702a0a3ce07029ca38e070298a34e070294a30e070290a2ce07028ca28e070288a22e070288a1ce070288a16e070288a10e07028ca0ae070290a04e0702909fee0702989f6e07029c9f0e0702a49e8e0702ac9e0e0702b49d8e0702c09d0e0702cc9c6e0702e09babe16832c40000000001cae0703749d6e0703649dee07035c9e4e0703589eae0703549ece0703509eee0703509f0e0703509eee0703509e8ea75381c0d4377b9dcee070350dd6e974395cae0703551d4e0703589d2e0703589d2e07035c9d0e0703609cee0703649cce07036c9c8e07037194b6371381c0de6aaacdb6a41702785c6e0702649cae0702549cee0702409d2e0702309d6e0702249d8e07021c9dae0702109dce0702089dee0702009dee0701f89dee0701f09dee0701e89dee0701e09dee0701d89dce0701d09dce0701cc9dae0701c49d8e0701c09d4e0701b89d0e0701b49cee0701b09c8e0701a89c4e0701a49bc6816d19c5a66616599458a6515f9905c6e0703797664377b81c0d85c190dece0703516e6437e381c0cf5c2391c64481381c0ca5d23d1e64484381c0c35e2412064486b81c0c2612cd66a351995624e07030984a35199522ee07028d466538db81c0a351998e40e07028d4666392b81c0a45219ce52e0702914868397381c06a299381c06b29b381c06d29d381c06f29f381c0712a1381c0732a3381c0742a5381c0762a6b81c0782a8b81c07a2aa381c07b2abb81c07d2ad381c07f2aeb81c0812b0381c0842b1381c0862b2381c0892b3381c08c2b4381c08e2b5381c0912b6381c0942b6b81c0982b7b81c09b2b8381c09e2b9381c0a12b9b81c0a52ba381c0a82bab81c0ac2bb381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨80,96,96,128,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27785 :=
  Segment.checked (readColumns 256 0x218e07010ca10e07010ca08e0701089fee0701089f4e070245224137ab81c09148904ddee0702e57291489051cee07035daecd66ae57291489059b24116c9085cce0701089d6e07010c9e0e0701109e6e0701149eee0701189f2e07011c9f8e0701249fae0701289fee070130a00e070134a02e07013ca04e070144a04e07014ca04e070154a04e070160a04e070168a02e070174a00e07017c9fee0701889fce0701949fae0701a09fae0701ac9f8e0701b89f8e0701c89f8e0701dc9f8e0701f09fae0702089fae0702289fce0702489fce0702709fce0702989fce0702bc9fce0702d09fae0702e49fae0703399cbc37e381c0d0682fcdf8e070345a2c137db81c0d168b08df6f47a3b5dae070349a4c457d3cde6ed76b81c0d369b155f4ed76b81c0d46a3399cc757cbb1d8e070351a8ce673215f2ec76381c0d56ab3d9ec957c3b1d8e070359acd168b2d5eeeb75b81c0cd37aba9d4e07033cde6e0703449e0e0703509d4e0703648000000000160ac16227059a9616aa445b68e17022c5cae0702249d2e07021c9dae0702189e2e0702149e8e0702109f0e07020c9f6e07020c9fee070208a04e070208a0ae070208a10e07020ca16e070210a1ce070214a20e070218a26e070220a2ae070224a2ee07022ca32e070234a36e07023ca3ae070244a3ee07024ca42e070258a46e070264a4ae07026ca4ee070278a50e070288a54e070294a56e0702a4a590683381c0ad396c1a0ce0702c8e5d0783b81c0b639741e0ee0702f0e5d0783b81c0c2397c964b1b8dc1e0ef379b81c0c8697c6e370783bcde6e974b81c0d1697c361aec2973c065cec196b81c0dd296b81c0d6296381c0d1295b81c0cd295381c0c9294b81c0c6294381c0c3293b81c0c0292b81c0bd292381c0bb291b81c0b9291381c0b7290381c0b528fb81c0b328eb81c0b128e381c0b028d381c0ae28c381c0ad28b381c0ac28a381c0ab289381c0aa288381c0aa286b81c0a9285b81c0a9284381c0a9282b81c0a9281381c0aa27fb81c0ab27e381c0ac27c381c0ad27a381c0af278381c0b2276381c0b4273b81c0b8271381c0bc26db0c400000000000001cce0703709dae0703609e2e0703589e8e0703549eee0703509f2e07034c9f6e07034c9f8e0703489fae0703489f8ee7739dcee07034d1f0ec76381c0d33783a1d0e07034cdd6e0703509d6e0703549d4e0703589d2e07035c9d0e0703649cce07036990b2372b81c0dc68aa0dc6e070375aea136e26c5be96171381c092272381c08e273381c08a273b81c086274b81c084275381c081275b81c07f275b81c07d276381c07b276381c079276381c077276381c075275b81c073275b81c072275381c070274b81c06e274381c06d273b81c06c272b81c06a272381c069271381c06826f99c5b86616c1945a66416619058c6316018857462171b81c0de5a988ddee07035d626237bb81c0d35718cdfce07033d5a63382381c0cb56a211063484b81c0c7572251264487381c0c157a291464489b81c0ba58994e30e07030984b359a8d466558eb81c0a351998e44e07028d4666393b81c0a45219ce56e0702914868398381c0a5529a4e6ae0702994c6b39cb81c06d29eb81c0702a0b81c0722a2b81c0742a4b81c0762a6b81c0782a8b81c07a2aab81c07c2ac381c07e2adb81c0802afb81c0822b0b81c0842b2381c0862b3b81c0882b4b81c08b2b5b81c08d2b6b81c0902b7b81c0932b8b81c0962b9b81c0992ba381c09c2bb381c09f2bbb81c0a22bcb81c0a62bd381c0a92bdb81c0ac2be381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨80,96,0,128,32768,73728⟩ := (cutB 64 (cutF 53248 (cutB 32 b0_ok b1_ok) (cutB 32 (cutF 63488 b2_ok b3_ok) (cutF 63488 b4_ok b5_ok))) (cutF 53248 (cutB 96 b6_ok b7_ok) (cutB 96 (cutF 63488 b8_ok b9_ok) (cutF 63488 b10_ok b11_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
