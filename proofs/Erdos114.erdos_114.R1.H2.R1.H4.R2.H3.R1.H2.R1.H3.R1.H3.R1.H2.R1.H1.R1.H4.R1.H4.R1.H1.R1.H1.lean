import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
def b0 : Box := ⟨240,256,0,32,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26890 :=
  Segment.checked (readColumns 256 0x288e0701d4a84e0701cca7ee0701c4a78e0701c0a72e0701b8a6ce0701b0a64e0701aca5ee0701a4a58e0701a0a50e070198a4ae070194a42e07018ca3ae070188a32e070184a2ae070180a22e07017ca1ae070178a12e07027d3e5d382381c09e4f170e00e0702793c5c37d381c0bf5fa793c5b47ab81c0bf5fa793c5b477b81c0d0682fd7e9e4f16d5cce070375a4974b96d1a25c1689705b85d173381c05d275b81c05e277381c05f278b81c06027a381c06127bb81c06327cb81c06427db81c06527eb81c06727f381c069280381c06a280b81c06c281381c06e281381c070281b81c072281b81c074281b81c077281381c079281381c07c280b81c07f280381c08227f381c08527e381c08827cb81c08c27b381c091279b81c097278381c09d277381c0a4276381c0ac275b81c0b6275b81c0c0275b81c0c9275b81c0d1275b81c0da6d350dd6e0703549d6e0703549d6e0703549d6e0703549d6e0703549d4e0703589d4e0703589d2e0703589d2e07035c9d2e673391c8e07035d1d0e472381c0d8374381c0d9273381c0db272381c0dc20000000000006daf05c4e0702c89cee0702b09d6e0702a09dee0702909e6e0702849ece07027c9f4e0702749fae07026ca02e070268a08e070264a0ee070260a16e070260a1ce07025ca22e07025ca28e070260a2ce070260a32e070264a36e070268a3ae07026ca40e070270a44e070278a48e07027ca4ce070284a50e07028ca52e070294a56e07029ca5ae0702a4a5ee0702aca60e0702b8a64e0702c4a66e0702d0a6ae0702dca6ce0702eca6ee0702fca70e07030ca72e070320a74e070338a76e070354a78e119e384678e070364a78e070340a76e070328a74e070314a72e070300a70e0702f0a6ee0702e0a6ce0702d4a6ae0702c4a68e0702b8a64e0702aca62e0702a4a5ee070298a5ce070290a58e070288a54e070280a52e070278a4ee070270a4ae07026ca46e070264a42e070260a3ee07025ca3ae070254a34e070250a30e070250a2ae07024ca24e07024ca1ee07024ca18e07024ca12e070250a0ce070250a06e070254a00e0702589f8e07025c9f2e0702649ece07026c9e4e0702749dee07027c9d6e07028c9cee0702989c6e0702b09bab4100000000071b81c0de273b81c0db275381c0da275b81c0d9276b81c0d8276b81c0d7276b81c0d6276b81c0d6276381c0d6275b95cae070354dd4e0703549d4e0703549d4e0703549d6e0703549d6e0703549d4e0703589d4e0703589d4e0703589d4e0703589d4e07035c9d2e07035c9d2e0702fc9d0e0702b09d0e0702849d2e0702649d8e07024c9dee07023c9e2e07022c9e8e0702209ece0702149eee0702089f2e0702009f4e0701f49f4e0701ec9f6e0701e09f6e0701d89f4e0701d09f4e0701c89f2e0701c09f0e0701bc9eee0701b49eae0701ac9e8e0701a89e2e0701a09dee07019c9d8e0701989d2e0701949cae0701909bc6316898859a611713819e61275b81c0d967184de2e070341a0c86430180a0501819eee07030180a0501811f8e07030180a050181202e0702854261382b81c0a150984e12e0702854262386b81c062288b81c06328ab81c06428cb81c06528eb81c067290b81c068292381c069294381c06b296381c06c297b81c06d299b81c06f29b381c07029cb81c07229eb81c0732a0381c0752a1b81c0762a3381c0782a4b81c07a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨240,256,32,64,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26596 :=
  Segment.checked (readColumns 256 0xa1381c07729fb81c07529eb81c07329d381c07129c381c06f29ab81c06d299b81c06b298381c068296b81c066295381c064293b81c063291b81c061290381c06028e381c05e28c381c05d28a381c05c288381c05a285b81c059283381c09c4e160e04e070271385837e381c0be5f271385747b381c0be5f2713857478381c0cf67af97c9c4e15d5cee070371a65736915c5a45716f95c5d0e0701609dae0701649e2e0701649e8e0701689f0e07016c9f6e0701709fae070178a00e07017ca04e070180a08e070188a0ce07018ca10e070194a12e07019ca14e0701a4a18e0701a8a1ae0701b4a1ae0701bca1ce0701c4a1ce0701d0a1ce0701d8a1ce0701e4a1ce0701eca1ce0701f8a1ae070208a16e070218a10e07022ca0ae07023ca02e0702509fce0702649f4e0702789eee0702909e8e0702a49e2e0702bc9dee0702d49dae0702ec9d8e0703049d8e0703189d6e07032c9d6e07033c9d6e0703489d4e0703509d4e07036db6d6374b81c0d7274b81c0d8274381c0d8273b81c0d9272b81c0db271b81c0dd2000000000000000006db085c6e0702e09d2e0702c89dce0702b89e4e0702a89ece0702a09f4e0702949fce070290a04e070288a0ae070284a10e070284a16e070284a1ce070284a22e070288a28e070288a2ce07028ca32e070290a36e070294a3ae070298a40e0702a0a44e0702a4a48e0702aca4ce0702b4a50e0702bca54e0702c4a56e0702d0a5ae0702dca5ee0702e8a62e0702f4a64e070304a68e070314a6ae070324a6ce07033ca6ee070354a72e119cb84672e070364a72e070344a72e07032ca72e070318a72e070304a70e0702f0a70e0702e0a6ee0702d0a6ee0702c0a6ce0702b4a6ae0702a8a68e07029ca64e070290a62e070288a60e07027ca5ce070274a5ae07026ca56e070264a54e07025ca50e070254a4ce070250a48e070248a44e070244a40e070240a3ce070238a38e070234a32e070234a2ce070230a26e070230a22e070230a1ce070230a16e070230a10e070234a0ae070234a04e0702389fce0702389f6e07023c9f0e0702449eae0702489e2e0702509dce0702589d4e0702609cce07026c9c4e07027c9b6a415eac0400001c6e0703789d2e07036c9dce0703649e2e0703609e8e07035c9ece0703589f0e0703549f4e0703549f6e0703509f8e0703509fae0703509fae0703549f8e0703549f6e0703549f0e0703549eae0703549e0e0703549d6e874395cae0703591d4e0703589d2e0703589d2e07035c9d2e07035c9d0e0703609d0e0703649cee0703649cce0703689cae07036d70ad372381c0dc64a84dc6e070375ac9b371381c096271b81c092273381c08e274b81c08b275b81c088276381c086277381c083277381c081277b81c07e277b81c07c277b81c07a277381c078277381c076276b81c075275b81c073275381c071273b81c070272b81c06f2701b45ac6c1671ac5946a1651a85d2e07036d949a4d1a51dee070359926937a381c0d168b2994c261291486867cb81c0c261291486847eb81c0c2612914868480b81c0a4521a0e0ae0702914868384b81c069286b81c06a288b81c06b28a381c06b28c381c06c28e381c06d290381c06e291b81c070293b81c071295b81c072297381c073299381c07429ab81c07529cb81c07729e381c0782a0381c0792a1b81c07a2a3381c07c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨240,256,0,32,53248,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 26280 :=
  Segment.checked (readColumns 256 0x28ae0701cca84e0701c0a80e0701b8a78e0701b0a72e0701a8a6ce0701a0a64e070198a5ee070190a56e070188a50e070180a48e070178a42e070174a3ae07016ca32e070164a2ae0702713858388b81c09b4d958e1ae07026d3655384b81c09a4d150e0ae0702f57a9a4d14d200e0702f57a9a4d14d1f6e07033d9ebd5ea65325257ab81c0d162948ddee07035d8c8c461451cee0703758e8c4614518e511659445a6521701485cae07014c9d4e0701509dae0701509e0e0701549e6e0701589eae0701609eee0701649f2e0701689f4e0701709f6e0701749fae07017c9fae0701809fce0701889fce0701909fce0701989fce0701a49fae0701ac9f8e0701b89f6e0701c09f2e0701cc9eee0701d89eae0701e49e6e0701f49e2e0702089e0e07021c9dee0702349dee07024c9dee07026c9e0e07028c9e0e0702b49e2e0702e09e2e0703089e2e070355aac9378b81c0d66b330de2e07035daece378b81c0d86c351a8cf478381c0d0278381c0d0278381c0d0277b81c0d1277badd6e773b81c0d1477b9dcee070348ddee773b81c0d337739dcee070350dd8e0703589d4e0703609cee07036c800000000000000019ac116dad45c4e0702b89cee0702a89d6e0702989dee0702909e6e0702849eee0702809f6e0702789fce070274a04e070274a0ae070274a0ee070274a14e070274a1ae070278a1ee070278a22e07027ca28e070280a2ce070284a30e07028ca34e070290a38e070298a3ce0702a0a40e0702a8a42e0702b0a46e0702bca4ae0702c8a4ce0702d4a50e0702e0a52e0702eca56e0702fca58e07030ca5ae070320a5ce070338a60e070354a60e1198b88660e070364a60e070344a5ee07032ca5ce070314a5ae070304a58e0702f4a56e0702e4a52e0702d8a50e0702c8a4ce0702c0a4ae0702b4a48e0702a8a44e0702a0a40e070298a3ee070290a3ae070288a36e070280a32e07027ca2ee070278a2ae070270a26e07026ca22e07026ca1ce070268a18e070264a12e070264a0ce070264a06e070264a00e0702689fae07026c9f2e0702709ece0702749e4e07027c9dce0702849d4e0702909cce07029c9c4e0702b09b8b11692ec40000000000001c8e0703749d4e0703649dae07035c9e0e0703549e4e0703509e6e07034c9e8e0703489e8e0703449e8e0703449e6e974b81c0d03793a5d2e070340de2e874381c0d0378381c0d0278381c0d0278381c0d0278381c0d0278381c0d1277b81c0d1277b81c0d1277b81c0d76bb34ddce07034da6c562aa91dae0702709d8e0702509d8e0702349d4e07021c9d4e0702089d8e0701f89dae0701ec9dee0701e09e2e0701d49e6e0701cc9e8e0701c09eae0701b89ece0701b09ece0701a89ece0701a09ece0701989eae0701909eae07018c9e8e0701849e4e0701809e2e0701789dee0701749d8e0701709d4e07016c9cee0701689c6e0701649bc581699605945716295c5c4e06115c9d6e070369828c4615d1e4e070355808c4615d1eee0703417e8b4595d1f8e0703257eb95cacd66a6532311858780b81c0be5f2b55a9c4e16160ae0702fd7e9d4e965214e0702753a59387381c09d4e968e24e0702793c5b38ab81c09f4f974e32e070281405f38eb81c060290b81c062292381c064294381c066296381c068297b81c06a299b81c06b29b381c06d29d381c06f29eb81c0712a0b81c0732a2381c0742a4381c0762a5b81c0782) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨240,256,32,64,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 28475 :=
  Segment.checked (readColumns 256 0x294e0701b8a8ee0701aca8ae0701a4a84e070198a7ee070190a78e070188a72e07017ca6ce070174a66e07016ca60e070164a5ae07015ca52e070154a4ae070150a42e070148a38e070144a30e070140a28e070261304f387b81c0974b938e14e07025d2e4d382b81c0bb5da592c4c47fb81c0bb5da592c4c47cb81c0ce672ed76964b1315e4e07035daece672ed76964b12d9d2e0703719e8d4692d19c8d4692c9a24b16d9305cae0701309d4e0701349dee0701389e4e0701389ece07013c9f2e0701409f6e0701449fce07014ca00e070150a04e070154a08e07015ca0ce070160a0ee070168a12e070170a14e070178a14e070180a16e070188a16e070190a18e070198a18e0701a4a16e0701aca16e0701b8a14e0701c4a10e0701d0a0ce0701e0a06e0701f0a00e0702009fae0702149f6e0702249f2e0702389eee07024c9eae0702649eae0702789eae0702909eae0702a89eae0702c09e8e0702d89e8e0702ec9e6e0703009e6e0703109e4e07031c9e2e070355aaca378381c0d76bb34ddee070361b0cf376b81c0d96cb44dd8e974b99cce070369b4d357539dcee572b81c0db6db595cce07036880000000000000000001b2b61702c05cee0702ac9d8e0702a09e0e0702989eae0702909f2e0702889fae070284a00e070284a06e070284a0ce070284a12e070284a18e070288a1ee070288a22e07028ca28e070290a2ce070294a30e07029ca36e0702a0a3ae0702a8a3ee0702b0a42e0702b8a46e0702c4a4ae0702cca4ee0702d8a50e0702e4a54e0702f0a58e070300a5ae070310a5ee070324a60e070338a62e070354a64e1199b88666e070364a66e070344a66e07032ca66e070314a64e070304a64e0702f0a62e0702e0a62e0702d0a60e0702c0a5ee0702b4a5ce0702a8a5ae07029ca58e070290a56e070284a52e07027ca50e070274a4ce07026ca4ae070264a46e07025ca42e070254a3ee07024ca3ae070248a36e070240a32e07023ca2ee070238a2ae070234a24e070230a1ee070230a18e070230a12e070230a0ee070230a08e070230a00e0702309fae0702349f4e0702389eee0702389e8e07023c9e0e0702449dae0702489d2e0702509cae0702589c09816e26c5aa9f1652944000001cce0703709dee07035c9e8e0703549f2e07034c9f8e070344a00e070340a04e070338a0ae070338a0ee070334a12e070334a14e070330a18e070330a1ae070330a1ce070330a1ce070334a1ce070334a1ce070334a16f57aba9d4e07033920af2793a5d2e07033d1e6ee773a5d2e07033d1dee0703409dee0703449dce0703489dae07034c9d8e0703517a97375b81c0d563a3cdd2e07035d9c8b373b81c0d86aa1cdcae07036db6d56ab2592b2592119c6e0702049c6e0701f89cae0701ec9d0e0701e09d4e0701d89d6e0701d09d8e0701c89dae0701c09dae0701b89dae0701b09dae0701a89d8e0701a09d6e07019c9d4e0701949d0e0701909cee07018c9c8e0701849c06016e17c5aa5e1669745905d171381c0de62970dd8e0703658890481711e4e0703558890481711eee07033d885c37e381c0d0682fd7e9e4f1f4fa5b680381c0bf5fa793c5b482b81c0bf5fa793c5b484b81c09e4f170e1ae0702793c5c388b81c09f4f974e2ae07027d3e5d38cb81c05e28eb81c05f290b81c060292b81c062294b81c063296b81c064298b81c06629ab81c06729cb81c06929eb81c06a2a0b81c06c2a2b81c06e2a4b81c06f2a6381c0712a7b81c0732) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨240,256,32,64,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 28570 :=
  Segment.checked (readColumns 256 0x296e0701b0a90e0701a4a8ce070198a86e070190a80e070184a7ae07017ca74e070170a6ee070168a68e070160a62e070154a5ae07014ca52e070148a4ae070140a42e070138a3ae070134a32e0702592c4b38a381c0954a928e1ee0702552a49385b81c0954a924e0ae0702e974944a121200e0702e974944a1b8dc4757cb81c0cd66b1188ba5d2512847679381c0d5652251247474b81c0db65221104646511859c4616c11c5c4e07011c9d0e07011c9d8e0701209e0e0701249e6e0701289ece07012c9f2e0701309f8e0701349fce070138a00e07013ca04e070144a08e070148a0ae070150a0ce070158a0ee070160a10e070168a10e070170a10e070178a10e070180a10e07018ca0ee070194a0ce0701a0a0ae0701aca06e0701b8a02e0701c89fee0701d89f8e0701e89f4e0701fc9f2e07020c9eee0702209eee0702349eee07024c9eee0702609eee0702789eee0702909eee0702a89eee0702c09ece0702d89ece0702ec9eae0702fc9e8e07030c9e6e07034da6c6379381c0d56ab24de2e070359accc3783b1d8e874381c0d76bb395dce773b81c0d96cb451d8e673381c0da6d3511d0e472381c0d930000000000000000000006badc5beb0172b81c0ac275381c0a9277b81c0a727a381c0a527bb81c0a427db81c0a427f381c0a3280b81c0a3282381c0a4283b81c0a4285381c0a5286b81c0a6287b81c0a7289381c0a828a381c0a928b381c0ab28c381c0ad28d381c0af28e381c0b128f381c0b4290381c0b6291381c0b9292381c0bd292b81c0c0293b81c0c4294b81c0c9295381c0ce296381c0d5296b8465ae2196b81c0d9296b81c0d1296b81c0cb296381c0c6296381c0c1295b81c0bc295b81c0b8295381c0b5295381c0b1294b81c0ad294381c0aa293b81c0a7292b81c0a5292381c0a2291b81c0a0290b81c09e290381c09c28f381c09a28e381c09828d381c09728c381c09528bb81c09428a381c092289381c091288381c090287381c090285b81c08f284381c08f282b81c08f281381c08f27fb81c08f27e381c09027cb81c09127ab81c091279381c093277381c094275b81c095273b81c097271b81c09926fa705b49f169a8c592aa10000000073b81c0dc278381c0d727b381c0d327db81c0d127fb81c0cf281381c0ce283381c0cd284381c0cc285b81c0cb286b81c0ca287b81c0ca288b81c0ca289b81c0ca28a381c0ca28b381c0ca28bb81c0cb28cb81c0cb28d3f5faee77381c0cc48dbf5faee77381c0cc48ebf9fcef77b81c0cd4903f1ecf0783add6e0703396470778b81c0cf393c29e0e07034154a1495431dee0703457692496c31dce070349888b496c39d8e0703519885495c49d4e070359a681493c59d0e070369b4d76bb51a8c8642bd5e7e873381c0da6d351a8c763ab95c7b672381c078271b81c075272b81c073273b81c070274b81c06e275381c06c275381c06a275b81c068275b81c066275b81c064275381c063275381c061274b81c060273b81c05f273381c05d272381c05c27016c5ba5a16c1645a25816515c58857171b81c0de6015cdd8e0703657a57379381c0d55ea29145747c381c0d15ea29145747e381c0cb5e95ce02e07030d7eb95cac964a552a2d1657782b81c0be5f2713857484b81c0be5f2713857486b81c09c4e160e22e070271385838ab81c09d4e964e32e0702753a5a38eb81c09e4f16ce42e07027d3e5d392b81c05e294b81c060296b81c061298b81c06329b381c06529d381c06629f381c0682a1381c06a2a3381c06c2a5381c06d2a7381c06f2a9381c0722) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨240,256,64,96,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26189 :=
  Segment.checked (readColumns 256 0x27ae0701eca76e0701e4a72e0701dca6ee0701d0a68e0701c8a64e0701c0a5ee0701b4a5ae0701aca54e0701a4a50e07019ca4ae070190a44e070188a3ee070180a38e070178a30e070174a2ae07016ca22e070164a1ae070160a10e07026d3656381b81c09b4d954dfce0702f97c9b4d9551eee0702f57a9a4d1511e0e07033d9ebd5ea693454573b81c0dc6a150da6934994c9a6541702693454274b81c054277381c055279b81c05527b381c05627d381c05727eb81c058280381c059281b81c05a283381c05b284381c05d285b81c05e286b81c060287b81c061288b81c063289381c06528a381c06728ab81c06928b381c06b28bb81c06d28c381c07028cb81c07228d381c07528d381c07728db81c07b28db81c07e28d381c08228c381c08628b381c08a28a381c08f288381c093285b81c098283381c09c281381c0a127eb81c0a627d381c0ab27b381c0af279b81c0b4278b81c0b9277381c0be276b81c0c2275b81c0c7275381c0cb275381c0ce274b81c0d2274381c0d5273b81c0d7272b81c0d9272381c0dc200000000000000000000000703085cee0702e89dae0702d89e4e0702c89eee0702c09f6e0702bc9fee0702b8a04e0702b4a0ce0702b4a12e0702b0a18e0702b4a1ee0702b4a24e0702b4a28e0702b8a2ee0702bca32e0702c4a38e0702c8a3ce0702d0a40e0702d8a46e0702e0a4ae0702e8a4ee0702f4a52e070300a56e07030ca58e07031ca5ce07032ca60e070340a62e070358a66e119a384668e070364a68e070348a68e070330a68e07031ca68e070308a68e0702f8a68e0702e8a68e0702d8a68e0702c8a66e0702bca66e0702aca64e0702a0a64e070294a62e070288a60e07027ca5ee070270a5ce070268a5ae07025ca58e070254a56e07024ca52e070244a4ee070240a4ce070238a48e070230a44e07022ca40e070228a3ae070224a36e070220a30e070220a2ae07021ca26e07021ca20e070218a1ae070218a14e070218a0ee070218a08e07021ca02e07021c9fce07021c9f6e0702209f0e0702249e8e0702289e2e07022c9dae0702309d2e0702349cae07023c9c091169a4c5809615ba6455e9e1072381c0de275b81c0db278b81c0d827ab81c0d627cb81c0d427eb81c0d2280381c0d0281b81c0cf283381c0cd284381c0cd285381c0cc286381c0cc287381c0cc288381c0cc288b81c0cd289381c0cd28a381c0ce28ab81c0d028b381c0d128bb81c0d328bb81c0d528c381c0d628d381c0d828db81c0d828eb81c0d928f3b9cce070368e38fa72b81c0db38c409c8e070370dc6e0703749c4e07037880017ca8163a8059a9a169a585b09216da3c5bc8c1702245c0871702145c0821702005ba7f16c9f45a47b1661e858e781619dc58476173b81c0dc60a6d3675476381c0d9609d4de0e070355807437a381c0d0601ccdf0e07032582b85c2b95c9a4d1cd9f8e0703158aa9549c9200e0703158aa9549c9206e0702a55272383b81c0aa551cce14e0702a95474387381c074289381c07528ab81c07628cb81c07728e381c077290381c078292381c079294381c07a295b81c07b297b81c07b299b81c07c29bb81c07d29db81c07e29f381c07f2a1381c0812) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨240,256,96,128,32768,43008⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 28874 :=
  Segment.checked (readColumns 256 0x27ae0701eca76e0701e4a70e0701d8a6ce0701d0a68e0701c4a64e0701bca5ee0701b4a5ae0701a8a54e0701a0a50e070198a4ae070190a44e070188a3ee070180a38e070178a32e070170a2ae07016ca22e070164a1ae07015ca12e07026d3656382381c09b4d954dfee070269345437cb81c0bd5ea693453479381c0cf67af57a994c9495d2e070361b0cf67af57a994c9499ae944a1449ac51172381c051276381c051278b81c05227b381c05227d381c05327f381c054281381c054282b81c055284381c056285b81c058287381c059288b81c05a28a381c05c28b381c05d28c381c05f28db81c06028eb81c06228f381c064290381c066291381c068292381c06b292b81c06d293b81c06f294381c072295381c075295b81c078295b81c07b296381c07f296381c083296381c086296381c08a296381c08e296381c092296381c096295b81c09a295b81c09f2954160ae07028ce530482381c0a7393c0e06e0702b0e470180b81c0b038f41e00e0702d0df0e0702e49e8e0702f49e0e0703089dae0703189d6e07032c9d2e07033c9cee0703509c8e0703648000000000000000000000000001bec7174381c0c0277381c0bc27a381c0b927cb81c0b727eb81c0b6280b81c0b5282b81c0b5284b81c0b5286381c0b5287b81c0b5289381c0b628ab81c0b728c381c0b828db81c0ba28f381c0bc290381c0be291b81c0c0292b81c0c2293b81c0c5294b81c0c9295b81c0cd296b81c0d1297b81c0d7298b84664e1199b81c0da299b81c0d329a381c0cd29a381c0c829ab81c0c429ab81c0bf29ab81c0bb29ab81c0b729ab81c0b329ab81c0b029ab81c0ac29ab81c0a929a381c0a629a381c0a229a381c09f299b81c09c299381c099299381c096298b81c094298381c091297b81c08f297381c08c296381c08a295b81c088295381c086294381c084293381c082292381c081290b81c08028fb81c07f28e381c07e28d381c07d28bb81c07c28a381c07c288b81c07b287381c07b285b81c07a284381c07a282b81c07a281381c07a27f381c07a27db81c07a27bb81c07a279b81c07a278381c07b275b81c07b273b81c07c2701f05a67d1659f858e7f173381c0dd63a914880477b81c0d8642954a8247b381c0d364a9d4e8447e381c0ca652cd669c4e215600e07032994b45a21d20ae07032d96b55aa25212e0702d56a8a386381c0b65b230e20e0702dd6e8e389b81c0b85c240e2ce0702e9749338c381c0bb5da54e36e0702f1789838eb81c0be5f270e40e070280a44e070290a48e0702a4a4ce0702b4a50e0702c4a52e0702d0a56e0702dca5ae0702e8a5ee0702f4a60e070300a64e07030ca66e07031ca68e07032ca66e070338a66e070348a64e070354a62e070364a5ee070370a5ae019539c64cf01903e86230c10000005d2845829a16325458e9116423858e8b1632205828615fa145cee0703717ca150a0d1d4e0703657ea0502051dce07035d8080378b81c0d3609f8de8e070339827c37c381c0c763aed76ae571ed5f6e07031d8ead569e91fee0702b55a79381381c0ad569e4e0ce0702b55a79384b81c079286b81c079288b81c07928ab81c07928cb81c07928eb81c07a290b81c07a292b81c07b294b81c07b296b81c07c298b81c07c29b381c07d29d381c07e29f381c07f2a1381c0812) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨240,256,96,128,43008,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 28166 :=
  Segment.checked (readColumns 256 0x27ce0701e4a78e0701d8a74e0701cca6ee0701c4a6ae0701b8a66e0701b0a60e0701a4a5ce07019ca56e070190a52e070188a4ce070180a46e070178a40e07016ca3ae070168a32e070160a2ce070158a24e070150a1ce0702693453385381c0994c944e0ae0702613050380381c0bc5e261304f47d381c0bc5e25d2e4e479381c0ce672f178974b9355d2e07036daa4d369a41204c26a1305c04c175381c04c277b81c04c27a381c04d27c381c04e27e381c04e280381c04f281b81c050283381c051284b81c052286381c053287b81c054288b81c05628a381c05728b381c05928c381c05b28d381c05d28e381c05e28eb81c06028fb81c063290381c065291381c067291b81c06a292381c06c293381c06f293381c072293b81c076293b81c079293381c07d293381c081292b81c085292b81c089291b81c08d291381c091290381c09628e381c09a288381c09f283381c0a3280381c0a827db81c0ac27c381c0b127ab81c0b6279381c0ba278381c0bf277381c0c4276b81c0c8275b81c0cd274381c0d2272b81c0d82000000000000000000000000000007030c5d0e0702f89dce0702ec9e6e0702e49f0e0702e09f8e0702dca00e0702d8a08e0702d8a0ee0702d8a14e0702dca1ae0702e0a20e0702e4a26e0702e8a2ce0702f0a30e0702f8a36e070300a3ce07030ca40e070314a44e070324a48e070330a4ce070344a50e07035ca54e1195b84658e070368a5ae07034ca5ae070334a5ce070320a5ce070310a5ce0702fca5ce0702eca5ce0702e0a5ce0702d0a5ce0702c0a5ce0702b4a5ce0702a4a5ce070298a5ae07028ca5ae070280a58e070274a58e070268a56e070260a54e070254a52e070248a50e070240a4ee070238a4ce07022ca4ae070224a46e07021ca44e070218a40e070210a3ae07020ca36e070208a32e070204a2ce070200a26e070200a22e0701fca1ce0701f8a16e0701f8a10e0701f8a0ae0701f4a04e0701f49fee0701f49f8e0701f49f0e0701f89eae0701f89e2e0701f89dce0701fc9d4e0701fc9cae0702009c08116b2085968316221057c86173381c0dc5d220de0e0703616e8b37c381c0d45b238dfae0703416ea452245204e07033170a6532753a94583b81c0c85ca58e16e0703117298387b81c0c05ca68e26e0702fd7ebb5dadd6eae57275a2ce07030180b85c2d168b058281a32e07030d86b45a2c562ad56a95a38e0702d8a3ee0702d8a44e0702dca48e0702e0a4ee0702e4a52e0702e8a58e0702eca5ce0702f4a60e0702f8a64e070300a68e070308a6ce070310a70e070318a74e070320a76e07032ca78e070338a78e070344a78e070350a76e07035ca76e070368a74e070374a72e019bb98668ec1983cc658fb192c184015aa315ba645789416023c5868c162a2058c86162a0c588811611fc57a7e171381727d273b81c0db5b9f0dd6e0703616c7b377381c0d65b2613079479381c0d35ba61307847ab81c0d05b9dcdf0e070331707637e381c0c75c1d4dfee0703158ab85c2a95474581381c0c562aa95474483381c0aa551d0e12e0702a95474386b81c0aa551d0e22e0702ad567538ab81c07528c381c07628e381c076290b81c077292b81c078294b81c079297381c079299381c07a29bb81c07b29db81c07c2a0381c07d2a2381c07f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨240,256,64,96,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28436 :=
  Segment.checked (readColumns 256 0x28ce0701c4a86e0701bca82e0701b0a7ce0701a4a76e07019ca72e070190a6ce070188a66e07017ca60e070174a5ae07016ca54e070164a4ee07015ca48e070154a40e07014ca3ae070144a32e07013ca2ae07025d2e4e388b81c0964b130e18e0702592c4b383381c0954a928e02e0702ed76954a9291f4e0702ed76954a9bcde49579b81c0ce672ed76954a9255d2e07036da08c4612119e8c461209a24816e9245cce0701249d8e0701249e0e0701289e8e07012c9f0e07012c9f6e0701309fee070134a02e070138a08e07013ca0ee070144a12e070148a16e070150a1ae070154a1ee07015ca20e070164a24e07016ca26e070174a28e07017ca2ae070184a2ce07018ca2ce070198a2ee0701a0a2ee0701aca2ee0701b8a2ee0701c8a2ae0701d8a24e0701e4a1ee0701f4a18e070208a10e070218a0ae070228a02e07023c9fce0702509f8e0702649f2e0702749f0e0702889ece0702a09eae0702b49eae0702c89e8e0702d89e6e0702ec9e4e0703009e2e0703109dee0703209dce07032c9d8e07033c9d2e07034c9cce0703608000000000000000000000001aac21702e45cee0702d09d8e0702c49e2e0702bc9eae0702b89f2e0702b49fae0702b0a02e0702b0a08e0702b0a0ee0702b0a14e0702b4a1ae0702b8a1ee0702bca24e0702c0a2ae0702c4a2ee0702cca32e0702d4a38e0702dca3ce0702e4a40e0702f0a44e0702fca48e070308a4ce070318a50e070328a54e07033ca56e070358a5ae1196b8865ce070364a5ce070348a5ce070330a5ce07031ca5ce070308a5ce0702f8a5ce0702e8a5ae0702d8a5ae0702c8a58e0702b8a58e0702aca56e0702a0a56e070294a54e070288a52e07027ca52e070270a50e070264a4ee07025ca4ce070254a48e07024ca44e070244a42e07023ca3ee070234a3ae070230a36e070228a32e070224a2ee070220a28e070220a22e07021ca1ee07021ca18e070218a12e070218a0ce070218a06e070218a02e0702189fae0702189f4e07021c9eee07021c9e8e0702209e2e0702249dae0702289d2e07022c9cce0702309c08e16e2405a89216525457c99159a78401cee0703709e0e07035c9eee0703509f8e070348a02e070340a0ae070338a12e070334a1ae070330a20e07032ca26e070328a2ce070328a30e070328a36e070328a3ae070328a40e07032ca44e07032ca48e070330a4ee070334a52e070338a56e070338a5ae07033ca5ee070340a62e070344a66e070348a6ae070350a6f0b85bd5eaea75381c0d559bc2e16f57aba9d4e873b95cae07035de6cf174381c0d939abd9cce07036ce66fa72381c0dc5b265262fd71381c0de5f24d25d0162238a550765228a4312672189a28316aa005ae7e16d1ec5b67916e9dc5ba7516f1cc5bc7116e9c05b86e16d1b45ae6b1699a859a691649a058667171381c0de5f998dd4e0703697866377b81c0d75e245226547a381c0d35e245226547c381c0cf5e194df8e0703297890481e8f464580381c0c160ac964a251191606e07030582a25119120ee07030582a251191216e0702894464387b81c0a351994e24e07028d466538b381c0a351998e34e070291486738f381c068291381c069293381c06a295381c06c297381c06d299b81c06e29bb81c07029db81c0712a0381c0722a2381c0742a4381c0752a6381c0782) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨240,256,64,96,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28437 :=
  Segment.checked (readColumns 256 0x28ee0701bca88e0701b0a82e0701a8a7ce07019ca78e070190a72e070184a6ce07017ca66e070170a62e070168a5ce07015ca56e070154a4ee07014ca48e070140a42e070138a3ae070134a32e0702592c4b38ab81c0954a924e22e0702512848386381c0944a11ce0ee0702e9749349919202e0702e97493499b0d84557db81c0cd66ae97493499155e6e0703519888441111d2e07036d9688441111964316790c5b244172381c044275381c044277381c045279381c04527b381c04627cb81c04727e381c04827fb81c049281381c04a282381c04b283b81c04c284b81c04e285b81c04f286381c051287381c053287b81c055288381c057288b81c059289381c05b289381c05e289381c060289381c063289381c065288b81c069288381c06c287381c070285b81c074284381c078282b81c07c281381c080280381c08527f381c08a27e381c08e27d381c09327cb81c09927c381c09e27c381c0a327bb81c0a827bb81c0ae27b381c0b327ab81c0b727a381c0bc279b81c0c0278b81c0c5277b81c0c8276b81c0cc275b81c0d1273b81c0d62000000000000000000000000006bafc5c0b9173381c0b5275b81c0b2278381c0b027a381c0af27c381c0af27e381c0ae27fb81c0ae281b81c0ae283381c0af284381c0b0285b81c0b1287381c0b2288381c0b4289b81c0b528ab81c0b728bb81c0ba28cb81c0bc28e381c0bf28f381c0c3290381c0c6291381c0ca292381c0cf292b81c0d6293b84650e2194381c0da294381c0d2294381c0cc294381c0c7294381c0c2293b81c0be293b81c0ba293b81c0b6293381c0b2293381c0af292b81c0ac292b81c0a9292381c0a5292381c0a3291b81c0a0291381c09d290b81c09b290381c09828fb81c09628eb81c09428e381c09228d381c09128c381c08f28b381c08e28a381c08d289381c08c288381c08b286b81c08a285381c08a284381c08a282b81c08a281381c08927fb81c08a27e381c08a27cb81c08a27b381c08b279b81c08b277b81c08c276381c08d274381c08f272b81c0902702485b89416aa5c59a9b160a80400001cee0703709e4e0703589f2e07034c9fce070344a06e07033ca10e070334a18e070330a20e07032ca26e070328a2ce070324a34e070324a3ae070324a40e070324a46e070324a4ae070324a50e070324a56e070328a5ae07032ca60e07032ca66e070330a6ae070334a6ee070338a74e070340a78e070344a7ce070348a8110883e1f0ec76381c0d45a044220f87c3b1d8e974b99cce0703594a9e8a03b9d2e07036162934a03c9cce070369708d49fbd9c8e0703717c8949f3e1c4e070379888549e3ed928129d3f99a7e29bc0da27b29942da679295459ac7626c1d05b27216d1c05b66e16d9b45b66b16d9a45b46816c19c5ac6516999059e6316518858a6115f9845c4e0703797660375b81c0d95b980de0e070359686037a381c0d35a229146047cb81c0cf59a29146047e381c0cb59980e00e07031d6660382381c0c15a2a9549f4fa291460684381c0c0602c160a050181616e07030180a05018121ee0702854261389b81c0a150984e2ce070285426238d381c0a251190e3ce07028d4665391381c066293381c068295381c069297381c06a299b81c06c29bb81c06d29e381c06f2a0381c0712a2b81c0722a4b81c0742a6b81c0762) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨240,256,96,128,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27575 :=
  Segment.checked (readColumns 256 0x27ee0701dca7ae0701d0a74e0701c4a70e0701b8a6ae0701aca66e0701a0a62e070198a5ce07018ca58e070184a52e070178a4ce070170a46e070164a40e07015ca3ae070154a34e07014ca2ce070144a26e0702613050387b81c0974b938e14e07025d2e4d382b81c0bb5da592c4c480381c0bb5da552a70381295f4e0702ed76954a9bcde49579b81c0ce672ed76954a9255d2e07036da28d4692119e8b4591c9a44716f11c5cee07011c9dae07011c9e4e0701209ece0701209f4e0701249fae070128a02e070128a08e07012ca0ee070130a14e070138a18e07013ca1ee070140a22e070148a26e07014ca2ae070154a2ee07015ca32e070164a34e07016ca38e070174a3ae07017ca3ce070188a3ee070190a40e07019ca42e0701a8a44e0701b4a42e0701c0a40e0701d0a3ee0701e0a3ce0701f0a36e070200a30e070210a28e070220a1ee070234a14e070244a0ae070258a04e0702689fce07027c9f6e0702909f2e0702a49ece0702b89eae0702cc9e6e0702e09e4e0702f09e0e0703049dce0703189d8e07032c9d4e0703409cce07035c8000000000000000000000000000001b0c9171b81c0c1274b81c0bd277b81c0bb279b81c0b927c381c0b827e381c0b827fb81c0b8281b81c0b8283381c0b9284b81c0ba286381c0bb287b81c0bc288b81c0be28a381c0c028bb81c0c328cb81c0c528e381c0c928f381c0cc290381c0d1291381c0d729238464ae2193381c0da293381c0d3293b81c0cd293b81c0c8293b81c0c4293b81c0c0293b81c0bc294381c0b8293b81c0b4293b81c0b1293b81c0ad293b81c0aa293b81c0a7293381c0a4293381c0a1292b81c09e292b81c09b292381c099291b81c096291381c094290b81c092290381c08f28fb81c08d28f381c08b28eb81c08928db81c08828cb81c08628bb81c08528a381c084289381c084287b81c083286b81c082285381c082283b81c082282b81c081281381c08127fb81c08127e381c08127cb81c08127ab81c082279381c082277b81c083275b81c083273b81c084271381c08526ea185aa881652245828b15d23456490173b81c0dc55254de4e07035c9f2e0703509fee070344a0ae070338a12e070330a1ce070324a24e07031ca2ce070314a32e070310a3ae070308a40e070304a46e070304a4ce070300a52e070300a58e070300a5ee070304a62e070308a68e070308a6ce070310a72e070314a76e070318a7ae070320a7ee070328a82e070330a86e070338a88e070340a88e07034ca88e070354a88e070360a88e07036ca86e070374a86e11a0b9467eea19ebc0674f619b3f5569d298c1966952944456e9025da3057c89160a145848316220058a7e1621f05867a1609e057e7715c9d85c4e0703796a75374381c0da589d0dd8e07035d5e74377b81c0d5571ccde6e0703495c91489cd1ece0703415c7237cb81c0cd571c4df8e0703255c70380381c0c5571c0e06e0702fd5ea0502412070583381c0c4622d96ca8541c1614e0702a15070386b81c0a8541c0e22e0702a5527138a381c0a9549c8e30e0702a9547338e381c074290381c075292381c076294b81c077297381c077299381c07829bb81c07929e381c07a2a0b81c07c2a3381c07e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨240,256,96,128,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27468 :=
  Segment.checked (readColumns 256 0xa0381c07529eb81c07229d381c06f29c381c06c29ab81c069299b81c066298b81c063297381c060296381c05d294b81c05a293381c058292381c055290b81c05328f381c05128d381c0984c13ce2ee07025d2e4d389b81c0964b12ce1ee0702552a4a385b81c0944a120e0ce0702e974944a11d202e0702e97493499191f6e0703359aba5d24d2645579b81c0d4662211044474b81c0db66221104346590859e4216d1085cae0701089d6e0701089dee07010c9e8e07010c9f0e0701109f6e0701109fee070114a04e070118a0ae07011ca10e070120a14e070124a1ae07012ca1ee070130a22e070138a26e07013ca2ae070144a2ce07014ca2ee070154a32e07015ca34e070168a34e070170a36e07017ca38e070184a38e070190a38e0701a0a36e0701aca32e0701bca2ce0701cca28e0701dca20e0701eca1ae0701fca14e07020ca0ce070220a06e070230a00e0702449fce0702589f8e07026c9f4e0702809f2e0702949eee0702a89ece0702c09eae0702d49e6e0702e89e4e0702fc9e0e0703109dce0703249d6e07033c9cee070354800000000000000000000000000000001bac5172b81c0c0275b81c0bd278381c0bb27a381c0ba27c381c0b927e381c0b927fb81c0ba281381c0ba282b81c0bb284381c0bd285b81c0bf286b81c0c1288381c0c3289b81c0c628ab81c0c928c381c0cd28d381c0d128e381c0d728f38863ee2190381c0da290381c0d3290b81c0ce290b81c0c9290b81c0c4290b81c0c0290b81c0bc290b81c0b9290b81c0b5290b81c0b2290b81c0ae290381c0ab290381c0a8290381c0a528fb81c0a228fb81c09f28f381c09d28eb81c09a28eb81c09828e381c09628db81c09328d381c09128cb81c08f28bb81c08d28b381c08b28a381c08a289381c089288381c088287381c087285b81c087284b81c086283381c086281b81c085280381c08527f381c08527db81c08527c381c08527ab81c086278b81c086277381c087275b81c087273b81c088271b81c08926fa2c5b28d168a3c58e9115e2505649810074381c0dc279b81c0d627db81c0d3280b81c0d0283b81c0ce286381c0cc288381c0ca28ab81c0c828cb81c0c728eb81c0c6290381c0c5292381c0c4293b81c0c4295b81c0c3297381c0c3298b81c0c429a381c0c429bb81c0c529d381c0c529e381c0c629fb81c0c82a0b81c0c92a2381c0ca2a3381c0cc2a4381c0ce2a5381c0d02a5b81c0d22a6381c0d42a6381c0d72a6381c0d92a6381c0db2a6381c0dd2a6384696e453270a92e957250a8eee59a3ca8af35b22ca86f95ca1ca7eff5e210a77075f204a6b10601fca5120609f09867a1619e0588761621d0586731609c457c7015e1bc56c6e171381c0de589b8dd2e0703655a6d376b81c0d6551b4de2e0703514e6d37a381c0d1531b4deee07033d4a89449b11f4e0703314a89449b11fae0703254a6c380b81c0c6529b0e08e0703094a6b383b81c0bd52a793c974ba25126c685381c0b7532613089449b161ae07031188b65b29d4e8a451b5a22e07029d4e6e38a381c0a8541bce30e0702a1507038e381c0a9549c4e3ee0702a95473392381c074294381c075296b81c076299381c07729bb81c07929eb81c07a2a1381c07b2a3b81c07d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨240,256,0,128,32768,73728⟩ := (cutB 64 (cutF 53248 (cutB 32 b0_ok b1_ok) (cutB 32 b2_ok (cutF 63488 b3_ok b4_ok))) (cutF 53248 (cutB 96 b5_ok (cutF 43008 b6_ok b7_ok)) (cutB 96 (cutF 63488 b8_ok b9_ok) (cutF 63488 b10_ok b11_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
