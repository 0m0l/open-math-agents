import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
def b0 : Box := ⟨224,240,0,32,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 27792 :=
  Segment.checked (readColumns 256 0x282e0701c0a7ce0701b8a76e0701b0a6ee0701aca68e0701a4a62e0701a0a5ae070198a54e070194a4ce070190a44e070188a3ee070184a36e070180a2ee07017ca26e070178a1ee070174a14e070174a0ce0702793c5c380b81c09e4f170dfae0702793c5b37bb81c0bf5fa793c5b478b81c0d0682fd7e9e4f16d5d4e070361a8d2693399cc6632dd6e994c9721a85c1691705b05d172b81c05e275381c05f277381c060278b81c06127a381c06227b381c06327c381c06527d381c06627e381c06827eb81c06a27fb81c06b280381c06d280381c06f280b81c071280b81c074280b81c076280b81c078280381c07b27fb81c07e27f381c08027e381c08327d381c08627c381c08a27ab81c08e279b81c093278381c099276b81c0a0275b81c0a9276381c0b4276381c0c1276381c0cd276381c0da6d34cdd8e0703509d8e0703509d8e0703509d8e0703509d8e0703509d8e0703509d8e0703509d6e0703509d6e0703549d6e874395cae0703551d6e572b81c0d6375b81c0d6275b81c0d7275381c0d8274b81c0d9273381c0db2713804000000001b6b1171381c0a9273381c0a4275381c0a0277381c09d279381c09b27ab81c09927cb81c09727e381c09527fb81c094281b81c093283381c092284b81c092286381c091287b81c091289381c09128ab81c09128c381c09228db81c09328eb81c09428fb81c095291381c097292381c098293381c09a294381c09b295381c09d296381c09f296b81c0a1297b81c0a3298b81c0a6299381c0a829a381c0ab29ab81c0ae29bb81c0b129c381c0b429cb81c0b829d381c0bc29e381c0c029eb81c0c529f381c0cb29f381c0d129fc3e1ef77bb81c0da49fb8467ee019f381c0d429f381c0cd29eb81c0c829e381c0c329db81c0be29cb81c0ba29c381c0b729bb81c0b329b381c0b029a381c0ad299b81c0ab298b81c0a8298381c0a6297381c0a4296381c0a2295b81c0a0294b81c09e293b81c09c292b81c09b291b81c099290b81c09828f381c09728e381c09628d381c09528bb81c09428a381c094288b81c094287381c094285b81c095284381c095282381c096280b81c09727f381c09827db81c09a27bb81c09b27a381c09d278381c0a0276b81c0a3274b81c0a6272b81c0ab2702c45aabd100000000073381c0dc274381c0da275381c0d9275b81c0d8276381c0d7275b81c0d6275b95cae070358dd4e0703549d4e0703549d6e0703549d6e0703549d6e0703549d6e0703549d6e0703549d6e0703549d6e0703589d6e0703589d4e07036db6d86c3551d4e07031c9d4e0702d89d2e0702ac9d4e0702889dae0702709e0e0702589e6e0702409ece0702309f0e0702249f4e0702189f8e07020c9fae0702009fce0701f89fce0701ec9fee0701e49fee0701dc9fce0701d49fce0701cc9fae0701c49f8e0701bc9f6e0701b49f4e0701ac9f0e0701a89ece0701a09e8e07019c9e4e0701989dee0701909d8e07018c9d0e0701889c6e0701849ae601679805a0984c17c9d2e07036da25f378381c0d06830180a05017d5ece070301809f4f9791f8e070301809f4f979202e07027d3e5e382b81c0a05017ce14e070281405f387381c060289381c06128b381c06228db81c06328f381c064291381c065293381c066295381c068297381c069298b81c06b29ab81c06c29c381c06d29db81c06f29fb81c0712a1381c0722a2b81c0742a4381c0762a5381c0782a6b81c07a2a7b81c07c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨224,240,32,64,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27587 :=
  Segment.checked (readColumns 256 0x280e0701c0a7ae0701b8a76e0701b0a70e0701a8a6ce0701a0a66e070198a60e070190a58e07018ca52e070184a4ae070180a44e070178a3ce070174a34e070170a2ce07016ca22e070168a1ae070164a12e070160a08e070271385737fb81c09c4e15cdf2e0702f97c9c4e15d1e6e0702f97c9c4e15d1d6e070361b0d46a33d9ebe5f271385776a95c5a85716d15c5cce0701609d8e0701649e0e0701689e8e07016c9eee0701709f4e0701749fae0701789fee07017ca02e070184a06e070188a0ae070190a0ee070198a10e07019ca14e0701a4a16e0701aca16e0701b4a18e0701c0a1ae0701c8a1ae0701d0a1ae0701dca1ae0701e8a18e0701f0a18e0701fca16e07020ca12e07021ca0ce07022ca06e0702409fee0702549f6e0702689f0e0702809e8e0702989e4e0702b09dee0702c89dce0702e09dae0702fc9dae0703149dae0703289dae0703389d8e0703449d8e070369b4d4375b81c0d5275b81c0db6db61aed5475381c0d6275381c0d7274b81c0d7274381c0d8273381c0da272b81c0db20000000000000067b205beb7172b81c0b0274b81c0ab277381c0a7279381c0a427b381c0a227d381c0a027eb81c09e280b81c09d282381c09b284381c09b285b81c09a287381c09a288b81c09b28a381c09b28bb81c09c28cb81c09d28e381c09e28f381c09f290381c0a0291381c0a2292381c0a3293b81c0a5294381c0a7295381c0a9296381c0ab297381c0ae298381c0b1299381c0b3299b81c0b729ab81c0ba29b381c0be29c381c0c229cb81c0c629d381c0cc29db81c0d229e43a1cf77bb81c0db49eb8467ae019eb81c0d429eb81c0cd29e381c0c829e381c0c329e381c0be29db81c0ba29db81c0b629d381c0b229cb81c0af29bb81c0ac29b381c0a929ab81c0a629a381c0a3299381c0a1298b81c09e297b81c09c297381c09a296381c098295381c097294381c095293381c093292381c092291381c091290381c08f28f381c08e28db81c08e28c381c08d28b381c08d289b81c08d288381c08d286b81c08d285381c08d283b81c08d282381c08e280b81c08f27eb81c09027d381c09127bb81c09227a381c093278381c095276381c097274b81c09a272b81c09d2702845aca6100000073b81c0dc276381c0da278381c0d8279381c0d727ab81c0d627bb81c0d627c381c0d527cb81c0d527cb81c0d427cb81c0d427c381c0d427bb81c0d427a381c0d4278381c0d4276399cce070354dd4e0703549d4e0703549d4e0703589d4e0703589d2e07035c9d2e07035c9d0e0703609d0e0703649cee0703649cce0703698ea7372b81c0db6b278dc8e0702649c8e0702549cee0702449d4e0702389d8e07022c9dce0702209e0e0702149e2e07020c9e4e0702009e6e0701f89e6e0701f09e6e0701e89e4e0701e09e4e0701d89e2e0701d09e0e0701c89dce0701c49dae0701bc9d4e0701b89d0e0701b09c8e0701ac9be6a1699a459a68166a693467274381c0dc6699cddce0703599a6637a381c0d168b0984a3519995f2e07030984a3519951fae07030984a351995204e07028d4665383381c0a351994e14e07028d4666387381c067289381c06728b381c06828d381c06928f381c06a291381c06b293381c06c294b81c06d296b81c06e298b81c07029a381c07129c381c07229db81c07329fb81c0752a1381c0762a2b81c0782a4381c07a2a5b81c07c2a7381c07e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨224,240,0,32,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27325 :=
  Segment.checked (readColumns 256 0x284e0701b0a7ee0701a8a76e0701a0a70e070198a6ae070190a62e07018ca5ce070184a54e07017ca4ce070178a46e070170a3ee07016ca36e070164a2ee070160a26e07015ca1ee070158a16e07026d3655383381c09a4d150e04e0702f57a9a4d1511fae0702f57a9a4d14d1f0e07033d9ebd5ea693453579381c0d26614cdd6e07036998904814d19a904814c99a531699505c054173381c055275381c056276b81c057278381c058279b81c05927ab81c05a27bb81c05c27cb81c05d27d381c05f27db81c06027e381c06227eb81c06427eb81c06627eb81c06827eb81c06a27eb81c06c27e381c06f27d381c07127cb81c07427bb81c07727ab81c07a279b81c07d278b81c081278381c086277381c08b277b81c091277b81c099278381c0a1278381c0ad278b81c0bb278b81c0d46a31cde2e070359accc378b81c0d76bb4da6ce478b81c0cf278b81c0cf278b81c0cf278b81c0cf278381c0cf278381c0d0278ba1d0e070340de2e874381c0d1378ba1d0e070348de2e0703489e0e0703509dce0703549d8e07035c9d2e0703649c4e0703788000000000001a4b516e2b05c4e07029c9cce07028c9d4e0702809dce0702749e4e07026c9ece0702649f2e0702609fae07025ca00e070258a06e070254a0ee070254a14e070254a1ae070254a1ee070258a24e070258a28e07025ca2ce070260a32e070264a36e07026ca3ae070270a3ee070278a42e070280a46e070288a48e070290a4ce070298a50e0702a4a52e0702aca56e0702b8a58e0702c4a5ce0702d0a5ee0702e0a60e0702f0a64e070300a66e070314a68e070328a6ae070344a6b0a853d5eae07036926ce219ab88668e070350a66e070334a64e070320a62e07030ca60e0702fca5ee0702eca5ce0702e0a58e0702d4a56e0702c8a52e0702bca50e0702b0a4ce0702a8a4ae0702a0a46e070298a42e070290a3ee070288a3ae070280a36e07027ca32e070278a2ee070274a2ae070270a26e07026ca20e070268a1ce070264a16e070264a10e070264a0ae070268a02e0702689fce07026c9f6e0702709eee0702789e6e0702809e0e0702889d8e0702909d0e0702a09c6e0702b09bcb116aae440000000000001d0e0703689d8e0703609dce0703589e0e0703509e2e07034c9e2e07034c9e2e874381c0d23783a1d0e070344de0e874381c0d1377b81c0d1277b81c0d1277b81c0d1277b81c0d1277b81c0d1277b81c0d1277b81c0d96cb55aad1477b81c0d76bb38ddce070361b0d0682fd1dce0702b49dae0702889dae0702689d8e07024c9d6e0702349dae0702209dee0702109e2e0702009e6e0701f49ece0701e89eee0701dc9f2e0701d49f4e0701c89f4e0701c09f6e0701b89f6e0701b09f4e0701a89f4e0701a09f2e0701989f0e0701909eee07018c9ece0701849e8e0701809e4e07017c9e0e0701749dae0701709d6e07016c9cee0701689c6e0701649b8591681605945816395c5d2e07036d8c8f4795d1e2e0703598c8f4795d1eee0703418c8f4795d1f8e07033d9ebe5f2713858580b81c0be5f2713858483381c0be5f2713858485b81c09d4e964e1ee0702753a5a389b81c09e4f16ce2ee0702793c5c38db81c05d28fb81c05f291b81c060293b81c062295b81c063297b81c065299381c06729b381c06929d381c06a29eb81c06c2a0b81c06e2a2381c0702a4381c0722a5b81c0742a7381c0762a8381c0782a9381c07b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨224,240,32,64,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27121 :=
  Segment.checked (readColumns 256 0xa0b81c06c29f381c06a29e381c06829cb81c06529b381c06329a381c061298b81c05f296b81c05d295381c05b293381c059291381c05828f381c05628d381c05528b381c054289381c052287381c0994c944e12e0702613050382381c0984c140dfee0702f178984c13d1f4e0702f178984c13d1e6e0703399cbc5e25d2e73399399d6e0703659e8f4793919e8f4793899c4e16a93c5c4e07013c9d0e0701409dae0701409e2e0701449e8e0701489eee07014c9f4e0701509f8e0701549fce07015ca00e070160a04e070168a06e07016ca0ae070174a0ce07017ca0ee070184a0ee07018ca10e070194a10e07019ca10e0701a8a0ee0701b0a0ce0701bca0ae0701c8a08e0701d0a04e0701e0a00e0701f09fae0702009f4e0702149f0e0702289ece07023c9e8e0702549e6e07026c9e4e0702849e4e0702a09e4e0702bc9e4e0702d89e4e0702f09e4e0703089e2e0703189e2e0703289e0e070359accc378381c0d76bb38ddee070361b0d0377381c0d96cb55aad1476b81c0d96cb59acd2476381c0d4275b81c0d5274b81c0d7273b81c0d9271381c0de2000000000000000006bae45c0b1172b81c0ac275381c0a8277b81c0a5279b81c0a327bb81c0a127db81c09f27f381c09e281381c09e282b81c09e284381c09e285b81c09e286b81c09f288381c0a0289381c0a128ab81c0a228bb81c0a328cb81c0a428db81c0a628f381c0a8290381c0aa290b81c0ac291b81c0ae292b81c0b1293b81c0b3294b81c0b7295381c0ba296381c0be296b81c0c2297b81c0c6298381c0cb298b81c0d229942612f47a381c0db499b88666e3199b81c0d4299381c0ce299381c0c8299381c0c3298b81c0bf298b81c0bb298381c0b7297b81c0b3297381c0b0296b81c0ad295b81c0aa295381c0a7294b81c0a5293b81c0a3293381c0a1292381c09f291b81c09d290b81c09b28fb81c09928eb81c09828db81c09728cb81c09528bb81c09428ab81c093289b81c092288381c092286b81c092285381c092283b81c092282381c093280b81c09327f381c09427db81c09527bb81c09627a381c097278b81c099276b81c09b274b81c09d273381c0a02702905b8a91692c44000000001d2e0703689dce07035c9e4e0703589ece0703509f0e07034c9f6e0703489fae0703449fce0703449fee070340a00e070340a00e0703409fee0703409fce0703409f8e0703409eeeb75b81c0d03793a5d2e070344ddeeb75b9dcee0703451dce0703489dae0703489dae07034c9d8e0703509d6e0703549d6e0703596aa8375381c0d763a68dd0e070361a692373b81c0db6db59accb65ad96c8c672b81c089272381c085272b81c082274381c07f275381c07d276381c07a276b81c078277381c076277b81c074277b81c072277b81c070277b81c06e277b81c06c277381c06a276b81c069275b81c067275381c066274381c065272b81c064271381c06326f1885aa6116698058e5f16197c5d0e07037182904817d1dee0703618290481791e8e07034d808f479791f2e070335808f479dcee5e57f381c0d068301809f4f9fcfe6f37979e04e07030180b058281405f583b81c0c060281405f485b81c0a05017ce1ee0702814060389b81c0a150984e2ee070285426238db81c06428f381c065291381c066293381c068295381c069297381c06b299381c06c29b381c06e29cb81c07029eb81c0712a0b81c0732a2b81c0742a4381c0762a5b81c0782a7381c07a2a8b81c07d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨224,240,0,32,65536,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26919 :=
  Segment.checked (readColumns 256 0xa1381c06929f381c06729db81c06429bb81c06229a381c060298381c05e296b81c05c294b81c05a293381c058291381c05628f381c09a4d150e36e070269345338bb81c0994c944e26e0702613050387b81c0974b938e16e07025d2e4d383b81c0bc5e25d2e4d481381c0bb5da592c4c47eb81c0ce673158abb5da592c713892ddf0e07033d84874392d1e4e07035586874392d1d6e07036988884412d18a4a16412c59e4b16c92c5c4e0701309cce0701349d4e0701349dae0701389e0e07013c9e4e0701409e8e0701449ece07014c9eee0701509f0e0701589f2e07015c9f4e0701649f4e07016c9f4e0701749f4e07017c9f2e0701849f0e0701909eee0701989eae0701a49e8e0701ac9e4e0701b89e2e0701c49e0e0701d49e0e0701e89e2e0701fc9e4e0702109e6e0702289e8e0702489e8e0702689eae0702949eae070355aaca652d11eae070341a0bf37ab81c0d369b14deae070351a8c837ab81c0d56ab3d9ec947ab81c0d56ab41a0ca47b3c1e0eb75b81c0cb47b3add6e070359acd168b399ccb67bbadd6e070330deeeb75b81c0d66b345a2cf67b319eeeb75b81c0cd37bbadd6e070338dece07033c9eae0703449e6e07034c9e0e0703549d6e0703609c6e07037880000000000000018abe16a2c05b8aa171381c0a5273b81c0a2275b81c09f277b81c09d279b81c09c27bb81c09a27d381c09927f381c099280b81c099282381c099283381c099284b81c09a286381c09b287381c09b288381c09d289381c09e28a381c09f28bb81c0a128c381c0a328d381c0a528e381c0a728f381c0a928fb81c0ac290b81c0ae291b81c0b1292381c0b4293381c0b8293b81c0bc294381c0c0295381c0c5295b81c0ca29641a0ce070344e5b06833cde6e07036925ae2196390656e070354a54e070338a52e070324a50e070310a4ce070300a4ae0702f0a46e0702e4a44e0702d8a40e0702cca3ee0702c0a3ae0702b8a38e0702b0a34e0702a8a30e0702a0a2ce070298a28e070294a24e07028ca20e070288a1ce070284a16e070284a12e070280a0ce07027ca08e07027ca02e07027c9fce07027c9f4e0702809eee0702849e6e07028c9dee0702949d6e07029c9cce0702a89c4e0702b89b6b31692ec400000000000000001d4e0703649dee0703589e4e0703509e8e0703489ece0703409eee07033c9eeeb75b81c0cf37bbadd6e070338deeeb75b81c0cd37b3add6e070334deaef77ba9d4e0703351e8ef77ba9d4e0703351e6e070359acd168b311e6e070359acd168b311e6e070355aaca379b81c0d369b14de4e070355aaca652cd1e4e070345a2c2612911e2e0702689e2e0702489e0e0702309dee0702189dae0702049d8e0701f09dae0701e09dce0701d09e0e0701c49e4e0701bc9e8e0701b09eae0701a89ece07019c9eee0701949eee07018c9eee0701849eee07017c9ece0701749ece0701709eae0701689e6e0701649e4e0701609e0e0701589dce0701549d8e0701509d2e07014c9cce0701489c4e0701489ba5116a1405965016214058050175381c0db5e140de2e07035d7686431411eee0703497485429411fae070335728542945204e07031d72854294520ee0702f57aab55a653252585b81c0bd5eab1589a4d14d61ee0702f57a9a4d151226e07026d365538c381c09b4d958e38e070271385838fb81c09d4e964e46e0702793c5b393b81c05d295b81c05f297b81c062299b81c06429b381c06629d381c06829f381c06a2a1381c06d2a3381c06f2a4b81c0712a6b81c0732a8381c0752a9b81c0782aab81c07b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨224,240,32,64,65536,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26734 :=
  Segment.checked (readColumns 256 0x280e0701a8a7ce07019ca76e070190a70e070184a6ce07017ca66e070170a60e070168a5ae070160a52e070154a4ae07014ca44e070148a3ce070261305038d381c0974b938e2ce0702592c4c389381c0964b12ce1ce0702552a4a384b81c0bb5da552a49482b81c0ba5d2512848480381c0ba5d251286e3711d5f4e07032990c0602e170a854221104777a381c0d4632190c46476381c0da63a1d0e46463918594461689185ba46172381c047274b81c047276b81c048278b81c04927a381c04a27b381c04b27cb81c04c27db81c04d27eb81c04e27fb81c050280381c051281381c053281b81c055281b81c056281b81c059282381c05b281b81c05d281b81c05f281381c062280b81c06527fb81c06727f381c06a27e381c06e27d381c07227cb81c07627bb81c07a27b381c07f27ab81c08527ab81c08a27ab81c09027b381c09627b381c09d27b381c0a427b381c0ac27b381c0b227b381c0b827ab81c0bd27ab81c0c127a381c0d369b14de8e070351a8c7379b81c0d56ab28de4e070359accc378bb1d8e874381c0d76bb395e0e874381c0d86c3411dee773b81c0d96cb491dae673381c0da6d3511d4e572b81c0dc6e369b4d7571381c0de20000000000000000000068ae85b8b1171381c0ac274381c0a9276381c0a6278b81c0a427ab81c0a327c381c0a227e381c0a227fb81c0a2281381c0a2282b81c0a2283b81c0a3285381c0a3286381c0a4287b81c0a6288b81c0a7289b81c0a928ab81c0aa28bb81c0ac28cb81c0af28db81c0b128eb81c0b428fb81c0b7290b81c0ba291381c0bd292381c0c1293381c0c6293b81c0cb294c1208e070344e550582bc9e4e070369254e2195390652e070354a52e070338a50e070324a50e070310a4ee070300a4ee0702f0a4ce0702e0a4ae0702d0a48e0702c4a44e0702b8a42e0702b0a40e0702a4a3ce07029ca3ae070294a36e07028ca34e070284a30e070280a2ce070278a28e070274a24e070270a20e070268a1ce070268a18e070264a12e070260a0ee070260a08e070260a02e0702609fae0702649f4e0702649eee0702689e6e07026c9e0e0702749d8e07027c9d0e0702849c8e0702909c0a716d2b05a4b21000000000000075b81c0d9278b81c0d627b381c0d327cb81c0d127eb81c0d027fb81c0cf281381c0ce282381c0cd283381c0cd283b81c0cc284381c0cc284b81c0cc285381c0cc285381c0cc2843d1e8ea75381c0cd482bc9e4e070334dfaee77381c0ce37a3bddeea75381c0ce478b81c0cf278381c0d0277b81c0d1277381c0d25ea60ddae07034d928f376381c0d56ab2994b45a2215d4e07036db6d86c355aac964ac56282774381c0da6d351a8c8642bd5e7e673b81c07b272b81c078272381c075273381c072274381c070275381c06e275b81c06c276381c06a276381c068276381c066276381c064275b81c063275b81c061275381c060274381c05e273b81c05d272b81c05c271b81c05b2701685b85916b16059c5816395c5825715e15c5d2e07036d7057378381c0d75a95cdeae07035168864315d1f4e07034166854295d1fee07032d648542961206e0703196485429bcde58583b81c0c05929d4e9c4e2190c59685b81c0bf5fab95c9d4e96961ee0702fd7e9d4e969226e0702793c5b38bb81c09f4f974e36e070281405f38f381c0a050180e44e0702854262393381c064295381c066297381c068299381c06b29b381c06d29d381c06e29f381c0702a1381c0722a3381c0742a5381c0762a6b81c0782a8b81c07a2aa381c07d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨224,240,0,32,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26595 :=
  Segment.checked (readColumns 256 0x9fb81c06729e381c06429c381c06129ab81c05f299381c05c297381c05a295b81c057294381c055292381c0994c948e42e070261305038eb81c0974b938e34e0702592c4c38b381c0954a928e26e0702ed76954a92521ee0702e974944a11d216e0702e974934991920ee0702e974a753a4d266c36115a04e0703156eb0582a5529b4d9f8fc4577f381c0cb5b910df0e070345727e3f10d1e6e070355747f3f90d1d6e070369784235f908588421659085a84216e90c5c4e07010c9cce0701109d2e0701149d8e0701189dee07011c9e2e0701209e6e0701249e8e0701289ece07012c9eee0701349eee07013c9f0e0701409eee0701489eee0701509ece07015c9eae0701649e8e07016c9e4e0701789e2e0701849e0e0701909e0e07019c9e2e0701a89e6e0701bc9e8e0701cc9eae0701e49ece0701f89eee0702109f0e0702309f0e0702509f2e070341a0c06027d1f2e07034da6c6632b11f2e07033198b737d3cde6ed76b81c0cf67af55f6f47a3b5dae070341a0c057e3b9dce070349a4c347ebb9dce070349a4c447f3bddee07034da6c547f3bddee070351a8ce6731d5fcef77b81c0d46a3399cc857f3bddee070355aacf67b255faee77381c0d56ab41a0ca57db81c0d66b345a2cc47cb81c0ce27bb81c0d0279b81c0d96cb59acd2477381c0d6272381c0dd20000000000000000000672d05b0ac16fa9c5c8e0702909d2e0702889dae0702809e2e0702789eae0702749f0e0702749f6e0702749fce070274a02e070274a06e070278a0ce07027ca10e070280a16e070284a1ae070288a1ee070290a22e070298a26e0702a0a2ae0702a8a2ce0702b0a30e0702bca34e0702c8a36e0702d4a3ae0702e0a3ce0702f0a40e070300a42e070314a46e070328a490281381c0d1392c0a04f178b81c0da492b8c648e5191b81c0d5290b81c0cf290381c0c928f381c0c528eb81c0c128db81c0bd28d381c0ba28c381c0b728b381c0b528ab81c0b2289b81c0b0288b81c0ae287b81c0ac286b81c0ab285b81c0a9284b81c0a8283b81c0a7282381c0a7281381c0a627fb81c0a627e381c0a627cb81c0a627b381c0a6279b81c0a7277b81c0a8275b81c0aa273381c0ac2702c05b4b5167af84000000000000000000001d8e0703609e4e0703509ece0703449f2e070361b0d46a349a4cf57db81c0ce27eb81c0d66b345a2cc47f3bddee070359acd168b2d5fcef77b81c0d56ab41a0ca57f3bddee070355aacf67b255fcef77b81c0d56ab3d9ec957ebb9dce070351a8ce673215f6ed76b81c0d46a3399cc757cbc9e4ec76381c0d369b155f0f2793b1d8e070345a2c257b381c0cd66ae4dece07034da6c562aa51eae070341a0bf5fa751eae0703359aba5d24d1e8e0702309e6e0702149e4e0702009e2e0701ec9e0e0701d89dce0701c49d8e0701b49dae0701a89dce07019c9dee0701909e2e0701889e4e07017c9e8e0701749e8e07016c9eae0701649e8e07015c9e8e0701549e6e0701509e4e0701489e2e0701449e0e07013c9dce0701389d8e0701349d4e0701309cee07012c9c8e0701289c04a16e9245ac4916712058c4815f92057448175381c0da5a920de4e070359624937c381c0d257928dfce0703395c7c3e129206e0703295a7c3e12d20ee070315567c3e131218e0702fd544d388381c0b955a8140944a1f4fa4e68a381c0bc5e2a954984c141630e0702f57a994c945238e070269345338fb81c09b4d954e46e0702713857393b81c09d4e968e56e0702793c5c397381c0a05017ce64e070285426239b381c06529d381c06829f381c06a2a1381c06d2a3381c06f2a5381c0722a7381c0742a8b81c0772aa381c07a2abb81c07d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨224,240,32,64,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26996 :=
  Segment.checked (readColumns 256 0x9f381c06829db81c06429cb81c06129b381c05e29a381c05b298b81c058297381c055295b81c052294381c0984c140e48e07025d2e4e390b81c0964b12ce3ae0702552a4938d381c0944a11ce2ce07024d2646389381c0b95ca492444487381c0b95ca492443484b81c0b95ca452242482b81c0cd66ae5729148905600e070325767e3f1011f4e07033d787e3f0fd1e8e0703557a7e3f0fd1d8e0703657e3e3608f858c3e1668f85ae3e1700f85cce0700fc9d4e0700fc9dae0701009e2e0701049e6e0701049ece0701089f0e0701109f4e0701149f8e0701189fae0701209fee070124a00e07012ca00e070134a00e07013ca00e0701449fee07014c9fee0701589fae0701609f8e07016c9f6e0701789f4e0701809f2e0701909f0e0701a09eee0701b09ece0701c49eee0701d49f0e0701ec9f0e0702009f2e0702189f2e0702309f4e07024c9f4e0702689f4e0702849f4e0702a49f2e0702bc9f2e0702d49f2f57abc9e4ec76381c0b957c381c0cf67af4df0f2793b1d8e070345a2c157bbc5e2eb75b81c0d26930d5eeeb75b81c0d369b191eceb75b81c0d46a3211e8ea75381c0d66b32d1e6e974b81c0d76bb391e0e874381c0d96cb451d8e673381c0db6db551c6e070374800000000000000000000001a0ba16d2c45c0ad173381c0aa275b81c0a8277b81c0a7279b81c0a627b381c0a527cb81c0a527eb81c0a5280381c0a6281381c0a6282b81c0a7283b81c0a8285381c0aa286381c0ab287381c0ad288381c0af289381c0b128a381c0b428b381c0b728c381c0ba28d381c0bd28e381c0c128f381c0c628fb81c0cb290c0200e070344e450180bc1e0e070369244e3190b94642e070354a40e07033ca3ee070328a3ee070314a3ce070304a3ae0702f4a38e0702e4a36e0702d8a34e0702cca30e0702c0a2ee0702b8a2ce0702b0a28e0702a8a24e0702a0a22e070298a1ee070290a1ae07028ca16e070288a12e070284a0ee070280a08e07027ca04e07027c9fee0702789fae0702789f4e0702789ece07027c9e6e0702809dee0702849d6e07028c9cee0702949c6e0702a09bcab16bac059ab810000000000000000076b81c0d827a381c0d427cb81c0d127eb81c0cf280b81c0ce282381c0cc283b81c0cb285381c0ca286381c0ca287b81c0c9288b81c0c9289b81c0c928ab81c0c928c381c0c928d3f5faee77381c0ca48e3f9fcef77b81c0ca48fbfdfeef77b81c0cb491c0602f078381c0cb493c0e06f178b81c0cc495c01eaef77ba9d4e0703356899698419e4e07035daed269341a0cd61a39e690878b81c0d56ab41a0ca652cd668679bc29dee070351a8c8642c1608069d429dce070351a8c763ab55a7a69e42dd8e070369b4d369b198cab559d9e770c75381c0da6d34da6c562aa5527279dc39d0e0701bce750f72b81c06c39c445c8e0701a4e6b1472b81c067398c65cee070190dd2e0701889d2e0701809d4e0701789d4e0701749d4e07016c9d2e0701649d0e0701609cee07015c9cce0701549cae0701509c6e07014c9c05216f1445b45116b14059e4f16493c5844f15e13c56c4f174b81c0da5893cde0e0703595a4f37b381c0d355140df6e07033d4e51380381c0cc531f0f851482381c0c8529f0f852484381c0c4521f0f853486381c0bf51150e1ee0702e94255389b81c0b450a3d1e7c3e15d62ee0702ad487e3f161234e0702fd7e9d4e9f0f85a58f381c09e4f170e44e070281405f392b81c0a150988e52e07028d4665396b81c0a4521a0e62e0702994c6b39a381c06d29cb81c07029eb81c0722a0b81c0742a3381c0762a5381c0782a7381c07a2a9381c07d2aab81c07f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨224,240,64,96,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27218 :=
  Segment.checked (readColumns 256 0x27ae0701cca74e0701c4a70e0701bca6ae0701b0a66e0701a8a60e0701a0a5ce070198a56e070190a50e070188a4ae070180a44e070178a3ee070170a36e07016ca30e070164a26e070160a1ee07015ca14e070158a0ae07026d3655380381c09a4d150df4e0702f57a9a4d1511e8e0702f57a9a4d14d1d8e07033d9ebd5ea69345356b14c5a8944a14c9b653174381c054276b81c055279381c05527b381c05627d381c05727eb81c058280381c059281b81c05a283381c05b284381c05d285381c05e286381c060287381c061288381c063289381c065289b81c06728a381c06928ab81c06b28b381c06e28bb81c07028c381c07328cb81c07528cb81c07828d381c07b28d381c07f28cb81c08228c381c08628b381c08b289b81c08f287b81c093285381c098282b81c09d280b81c0a227e381c0a627cb81c0ab27ab81c0b0279b81c0b5278381c0ba277381c0bf276b81c0c3276381c0c7276381c0cb275b81c0cf275381c0d2274b81c0d4274381c0d6273b81c0d8272b81c0db2000000000000000000006cb105c6e0702e89d2e0702d09dce0702bc9e6e0702b09eee0702a49f8e0702a0a00e07029ca06e070298a0ee070298a14e070298a1ae070298a20e070298a24e07029ca2ae0702a0a30e0702a0a34e0702a8a3ae0702aca3ee0702b0a42e0702b8a48e0702c0a4ce0702c8a50e0702d0a54e0702dca58e0702e4a5ce0702f4a5ee070300a62e070310a66e070320a68e070334a6ce07034ca6f0b85bd5eae07036d270e119c384670e070354a70e070338a72e070324a70e070310a70e0702fca70e0702eca70e0702dca6ee0702cca6ee0702c0a6ce0702b0a6ce0702a4a6ae070298a6ae07028ca68e070280a66e070274a64e070268a60e070260a5ee070258a5ae070250a58e070248a54e070240a50e07023ca4ce070234a4ae070230a44e070228a40e070224a3ae070224a36e070220a30e07021ca2ae07021ca26e07021ca20e070218a1ae070218a14e070218a0ee070218a08e07021ca02e07021c9fae0702209f4e0702209eee0702249e6e0702289e0e07022c9d8e0702349d0e0702389c8e0702409bc92167a505849615d2645649e1074b81c0dc277b81c0d927a381c0d727c381c0d427db81c0d227fb81c0d1280b81c0cf282381c0ce283381c0ce284381c0cd285381c0cd285b81c0cd286b81c0ce287381c0cf287b81c0d0287b81c0d1288381c0d2288381c0d4288381c0d5288381c0d6288381c0d7287b81c0d82873c5d0e673391c8e0703616190473b81c0d9373381c0da272b81c0db272381c0dc271b81c0dd271381c0de205faa8594a11682705ac9716e24c5c090171381c08d272381c08a272b81c087272b81c085273381c083273381c080272b81c07e272381c07c271b81c07b2701e45ba7716a1d859c741649cc58c72173381c0dd63a713871476381c0d9631c4de2e0703518c7037ab81c0cd63b0984bc5e2c5629b4d9bddf2e07031188a8541bd1fae07031188a7539b9202e07029d4e6e382b81c0a7539b8e12e07029d4e6e386b81c06f288381c07028a381c07028c381c07128e381c072290381c073291b81c073293b81c074295b81c075297b81c076299b81c07729bb81c07829d381c07929f381c07a2a0b81c07c2a2b81c07d2a4381c07f2a5381c0812) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨224,240,96,128,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27061 :=
  Segment.checked (readColumns 256 0x26ee0701e0a6ae0701d4a66e0701cca62e0701c0a5ee0701b8a58e0701b0a54e0701a4a4ee07019ca4ae070194a44e07018ca3ee070184a38e07017ca32e070174a2ae07016ca24e070164a1ce070160a14e070158a0ae07026d3655380381c09a4d150df6e0702f57a9a4d14d1e8e0702f57a994c9491d8e07033d9ebd5ea6532753a9459ae5116a9445b851174381c051277381c052279b81c05227bb81c05327db81c05427fb81c055281381c055283381c056284b81c058285b81c059287381c05a288381c05c289b81c05d28ab81c05f28bb81c06128cb81c06228d381c06428e381c06628f381c06928fb81c06b290381c06d290b81c070291b81c072292381c075292b81c078292b81c07c292b81c080292b81c083292381c087291b81c08b291381c08f290b81c09428fb81c09828e381c09c28b381c0a1285b81c0a5281b81c0aa27eb81c0ae27cb81c0b327ab81c0b7279381c0bc277b81c0c0276b81c0c5275b81c0c9274b81c0cd274381c0d1273b81c0d5272b81c0d927037840000000000000000000000001b2c9172b81c0bf275b81c0bb278381c0b827ab81c0b527d381c0b427f381c0b3281381c0b2282b81c0b2284b81c0b2286381c0b2287b81c0b3289381c0b428a381c0b528bb81c0b628d381c0b728e381c0b928fb81c0bb290b81c0bd292381c0c0293381c0c3294381c0c6295381c0ca296381c0ce297381c0d4297c1e0ef379b81c0db498384662e2199381c0d5299381c0cf299381c0ca299b81c0c6299b81c0c1299b81c0bd299b81c0b9299b81c0b5299b81c0b2299381c0ae299381c0ab299381c0a8298b81c0a5298b81c0a2298381c09f298381c09c297b81c099297381c097296b81c094296381c092295b81c090295381c08d294381c08b293b81c08a292b81c088291b81c087290381c08628f381c08528e381c08428cb81c08328b381c08328a381c082288b81c082287381c081285b81c081284381c081282b81c081281381c08127fb81c08127db81c08127c381c08227a381c082278b81c083276b81c083274b81c084272381c08526ea1859a8716222057e8a15e2305d4e07036d768e378b81c0d85da994c9047bb81c0d45da4cdf8e0703417695380381c0cc5da58e08e0703217698384381c0c45d26ce16e070301729d387381c0bb5c2d96cb359ab55aa1688b81c0b95a294e26e0702e4a2ce0702e8a30e0702e8a36e0702eca3ae0702f0a3ee0702f4a42e0702fca44e070300a48e070308a4ce070310a50e070318a52e070320a56e070328a58e070334a5ce070340a5ee07034ca5ce070358a5ae070364a58e070370a56e019439c648ee18fbe06230910000005b29857e9d161a6058c94163a4458e8e162a2c5888916121c57e8515da0c5cae0703757282374b81c0db5ca753a81476b81c0d85d200de0e070355747e37a381c0d25d1f4deee070335747c37db81c0c75dacd66ab55a6d367b67f381c0c763ab95c7b480b81c0ad569e8e0ae0702b55a7a384b81c0ae571ece18e0702b95c7b388381c07b28a381c07c28bb81c07c28db81c07d28fb81c07d291b81c07e293b81c07e295b81c07f297b81c080299b81c08029bb81c08129db81c08229fb81c0832a1b81c0852a3381c0872) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨224,240,64,96,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26943 :=
  Segment.checked (readColumns 256 0x9eb81c07029db81c06d29c381c06a29b381c068299b81c065298b81c063297381c060295b81c05e294381c05c293381c05a291381c05828fb81c05628e381c05428c381c05228a381c050288381c0984c13ce16e07025d2e4e383381c0974b934e02e0702ed76964b1311f6e0702ed76964b1311e8e0703399cbb5da592c713892d9d8e070365a08e4712d1a08e4712c99e4b16b12c5c8e07012c9d4e0701309dee0701309e6e0701349ece0701389f4e07013c9fae070140a00e070144a04e070148a0ae07014ca0ee070150a12e070158a16e070160a18e070164a1ce07016ca1ee070174a20e07017ca22e070184a22e070190a24e070198a24e0701a4a24e0701aca24e0701b8a22e0701c4a20e0701d4a1ce0701e4a16e0701f4a10e070204a0ae070214a04e0702289fee07023c9f8e0702509f2e0702649eee0702789eae0702909e8e0702a49e6e0702bc9e4e0702d09e4e0702e49e2e0702f89e2e0703089e0e0703189dee0703249dce0703349d8e07033c9d6e0703489d2e0703549cee070371b8d8371381c0de200000000000000000000006ab045c0b7173b81c0b2276381c0af278b81c0ac27ab81c0ab27cb81c0aa27e381c0a9280381c0a9281b81c0a9283381c0a9284b81c0a9286381c0aa287b81c0ab288b81c0ac28a381c0ad28b381c0ae28c381c0b028db81c0b228eb81c0b428fb81c0b7290b81c0b9291b81c0bc292b81c0c0293b81c0c3294b81c0c8295381c0cc29641a0ce070348e5b06833cde6e07036d25ce219738c65ce070354a5ce07033ca5ce070324a5ce070310a5ce070300a5ae0702f0a5ae0702e0a5ae0702d0a58e0702c4a58e0702b4a56e0702a8a56e07029ca54e070290a52e070288a50e07027ca4ee070270a4ce070268a48e070260a46e07025ca42e070254a3ee07024ca3ce070248a38e070244a34e07023ca30e070238a2ae070234a26e070234a20e070234a1ae070230a14e070230a10e070230a0ae070230a04e0702349fee0702349f8e0702389f2e0702389eae07023c9e4e0702409dee0702489d6e07024c9cee0702549c6e0702609be9b16ba7c592a6100000075b81c0da278b81c0d727b381c0d527db81c0d427fb81c0d2281381c0d1282b81c0d0284381c0cf285b81c0cf287381c0ce288381c0ce289381c0ce28a381c0cf28b381c0cf28c381c0cf28d381c0d028e381c0d028f381c0d128fb81c0d2290b81c0d3291b81c0d3292b81c0d429441208f2793a5d2e070355654ee753a1cee572b81c0d65963d9d0e070360e56fb73b81c0d93953fdcae07036ce4f0372381c0dc5aa7d2470871381c0de5fa6122f15632489988e1692285aa8716c2105b68216f1fc5be7d1701ec5c0791701dc5c0751701d05c07216f1c05b66f16c1b85a66d1661ac58e6a1611a857a69173b81c0dc5d1a4ddae0703657291489a11e2e0703597090481a11ece070349706837d381c0ce5b9a0dfce0703256e68381381c0c15c2b95ca4522412068682b81c0c2612914868484b81c0c2612914868486b81c0a5529a4e22e0702954a6a38a381c0a6531ace30e0702994c6c38e381c06d290381c06f291b81c070293b81c071295b81c073297b81c074299b81c07529c381c07729e381c0782a0381c0792a2381c07a2a3b81c07c2a5b81c07e2a7381c0812) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨224,240,96,128,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 28338 :=
  Segment.checked (readColumns 256 0x9f381c06f29db81c06c29cb81c06929b381c06729a381c064298b81c062297381c060296381c05d294b81c05b293381c059291b81c057290381c05528e381c05328cb81c05228ab81c050288b81c04e286b81c0974b934e10e0702592c4c381b81c0964b12cdfae0702ed76954a9291ece0703399cbb5da552a49577381c0d76bb4da6ce672ed76954a925da88e471209a44816d1205cee0701209dae0701249e4e0701249ece0701289f4e0701289fce07012ca02e070130a08e070134a0ee070138a14e07013ca1ae070144a1ee070148a22e070150a28e070154a2ce07015ca2ee070164a32e07016ca36e070174a38e07017ca3ae070184a3ee070190a40e070198a42e0701a4a44e0701aca46e0701bca46e0701c8a44e0701d8a42e0701e4a40e0701f4a3ce070204a38e070218a30e070228a26e070238a1ae07024ca10e07025ca06e0702709fee0702809f8e0702949f2e0702a89eee0702bc9eae0702cc9e8e0702e09e4e0702f49e2e0703049dee0703189dae0703289d6e07033c9d0e0703509c4e070374800000000000000000000000001acc41702f05d0e0702e09dae0702d49e4e0702cc9eee0702c89f6e0702c49fee0702c4a04e0702c4a0ae0702c4a12e0702c8a18e0702cca1ee0702d0a22e0702d4a28e0702d8a2ee0702e0a32e0702e8a38e0702f4a3ce0702fca40e070308a44e070318a4ae070324a4ee070338a50e07034ca550582bc9e4e07036d256e2196388658e070358a5ae070340a5ae070328a5ae070318a5ae070304a5ae0702f4a5ae0702e4a5ae0702d8a5ae0702c8a5ae0702b8a5ae0702aca58e0702a0a58e070294a56e070288a56e07027ca54e070270a52e070264a52e07025ca50e070250a4ee070248a4ce07023ca48e070234a46e07022ca44e070224a40e070220a3ae07021ca36e070218a32e070214a2ce070210a28e07020ca22e070208a1ce070208a18e070204a12e070204a0ce070204a06e070204a00e0702049fae0702049f4e0702049ece0702049e6e0702089dee07020c9d8e07020c9d0e0702109c6e0702149ba8616aa2059489161a2c5788d15b2405dce0703655e9537b381c0d553a70df8e070348a04e07033ca0ce070330a16e070324a1ee07031ca24e070314a2ce07030ca32e070308a38e070304a3ee070300a44e070300a48e070300a4ee070304a52e070308a58e07030ca5ce070310a60e070314a64e07031ca68e070320a6ce070328a70e070330a74e07033ca78e070344a7ae070350a7ae07035ca7ae070368a78e070374a76e019d394670e919b3bc666f5197bf46530657a8496e9815ea4c5828f16222c58e8816521459882166a0059a7e1661f05947a1641e058a761609d457874173b81c0db5c1ccdd8e0703616c73378381c0d55b251287247a381c0d35b251287147bb81c0cf5ba51287047db81c0cb5b9c0dfce070319706f381381c0c4622d96ca7539b960ae07031188a7539b9212e07029d4e6e386b81c0a7539b8e20e07029d4e6e38a381c0a8541bce30e0702a1506f38e381c070290381c071292b81c072294b81c073297381c074299381c07529bb81c07629db81c0772a0381c0782a2381c0792a4381c07b2a6381c07d2a7b81c0802) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨224,240,96,128,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 28202 :=
  Segment.checked (readColumns 256 0x9f381c06c29e381c06929cb81c06729b381c06429a381c061298b81c05f297b81c05c296381c05a294b81c058293381c056291b81c053290381c05128eb81c05028cb81c04e28ab81c04c288b81c0964b12ce1ae0702552a49384381c0944a120e06e0702e974944a11d1fae0702e97493499191eee0703359aba5d24d2645577381c0d76922d1644468a2d16442681105b044172b81c044275b81c044278381c04527a381c04527c381c04627e381c04727fb81c048281b81c049283381c04a284381c04b285b81c04c286b81c04e288381c04f289381c05128a381c05228ab81c05428bb81c05628c381c05828d381c05a28db81c05d28e381c05f28eb81c06128eb81c06428f381c06728f381c06a28f381c06e28e381c07128d381c07528c381c07928ab81c07d288b81c081286b81c086284b81c08a283381c08f281381c09327fb81c09827eb81c09d27db81c0a227cb81c0a727c381c0ac27b381c0b127ab81c0b527a381c0ba279381c0bf278381c0c4277381c0c8276381c0cd274b81c0d3271381c0dc200000000000000000000000000066b2c5bcbe172b81c0b9275b81c0b6278381c0b427a381c0b327c381c0b227e381c0b227fb81c0b2281b81c0b2283381c0b3284b81c0b4286381c0b5287381c0b7288b81c0b828a381c0ba28b381c0bd28cb81c0bf28db81c0c228eb81c0c5290381c0c9291381c0ce29240a04e07034ce4b02813c5e2e07036d24ce2193b8c64ee070358a50e070340a50e07032ca50e070318a50e070308a50e0702f8a50e0702e8a50e0702d8a50e0702cca50e0702bca4ee0702b0a4ee0702a4a4ce070298a4ce07028ca4ae070280a4ae070274a48e070268a46e070260a44e070258a42e07024ca40e070244a3ee07023ca3ce070234a38e07022ca34e070228a30e070224a2ce070220a26e07021ca22e070218a1ce070218a18e070214a12e070214a0ce070210a08e070210a02e0702109fce0702109f6e0702109eee0702149e8e0702149e2e0702149dae0702189d4e07021c9cce0702209c08916e22c5aa8c165a385829015ca4c562971077b81c0d827bb81c0d427f381c0d1281b81c0cf284381c0cd286b81c0cb288b81c0c928ab81c0c728c381c0c628e381c0c528fb81c0c4291381c0c4292b81c0c4294381c0c4295b81c0c4297381c0c5298381c0c6299b81c0c729ab81c0c829c381c0c929d381c0cb29e381c0cc29f381c0ce2a0381c0d02a1381c0d32a1b81c0d52a1b81c0d82a1b81c0da2a1b81c0dd2a1b80684e41a0ba067eed19ebc9649829d3e16e9329b3fd768e298c1d7e8b29444d848726221058c811641fc5947c1659e8596781659d8594751641cc58a721619c057c6f15c9bc5cee07036d686e376381c0d7589b8de2e0703515e6d37a381c0d257a391c6d47c381c0cf57a391c6c47e381c0cc581b0dfee070321606b381b81c0c3589ace0ce0702f166aa55285428f479ada14e07030d86a5529a921ae0702994c6b388b81c0a6531ace2ae0702994c6c38c381c0a7539b4e38e07029d4e6e390381c06e292b81c070294b81c071297381c072299b81c07329bb81c07429e381c0752a0b81c0762a3381c0782a5381c07a2a7381c07d2a8b81c07f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨224,240,64,96,65536,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26863 :=
  Segment.checked (readColumns 256 0x9e381c06d29cb81c06a29bb81c06729ab81c064299381c061298381c05e296b81c05b295b81c059294381c056292b81c054291381c05128fb81c04f28e381c0974b934e30e0702592c4b38a381c0954a924e20e0702512848385b81c0944a11ce0ce0702e9749349919202e0702e97493499151f6e0703359ac361ae57292491119eae0703499044376381c0d9642190c4346490c5964316910c5be43173381c043275b81c044278381c044279b81c04527bb81c04627d381c04627eb81c04727fb81c049280b81c04a282381c04b283381c04c283b81c04e284b81c050285381c052285b81c053286381c056286381c058286381c05a286381c05d286381c05f285b81c062285381c064284b81c068283b81c06b282b81c06f281b81c073280381c07827f381c07c27e381c08127db81c08627cb81c08b27c381c09127bb81c09627bb81c09c27bb81c0a227bb81c0a827b381c0ad27b381c0b227ab81c0b827a381c0bc279b81c0c0279381c0c4278b81c0c7277b81c0cb276b81c0ce275b81c0d1274381c0db6db54dc4e06fb7480000000000000000000000001aebd1702d85cce0702c89d6e0702c09dee0702b89e6e0702b49eee0702b09f6e0702b09fce0702aca02e0702b0a08e0702b0a0ee0702b4a12e0702b8a18e0702bca1ce0702c4a22e0702cca26e0702d4a2ae0702dca2ee0702e8a32e0702f0a36e070300a3ae07030ca3ee07031ca42e070330a470180b81c0d239240a04f178b81c0db492b8864ae4192b81c0d5292b81c0cf292381c0ca292381c0c5292381c0c1291b81c0bd291b81c0b9291381c0b6291381c0b2290b81c0af290b81c0ac290381c0a928fb81c0a628f381c0a428f381c0a128e381c09f28db81c09d28cb81c09b28c381c09a28b381c09828a381c097289381c096288381c095287381c094286381c093285381c092283b81c092282381c092280b81c09227f381c09327db81c09327c381c09427ab81c095279381c096277b81c097275b81c098274381c09a272381c09d27027c5b4a3169aa458cb4100000000076381c0d9279b81c0d527cb81c0d327f381c0d1281381c0d0283381c0ce285381c0cd286b81c0cd288381c0cc289b81c0cc28b381c0cb28cb81c0cb28e381c0cb28fb81c0cc291381c0cc292b81c0cc293b81c0cd295381c0ce296b81c0cf298381c0cf299381c0d029ab81c0d229bc2e16f57aba9d4e07034d6750d86bd9eceb75b81c0d459e3b5d0e572b81c0d656261678f374b81c0d75aa41278f773b81c0d95e22d276fa72b81c0db6121d274fc71b81c0dd6420d272ff66a00a6f02689f4a69066a9e8a5d0f6b9dc9b27516d9cc5b87116e9bc5ba6d16e9b05ba6a16e1a45b66816d1985b06516a9905a26316618858c611609845786015b1805d0e07036d6460377381c0d757180de4e070355586037bb81c0d2552190c6147db81c0ce54a150a6147fb81c0cb542150a61481381c0c754188e0ce07030d4c62385381c0be532793c964b2150a63686b81c0b7532592c8542991622e07030984b359a8d468442195a28e07028d468542999230e070291486838db81c0a5529a8e3ee0702994c6c391b81c0a7539b8e4ce0702a15070395381c072297381c074299b81c07629bb81c07729e381c0792a0381c07a2a2b81c07b2a4b81c07d2a6b81c0802a8381c0822) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨224,240,96,128,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 28194 :=
  Segment.checked (readColumns 256 0x27ce0701a8a78e07019ca72e070190a6ce070184a68e07017ca62e070170a5ee070164a58e07015ca52e070154a4ce070148a46e070140a40e070138a3ae070130a34e070128a2ce0702512848389381c0944a11ce1ae07024d2646384b81c0b95ca492444482381c0b95ca49244347f381c0b95ca45224247bb81c0cd66ae57291489055dce0703619c884410519c874390099c4016b1005c6e0701009d2e0701009dce0701049e6e0701049eee0701089f4e0701089fce07010ca02e070110a08e070114a0ee070118a12e070120a18e070124a1ce070128a20e070130a24e070138a26e070140a2ae070148a2ce070150a2ee070158a30e070160a32e070168a32e070174a34e070180a34e070188a34e070198a30e0701a4a2ce0701b4a26e0701c4a22e0701d4a1ae0701e4a14e0701f4a0ee070208a0ae070218a04e07022ca00e0702409fce0702549f8e0702689f6e07027c9f4e0702909f2e0702a49f0e0702b89eee0702cc9eae0702e09e6e0702f49e4e0703049dee0703189dae0703309d2e0703489c6e070370800000000000000000000000000001b4bf171381c0ba274381c0b7276b81c0b5279381c0b427b381c0b327d381c0b327eb81c0b3280b81c0b4282381c0b4283381c0b6284b81c0b7286381c0b9287b81c0ba288b81c0bd28a381c0bf28b381c0c228cb81c0c528db81c0c928eb81c0ce28fbfdfee07034ce4300803c1e0e07036d244e2191390644e070358a46e070340a46e07032ca46e070318a46e070308a46e0702f8a46e0702e8a46e0702dca44e0702cca44e0702c0a44e0702b4a44e0702a8a42e07029ca42e070290a40e070284a3ee070278a3ee070270a3ce070264a3ae07025ca38e070254a36e07024ca34e070244a30e07023ca2ee070234a2ae070230a26e07022ca20e070228a1ce070224a16e070224a12e070220a0ce070220a06e070220a02e07021c9fce07021c9f6e0702209f0e0702209eae0702209e4e0702249dce0702249d6e0702289cee07022c9c6e0702309be8e16ca405a492164a5057e9815a2704001e0e0703609f0e0703509fee070344a0ae070338a14e070330a1ee070328a26e070324a2ee070320a36e07031ca3ee070318a44e070314a4ce070314a52e070314a58e070314a5ee070318a64e070318a6ae07031ca70e070320a74e070324a7ae070328a7ee070330a82e070334a88e07033ca8ce070344a90e07034ca92e070358a92e070360a94e07036ca94e070374a94e01a4b915a972a439d68912a3bb1708d2a2bc176892a1bd97c862a03ed808329ec09868029c4298a7e298c4d8c7b2641e4592771651d4596731651c4592701641b858c6d1619b05806b15d9a856c69174381c0da589a4ddae07035d5a69378b81c0d4551a4deae070345526837cb81c0ce541a0df8e07032d5088441a1200e0703215268381b81c0c4549a0e0ee0703015268385381c0ba55289449a4d2251267687381c0c2612cd66a4521a1622e070291486838ab81c0a5529a4e32e0702954a6a38e381c0a6531ace40e0702994c6c392b81c06e294b81c06f297381c070299b81c07129c381c07329eb81c0742a1381c0752a3b81c0772a6381c0792a8381c07c2a9b81c07f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨224,240,96,128,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 28208 :=
  Segment.checked (readColumns 256 0x27ce0701a0a76e070194a72e070188a6ce07017ca68e070170a62e070164a5ce070158a58e070150a52e070144a4ce07013ca46e070134a40e0702592c4b38eb81c0944a120e34e070251284738b381c09349914e24e0702492443387381c09148908e12e0702e5729148905208e0702e17090481a0d03f57f381c0cc662e1708f478f95eee07033d9684420f51dce0703619484420f51943c1660f05a83c1700f05cee0700f09dae0700f09e2e0700f49eae0700f49f2e0700f89f8e0700fc9fee070100a04e070104a0ae070108a10e07010ca14e070110a18e070118a1ce07011ca20e070124a22e07012ca26e070134a28e07013ca2ae070144a2ae070150a2ce070158a2ce070164a2ce07016ca2ae070178a2ae070188a26e070194a20e0701a4a1ce0701b4a16e0701c4a12e0701d4a0ce0701e4a08e0701f8a04e070208a00e07021c9fee0702309fce0702449fae0702589f8e07026c9f6e0702849f4e0702989f2e0702ac9f0e0702c09ece0702d49eae0702e89e6e0702fc9e0e0703109dce0703289d4e0703409c6e0703708000000000000000000000000000001b0c11702ec5cee0702e09d8e0702d89e0e0702d49e8e0702d09f0e0702d09f6e0702d49fee0702d4a04e0702d8a08e0702dca0ee0702e4a14e0702eca18e0702f4a1ee0702fca24e070308a28e070314a2ee070324a32e070334a36fd7eb81c0d338e3f9fcef77b9dcee07036d63ae318f39063ce070358a3ce070340a3ce07032ca3ce07031ca3ce07030ca3ce0702fca3ae0702eca3ae0702dca3ae0702d0a3ae0702c4a3ae0702b8a38e0702aca38e0702a0a36e070294a36e070288a34e070280a32e070274a30e07026ca2ee070264a2ce07025ca2ae070254a28e07024ca26e070244a22e07023ca1ee070238a1ae070234a16e070234a10e070230a0ce070230a06e07022ca00e07022c9fae07022c9f6e07022c9f0e07022c9eae07022c9e2e0702309dce0702309d6e0702349d0e0702389c8e07023c9c09116da4c5aa9516726058a9c15c28c400001e0e07035c9f2e07034ca00e070340a0ee070334a18e07032ca22e070328a2ae070320a34e07031ca3ce070318a44e070318a4ae070314a52e070314a5ae070314a60e070318a66e070318a6ce07031ca72e07031ca78e070320a7ee070324a84e07032ca88e070330a8ee070338a92e070340a96e070344a9ae070350a9ee070358a9ee070360aa0e07036caa0e07037556923a8381648c2a83916e882a7b9d78842a73ad7c812a6bbd807f2a5bd1847c2a4be5887a2a33f98a772a1c158e7529fc31907329cc5592712649bc5946e1651b05926b1641a458c6816219c5826615f194572651599905d2e0703695c64377381c0d654990de4e07034d4c6437b381c0d052190df4e070335446437eb81c0ca50990e02e07031d428341991208e07031142834199120ee0703014265385b81c0bc50994e1ce0702dd449b4da4d268442195a24e0702c148954aa150a6558ab81c0c26128d468542999632e07029148864319d23ae0702954a69390381c0a5529a8e4ae0702994c6c394b81c0a7539b4e5ce0702a1506f399b81c07129c381c07229f381c0732a1b81c0752a4381c0762a6b81c0792a9381c07c2aab81c07f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨224,240,64,96,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 29134 :=
  Segment.checked (readColumns 256 0x28ae070188a82e07017ca7ce070170a78e070164a72e070158a6ce07014ca66e070144a60e070138a5ae070130a54e0702552a49393b81c0944a11ce48e07024d2645390381c0924910ce38e070245224138c381c09048100e26e070241203f387b81c0b85c23d1e3e484b81c0b85c23d1e3d482381c0b75ba391c3c47f381c0cc6630984b75ba391c3b67bb81c0d262a01003b477381c0d862a01003a4638e85943a1688e85ba3a172381c03a275381c03a277381c03b279381c03c27ab81c03c27c381c03d27db81c03e27f381c03f280381c041281381c042282381c043283381c045284381c046284b81c048285381c04a285381c04c285b81c04e285b81c051285381c053285381c056284b81c058284381c05b283b81c05e282b81c062281b81c065280b81c069280381c06d27fb81c07227f381c07627eb81c07b27eb81c08027eb81c08527f381c08a27f381c08f27eb81c09527eb81c09b27e381c0a027e381c0a627db81c0ab27d381c0b027cbddeef57abc9e4ec76381c0b567bb81c0b927b3c1e0eb75b81c0be47a3bddeea75381c0c24793b5dae974b81c0c64783a1d0e07032cdd8e673381c0d1371b81c0de6f370c00000000000000000000000001a8ba16ead05c6e0702c49d0e0702b89dae0702b49e2e0702b09eae0702ac9f0e0702ac9f8e0702ac9fee0702b0a04e0702b0a08e0702b4a0ee0702bca14e0702c0a18e0702c8a1ce0702d0a20e0702d8a26e0702e4a2ae0702f0a2ee0702fca32e07030ca36e07031ca3ae070330a3eff7fb81c0d239040200f0783a1d0e07036d642e3190b94640e070358a40e07033ca40e070328a3ee070318a3ee070304a3ce0702f4a3ce0702e4a3ae0702d8a3ae0702cca38e0702bca38e0702b0a36e0702a8a34e07029ca32e070290a30e070288a2ee070280a2ce070278a28e070270a24e070268a22e070264a1ee070260a1ae070258a16e070254a12e070250a0ce07024ca08e07024ca02e07024c9fce07024c9f6e07024c9f0e07024c9eae0702509e2e0702549dce0702549d4e07025c9cee0702609c6e0702689be9c16d2785aaa1167a9458aac1000000000078381c0d727cb81c0d2280381c0cf282b81c0cd285381c0cb287b81c0ca289b81c0c828bb81c0c728db81c0c728f381c0c6291381c0c6292b81c0c6294b81c0c6296381c0c6297b81c0c7299381c0c729b381c0c829cb81c0c929db81c0ca29f381c0cb2a0b81c0cc2a1b81c0cd2a344e26f97cbb1d8e07033d5a8d6a445228fa7d3b5dae0703456a866a54562afa7d3b5dae07034d76816a5c562afa7d3b5daeb75ba5d2e673381c0d5601f6696f174b81c0d7621e9296f473381c0da649dd296f671b81c0dd669d1294f8689c4a92fa6a1b8a90fd6b9b0a8d016c9a8a87076d1a0a7f0d6d998a75156e190a63216e9889ba6116e17c5b85e16d9745b45b16c1685ac5916a1605a2571669585905616195457c5515b9505d4e0703656454378b81c0d557154dece070345565537db81c0ce54954dfee07032d5055381b81c0c7541fcfe56483b81c0c3539fcfe56485b81c0be5395ce1ee0702e550a351a793c944a2010057789381c0af5625d2e824116162ce0702fd7e9d4e965234e0702753a5a38f381c09e4f16ce44e0702793c5c393381c09f4f978e54e0702814060397381c0a150988e66e070289446339bb81c06529e381c0672a0b81c0692a3381c06b2a5b81c06d2a8381c06f2aa381c0722ac381c0752adb81c0782) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨224,240,96,128,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 28285 :=
  Segment.checked (readColumns 256 0x9eb81c06629d381c06329c381c05f29ab81c05c299b81c059298381c056297381c054295b81c051294b81c0974b938e4ce0702592c4c391b81c0954a924e40e070251284738eb81c09349914e34e070249244338b381c09148904e24e0702412040387381c0b85c23d1e3e484b81c0b85c23d1e3d482381c0b75ba391c3c47f381c0cc6630984b75ba391c3b67bb81c0d163201003a477381c0d86320100394638e0596381690e05bc38173381c038275b81c038277b81c03927a381c03927bb81c03a27db81c03b27f381c03b280b81c03c282381c03e283381c03f284381c040285b81c041286b81c043287381c045288381c047288b81c049288b81c04b289381c04d289381c04f289b81c052289381c054289381c057288b81c05a288381c05d287381c061286381c065285381c069284381c06d283381c071282381c075281381c07a280b81c07f280381c08327fb81c08827fb81c08e27f381c09327f381c09827eb81c09e27e381c0a327db81c0a827cb81c0ae27c381c0b327b381c0b827a381c0bd2793bddeed76ba5d2e07030d5deed76badd6e773b81c0c8575ba1d0e572b81c0cf471b81c0db200000000000000000000000000000006b3085bebc172b81c0b9275381c0b7277b81c0b6279b81c0b627bb81c0b527d381c0b627eb81c0b7280381c0b8281b81c0b9282b81c0bb284381c0bd285b81c0bf286b81c0c2288381c0c5289381c0c928ab81c0cd28bbedf6e07034ce32fc7e3b9dce773b81c0db58cb8c632e518cb81c0d728cb81c0d128cb81c0cc28cb81c0c728cb81c0c328cb81c0bf28c381c0bc28c381c0b828c381c0b528c381c0b228bb81c0af28bb81c0ac28bb81c0a928b381c0a628ab81c0a428ab81c0a128a381c09f289b81c09d289381c09b288b81c099288381c097287b81c095286b81c093286381c092285381c091283b81c090282b81c08f281381c08f27fb81c08f27eb81c08f27d381c08f27bb81c08f27a381c08f278b81c08f277381c090275b81c091273b81c092272381c0932702505b89616b2605a09b164280578a71000000078b81c0d727db81c0d2281381c0cf284381c0cc287381c0ca289b81c0c928c381c0c728e381c0c6290b81c0c5292b81c0c5294b81c0c4296381c0c4298381c0c429a381c0c529bb81c0c529d381c0c629f381c0c72a0b81c0c82a2381c0c92a3381c0ca2a4b81c0cc2a6381c0cd2a7381c0cf2a8381c0d12a9381c0d32aa381c0d52aab81c0d854238eaae0703695c893ab381c0dd5a210eace05ca04aace35e9f4aace6601e8aaaea611e0aa8ee619d8aa4f2629ccaa2f7631c4a9cfc639bca9902641b8a9308649b0a8b0f649a8a7f17649a0a6b246499c9926616419058c631621885846115f9845766015b97c5605f174b81c0da5597cddee0703554c5f379b81c0d251180deee07033d3e6037db81c0cc4e980dfce0703253661381381c0c64d984e0ae07030d347e3f185210e0703013462386381c0bc4d188e1ee0702e13462389381c0b34d18ce2ce0702b5368e47201006458cb81c0a351a7138944a211086568eb81c0a45219ce42e0702954a69392b81c0a6531ace52e0702994c6c396b81c0a7539b8e64e0702a1507039c381c07229f381c0732a2381c0752a4b81c0762a7b81c0792a9b81c07d2abb81c0802) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨224,240,64,96,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 29205 :=
  Segment.checked (readColumns 256 0x288e070180a82e070170a7ce070164a76e070158a70e07014ca6ae070144a66e070138a60e07012ca5ae0702552a49395381c09349918e4ee0702492444391b81c09148908e40e070241204038e381c08f478f8e30e0702391c3c38a381c0b75ba391c3b487b81c0b75ba351a3a485381c0b75ba351a39482381c0cb65ad96c8c460e15fce07032d827c3e0dd1eee070349827c3e0dd1dce07036184363620d8590361680d85b436171381c036274381c036276381c037278381c03727a381c03827bb81c03927d381c03a27e381c03b27fb81c03c280b81c03d281b81c03f282b81c040283381c042283b81c044284381c046284381c048284381c04a284381c04c284381c04f283b81c051283381c054282b81c057282381c05a281381c05d280b81c061280381c06527fb81c06927f381c06d27f381c07227f381c07727fb81c07c27fb81c08127fb81c08627fb81c08b27fb81c09127f381c09727f381c09c27eb81c0a227e381c0a827db81c0ad27d381c0b227cbc9e4ec76381c0b647c3c9e4ec76381c0bb47b3c1e0eb75b81c0bf47a3a9d4e070310de2e874381c0c9376b99cce07033cdc6e07037080000000000000000000000000019ebe16cad85c0b2173381c0b0275b81c0ae277b81c0ad279b81c0ad27b381c0ad27d381c0ad27eb81c0ad280381c0ae281b81c0af282b81c0b1284381c0b2285381c0b4286381c0b6287381c0b9288b81c0bc289b81c0bf28ab81c0c328bb81c0c728cb81c0cc28dbf5fae070348e3afe7f3bddee773b81c0da58eb8c63ae518e381c0d628e381c0d028db81c0cb28db81c0c628d381c0c228d381c0be28cb81c0ba28cb81c0b728c381c0b328bb81c0b028bb81c0ad28b381c0ab28ab81c0a828a381c0a6289b81c0a3289381c0a1288381c09f287b81c09e286b81c09c285b81c09b284b81c09a283b81c099282b81c098281b81c097280381c09627eb81c09627d381c09627bb81c09727a381c097278b81c098276b81c099275381c09a273381c09b271381c09d26f27c5b2a1169a94598a91612c44000000000001e2e0703589f4e070348a02e07033ca0ee070330a18e070328a22e070320a2ae07031ca34e070318a3ce070314a42e070314a4ae070314a52e070310a5ae070314a60e070314a68e070314a6ee070318a74e07031ca7ce07031ca82e070320a88e070328a8ce07032ca92e070331568c3a5c562afa7d3b5dae07033966846a745e2efb7dbb5dae070341747e6a846230fc7e3b9dce0703497e796a8c6230fc7e3b9dcea7539dcee07035186768a8bbdd2e07035d8e734a8bc9cce07036996704a8bd1c8e0703719e6d4a8bd9a46a2a8be1aa682a83e9b0662a73f9b2642a640db4622a5421b6602a3c39b85e2a1455b85d29e479b85b26d9685b65816d15c5b05616b1545a85416914c59c5216514858c511609445765015a9405d4e0703655e50378b81c0d555944deee0703454e5137db81c0cd52144e00e0703294452382381c0c650948e10e07030d427a3d14d216e0702fd4254387b81c0ba501e8f454489b81c0b550154e2ee0702b9448f479f0f85658d381c0be5f271385748f381c09c4e160e44e0702753a5a393381c09e4f170e54e07027d3e5e397381c0a050180e64e070285426239bb81c0a251190e78e07028d46663a0b81c0682a3b81c06a2a6381c06c2a8b81c06f2ab381c0722ad381c0752aeb81c0792) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨224,240,96,128,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 28343 :=
  Segment.checked (readColumns 256 0x278e070190a72e070184a6ee070174a68e070168a64e07015ca60e070150a5ae070144a56e07025d2e4e394381c0964b12ce4ce0702552a49391b81c09349918e40e070249244438eb81c09148908e34e070241204038b381c08f478f8e24e0702dd6e8e470f121ce0702dd6e8e470ed212e0702dd6e8d4698cc639582381c0cb65ad96c8c460e15fce07032d847d3e8dd1eee070349847c3e0d91dee07036186353628d0592341680d05b634172381c034274b81c034277381c035279381c03527b381c03627cb81c03627e381c03727fb81c038281381c039282b81c03a283b81c03c284b81c03d285b81c03f286381c040287381c042287b81c044287b81c046288381c049288381c04b288381c04d287b81c050287381c053286b81c056286381c059285381c05d284381c061283b81c065282b81c069282381c06d281381c071280b81c076280b81c07b280381c080280381c085280381c08a280381c09027fb81c09527f381c09b27eb81c0a027e381c0a627db81c0ab27cb81c0b027bb81c0b627ab81c0bb279bb9dce974b81c0c14783b1d8e874381c0c74763a5d2e673381c0ce471b81c0db2000000000000000000000000000000006a30c5bcbd172381c0ba274b81c0b8277381c0b7279381c0b727b381c0b727cb81c0b727e381c0b827fb81c0b9280b81c0bb282381c0bd283381c0bf284b81c0c2286381c0c5287b81c0c9288b81c0cd28a3e9f4e07034ce2afa7d3b5dae673381c0db58b38c62ae618ab81c0d728ab81c0d128ab81c0cc28a381c0c828a381c0c428a381c0c028a381c0bc289b81c0b9289b81c0b6289b81c0b3289381c0b0289381c0ad288b81c0aa288b81c0a8288381c0a5287b81c0a3287381c0a1286b81c09f286381c09d285b81c09b285381c099284b81c097283b81c096283381c094282381c093280b81c09327f381c09327e381c09227cb81c09227b381c092279b81c093278381c093276b81c094275381c094273381c095271b81c09726fa605b69a16b2705a09f164a8c57cab100000000079381c0d627e381c0d2281b81c0ce285381c0cc288381c0c928ab81c0c828d381c0c628fb81c0c5291b81c0c4293b81c0c4296381c0c3298381c0c329a381c0c329bb81c0c429db81c0c429f381c0c52a1381c0c62a2b81c0c62a4381c0c82a5b81c0c92a7381c0ca2a8381c0cc2a9b81c0ce2aab81c0d02abb81c0d251a30eb2e07035554863ad381c0d757a08eb6e070369687e3adb81c0dd5c9eceb8e05e9dcab8e3609d4ab8e6621c8ab6e9629c0ab4ed631b8ab2f1639b0ab0f5641a8aacfa649a0aa8ff6499caa30564994a9d0b6518ca951264988a8b1a64984a79266417c98e5e1629785865d16017057a5b15c96c5685a1571685d4e070365505b377b81c0d55196cde8e0703453e5b37c381c0ce4e170df8e07032d325c37fb81c0c84b174e06e0703152a5d383381c0c24a178e12e0702fd26793c97d21ae0702ed26793c97d220e0702e12660389b81c0b449184e2ce0702bd248c462190c7a3d189a34e0702a92487439ecf66358eb81c0a4499f0f865490b81c0a4522552a864319d64ae0702954a6a394b81c0a6531b0e5ae07029d4e6e399381c0a9549c4e6ee0702a9547339eb81c0742a2381c0752a5381c0772a8381c07b2aa381c07e2ac381c0812) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨224,240,128,160,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 26615 :=
  Segment.checked (readColumns 256 0x97b81c07f297381c07c296381c079295381c077294381c074293381c071292381c06f291381c06c290381c06a28f381c06728db81c06528c381c06328ab81c061289381c05f287b81c05d286381c05b284381c09d4e964e06e070271385837fb81c09b4d958df4e0702f97c9b4d9551e6e0702f57a9a4d1511d8e07033d9ebd5ea6934773b94d9ac5316aa51285226e1485d0e0701489dce0701489e6e0701489f0e0701489f8e070148a00e07014ca08e07014ca0ee070150a16e070154a1ce070158a22e070160a26e070164a2ce070168a30e070170a36e070174a3ae07017ca3ee070184a42e07018ca46e070194a48e07019ca4ce0701a4a50e0701b0a52e0701b8a56e0701c4a58e0701d0a5ae0701dca5ae0701e8a5ce0701f8a5ce070208a5ce070214a5ee070224a5ee070234a5ee070244a5ee070258a5ee070268a5f0783b81c09e397c1e0ee07028ce5d0783b81c0a7396c1a0ce0702ace55178bc3a1d0582b81c0b0593435fae0702d4e37177bb81c0b9379b81c0be277b81c0c3276381c0c7274b81c0cc273b81c0d1272b81c0d7270378400000000000000000000000000000001c6e0703289d4e0703149e0e0703089eae0703009f4e0702fc9fce0702f8a04e0702f8a0ae0702f8a12e0702fca18e070300a1ee070304a24e07030ca2ae070314a30e07031ca36e070324a3ae070334a40e070340a450180b81c0d539240a04f178b81c0dc49338864ee2194381c0d7294b81c0d1294b81c0cc295381c0c8295b81c0c4295b81c0c0295b81c0bc296381c0b8296381c0b5296381c0b2296381c0ae296381c0ab296381c0a8296381c0a5296381c0a2295b81c09f295b81c09c295381c09a295381c097294b81c094294381c092293b81c090293381c08d292b81c08b292381c089291381c088290381c08628f381c08528e381c08328d381c08228c381c08128b381c080289b81c07f288b81c07e287381c07e285b81c07d284381c07d282b81c07d281381c07c27f381c07c27db81c07c27bb81c07c27a381c07c278381c07d276381c07d273b81c07d2701f85a67e1641fc5887f161a005d6e07036d88a351a091e6e07035988a45220d1f2e0703418a8437fb81c0ca653158abf5facd6685682381c0ca652fd7eb359a19610e07032994bf5fad16887586381c0b55aa24e20e0702d56a8a389b81c0b65b230e2ee0702dd6e8e38d381c0b85c240e3ae0702e57292390381c0bb5da54e46e0702f17898392b81c09b294381c09f295381c0a2296381c0a6297381c0a9298b81c0ab299b81c0ae29ab81c0b029b381c0b329c381c0b529d381c0b929db81c0bd29db81c0c029e381c0c329e381c0c629db81c0c929db81c0cc29d381c0cf29cb81c0d229bb81c0d529ab81c0d9299b81c0dd298388658eb193bd463d0410000000000071b81c0dd273381c0db274381c0da275381c0d8276381c0d7277b81c0d5278b81c0d327a381c0d127bb81c0cd27d381c0ca4f254dfce0703153e93380b81c0bf5124ce08e0702d55292384381c0b95ca44e16e0702e17090387b81c08f289b81c08e28bb81c08d28db81c08d290381c08c292381c08b294b81c08b297381c08b299381c08b29bb81c08c29db81c08e29f381c08f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨224,240,160,192,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26413 :=
  Segment.checked (readColumns 256 0x246e070228a44e07021ca42e07020ca40e070200a3ee0701f4a3ce0701e4a3ae0701d8a36e0701cca32e0701c4a30e0701b8a2ce0701aca26e0701a4a22e070198a1ce070190a16e070188a10e070180a0ae07027d3e5e380b81c09e4f170dfae0702793c5b37c381c0bf5fa753a59479381c0be5f2713858475b81c0d86c351a8cf67af97c9c4e15ddac5616a2552a5526d9545cee0701509dae0701509e4e0701509eee0701509f6e0701509fee070150a06e070154a0ee070154a14e070154a1ce070158a22e07015ca2ae070160a30e070164a36e070168a3ae070170a3ee070174a44e07017ca48e070184a4ce07018ca50e070194a54e07019ca58e0701a4a5ae0701aca5ee0701b8a62e0701c4a64e0701d0a66e0701dca68e0701e8a6ae0701f8a6ae070204a6ce070214a6ee070224a70e070234a72e070244a72e070254a74e070264a770d86b81c09d39dc361ae070288e770d86b81c0a639d4361ae0702ace730c86381c0af39bc2e16e0702d0e6b0a8541208ff7fbd5eae0702e5a67047b381c0be397c1de0e07030ce591c8e431d8e07032524f1274381c0cf391c5dcae070354e3d1a70378800000000000000000000000000000000000001c0d3174381c0ce277381c0cc279b81c0cb27c381c0ca27e381c0cb280381c0cb282381c0cc284381c0ce286381c0d0287b81c0d32893e5f2e07035ce2afa7d3b5dae07037122ee218c38c634e070360a36e07034ca3ae07033ca3ce07032ca3ee07031ca40e070310a42e070300a42e0702f4a44e0702e4a46e0702d8a46e0702cca48e0702c0a48e0702b4a48e0702a8a48e07029ca48e070290a48e070284a48e070278a48e07026ca48e070264a46e070258a44e070250a44e070244a42e07023ca40e070234a3ce07022ca3ae070224a36e07021ca34e070218a30e070210a2ce07020ca28e070208a24e070200a20e0701fca1ae0701f8a16e0701f4a12e0701f0a0ce0701eca06e0701e8a00e0701e89fae0701e49f2e0701e49ece0701e49e4e0701e49dce0701e49d2e0701e49c6e0701e49ae791659e458c791631e45d8e07036990a1509e91e8e07035192a2511ed1f6e070351a8c763ab95c7c580b81c0c763ab95c954aa25127c683381c0c8642bd5e7d485b81c0af579f8e1ee0702c1607f38a381c0b058200e2ee0702c5628238db81c0b25920ce3ee0702cd6685391381c0b45a21ce4ae070224a50e070230a56e070238a5ce070244a62e070250a66e07025ca6ce070264a70e070270a74e070278a78e070284a7ee07028ca80e070298a84e0702a4a88e0702b4a8ae0702c0a8ae0702d0a8ce0702dca8ce0702e8a8ce0702f4a8ce070300a8ce07030ca8ae070318a8ae070324a88e070330a84e07033ca82e070348a7ee070354a7ae070364a76e070370a70e119aba4660f41953fc63f0e10000071b81c0dd272b81c0db273381c0da273b81c0d9274381c0d8274b81c0d7275381c0d5275b81c0d4276b81c0d3277381c0d2278381c0d1279b81c0d027ab81c0ce27c381c0cb27db81c0c827fb81c0c4281381c0c0283381c0bb285381c0b5287381c0ae289381c0a828bb81c0a328eb81c09f291b81c09c294b81c09c297381c09c299381c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨224,240,128,160,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27846 :=
  Segment.checked (readColumns 256 0x26ce0701d4a68e0701c8a62e0701bca5ee0701b0a5ae0701a4a56e07019ca52e070190a4ce070188a48e07017ca42e070174a3ee07016ca38e070164a32e07015ca2ce070154a24e07014ca1ce0702653251385381c0984c140e0ce07025d2e4e380b81c0bc5e25d2e4d47e381c0bb5da592c4c47ab81c0ce672ed76964b12d5dae07035daed369b399cbb5da552a4a76a1285a44916d1245cce0701249dae0701249e4e0701249eee0701249f6e0701249fee070128a06e070128a0ce07012ca12e070130a18e070134a1ee070138a24e070140a2ae070144a2ee070148a32e070150a38e070158a3ce070160a40e070168a42e070170a46e070178a4ae070180a4ce070188a50e070194a52e0701a0a54e0701aca56e0701b8a56e0701c4a56e0701d4a56e0701e0a56e0701f0a56e070200a56e070210a56e070220a54e070234a530482381c09139441208e070254e4b0281381c09a390442210080381c09f483381c0a3280381c0a827db81c0ad27c381c0b227ab81c0b7279381c0bc278381c0c1277381c0c6275b81c0cc274381c0d3271381c0dd200000000000000000000000000000000071381c0c6274b81c0c2277381c0c0279b81c0be27c381c0be27e381c0bd27fb81c0be281b81c0be283381c0bf284b81c0c0286381c0c2288381c0c4289381c0c628ab81c0c928c381c0cc28db81c0d028ebf9fce070354e3eff7fbbddee070371240e2190b8c644e07035ca46e070344a48e070330a48e070320a4ae070310a4ae070300a4ce0702f0a4ce0702e4a4ce0702d4a4ce0702c8a4ce0702b8a4ce0702aca4ce0702a0a4ce070294a4ce070288a4ce07027ca4ae070270a4ae070268a48e07025ca46e070250a46e070248a44e070240a42e070234a40e07022ca3ce070224a3ae07021ca36e070218a32e070210a2ee07020ca2ae070208a26e070204a22e070200a1ce0701fca18e0701f8a12e0701f8a0ce0701f4a06e0701f4a00e0701f49fae0701f49f4e0701f09ece0701f49e6e0701f49dee0701f49d6e0701f89cee0701f89c4e0701fc9b67f16820058e81160a0857883177b81c0d95ca14deee070351708837f381c0d05d289448a482381c0cb5e291488c484b81c0c55fa9d4e9b4da3961ce07033198c2612e170a4522693490789b81c0b95ca48e2ee0702e9749338db81c0bb5da54e3ce0702f17897391381c0bd5ea64e4ae0702f97c9c394381c0c06027ce56e07030582a2397381c0a6298b81c0aa29a381c0ac29b381c0ae29cb81c0b029db81c0b229eb81c0b429fb81c0b62a0b81c0b82a1b81c0ba2a2b81c0bd2a3b81c0c02a3b81c0c32a4381c0c62a4381c0c92a4381c0cb2a4381c0ce2a3b81c0d12a3b81c0d42a3381c0d72a2b81c0da2a1b81c0de2a0b8c67ee819e3bc672f619a3f865d0818fc6c4000015294155a4054c8f173381c0db51238dd2e0703613e8d376381c0d64ea30ddce0703513a8a378b81c0d24f220de8e070341408637b381c0ce5120cdf2e07032d488137e381c0c8529fcdfee0703154c7e381b81c0c0539f4e0ce0702ed549f4fa4d267c584b81c0ae572552a7c486b81c0af579f4e20e0702bd5e7d38a381c0af579f4e30e0702bd5e7e38eb81c07e291381c07e293381c07f296381c07f298b81c08029bb81c08029e381c0812a0b81c0832a2b81c0862a4381c0882) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨224,240,128,160,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 27031 :=
  Segment.checked (readColumns 256 0x26ce0701cca66e0701bca62e0701b0a5ee0701a4a5ae07019ca56e070190a52e070184a4ce070178a48e070170a42e070168a3ee07015ca38e070154a32e07014ca2ce070144a26e07013ca1ee07025d2e4d385b81c0964b130e0ce0702592c4b381381c0bb5da552a4947e381c0ba5d251284847b381c0cd66ae974944a11d5dae070361a28c461191a08b459149a04516c1145cae0701109d6e0701109e0e0701109eae0701109f2e0701149fae070114a02e070118a08e07011ca10e070120a16e070124a1ce070128a20e07012ca26e070130a2ae070138a30e070140a34e070144a38e07014ca3ae070154a3ee07015ca40e070164a44e070170a46e070178a48e070184a4ce07018ca4ee070198a4ee0701a8a4ee0701b4a4ce0701c4a4ce0701d0a4ae0701e0a46e0701f0a42e070200a3ee070214a34e070224a28e070238a1ae070248a10e07025ca06e070270a00e0702809f8e0702949f4e0702a89eee0702bc9eae0702d49e6e0702e89e2e0702fc9dee0703149d8e07032c9d2e0703449c4e07037080000000000000000000000000000000001c0c6174381c0c2276b81c0c0279381c0bf27b381c0be27d381c0be27eb81c0be280b81c0bf282381c0c0283b81c0c2285381c0c4286b81c0c6288381c0c9289b81c0cc28b381c0d028c3f1f8e070354e34fd7ebb9dce070371238e218e39063ae07035ca3ce070348a3ce070334a3ee070320a3ee070310a40e070300a40e0702f4a40e0702e4a42e0702d8a42e0702c8a42e0702bca42e0702b0a42e0702a4a42e070298a40e07028ca40e070280a40e070278a3ee07026ca3ee070260a3ce070258a3ae070250a38e070244a36e07023ca34e070234a32e07022ca2ee070224a2ce070220a28e07021ca24e070214a20e070210a1ce07020ca18e070208a12e070208a0ce070204a08e070204a02e0702009fce0702009f6e0702009f0e0702009eae0702009e2e0702009dce0702049d4e0702049cce0702089c08316da105a4841642145808715d2205688b178381c0d857238df2e0703515093380381c0d05026ce0ce070334a16e070328a20e070318a2ae07030ca32e070300a3ae0702f4a42e0702e8a4ae0702e0a50e0702dca58e0702d8a5ee0702d4a64e0702d4a6ae0702d8a70e0702d8a74e0702dca7ae0702e0a80e0702e4a84e0702e8a88e0702eca8ce0702f4a90e0702f8a94e070304a98e07030ca9ae070318a9ae070320a9ce07032ca9ce070334a9ce070340a9ce070348a9ae070354a98e070360a96e07036ca94e01a4b9068ee91a2bbc684f519f3f067504199c3464d1e105125c550901552305588815621854c85173381c0db51214dd4e0703613c85376b81c0d54d214de0e07034d3084379381c0d04ba0cdeae0703392e8237c381c0cc4ca00df6e070329367f37f381c0c74e1f4e00e0703113a7c382381c0c14f1ece0ee0702f53e7a385381c0b85025d2e8d469e961ae0702c5468f479e9222e0702b95c7b38a381c0ae571f0e30e0702bd5e7d38eb81c0af579f4e42e0702bd5e7e393381c07e296381c07f298b81c07f29bb81c08029eb81c0812a1381c0832a3b81c0862a5381c0882) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨224,240,160,192,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 27313 :=
  Segment.checked (readColumns 256 0x94b81c07e294381c07b293381c077292b81c074292381c071291381c06e290b81c06b28fb81c06828eb81c06528db81c06328cb81c06028bb81c05e28a381c05c288b81c05a287381c058285b81c09b4d958e10e0702693454382381c0994c948dfee0702f57a994c9451f4e0702f178984c1411e8e0703399cbc5e261304f576b81c0d76a138da690481349a44c16c92c5cce07012c9d8e07012c9e2e07012c9eae07012c9f4e07012c9fce07012ca04e07012ca0ae070130a12e070130a1ae070134a20e070138a26e07013ca2ee070140a34e070144a38e070148a3ce070150a42e070158a46e070160a4ae070168a4ee070170a52e070178a54e070180a58e070188a5ce070194a5ee0701a0a60e0701aca62e0701b8a64e0701c4a64e0701d4a66e0701e0a68e0701f0a68e070200a6ae070210a6ae070220a6ce070230a6d0b85b81c09139b42e16e070254e6d0b85b81c09a39ac2a14e070278e670984b81c0a339842210e0702a0e5b0881b81c0ad393c41f6e0702c8dece0702e09e4e0702f49dee07030c9d8e0703289d0e0703449c4e0703748000000000000000000000000000000000000001c4e07033c9d2e0703309dce0703289e4e0703289eee0703289f6e07032c9fee070330a06e070338a0ce070340a14e07034ca1af67b381c0d63883e1f0ec76399cce070371624e2189b90628e070360a2ce07034ca2ee07033ca30e07032ca32e07031ca34e070310a36e070300a36e0702f4a38e0702e4a3ae0702d8a3ae0702cca3ce0702c0a3ce0702b4a3ce0702a8a3ee07029ca3ee070290a3ee070284a3ce070278a3ce07026ca3ce070264a3ae070258a3ae070250a38e070244a36e07023ca34e070230a32e07022ca2ee070224a2ce07021ca28e070218a26e070210a22e07020ca1ee070208a1ae070200a16e0701fca12e0701f8a0ce0701f4a08e0701f0a02e0701ec9fce0701e89f6e0701e89f0e0701e89eae0701e49e2e0701e49dae0701e49d2e0701e89c8e0701e89bc7a1699e85927b1619ec5807c177b81c0d85f1f4df2e07034d80a0501fd200e07033586a25120120ce07032592b158a653281586381c0c964ac9649b4da0d622e07032592b25926d369048211a2ce0702cd668538d381c0b359a18e3ce0702d16888391381c0b55aa24e4ce0702d96c8b395381c0b65b230e5ae0702dd6e8e398381c0b95ca44e68e07024ca6ee070258a72e070264a78e07026ca7ee070278a82e070280a88e070288a8ce070294a90e07029ca94e0702a4a98e0702b0a9ce0702c0a9ee0702ccaa0e0702d8aa0e0702e4aa2e0702f0aa2e0702fcaa2e070308aa2e070314aa2e070320aa2e07032caa0e070338a9ee070344a9ce070350a9ae07035ca98e07036ca94e01a439068ce91a1bc0680f719e3f866f07197c444001cae07036c9cee0703649d2e0703589d6e0703549dae07034c9dee773b81c0d1378381c0cf279381c0cd27a381c0cc27b381c0ca27c381c0c827d381c0c727eb81c0c5280381c0c2281381c0c0282b81c0bc284b81c0b8286381c0b3288381c0ac28a381c0a228cb81c09928fb81c095293381c092296b81c09129a381c09229d381c09429f381c0952) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨224,240,160,192,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26709 :=
  Segment.checked (readColumns 256 0x93b81c07c293381c078292b81c075292381c071291b81c06e290b81c06b290381c06828fb81c06528eb81c06228db81c05f28cb81c05d28bb81c05a28a381c09c4e160e24e07026d3656387b81c09a4d150e16e0702653252384381c0984c140e08e0702f178984c13d200e0702f178974b9351f4e0702ed76964b1311e8e0703399cbb5da592c4b576b81c0d867a311849467a3118482679205ae47172381c047275381c046277b81c04627a381c04627c381c04627e381c047280381c047282381c047283b81c048285b81c049287381c049289381c04a28ab81c04b28c381c04c28d381c04e28e381c05028fb81c051290b81c053291b81c055292381c057293381c059294381c05c294b81c05e295b81c061296381c064296b81c067296b81c06a297381c06d297381c071297381c075297381c078297381c07c297b81c080297b81c085297c1e0ee070224e5d0783b81c08e396c1a0ce070248e550582b81c097392c4e270281381c09c483381c0a1280381c0a627e381c0ab27c381c0b027ab81c0b6279381c0bc278381c0c2276b81c0c8274b81c0d0271381c0dc20000000000000000000000000000000000000006d3505c8e0703349d2e07032c9dce0703289e4e0703289ece07032c9f4e0703309fce070334a04e070340a0ae07034ca12f47a381c0d6385bd5eaea75381c0dc486b8c61ce4187b81c0d9288381c0d4288b81c0d0289381c0cc289b81c0c828a381c0c428ab81c0c128b381c0be28b381c0ba28bb81c0b728bb81c0b428c381c0b128c381c0ae28cb81c0ab28cb81c0a828cb81c0a528cb81c0a228cb81c0a028c381c09d28c381c09a28c381c09828bb81c09528b381c09328b381c09128ab81c08f289b81c08d289381c08b288381c08a287b81c088286b81c087285b81c085285381c084284381c083282b81c082281b81c081280b81c08027fb81c07f27e381c07e27cb81c07e27b381c07d279b81c07d278381c07d276381c07d274381c07e272381c07e26f1f85ac7f1661fc5868015ea0057282178381c0d85aa10df4e0703516685380b81c0cf5921ce10e07032d6aa05022921ce07031570a251231226e07033198c2612f57ab75ba8944984c236230e0702e1708f38eb81c0b85c240e42e0702e57291392b81c0b95ca48e52e0702e97493396b81c0bb5da54e60e0702f1789739a381c0bd5ea68e6ee070274a74e07027ca7ae070288a80e070290a86e070294a8ce07029ca90e0702a4a94e0702a8a9ae0702b0a9ee0702b8aa2e0702c4aa6e0702d0aa8e0702d8aaae0702e4aaae0702f0aace0702f8aaee070304aaee070310aaee07031caaee070324aace070330aace07033caaae070348aa8e070358aa6e070364aa4e070374aa0e11a7b98698ec1a53c868ef81a23fc6810719d43c6631b10072b81c0db274381c0d8275381c0d5276ba5d2e673381c0d3477badd6e773b81c0d1478ba1d0e07033cde6e974b81c0cd37ab81c0cb27b381c0c927c381c0c827db81c0c627eb81c0c427fb81c0c2281381c0c0282381c0be283b81c0bb285381c0b8286b81c0b4288b81c0b028ab81c0ab28cb81c0a428f381c09d292b81c098296381c09429a381c09529db81c0972a0381c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨224,240,192,224,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 27096 :=
  Segment.checked (readColumns 256 0x21ee070290a20e070274a22e07025ca22e070244a24e070230a24e07021ca22e07020ca22e0701fca20e0701eca1ee0701e0a1ce0701d0a18e0701c4a16e0701b8a12e0701b0a0ee0701a4a08e0702914867380b81c0a351994dfce070289446337d381c0c160a85426147b381c0c060281405f478b81c0d068301809f4f9795d4e070361a8984c1711a8984c16c9a6974b9689b259173381c059276381c058278b81c05827ab81c05727cb81c05727eb81c057280b81c057282b81c058284381c058286381c058287b81c059289381c05a28b381c05b28cb81c05b28e381c05d28fb81c05e290b81c05f292381c060293b81c062294b81c064296381c065297381c067298381c06a299381c06c299b81c06f29ab81c07129b381c07429bb81c07729cb81c07b29d381c07e29db81c08229e381c08529eb81c08929f381c08d2a0381c0912a0b81c0952a1381c0992a1c4622e070278e871188b81c0a23a1c4622e07029ce871188b81c0ac3a144622e0702c0e831088381c0b63a04422104823e1f0e0702ed67f369b4ba5d1d8ec32190381bfdfefb7c381c0c099ecb65b1e8f3fddee0703196791e8f405d4e0703312751f8fc11cce0703512730570378a6f0419b404668fc198bd065ee8196b88656e070378a52e070370a4ce07036ca48e070364a44e070364a3ee070360a3ae070360a34e070360a2ee070360a28e070364a22e070364a1ae07036ca12e070374a0ae017fb8c5e8ee10000000000000000000000072b81c0d7275381c0d6278381c0d627b381c0d827dbb5dae070368dfcef77b9dcee070375202e3181b9060ce070368a10e070358a14e07034ca18e07033ca1ce070330a20e070324a22e070318a26e070308a28e0702fca2ae0702f0a2ee0702e4a30e0702d8a32e0702cca32e0702c0a34e0702b4a36e0702a8a36e07029ca36e070290a38e070284a38e07027ca38e070270a36e070264a36e07025ca36e070250a34e070248a32e070240a30e070238a2ce070230a2ae070228a26e070224a24e07021ca20e070218a1ce070210a1ae07020ca16e070208a10e070200a0ce0701fca08e0701f8a02e0701f49fee0701f09f8e0701ec9f2e0701e89eae0701e49e4e0701e09dce0701e09d4e0701dc9c8e0701d89b4761661d458e7516427d3e75276b81c0da65281407647ab81c0d365a85427647e381c0c6632b15877481b81c0c6632b15877484381c0c6632b15878486b81c0ac561e0e24e0702b55a7938b381c0ad569e8e34e0702b95c7b38f381c0af579f4e44e0702bd5e7e393381c080294b81c082296b81c084298381c086299b81c08929b381c08b29c381c08e29db81c09029f381c0922a0381c0952a1381c0972a2381c0992a3b81c09c2a4b81c09f2a5381c0a22a5b81c0a52a6381c0a82a6b81c0ac2a7381c0af2a7381c0b22a7b81c0b52a7b81c0b82a7b81c0bb2a7b81c0be2a7b81c0c12a7381c0c42a7381c0c72a6b81c0ca2a6381c0cd2a5b81c0d02a4b81c0d32a3b81c0d72a3381c0da2a1b80682e619f3c0674fa19b4046610a1071b81c0dd272b81c0db273381c0da273b81c0d9274381c0d8274b81c0d7275381c0d6275b81c0d5276381c0d4276b81c0d3276b81c0d2277381c0d1277b81c0d1277b81c0d0278381c0cf278b81c0ce279381c0ce27a381c0cd27b381c0cb27c381c0c927db81c0c727fb81c0c3281381c0c0283b81c0bc285b81c0b8288b81c0b528bb81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨224,240,224,256,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 27229 :=
  Segment.checked (readColumns 256 0x7c381c0c727d381c0c527e381c0c327f381c0c027fb81c0bd280b81c0ba281381c0b6281b81c0a9281b81c0b85c23ce08e0702d16888381b81c0b25920ce06e0702bd5e7e381381c0ad569e8e02e0702b15877380381c0aa551ccdfce0702a1507037e381c0a7539b8df4e07030d86a6531ad1eee07030d86a5529a51e6e07030984a45219d1dee070345a2ca6530984a3519999d2e070369a26436926934622689845ae60172381c05f275381c05e277b81c05d279b81c05d27bb81c05c27d381c05c27f381c05c281381c05c282b81c05c284381c05c286381c05d287b81c05d289381c05e28ab81c05e28c381c05f28db81c06028f381c061290b81c063292381c064293b81c065294b81c067296381c069297b81c06a298b81c06c299b81c06f29ab81c07129bb81c07429cb81c07629db81c07929e381c07c29f381c07f29fb81c0832a0b81c0872a1381c08a2a1b81c08e2a2b81c0922a3381c0962a3c4e26e07026ce91148a381c09f3a4c5228e070290e93148a381c0a93a4c5228e0702b8e91148a381c0b33a445228fa7d381c0b84a3c4e26f97cb81c0be4a347e3f0b85c0602fc7e3e9f4f87a381c0c48a2c8240fb76381c0cb4a2c8642fd73381c0d34a23f9c0de2a1bf8682fb1a03d467ce719eb80676e07036ca74e070360a70e070354a6ce07034ca6ae070344a66e07033ca62e070334a5ee070330a5ae07032ca56e070328a52e070324a4ee070324a4ae070320a46e070320a42e070320a3ce070320a38e070324a32e070324a2ee070328a28e07032ca22e070334a1ae07033ca12e070344a0ae070350a00e07035c9f8e07036c9eae01000000000000000000000071b81c0de275381c0da277b81c0d7279b81c0d427b381c0d127cb81c0ce27e381c0cb27fb81c0c8280b81c0c5282381c0c2283381c0bf284381c0bc284b81c0b9285b81c0b6286381c0b3286b81c0b0287381c0ad287b81c0aa288381c0a7288b81c0a4288b81c0a2288b81c09f288b81c09c288b81c099288b81c097288381c095287b81c093287381c091286b81c08f286381c08e285b81c08c284b81c08a284381c089283381c087282381c086281381c084280381c08327f381c08227e381c08027cb81c07f27b381c07e279b81c07d278381c07c276381c07b274381c07a271b81c07926c1e0596771639d85909f4f9d89dae07036994a0501d51ece07034998a1509d51fae0703198cab559d5208e0703198cab559d5212e0703198cab559d521ee0702ad567538a381c0ab559d8e30e0702b1587738eb81c0ac561e0e42e0702b55a79392b81c0ad569e8e52e0701f0a58e0701f8a60e0701fca66e070204a6ce07020ca72e070218a78e070220a7ee070228a84e070230a88e070238a8ee070240a92e07024ca96e070254a9ae070260a9ee07026caa0e070278aa4e070284aa6e070290aa8e07029caaae0702a8aaae0702b4aace0702c0aace0702ccaaee0702d8aaee0702e4aaee0702f0aaee0702fcaace070308aace070314aaae070324aa8e070330aa6e07033caa4e07034caa2e070358aa0e070368a9ce01a63a8694f31a3be8689001a0411c6e07036ce792291425cae07036126f2391c3dcee07035525f1774381c0d4374b81c0d3275381c0d2275b81c0d2276381c0d2276b81c0d2276b81c0d3277381c0d3277b81c0d2277b81c0d1278381c0d1278b81c0d0278b81c0cf279381c0ce279381c0ce279b81c0cd279b81c0cd279b81c0cc27a381c0cc27a381c0cc27a381c0cb27ab81c0cb27b381c0cb27bb81c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨224,240,192,224,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 28022 :=
  Segment.checked (readColumns 256 0x228e070248a2ae07022ca2ae070214a2ce070200a2ce0701f0a2ce0701e0a2ae0701d0a28e0701c4a28e0701b8a24e0701aca22e0702914868388381c0a351994e1ce0702894463386381c0a050180e12e07027d3e5e383b81c09e4f170e08e0702753a5a380381c0be5f271385847eb81c0be5f271385747c381c0be5f26d3655479b81c0cf67af57a9a4d1515d8e070365a292491491a291489449a25016c1405c8e07013c9d4e0701389dee0701389e8e0701389f0e0701389f8e070138a00e070138a06e070138a0ee07013ca14e07013ca1ce070140a22e070140a28e070144a30e070148a36e07014ca3ce070154a40e070158a46e07015ca4ce070164a50e07016ca56e070174a5ae07017ca5ee070184a60e07018ca64e070198a66e0701a4a6ae0701b0a6ce0701bca6ee0701c8a70e0701d8a72e0701e4a74e0701f4a76e070204a78e070214a7ae070224a7d0f87b81c08d39f43e1ee070248e7f0f87b81c09639fc3e1ee07026ce7d0f87b81c0a039ec3a1ce070294e790e87381c0aa39dcbe5f24924361af67b381c0af69d48e470d86c0602fe7f3edf6f67b381c0b589cc8241077ab81c0bb49c48a450c78381c0c149bc3dd8e070320e6d0e74381c0d039b42dc4e070370e6b0719a408666fd198bdc65ef0196bac656e719539464ee3192b88646e119038463ae118d38462ee218a38c620e51863a060cec17e3d440000000000000000000000001c4e07035c9cee0703589d8e0703589e4e07035c9eeeb75b81c0d937d3b5dae673381c0dd47eb8c5fce5180381c0db281381c0d7282381c0d3283381c0d0283b81c0cc284b81c0c9285b81c0c6286381c0c3287381c0c0287b81c0bc288381c0b9288b81c0b6289381c0b3289b81c0b028a381c0ad28a381c0aa28ab81c0a728ab81c0a428ab81c0a228b381c09f28b381c09c28ab81c09928ab81c09728ab81c09428a381c092289b81c090289381c08e288b81c08c287b81c08a287381c089286b81c087285b81c086284b81c084283b81c083283381c082281b81c080280b81c07f27fb81c07e27eb81c07d27d381c07c27bb81c07b27a381c07a278b81c07a276b81c079274b81c079272b81c07826f9e05a8771651dc58a771611e05e0e070361827937d381c0d36227d3e7a480b81c0d46a3399cc763ab55a7a684381c0c763ab95c954a9ed61ce07031d8eae572552a7c589b81c0c8642bd5e964b229147d68c381c0af579f8e3ae0702c1607f390b81c0b058200e4ae0702c56281394b81c0b25920ce5ae0702c96484398b81c0b359a18e68e070220a70e070228a76e070234a7ce07023ca82e070244a88e070250a8ce070258a92e070260a96e070268a9ae070270aa0e070278aa4e070284aa8e070294aaae0702a0aace0702acaaee0702b8ab0e0702c4ab0e0702d0ab2e0702dcab2e0702e8ab4e0702f4ab4e070300ab2e07030cab2e070318ab2e070324ab0e070330aaee07033caace070348aaae070358aa8e070364aa6e070374aa2e21a7ba069aef1a53d868efc1a241067f0e19c461cae070368dd0e07035c9d4e0703549d8e070369b4d4376b81c0d3277b81c0d2278b81c0d0279381c0cf279b81c0cd27a381c0cb27b381c0ca27bb81c0c827c381c0c727cb81c0c627d381c0c427db81c0c327eb81c0c127fb81c0c0280b81c0bf281b81c0bd282b81c0bb284381c0b9286381c0b6288381c0b228b381c0b028f381c0ae293381c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨224,240,192,224,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 26944 :=
  Segment.checked (readColumns 256 0x226e070264a28e070234a2ae0702cd668538ab81c0b0581fce2ae0702b55a7a38ab81c0ab559d4e2ae0702a5527138a381c0a7539b8e26e0702954a6a389381c0a45219ce22e0702894464388381c0a150984e1ce070281405f386381c09e4f170e14e0702753a5a383b81c09c4e160e08e0702f97c9b4d959202e0702f57a9a4d1511fae0702f57a994c9d8ec5257c381c0cf67af57a994c9455e6e0703499a8e4713d1d8e0703659a8e4713919a8d4693499c4c16b12c5c4e0701289d2e0701289dce0701289e4e0701249ece0701249f4e0701249fce070124a04e070128a0ae070128a12e07012ca18e07012ca1ee070130a26e070134a2ce070138a32e07013ca38e070140a3ce070148a42e07014ca46e070154a4ce070158a50e070160a54e070168a58e070174a5ce07017ca5ee070188a60e070194a62e0701a0a64e0701aca66e0701b8a68e0701c8a68e0701d8a6ae0701e4a6ce0701f4a6ee070204a710c86381c08639c43218e070228e730c86381c08f39c43218e07024ce6f0b85b81c09839b42e16e070274e690a85381c0a2398c2a0ae0702a0e5d209044dfae0702b52551f7c381c0b337a381c0b9278381c0bf276b81c0c6293489d2e07033ce551971381c0dc395c4c6570c195420651031933f864af8191bd0642f118fbbc638ee18d3b862eee189bbc61ef0185bcc606f91000000000000000000000000000006fb605cae0703589d2e0703589dce07035c9e8ea75381c0d937bbadd6e572b81c0dd47cb905f4e717db81c0db27e381c0d727f381c0d4280381c0d0281381c0cd281b81c0ca282b81c0c7283381c0c4284381c0c0284b81c0bd285381c0ba285b81c0b7286381c0b4286b81c0b2287381c0af287381c0ac287b81c0a9287b81c0a6287b81c0a3287b81c0a1287b81c09e287b81c09b287b81c099287b81c096287381c094286b81c092286381c090285b81c08f285381c08d284381c08b283b81c08a282b81c089282381c087281381c086280381c08527f381c08427e381c08227d381c08127bb81c08027ab81c080279381c07f277b81c07e276381c07e274381c07d272381c07d26f9f05b07c1669f058a7c15f9f05787d178b81c0d85c9f8df6e07034d6e7f381b81c0ce5ca753a80484b81c0c85f2814081488381c0c964ac9649b4da0d62ae07032592b25926d368458d381c0b359a71389148a1563ee0702cd6686392381c0b45a21ce50e0702d16888396381c0b55aa24e60e0702d56a8a39a381c0b65b230e70e0702dd6e8e39db81c09029f381c0922a0b81c0952a2381c0972a3b81c0992a5381c09b2a6b81c09d2a7b81c09e2a9381c0a02aa381c0a22ab381c0a52ac381c0a82acb81c0ab2adb81c0ae2ae381c0b12aeb81c0b32aeb81c0b62af381c0b92af381c0bc2afb81c0bf2afb81c0c22afb81c0c52af381c0c82af381c0cb2aeb81c0ce2aeb81c0d12ae381c0d42adb81c0d82ad381c0dc2ac3806aee51aabac6a6f21a83e469aff1a541c68d1019fc69cae070368e652b74381c0d6375b81c0d4276b81c0da6d34cddee070365b2d1378b81c0d0279381c0ce27a381c0cc27ab81c0cb27bb81c0c927c381c0c727cb81c0c627db81c0c427e381c0c327eb81c0c127fb81c0bf280381c0be281381c0bd282381c0bc283381c0ba284381c0b9285b81c0b6287381c0b4288b81c0b128ab81c0b028d381c0af28fb81c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨224,240,224,256,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 28287 :=
  Segment.checked (readColumns 256 0x81b81c0bb281b81c0ba282381c0b8282b81c0b7282b81c0b5283381c0b1283b81c0b359a753a86483b81c0b058200e0ee0702b95c7b383b81c0ab559d8e0ee0702a95473383381c0a8541bce0ae0702994c6c382381c0a5529a4e06e0702914867380b81c0c160a89446447fb81c0c160a85426247e381c0c060281406047cb81c0c06027d3e5e47ab81c0d06832190bf5fa793c7d3e971de2e0703519a5b375b81c0da67251285946724d26582679585ac55171381c054274381c054276b81c053278b81c05327ab81c05227cb81c05227eb81c052280381c052282381c052283b81c052285381c053287381c053288b81c05428a381c05528bb81c05628d381c05728eb81c058290381c059291b81c05b293381c05c294381c05e295b81c060296b81c062298381c064299381c06629a381c06929ab81c06b29bb81c06e29cb81c07129d381c07429e381c07729eb81c07b29f381c07f2a0381c0822a0b81c0862a1381c08b2a1c4622e07023ce891289381c0933a2c4a24e070260e8b1289381c09d3a2d06833e9f4e2712b95c4a24e070289e891289381c0a73a24de6f2b95c4a24f97cb81c0ad6a1caa551188be1f0e0702c96872a9544622f87c381c0b85a1486430179b81c0bf4a148e470576b81c0c64a141dd2e07033ce830571381c0dc3a0c08680fc19fbd867ced19e398676e119d381c0de29cb81c0db29bb81c0d929ab81c0d729a381c0d5299381c0d4298381c0d3297381c0d2296381c0d1295381c0d0294381c0d0293381c0d0292381c0cf290b81c0d028fb81c0d028e381c0d128d381c0d128bb81c0d228a381c0d4288b81c0d5286b81c0d7284b81c0da282381c0dd27fb845f0e7100000000000000000000000072381c0dc274b81c0d8276b81c0d5278381c0d2279b81c0cf27b381c0cc27c381c0c927db81c0c627eb81c0c327fb81c0c0280b81c0bd281381c0ba282381c0b7282b81c0b4283b81c0b1284381c0ae284b81c0ab284b81c0a8285381c0a5285381c0a2285b81c09f285b81c09c285b81c09a285381c097285381c095284b81c093284381c091283b81c090283381c08e282b81c08c282381c08a281381c089280b81c08727fb81c08627eb81c08527db81c08327cb81c08227bb81c08127a381c080279381c07f277b81c07e275b81c07d274381c07c271b81c07b26e9ec5a67a1651e4588791611e05e0e070361827837d381c0d262a7d3e78481381c0d369b198cac561e1612e0703198cac562492478587b81c0c763ab55a93499e562ae0702b55a7a38d381c0ad56a512887439e963ee0702b95c7b391b81c0ae571f0e50e0702bd5e7d396381c0af579f8e60e0702c1608039a381c08129bb81c08329db81c08529f381c0872a0b81c0892a2381c08b2a3b81c08d2a5381c08f2a6381c0912a7b81c0932a8b81c0952aa381c0972ab381c09a2ac381c09d2acb81c0a02adb81c0a32ae381c0a62aeb81c0a92af381c0ac2afb81c0ae2afb81c0b22b0381c0b52b0381c0b82b0b81c0bb2b0b81c0be2b0b81c0c12b0381c0c42b0381c0c72b0381c0cb2afb81c0ce2af381c0d12aeb81c0d52ae381c0d92adb81c0dd2ad38c6b0eb1ab3cc6a8fa1a940469f0672b81c0d93a5c31d0e070354e911175381c0d23a1c59dae070340e7b1d77381c0ce399ca1e0e070334de4e0703309e6e0703309eae07032c9ece07032c9eee0703289f0e070355aac937cb81c0c827d381c0c727db81c0c627e381c0c527eb81c0c327f381c0c227f381c0c127fb81c0c0280381c0bf280b81c0be280b81c0bd281381c0bd281b81c0be282381c0be282381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨224,240,224,256,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 27439 :=
  Segment.checked (readColumns 256 0x83381c0b8283381c0b7283381c0b7283381c0b6283b81c0b5283b81c0b4283b81c0b34ba14e10e0702c1447d384381c0ac561dce0ee0702a95473383b81c0a8541bce0ce07030d86a6531ad20ce07030984a4521a1208e07030984a351995206e07030582a150989202e07030180b058281406057fb81c0c06027d3e5e47e381c0d0682fd7e9e4f1715f2e070341a0c8642fd7e9d4e9699ece0703418c58378b81c0d56423d1e56475b81c0da64a3d1e5546514c59a5216a1445be50173381c04f275b81c04e278381c04e27a381c04e27bb81c04d27db81c04d27fb81c04d281381c04d282b81c04e284b81c04e286381c04f287b81c04f289381c05028ab81c05128c381c05228db81c05428f381c055290381c056291b81c058293381c05a294381c05c295381c05d296b81c060297b81c062298381c065299381c06729a381c06a29ab81c06d29b381c07029c381c07429cb81c07729d381c07b29db81c07f29eb81c08329f43e1ee07021ce7f0f87b81c08c39fc3e1ee070244e7f0f87b81c09539fc3e1ee070268e7d0f87b81c0a039f4ca65269343e1ee07029567b2592c3a1cf77bb81c0ab59e48a45087e381c0b049e4964b0e7b381c0b749e449e4e0702f4e771276b81c0c539dc41d2e070338e770d71381c0dc39dc246770319d3f8670f719bbbc66cea19ab94668e2199380662e070378a5ee070370a5ae07036ca56e070368a54e070364a50e070360a4ce070360a48e070360a42e070360a3ee070360a3ae070360a34e070364a30e070364a2ae070368a24e07036ca1ee070374a18e0183b84604e517dbac4000000000000000000000000001c6e07036c9cee07035c9d4e0703509dae0703449e0e0703389e4e07032c9e8e0703209ece0703149f0e0703089f4e0702fc9f8e0702f09fae0702e49fce0702d8a00e0702cca02e0702c0a04e0702b4a04e0702a8a06e07029ca08e070290a08e070288a08e07027ca08e070270a08e070268a06e070260a06e070258a04e070254a02e07024ca00e0702449fee07023c9fce0702389f8e0702309f6e07022c9f2e0702289f0e0702209ece07021c9e8e0702189e4e0702149dee0702109d8e07020c9d2e0702089cce0702049c4e0702049ba8016b1fc5987f1621f857e7e15d9f45e2e070361727e37db81c0d35c1f8e06e070339789d4e9f9216e07031584a0501f9222e07032190af57a5d2e7e58bb81c0c8642c160984c1fd638e0702c160984c2311880590b81c0b158a04e4ce0702c562994ca351a8743a110881795381c0b158a08e5ee0702c96483399b81c0b259210e6ee0702cd668639d381c08829f381c08a2a0b81c08c2a2b81c08e2a4381c0902a5b81c0912a7381c0932a8381c0952a9b81c0972aab81c0992ac381c09b2ad381c09d2ae381c0a02af381c0a32afb81c0a52b0381c0a82b1381c0ab2b1b81c0ae2b1b81c0b12b2381c0b42b2b81c0b72b2b81c0ba2b2b81c0bd2b2b81c0c02b2b81c0c32b2b81c0c62b2b81c0c92b2b81c0cd2b2381c0d02b1b81c0d42b1381c0d72b0b81c0dc2b03806bee71aebb86b6f61acbf46af041aa429cae070360ea11074b81c0d43a6459d6e070344e911c77381c0cf3a1491e0e070334de4e0703309e8e07032c9eae0703289eee0703249f0e0703209f4e07031c9f6e07034da6c637e381c0d369b3198c547eb81c0c427f381c0c327fb81c0c1280381c0c0280b81c0bf281381c0bd281b81c0bc282381c0bb282b81c0ba282b81c0b9283381c0b9283b81c0b9284381c0ba284381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨224,240,128,160,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 26705 :=
  Segment.checked (readColumns 256 0x26ae0701c0a66e0701b4a60e0701a8a5ce07019ca58e070190a54e070184a50e070178a4ce07016ca48e070164a42e070158a3ee070150a38e070144a32e070261304f38b381c0974b934e26e0702592c4b387b81c0954a928e16e0702512848383b81c0ba5d2512847481381c0ba5d24d266c361155f8e0702e57292491111ece0703359ab95ca492443577381c0d866a211042466a1d0e412671045ac40171381c040274b81c040277b81c040279b81c04027c381c04027e381c04127fb81c042281b81c042283381c043284b81c044286381c045287b81c047288b81c04828a381c04928b381c04b28c381c04d28cb81c04f28db81c05128eb81c05328f381c05528fb81c057290381c05a290b81c05c291381c05f291381c062291381c066290b81c069290381c06d28f381c07028e381c07428cb81c07828b381c07d289381c081287381c085285381c08a283381c08f281b81c094280381c09927f381c09e27e381c0a327d381c0a827c381c0ad27b381c0b227a381c0b8279381c0bd278381c0c3276b81c0c9274b81c0d0271b81c0dc200000000000000000000000000000000006a33c5c0c5173b81c0c2276381c0c0278b81c0bf27ab81c0bf27cb81c0bf27e381c0c027fb81c0c1281381c0c2282b81c0c4284381c0c6286381c0c9287381c0cc288b81c0d028a3e9f4e070350e2cfb7dbb5dae07037122ee318c390630e07035ca32e070348a32e070334a34e070324a34e070314a34e070304a36e0702f4a36e0702e8a36e0702dca36e0702cca36e0702c0a36e0702b4a36e0702a8a36e07029ca36e070290a36e070288a34e07027ca34e070270a32e070268a30e070260a30e070254a2ee07024ca2ce070244a2ae07023ca26e070234a24e070230a20e070228a1ce070224a18e070220a14e07021ca10e070218a0ce070214a06e070210a02e0702109fce0702109f6e0702109f0e0702109eae0702109e4e0702109dee0702109d6e0702149d0e0702149c8e0702189be8716d2205a489164a2c57e8d15c238560911532605e0e0703609f4e07034ca02e070340a0ee070334a1ae07032ca24e070320a2ee070318a38e07030ca40e070304a48e070300a50e0702f8a56e0702f4a5ee0702f0a64e0702f0a6ce0702eca72e0702eca78e0702f0a7ee0702f0a82e0702f4a88e0702f4a8ee0702f8a92e0702fca96e070304a9ae070308a9ee070310aa2e070318aa4e070320aa6e070328aa6e070330aa6e07033caa8e070344aa8e07034caa6e070358aa6e070364aa4e070370aa2e01a839469ce91a63bc694f41a3bec6870219fc293e9629c44d4a8e295c91508a25521c5588415620455a7f1559f454c7d173b81c0da509f4dd6e07035d387e377381c0d44c1f8de2e0703452a7e37a381c0cf491f8deee070335227e37cb81c0ca481f8df8e070321227d37fb81c0c649a1d0e7b481381c0c34a1e8e0ae0703012a79384381c0bd4a9e0e16e0702e52a78387381c0b54a9e4e22e0702bd2e7a38ab81c0a74d9ece30e0702bd5e964b1f5238e0702bd5e7e390b81c0b0581fce4ce0702c1607f395b81c080298b81c08029bb81c08029f381c0812a1b81c0832a4381c0862a6381c0892) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨224,240,128,160,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 26435 :=
  Segment.checked (readColumns 256 0x99b81c06f298b81c06b297b81c068296b81c064296381c061295381c05e294381c05b293381c058292381c09b4d954e42e070269345338fb81c0984c140e38e07025d2e4e38cb81c0964b130e2ce0702552a4a389b81c0944a120e1ee07024d2646385b81c0b95ca492444483b81c0b95ca492443481381c0b95ca45224247eb81c0cc662e17090481015ece0703459284420fd1dce0703659284420f91943d1660f45a83c1700f05cee0700f09dae0700f09e4e0700f09ece0700f09f4e0700f49fce0700f4a02e0700f8a08e0700fca0ee070100a14e070104a1ae070108a1ee070110a24e070114a28e07011ca2ce070124a2ee070128a32e070130a34e07013ca36e070144a38e07014ca3ae070158a3ce070160a3ce07016ca3ce070178a3ae070184a36e070194a32e0701a4a2ee0701b0a28e0701c0a22e0701d4a1ce0701e4a16e0701f4a10e070208a0ce07021ca06e07022ca02e0702409fee0702589fae07026c9f8e0702809f6e0702949f2e0702ac9eee0702c09ece0702d89e6e0702ec9e2e0703049dce0703209d4e07033c9c6e070370800000000000000000000000000000000001accc1703145cee0703089d8e0703009e0e0703009e8e0703009f0e0703009f6e0703049fce070308a02e070310a08e070318a0ee070324a14e070330a1ae070340a20f87c381c0d43893e5f2ec76399cce07036d626e3189b94628e070360a28e070348a28e070338a2ae070324a2ae070314a2ae070308a2ae0702f8a2ce0702eca2ce0702dca2ce0702d0a2ce0702c4a2ce0702b8a2ce0702aca2ce0702a0a2ae070298a2ae07028ca2ae070284a28e070278a26e070270a26e070268a24e07025ca22e070254a20e07024ca1ee070244a1ce070240a18e070238a14e070234a10e070230a0ee07022ca0ae070228a06e070224a00e0702209fce0702209f6e0702209f0e07021c9eae07021c9e4e0702209dee0702209d8e0702209d2e0702249cae0702289c08b16ea305ae8d16823c58e9115ea5056698152a80401e2e07035c9f6e07034ca04e07033ca12e070334a1ee070328a28e070320a32e070318a3ce070314a44e07030ca4ee070308a56e070304a5ee070300a64e0702fca6ce0702fca72e0702fca7ae0702fca80e0702fca86e0702fca8ce070300a90e070304a96e070304a9ce070308aa0e070310aa4e070314aa8e070318aace070320aaee070328ab0e070330ab0e070338ab2e070340ab2e070348ab2e070350ab2e07035cab2e070368ab0e070374aaee11ab3946aaea1a9bbd36982a8bd1468f2a73e94e8a2a5c0152862a441d56832a1c3d588129ec615a7e2569f055c7a1569e455a771559d854a76174381c0da4f9d8dd8e0703593477377b81c0d34b1dcde4e070341247837ab81c0ce471e4df0e07032d187a37db81c0c9451ecdfce070319107b380381c0c4449ece06e070309147a383381c0bf459e4e12e0702f11878386381c0b9459e0e1ee0702d51679389381c0b1449ece2ae0702b1107e38cb81c0a643a08e3ae0702751885390b81c0b259210e4ae0702c96483395381c083298381c08229bb81c08229f381c0832a2381c0852a5381c0882a7381c08b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨224,232,160,192,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 27798 :=
  Segment.checked (readColumns 256 0x96381c074295b81c070295381c06c294b81c069293b81c065293381c062292381c05f291b81c05d290b81c05a28fb81c05728eb81c09b4d954e34e070269345338c381c0984c140e2ae07025d2e4e389381c0974b934e1ce0702592c4b385b81c0954a924e0ee0702e974944a121204e0702e974944a11d1fae0703359aba5d24d264557b381c0cd66ae57292491115dce0703619e894490d1a04216b9085c4e0701049d2e0701049dce0701049e4e0701009eee0701009f6e0701049fee070104a04e070104a0ce070108a14e070108a1ae07010ca20e070110a26e070114a2ce070118a32e07011ca36e070124a3ae07012ca40e070134a42e070138a46e070140a4ae07014ca4ee070154a50e07015ca54e070168a56e070170a58e07017ca5ae070188a5ae070198a5ce0701a4a5ce0701b4a5ce0701c0a5ce0701d0a5ce0701e0a5ae0701f0a5b0683381c081395c160ae070214e4f0381b81c08939040200e070238e1ce07024ca10e070260a06e0702749fee0702889f8e0702a09f2e0702b49eee0702cc9e8e0702e49e2e0702fc9dce0703189d4e0703389c6e07036c800000000000000000000000000000000000001c0cb173b81c0c7276381c0c6278381c0c527a381c0c527c381c0c627db81c0c727fb81c0c9281381c0cb282b81c0ce284381c0d12853d5eae070354e18f67b3add6e572b81c0dc586b8c61ee070364a20e070350a22e070340a24e070330a26e070320a28e070310a28e070304a2ae0702f8a2ce0702e8a2ce0702dca2ce0702d0a2ee0702c4a2ee0702b8a2ee0702aca2ee0702a0a2ee070298a2ee07028ca2ee070280a2ce070278a2ce070270a2ae070264a28e07025ca28e070254a26e070248a24e070240a22e07023ca1ee070234a1ce07022ca18e070228a16e070224a12e07021ca0ee070218a0ae070214a06e070210a02e07020c9fee0702089fae0702049f4e0702009f0e0702009eae0701fc9e4e0701fc9dee0701fc9d8e0702009d0e0702009cae0702009c08116e2045aa821662085888315ea105dee0703616c8637d381c0d358a20e04e07033d5a8b384b81c0cb55234e1ee07031d4e9038ab81c0c353250e34e0702f558a25126123ee0702f57aac5628d469a592381c0bd5eab158a351a7d3e9d4ea69e50e0702f57a9a396381c0bd5ea68e60e0702f57a9a39a381c0be5f26ce6ee0702f97c9c39db81c0bf5fa78e7ce070280a82e070288a88e070290a8ee070298a94e07029ca9ae0702a4a9ee0702a8aa2e0702b0aa8e0702b8aace0702bcaaee0702c8ab2e0702d4ab4e0702e0ab6e0702e8ab8e0702f4ab8e070300abae070308abae070314abae070320abae07032cabae070334ab8e070340ab8e070350ab6e07035cab4e070368ab0e070378aaee21aab9c6a6ec1a8bc869ef71a63f8691051a243067d1519ac845cae070375bada375395cae07036db6d6476b99cce070350ddee773b81c0d23793a5d2e07033cde8ea75381c0cd37b381c0cb27cb81c0c927db81c0c627eb81c0c427fb81c0c2281381c0c0282381c0be283b81c0bc284b81c0ba286381c0b7287b81c0b4289381c0b128b381c0ad28d381c0a828f381c0a2291b81c09c294b81c096298381c09229c381c09029fb81c0902a2381c0922a4381c0932) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)

def b35 : Box := ⟨232,240,160,192,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b35c0 : Segment b35 0 256 27805 :=
  Segment.checked (readColumns 256 0x258e0701e8a56e0701d8a54e0701c8a52e0701b8a4ee0701a8a4ce07019ca4ae070190a46e070184a44e070178a40e0702793c5b38f381c09d4e964e38e07026d365638cb81c09a4d150e2ee070265325238a381c0984c13ce22e07025d2e4e387381c0964b130e14e0702ed76954a92920ce0702ed76954a925202e0702e974944a1211f6e0703359aba5d24d264657ab81c0d76bb359aba5d24d2645676381c0d967225124446810c5b043171b81c042274b81c042277381c041279b81c04127bb81c04127db81c04127fb81c042281381c042283381c042285381c043286b81c044288381c045289b81c04628b381c04728cb81c04828db81c04a28f381c04b290381c04d291381c04f292381c051292b81c053293b81c055294b81c058295381c05a296381c05d296381c060296b81c063297381c066297381c06a297b81c06d297b81c071297b81c075297b81c079297c1e0ee0701f4e5d0783b81c081396c1a0ce070214e550582b81c08a39340e06e07023ce22e07024ca12e070260a08e070274a00e07028c9f8e0702a09f2e0702b89ece0702d09e8e0702e89e2e0703009dae0703209d2e07034080000000000000000000000000000000000000001c0cd174381c0ca276b81c0c8278b81c0c827ab81c0c827cb81c0c927e381c0cb27fb81c0cd281b81c0cf282b81c0d32843d1e8e07035ce14e070378a16e1186b81c0d8287381c0d3287b81c0cf288381c0cb288b81c0c7289381c0c4289b81c0c028a381c0bd28a381c0ba28ab81c0b728ab81c0b328ab81c0b028b381c0ad28b381c0ab28b381c0a828b381c0a528b381c0a228ab81c0a028ab81c09d28ab81c09b28a381c098289b81c096289b81c094289381c092288b81c090288381c08e287381c08c286b81c08b285b81c089285381c088284381c087283381c085282381c084281381c083280381c08227f381c08127e381c08027cb81c08027bb81c07f27a381c07e278b81c07e277381c07e275b81c07e274381c07f272381c07f2701fc5b68016a2005968116120857883179381c0d75aa10df8e0703496286382381c0ce56a24e14e070329548b388b81c0c654a38e2ce070305549138db81c0bb59a914894490381c0bb5daa552a05025964ae0702f17897394b81c0bc5e25ce5ae0702f17897398b81c0bc5e25ce6ae0702f1789839cb81c0bd5ea64e78e0702f97c9b3a0381c09e2a1b81c0a02a3381c0a22a4b81c0a42a5b81c0a52a7381c0a72a8b81c0a92a9b81c0aa2aab81c0ac2abb81c0ae2acb81c0b12ad381c0b42adb81c0b62ae381c0b92aeb81c0bc2af381c0be2af381c0c12afb81c0c32afb81c0c62afb81c0c92af381c0cc2af381c0cf2af381c0d22aeb81c0d52ae381c0d82adb81c0dc2acb806b0e41ab3a46a8ef1a93d069efa1a6404691081a243c67b19173381c0dd6eb64dd4e572b81c0db6db591dae673381c0da6d35daed3577b9dcee070344de4e974b81c0cf37a3a9d4e070334deceb75b81c0cb37c381c0c927d381c0c627e381c0c427f381c0c2280b81c0c0281b81c0be282b81c0bc284381c0ba285b81c0b8286b81c0b5288381c0b2289b81c0ae28bb81c0aa28db81c0a528fb81c09f292b81c099296381c09429a381c09229e381c0922a0b81c0932) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b35_ok : Covered b35 := finish b35c0 (by decide)

def b36 : Box := ⟨224,232,160,192,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b36c0 : Segment b36 0 256 27094 :=
  Segment.checked (readColumns 256 0x95381c072295381c06d294b81c06a294381c066293b81c062292b81c05f292381c05c291381c09d4e964e42e07026d365638fb81c09a4d150e3ae070265325138db81c0984c13ce30e07025d2e4d38ab81c0964b12ce24e0702552a49387b81c0944a11ce16e0702e97493499b0d845583b81c0b95ca492444481381c0b95ca45224247eb81c0cd66ae57291489055eee070359acd168b3d9ecc662e17090481021dee0703619685428fd19c3e16a8f45c03d173b81c03d276381c03c278b81c03c27ab81c03c27cb81c03c27eb81c03c280b81c03d282b81c03d284381c03e285b81c03f287b81c040289381c04128ab81c04228bb81c04328cb81c04528e381c04628f381c04828fb81c04a290b81c04c291b81c04e292381c051292b81c053293b81c056294381c058294381c05b294b81c05f294b81c062294381c065294381c069293b81c06d292b81c071291381c07528f381c07928cb81c07d28a381c082287b81c086285b81c08b283b81c090282381c095280b81c09a27fb81c0a027e381c0a527d381c0ab27c381c0b127ab81c0b7279381c0be277b81c0c5275b81c0cd271b81c0db2000000000000000000000000000000000000006cb385c6e0703249d0e0703189dae0703189e2e0703149eae0703189f0e07031c9f6e0703249fce07032ca02e070334a08e070344a0ef379b81c0d53843d1e8ea75395cae070371612e3185381c0da285b81c0d5286381c0d0286b81c0cc287381c0c9287b81c0c5287b81c0c2288381c0be288b81c0bb288b81c0b8288b81c0b5289381c0b2289381c0af289381c0ad289381c0aa289381c0a7288b81c0a5288b81c0a2288b81c0a0288381c09d287b81c09b287b81c099287381c097286b81c095286381c093285b81c091284b81c090284381c08e283381c08d282b81c08b281b81c08a280b81c08927fb81c08827eb81c08727db81c08627cb81c08627bb81c08527ab81c084279381c084277b81c083276381c084274b81c084273381c084271b81c08526fa145b48616aa1c59a88162a2457a8a15aa305e0e0703615a8f37db81c0d252a50e06e07033ca14e07032ca22e070320a2ee070314a38e070308a42e0702f8a4ce0702eca56e0702e0a5ee0702d8a66e0702cca6ee0702c4a76e0702c0a7ce0702bca84e0702b8a8ae0702b8a90e0702b8a96e0702b8a9ce0702bcaa2e0702bcaa6e0702c0aace0702c4ab0e0702c8ab4e0702d0ab8e0702d8abae0702e0abce0702ecabee0702f4ac0e0702fcac2e070308ac4e070310ac4e07031cac4e070324ac4e070330ac4e07033cac4e070348ac2e070354ac0e070360abee070370abce01aeb906b6e91ad3b86aef31aabe46a4ff1a7c146970c1a3c506811d17338dc6e070375bada475b95cae07036db6d547739dcee07034cde2e874381c0d86c351a8d057a3a9d4e070338deceb75b81c0cb37c381c0c927db81c0c727eb81c0c427fb81c0c2281381c0c0282381c0be283b81c0bc284b81c0ba286381c0b8287381c0b5288b81c0b328a381c0b028bb81c0ad28d381c0a928f381c0a5291381c0a1294381c09c297b81c09829bb81c09529fb81c0942a2b81c0952a5381c0952) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b36_ok : Covered b36 := finish b36c0 (by decide)

def b37 : Box := ⟨232,240,160,192,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b37c0 : Segment b37 0 256 27096 :=
  Segment.checked (readColumns 256 0x252e0701e4a52e0701d0a50e0701c0a4ee0701aca4ee0701a0a4ce070190a48e070184a46e07027d3e5d391381c09d4e968e40e070271385838f381c09b4d954e38e070265325238d381c0984c140e2ee07025d2e4e38a381c0964b130e22e0702552a4a387381c0ba5d2512848485381c0ba5d24d266d3691960ce0702e9749349915202e0702e57292491111f8e0703359ab95ca45224257ab81c0d2652190c41476b81c0d965100d9c3f16b8f85c03e173b81c03d276381c03d278b81c03d27ab81c03d27cb81c03d27eb81c03d280b81c03e282381c03e284381c03f285b81c03f287381c040289381c04128ab81c04228bb81c04428d381c04528e381c04728f381c049290381c04b290b81c04d291b81c04f292381c051293381c054293b81c056294381c059294b81c05c294b81c05f294b81c062294b81c066294b81c069294381c06d293b81c071292381c075290b81c07928e381c07e28b381c082288381c087286381c08c284381c091282381c096280b81c09b27fb81c0a027e381c0a627d381c0ac27bb81c0b227ab81c0b8279381c0bf277381c0c6275381c0cf200000000000000000000000000000000000000006db405c8e07032c9d2e0703249dce0703209e4e0703249eae0703249f2e07032c9f8e0703349fee07033ca04e070348a0af279381c0d7383bcde6e974b91c8e070379610e2184b81c0d8285381c0d3285b81c0cf286381c0cb286b81c0c8286b81c0c4287381c0c1287b81c0be287b81c0ba288381c0b7288381c0b4288381c0b1288381c0af288b81c0ac288381c0a9288381c0a6288381c0a4288381c0a1287b81c09f287b81c09d287381c09a287381c098286b81c096286381c094285b81c092285381c090284381c08f283b81c08d282b81c08c282381c08b281381c089280381c08827f381c08727e381c08627d381c08527c381c08527b381c08427a381c083278b81c083277b81c082276381c082274b81c082272b81c083271381c08326f2105b28416a21459886161a1c5788815aa285e6e0703595a8d37eb81c0d252a44e0ae070338a18e070328a24e07031ca30e070310a3ce070300a46e0702f4a4ee0702e8a58e0702dca60e0702d0a68e0702c4a70e0702bca78e0702b4a80e0702b0a86e0702b0a8ce0702b0a94e0702b0a9ae0702b0a9ee0702b4aa4e0702b8aaae0702b8aaee0702bcab2e0702c4ab8e0702c8abae0702d0abee0702dcac0e0702e4ac2e0702f0ac4e0702f8ac6e070300ac6e07030cac8e070314ac8e070320ac8e07032cac8e070334ac6e070340ac6e07034cac4e07035cac4e070368ac0e070378abee21af3986b8eb1ad3c06b0f61ab3f06a7021a7c206970f1a34606792773b8dc6e070375bad9575b95cae07036db6d547739dcee070365b2d2478ba1d0e070340de6e974b81c0ce37b3add6e07032cdf0ec76381c0c937d381c0c727e381c0c427fb81c0c2280b81c0c0281b81c0be282b81c0bc284381c0ba285381c0b8286b81c0b6287b81c0b3289381c0b028ab81c0ad28c381c0aa28db81c0a628fb81c0a2292381c09e295381c099299381c09629db81c0962a1381c0962) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b37_ok : Covered b37 := finish b37c0 (by decide)

def b38 : Box := ⟨224,240,128,160,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b38c0 : Segment b38 0 256 26295 :=
  Segment.checked (readColumns 256 0x262e0701b4a60e0701a4a5ce070194a58e070188a56e070178a52e07016ca4ee0702713858392b81c09b4d954e46e0702653252390b81c0984c13ce3ee07025d2e4d38e381c0954a928e32e070251284838b381c09349918e26e0702492444387b81c0b95ca452242486381c0b95ca452241483b81c0b85c2412068340fd604e07033198b85c23d1e3e57eb81c0c96330984be5f2d56aa452205023c87b381c0d262a01003b477381c0d862a01003a4638e4594391690e05bc38173381c038275b81c038278381c03827a381c03827c381c03827e381c039280381c03a281b81c03b283381c03c284b81c03d285b81c03e287381c03f288381c041289381c04228a381c04428ab81c04628bb81c04828c381c04a28cb81c04d28cb81c04f28d381c05128d381c05428d381c05728cb81c05a28c381c05d28b381c06128a381c065288b81c069287b81c06d286381c071285381c075284381c07a283381c07e282381c083281381c088280b81c08d27fb81c09327f381c09827eb81c09d27e381c0a327d381c0a827cb81c0ae27bb81c0b427a381c0b9279381c0c0277b81c0c6275b81c0ce271b81c0db20000000000000000000000000000000000006c3285c0c4173b81c0c2276381c0c1278381c0c027a381c0c027bb81c0c127d381c0c227eb81c0c4280381c0c6281b81c0c9283381c0cc285381c0cf2863d9ece070350e1cf77bbadd6e572b81c0db587b8c61ee6187b81c0d8287b81c0d3288381c0ce288381c0ca288381c0c6288381c0c2288381c0bf288381c0bc288b81c0b8288b81c0b5288b81c0b2288b81c0af288381c0ad288381c0aa288381c0a7288381c0a5287b81c0a2287381c0a0287381c09e286b81c09c286381c09a285b81c098285381c096284b81c094284381c092283381c091282381c090281381c08f280b81c08e27f381c08d27e381c08c27d381c08c27bb81c08b27ab81c08b279381c08c277b81c08c276381c08c274381c08d272b81c08d271381c08e26f23c5b291169a4c59896161a6456e9e10000079381c0d627e381c0d2282381c0cf285b81c0cc288b81c0ca28b381c0c828db81c0c6290381c0c5292b81c0c4294b81c0c3297381c0c2299381c0c129ab81c0c129cb81c0c129eb81c0c02a0381c0c12a2381c0c12a3b81c0c12a5381c0c22a6b81c0c32a7b81c0c42a9381c0c52aa381c0c62abb81c0c72acb81c0c82adb81c0ca2ae381c0cc2aeb81c0ce2af381c0cf2af381c0d12afb81c0d32afb81c0d52afb81c0d82afb81c0db2af381c0de50a40ebae252a2cab8e653a1cab6ea55210ab4ef55a08ab0f4569fcaacf9571f4aa6ff579ecaa106579e4a990d579dca9115579d4a831e579d095c721569c4558701551bc5486f174381c0da4f1c0ddae0703593270378381c0d24a1c4de8e07033d1e7237bb81c0cd459d0df4e0703290e7537e381c0c7421dcdfee070314fe7a381381c0c2282b81c0c0284381c0bd285381c0bb286b81c0b8288381c0b5289b81c0b128b381c0ad28d381c0a928eb81c0a4290b81c09e292b81c097295381c08f297b81c08929b381c08629eb81c0862a2381c0882a5b81c08b2a7b81c08d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b38_ok : Covered b38 := finish b38c0 (by decide)

def b39 : Box := ⟨224,240,128,160,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b39c0 : Segment b39 0 256 26434 :=
  Segment.checked (readColumns 256 0x260e0701b0a5ce0701a0a5ae0702894463395b81c0a050180e54e0702793c5c394381c09c4e160e4ce07026d3655392b81c0994c948e46e070261304f390b81c0964b130e3ce0702552a4938e381c0944a11ce32e07024d264538b381c09148908e26e0702e5729148905220e0702e17090480fd218e0702e1708f478f520ee0702dd6e8e47194ca3b581b81c0cc6630984b75ba351a3a67eb81c0cc601f4fa3947bb81c0d3601f0f837477381c0d8608d8d88351640d45a03416d8d05c8e0700d09d2e0700d09dce0700d09e6e0700d09eee0700d09f6e0700d49fce0700d8a02e0700d8a08e0700dca0ee0700e0a14e0700e8a18e0700eca1ee0700f0a20e0700f8a24e070100a26e070108a28e070110a2ae070118a2ce070120a2ce07012ca2ce070134a2ce070140a2ce07014ca2ae070158a26e070168a22e070174a1ee070184a1ae070194a16e0701a4a12e0701b4a0ee0701c8a0ce0701d8a08e0701eca06e070200a04e070214a02e070228a00e0702409fee0702549fce07026c9fae0702809f6e0702989f4e0702b09f0e0702c89eae0702e09e6e0702f89e0e0703149d6e0703349c6e07036c80000000000000000000000000000000000001b4c8171381c0c4274381c0c2276381c0c1278381c0c1279b81c0c227b381c0c327cb81c0c427e381c0c627fb81c0c9281b81c0cc283381c0cf284bd1e8e070350e16f57aba9d4e572b81c0db586390616e7185b81c0d8285b81c0d3285b81c0ce285b81c0ca285b81c0c7285b81c0c3285b81c0c0286381c0bc286381c0b9286381c0b6286381c0b3285b81c0b1285b81c0ae285b81c0ab285b81c0a9285381c0a7284b81c0a4284b81c0a2284381c0a0283b81c09e283381c09c282b81c09a282381c098281b81c097281381c095280381c09427f381c09327e381c09227d381c09127c381c09127b381c090279b81c090278b81c090277381c090275b81c090273b81c091272381c0922702485ba9316ca545a89716726858c9e15da9040000001e6e0703589fae070344a0ae070338a18e07032ca24e070324a30e07031ca3ce070314a46e070310a4ee07030ca58e070308a60e070308a6ae070304a72e070304a7ae070304a80e070304a88e070308a8ee070308a96e07030ca9ce07030caa2e070310aa8e070314aace070318ab2e07031cab6e070324abce070328abee070330ac2e070334ac4e07033cac6e070344ac6e070348ac8e070351468c3b2381c0d65421cec8e07036154843b2381c0db56204ec8e0569fcac6e2571f0ac4e6579e8ac2ea581e0ac0ef589d8abcf4589d4ab8f9591ccab4ff591c4aaf05591c0aa90b589b8aa113589b4a971b581b0a8925579ac95a6a1561a4552691519a45d2e0703653a6a377381c0d54b9a8de4e070349246b37ab81c0cf469b4df0e070331106e37db81c0c9421c0dfce070318fe74380b81c0c3281b81c0c1283381c0be284b81c0bc286381c0b9287b81c0b6289381c0b328a381c0b028bb81c0ad28db81c0a928f381c0a5290b81c0a1292b81c09c294b81c097297b81c09229ab81c08d29e381c08b2a2381c08c2a5b81c08e2a8381c08f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b39_ok : Covered b39 := finish b39c0 (by decide)

def b40 : Box := ⟨224,232,160,192,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b40c0 : Segment b40 0 256 26794 :=
  Segment.checked (readColumns 256 0x94b81c070294381c0a6531ace50e0702914867393b81c063293381c060292b81c09e4f170e48e0702753a59391381c09b4d958e42e070269345338fb81c0984c140e3ae07025d2e4e38db81c0964b12ce30e0702552a4938b381c0944a11ce26e07024d2645387b81c0b95ca492443486381c0b95ca45226934905610e0702e1709048101206e07033198b85c23d1e3e57f381c0cc662e1708f478f55eee0703459082410f11dee070361903b3660e85a63916f8e45cae0700e09d6e0700e09dee0700e09e8e0700e09f0e0700e09f8e0700e09fee0700e4a06e0700e4a0ce0700e8a14e0700e8a1ae0700eca20e0700f0a26e0700f4a2ae0700fca30e070100a34e070108a38e070110a3ae070118a3ee070120a40e070128a42e070134a44e07013ca46e070148a48e070150a48e07015ca48e07016ca46e070178a44e070184a40e070194a3ae0701a4a36e0701b4a2ee0701c4a28e0701d4a22e0701e8a1ce0701f8a16e07020ca10e070220a0ce070234a06e070248a02e0702609fee0702749fae07028c9f6e0702a49f2e0702bc9ece0702d49e6e0702f09e0e07030c9d6e0703309c6e07036c8000000000000000000000000000000000000001bccb172b81c0c7275381c0c6277381c0c6279381c0c627ab81c0c727c381c0c927db81c0cb27f381c0cd280b81c0d12823c9e4e070354e0af2793a5d2e472381c0dc58339060ee070368a10e070354a10e070344a12e070334a14e070324a14e070318a16e070308a16e0702fca18e0702f0a18e0702e4a18e0702d8a18e0702cca18e0702c4a18e0702b8a18e0702aca18e0702a4a18e070298a16e070290a16e070288a14e070280a14e070274a12e07026ca10e070264a0ee07025ca0ce070258a0ae070250a06e07024ca04e070244a00e0702409fee07023c9fae0702389f6e0702349f2e0702309eee07022c9eae0702289e6e0702289e2e0702249dce0702209d8e0702209d2e0702209cce0702209c6e0702249c08916e2285b08b1692305988e16223c57691159a4c55298178b81c0d727e381c0d2282b81c0ce286381c0cb289b81c0c828cb81c0c528f381c0c3291b81c0c0294381c0be296b81c0bc299381c0ba29b381c0b829d381c0b729f381c0b62a1381c0b52a2b81c0b42a4b81c0b42a6381c0b42a7b81c0b42a9381c0b42aab81c0b42abb81c0b52ad381c0b62ae381c0b72af381c0b82b0381c0b92b1381c0bb2b1b81c0bd2b2381c0bf2b2b81c0c12b3381c0c42b3381c0c62b3b81c0c82b3b81c0cb2b3b81c0ce2b3b81c0d02b3b81c0d32b3381c0d72b3381c0da2b2b81c0de2b23886c6e61b0ba86beef1af3d06b6fa1acc006ad061a943469d141a4c71228a29f4b1cee371b81c0dd6eb655d8e673381c0da6d3511dee773b81c0d96cb451e4e974b81c0cf37aba9d4e070359acd168b315f0ec76381c0ca37d381c0c827eb81c0c527fb81c0c3281381c0c0282381c0be283381c0bc284b81c0b9285b81c0b7287381c0b5288381c0b3289b81c0b128b381c0ae28c381c0ac28e381c0a928fb81c0a5291b81c0a2293b81c09f296b81c09b29ab81c09829fb81c0972a2b81c0972a5b81c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b40_ok : Covered b40 := finish b40c0 (by decide)

def b41 : Box := ⟨232,240,160,192,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b41c0 : Segment b41 0 256 26762 :=
  Segment.checked (readColumns 256 0x94381c079294381c0aa551cce4ee07029d4e6e393b81c0a5529a4e4ce07028d4665392b81c0a150984e48e07027d3e5e391b81c09d4e968e42e0702713857390381c09a4d150e3ce070265325138e381c0984c13ce34e0702592c4c38bb81c0954a928e2ae0702512848389381c09349918e1ce0702e5729249111216e0702e572924910d20ee0702e5729148905204e07033198b85c241204057e381c0cb63a0d063e47b381c0d363209043d476b81c0d9638f0d983b16a8e85be3a173381c039275b81c039277b81c03927a381c03927c381c03927e381c03927fb81c039281b81c03a283381c03a285381c03b286b81c03c288381c03d289b81c03e28b381c03f28c381c04128d381c04328e381c04528eb81c04728fb81c049290381c04b291381c04d291b81c050292381c052292b81c055292b81c058292381c05b292381c05f291b81c062290b81c06628fb81c06a28e381c06d28c381c07228ab81c076288b81c07a287381c07f285b81c084284381c089283381c08e281b81c093280b81c09827fb81c09e27eb81c0a427db81c0aa27c381c0b027b381c0b6279381c0bd277b81c0c5275381c0ce200000000000000000000000000000000000000000703345cce0703289d6e0703249dee0703249e4e0703249ece07032c9f2e0703349f8e07033c9fee070348a04f178b81c0d7381bc5e2e874391c8e070379608e3182b81c0d8283381c0d4283b81c0d0284381c0cc284381c0c8284b81c0c5285381c0c1285381c0be285381c0bb285b81c0b8285b81c0b5285b81c0b3285b81c0b0285b81c0ad285b81c0ab285b81c0a8285b81c0a6285381c0a3285381c0a1284b81c09f284b81c09d284381c09a283b81c098283381c096282b81c095282381c093281381c092280b81c09027fb81c08f27f381c08e27e381c08d27d381c08c27c381c08b27b381c08a27a381c089279381c089278381c088277381c087275b81c087274b81c087273381c087271b81c08726fa205b68916ba245a48a165a305868d15d23c56491154a545e6e0703589fce070344a0ce070334a1ce070328a28e07031ca34e070310a40e070308a4ae0702fca54e0702f4a5ee0702eca66e0702e4a6ee0702dca76e0702d8a7ee0702d0a86e0702cca8ee0702cca94e0702c8a9ae0702c8aa0e0702c8aa6e0702c8aace0702ccab2e0702ccab6e0702d0abce0702d4ac0e0702d8ac4e0702e0ac6e0702e8ac8e0702f0acce0702f8acee070300acee070308ad0e070310ad2e07031cad2e070324ad2e070330ad2e07033cad2e070348ad0e070354ad0e070360acee070370acce01b2b906c8e81b13b46c0f21af3dc6b8fd1acc0c6ad091a9c4069d181a3c95d0e472381c0dc6e3615d8e673381c0da6d3511dee773b81c0d96cb451e4e974b81c0d76bb391eaea75381c0d66b345a2cc57c3b1d8e070328df4ed76b81c0c737e381c0c527fb81c0c3280b81c0c0281b81c0be283381c0bc284381c0b9285381c0b7286381c0b5287b81c0b3288b81c0b128a381c0af28bb81c0ac28cb81c0a928e381c0a6290381c0a3292381c09f294b81c09c298381c09929cb81c0982a0b81c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b41_ok : Covered b41 := finish b41c0 (by decide)

def b42 : Box := ⟨224,232,160,192,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b42c0 : Segment b42 0 256 26771 :=
  Segment.checked (readColumns 256 0x250e07029d4e6e393b81c0a5529a4e4ee07028d4665393381c0a150984e4ae07027d3e5d392381c09d4e964e46e07026d3656391381c0994c948e40e070261304f38fb81c0974b934e3ae0702552a4a38db81c0944a11ce30e07024d264538b381c0924910ce26e0702e5729148905220e0702e17090481a0d03f586381c0b85c23d1e3e484381c0b75ba391c3c481b81c0cc662dd6e8e470ed5fce070329887f3f8e51f0e070349887e3f0e11dee0703618a373650d85a43516e8d45c8e0700d09d2e0700d09dce0700d09e4e0700d09ece0700d09f4e0700d09fce0700d0a02e0700d4a0ae0700d4a10e0700d8a16e0700dca1ee0700e0a22e0700e4a28e0700eca2ce0700f0a30e0700f8a34e070100a36e070108a38e070110a3ce070118a3ce070124a3ee07012ca40e070138a40e070140a3ee070150a3ce07015ca3ae070168a36e070178a32e070184a2ee070194a28e0701a4a24e0701b8a1ee0701c8a1ae0701dca16e0701eca12e070200a0ee070214a0ae070228a08e070240a04e070254a00e07026c9fce0702849f8e07029c9f4e0702b49eee0702d09e8e0702e89e2ee773b1d8e874381c0c2576381c0cb271b81c0da20000000000000000000000000000000000000006c3385c0c9173b81c0c7275b81c0c6277b81c0c6279b81c0c727b381c0c827cb81c0ca27e381c0cd27fb81c0d0280bc1e0e070354e04f178ba1d0e07036d206f379b90a06e070368a08e070354a0ae070344a0ae070334a0ce070328a0ce070318a0ee07030ca0ee070300a0ee0702f4a0ee0702e8a0ee0702dca0ee0702d4a0ee0702c8a0ee0702c0a0ee0702b4a0ee0702aca0ce0702a0a0ce070298a0ae070290a08e070288a08e070280a06e070278a04e070270a02e070268a00e0702649fce07025c9fae0702589f6e0702549f4e07024c9f0e0702489ece0702449e8e0702449e4e0702409e0e07023c9dce07023c9d8e0702389d4e0702389d0e0702349cae0702349c6e0702349be8e16e23c5b09016a24459c931642545809715b26c4001e2e07035c9fae070344a0ce070334a1ae070328a28e07031ca36e070310a40e070308a4ce070300a56e0702fca60e0702f4a68e0702f0a72e0702eca7ae0702e4a82e0702e4a8ae0702e0a92e0702e0a98e0702dca9ee0702dcaa6e0702dcaace0702e0ab0e0702e0ab6e0702e0abce0702e4ac0e0702e8ac4e0702ecacae0702f0acce0702f8acee070300ad2e070304ad4e07030cad6e070314ad6e07031cad8e070328ad8e070330ad8e07033cad8e070348ad8e070354ad6e070360ad6e07036cad4e01b4b8c6d0e71b3bb12a8b2b2bc130872b1bd934842b0bed36822afc0136802ae41d367e2acc35367d2aac51347b2a8c6d327a2a4ca1cee371b81c0dd6eb65267c676b99cce070369b4d3442095e2e874381c0d86c3411e8ea75381c0d76bb351eeeb75b81c0d66b345a2cb57d3b5dae070351a8ce673215f8e0703189fee070310a02e070304a08e0702f8a0ce0702f0a12e0702e8a16e0702dca1ae0702d4a20e0702cca24e0702c4a2ae0702bca2ee0702b0a34e0702a8a3ae07029ca40e070294a46e070288a50e07027ca5ae070270a66e070268a78e070264a88e070260a99168b381c0983) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b42_ok : Covered b42 := finish b42c0 (by decide)

def b43 : Box := ⟨232,240,160,192,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b43c0 : Segment b43 0 256 26680 :=
  Segment.checked (readColumns 256 0x93b81c0ad569e4e4ee0702a55272393b81c0a6531b0e4ce0702914867392b81c0a25118ce4ae07027d3e5e392381c09e4f16ce46e0702713857390b81c09a4d150e40e070265325138f381c0974b938e38e0702592c4b38d381c0954a924e30e07024d264638ab81c0b95ca492444489381c0b95ca45226a3510961ee0702e17090481a0d040585b81c0b85c241203f483b81c0cc662e1708f478f5604e07033198c2612dd6e8e470f19fae070335847e3f0e91ece07034d8439376b81c0d9628e0d94371698d85ba36172381c035274b81c035277381c035279381c03527b381c03527d381c03527f381c035280b81c036282b81c036284381c037285b81c038287381c039288b81c03a28a381c03b28b381c03d28c381c03f28d381c04028db81c04228eb81c04528f381c04728fb81c049290381c04c290381c04e290381c051290381c05428fb81c05728f381c05b28e381c05e28d381c06228bb81c06628ab81c06a289381c06e288381c073286b81c077285b81c07c284b81c081283b81c086282b81c08b281b81c090281381c096280381c09c27f381c0a127e381c0a827cb81c0ae27b381c0b5279b81c0bc278381c0c4275b81c0cd2000000000000000000000000000000000000000006d3405c6e07032c9d0e0703249d8e0703249e0e0703289e6e07032c9ece0703349f2e07033c9fae0703489feef77b81c0d6380bc1e0e874391c8e271381c0de680b8c604e070364a06e070350a06e070340a08e070330a08e070324a0ae070314a0ae070308a0ce0702fca0ce0702f0a0ce0702e4a0ce0702dca0ce0702d0a0ce0702c4a0ce0702bca0ce0702b0a0ce0702a8a0ae07029ca0ae070294a08e07028ca06e070284a06e07027ca04e070274a02e07026ca00e0702649fee07025c9fae0702589f8e0702549f4e0702509f2e0702489eee0702449eae0702409e8e0702409e4e07023c9e0e0702389dce0702349d6e0702349d2e0702349cee0702309c8e0702309c4e0702309be8c16da345ae8e169a3c59c911642485809515b2605529f1007a381c0d527fb81c0d0284381c0cc287b81c0c928b381c0c628e381c0c4291381c0c2293b81c0c0296381c0be298b81c0bc29b381c0bb29d381c0ba29f381c0b82a1381c0b82a3381c0b72a5381c0b62a6b81c0b62a8b81c0b62aa381c0b62abb81c0b62ad381c0b72aeb81c0b72afb81c0b82b1381c0b92b2381c0b92b3381c0bb2b4381c0bd2b4b81c0be2b5381c0c02b5b81c0c22b6381c0c42b6b81c0c62b6b81c0c82b7381c0cb2b7381c0cd2b7381c0d02b7381c0d32b6b81c0d62b6b81c0da2b6381c0dd2b5b846d4e51b4ba46d0ee1b33cd2a882b23e12c852b13f92e822afc1130802aec29307f2acc412e7d2aac612c7c2a7c91d0e472381c0dc6e35d1e7f6a2ccddae673381c0da6d34d5e2e874381c0d86c3411e8ea75381c0d76bb351eeeb75b81c0cb37cbb1d8e070351a8ce673215f8ee77381c0c637f381c0c3280b81c0c1281b81c0be283381c0bc284381c0ba285381c0b7286381c0b5287b81c0b3288b81c0b1289b81c0af28b381c0ad28c381c0aa28db81c0a828f381c0a5290b81c0a2292381c09f294b81c09d297381c09a29ab81c09a29eb81c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b43_ok : Covered b43 := finish b43c0 (by decide)

def b44 : Box := ⟨224,232,192,224,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b44c0 : Segment b44 0 256 27867 :=
  Segment.checked (readColumns 256 0x232e0702cd668538d381c0af579f8e34e0702b1587838db81c0aa551cce36e0702a1506f38d381c0a6531ace34e070291486838cb81c0a251190e30e070285426138bb81c09f4f978e2ae0702793c5b38a381c09d4e964e24e07026d3656388381c09a4d150e1ae0702653252385381c0984c140e0ee0702f178974b9cce66130939a08e0702f178974b935200e0702ed76964b12d1f6e0703399cbb5da552a4a57ab81c0d76bb49a4d0683359aba5d2512848876b81c0d866a2914474671185ac451701145cee0701109d8e0701109e2e07010c9eae07010c9f2e07010c9fae07010ca02e07010ca08e070110a10e070110a16e070114a1ce070114a22e070118a2ae07011ca30e070120a34e070124a3ae07012ca40e070130a44e070138a4ae070140a4ee070148a52e070150a56e070158a58e070160a5ce07016ca5ee070178a60e070184a62e070190a64e07019ca66e0701a8a68e0701b8a6ae0701c8a6ae0701d4a6ce0701e4a6f0b85b81c07e39bc2e16e070208e6d0b85b81c08639ac2a14e07022ce670984b81c090398c2210e070254e5b289448e47198cc1a0ce070269a0ee07027ca02e0702909f8e0702a89f2e0702c09eae0702d89e4e0702f49dce0703149d4e070334a4b1a71b81c0db39444064d0c192c1c649021913f8640fa18fbe0638f618d3d862ef6189bdc61ef9184bf04000000000000000000000000000001bcd5172b81c0d2274b81c0d1276b81c0d1278b81c0d327ab81c0d527c3b1d8e070360df4ed76b99cce0703751f8f0783909fae07036c9fee07035ca00e07034ca04e070340a06e070334a08e070324a0ce070318a0ee07030ca10e070300a12e0702f4a14e0702e8a16e0702dca16e0702d0a18e0702c8a18e0702bca1ae0702b0a1ae0702a4a1ae07029ca1ae070290a1ae070288a1ae07027ca1ae070274a18e070268a18e070260a16e070258a14e070250a12e070248a10e070240a0ee07023ca0ce070234a08e070230a06e070228a02e070224a00e0702209fce0702189f8e0702149f4e0702109f0e07020c9ece0702089e6e0702089e2e0702049dce0702009d6e0702009d0e0702009cae0701fc9c4e0701fc9ba7f16b9fc59c7f1629fc57e80177b81c0d85ca04df4e07034d6a82381b81c0cf5920ce14e0703296284388b81c0c459a18e2ee07032994b45a2793c8758e381c0b55aa7d3e89490b81c0b55aa8140954aa2964ce0702d96ca150a592c8b595b81c0b65b230e5ee0702d96c8c399b81c0b75ba34e6ee0702dd6e8e39db81c0b85c23ce7ce0702e170903a1381c0b95ca48e8ae070250a90e070258a96e070260a9ce070268aa2e070270aa6e070278aace070280ab0e070288ab4e070290ab8e07029cabce0702a8abee0702b0ac0e0702bcac2e0702c8ac4e0702d4ac6e0702e0ac8e0702e8ac8e0702f4ac8e070300acae07030cac8e070318ac8e070324ac8e070330ac6e07033cac6e07034cac4e070358ac2e070368ac0e070378abce21aeb9c6b6ec1acbc86acf91aa3fc6a3061a6c41cae070364e8f1a74b81c0d43a0491d8e070348ddee07033c9e2e07035daece379b81c0d66b330deae070359accb37bb81c0d56ab3d9ec947c381c0c827d381c0c627db81c0c427eb81c0c227fbbddee070300e00f078381c0bf381381c0bd282381c0bb282b81c0ba283b81c0b9284b81c0b7285b81c0b6287381c0b4288381c0b2289b81c0b028bb81c0ae28db81c0ab290381c0aa293381c0a8298b81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b44_ok : Covered b44 := finish b44c0 (by decide)

def b45 : Box := ⟨232,240,192,224,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b45c0 : Segment b45 0 256 27951 :=
  Segment.checked (readColumns 256 0x22ee070270a30e07023ca30e0702c9648338cb81c0ae571f0e32e0702ad567638cb81c0a9549c4e32e07029d4e6d38c381c0a5529a4e30e07028d466638bb81c0a25118ce2ce070281406038a381c09f4f974e26e0702753a5a388b81c09c4e160e1ee07026d3656386381c09a4d14ce12e0702f57a994c94920ce0702f178984c141206e0702f178974b9391fce0703399cbb5da592c4c57d381c0ce672ed76964b12d5e8e07034d968b459291d8e070369964836791c5ae46171381c046274381c045276381c045278b81c04427ab81c04427cb81c04427eb81c044280381c044282381c045283b81c045285b81c046287381c046288b81c04728a381c04828bb81c04928d381c04a28eb81c04c290381c04d291381c04f292b81c050293b81c052294b81c054295b81c057296b81c059297381c05c297b81c05e298b81c061299381c064299b81c06829a381c06b29a381c06e29ab81c07229b381c07629bb81c07a29bc2e16e0701f8e6f0b85b81c08239bc2e16e07021ce6d0b85b81c08c39a42a14e070240e650984b81c095397c964b1b8dc1e0ee070269653209045e0ee070281202e0702949f8e0702ac9f0e0702c49eae0702dc9e2e0702f89dce070318a472174b81c0cf394c506550d19442464f031933f8648fa1913d8642f418fbc8638f218d3c462ef218a3cc620f4185bdc604fe100000000000000000000000000000703585cce0703509d4e0703509dce0703509e4e0703589eceb75b81c0d937c3b1d8e67338dc6e1703795f2e317db81c0da27e381c0d627f381c0d3280381c0cf280b81c0cc281381c0c9282381c0c6282b81c0c3283381c0c0283b81c0bd284381c0ba284b81c0b7285381c0b4285381c0b1285b81c0ae285b81c0ac285b81c0a9286381c0a6286381c0a4286381c0a1285b81c09f285b81c09c285b81c09a285381c098285381c095284b81c093284381c092283b81c090283381c08e282b81c08d281b81c08b281381c08a280381c08827fb81c08727eb81c08627db81c08527cb81c08427bb81c08327ab81c082279381c081278381c080276b81c080275381c07f273b81c07f272381c07e2701f85b87e16a9f85987e1621f857c7f179381c0d75c200df8e0703496881382b81c0ce59208e18e0703256283389381c0c35aa753a8448c381c0ca652cd669d4ea1963ae0702d1689e4f21d246e0702d1689e4f22124ee0702d56a9f4fa512889596381c0b55aa28e60e0702d96c8b39a381c0b65b22ce70e0702d96c8c39e381c0b75ba34e80e0702e1708f3a1b81c0b95ca44e8ce07024ca94e070254a9ae07025ca9ee070264aa4e07026caaae070274aaee07027cab2e070284ab8e07028cabce070298abee0702a4ac2e0702acac4e0702b8ac6e0702c4ac8e0702d0acae0702d8acae0702e4acce0702f0acce0702fcacce070308acce070314acce070320acce07032cacae070338acae070344ac8e070354ac6e070360ac4e070370ac0e01afb946baea1adbc06b2f71abbf46a9051a8439cce070360e991775381c0d43a3481dae070344e792c77b81c0cf378b81c0cd279b81c0d66b330deae070359accb37bb81c0d56ab24df2e0703209f4e0703189f8e0703109fae0703089fef77bbbddee070305200e0702fca04f178b81c0bd381b81c0bc282b81c0ba283381c0b9284381c0b7285381c0b6286381c0b5287381c0b3288b81c0b128a381c0af28bb81c0ad28db81c0ab28fb81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b45_ok : Covered b45 := finish b45c0 (by decide)

def b46 : Box := ⟨224,240,224,256,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b46c0 : Segment b46 0 256 26158 :=
  Segment.checked (readColumns 256 0x212e0702d4a12e0702d4a12e0702d4a12e0702d0a12e0702d0a12e0702d0a12e0702d0a12e0702d12c7a384381c0b44f1d0e10e0702d1488a451bd210e0702cd548b459ad20ee07030984b359a914867583381c0c160ac964a25119160ae07030582b158a854261581b81c0c0602c1609f4f979602e0702fd7eb75babd5e9e4f1719fee07030d78b058291488b459699fae0703217a8a451c4e25757d381c0cc5fa29145547b381c0d160a291453478b81c0d561a2d1652475b81c0da6222914504631385964d1691305ba4b172381c04a274b81c04a277381c049279381c04927b381c04927cb81c04927eb81c049280381c049282381c049283b81c04a285381c04a286b81c04b288b81c04c289b81c04d28b381c04e28cb81c04f28e381c05028f381c052290b81c054291b81c055292b81c057293b81c059295381c05c295b81c05e296b81c061297381c063297b81c066298b81c069299381c06d299381c070299b81c07429a381c07829ab81c07c29b42e16e070200e6f0b85b81c08439bc2e16e070224e6f0b85b81c08e39b42e16e07024ce6b0a85381c098399ca2511e8f44e270e8742612e070275e632391c5a08e07028d25d227f381c0a937cb81c0af27ab81c0b5279381c0bc29748ddce070310e611e75381c0cd399461c6e070370e6712199c3066507198c04662fa1983d065eef1973ac658e9195b9c652e5193b9064ce3192388644e119038463ce118e384632e118bb88628e3188b9061ce5185b9c60eea1813b440000000000000000000000000000001c0db172381c0d7273b81c0d3275381c0d0276381c0cd277381c0ca278381c0c7279381c0c4279b81c0c127ab81c0be27b381c0bb27bb81c0b827cb81c0b627d381c0b327db81c0b027db81c0ad27e381c0aa27eb81c0a827eb81c0a527eb81c0a227eb81c0a027eb81c09e27e381c09c27e381c09a27db81c09827d381c09627cb81c09527c381c09327bb81c09227b381c09027ab81c08f279b81c08e278b81c08c278381c08b277381c08a276381c089274b81c088273381c088271b81c0872702185b68616aa1459a8516221057a8415c21056884179381c0d758210df8e07034d5c85382b81c0ce56a14e18e0703295c85389b81c0c45a2753a8648cb81c0ca652fd7eba5d2d1689e4f21de3ce0702d1689e4f221246e0702d56a9f4fa512889594381c0b55aa28e5ae0702d56a8a398b81c0b55aa28e6ce0702d96c8b39d381c0b65b230e7ae0702dd6e8e3a0b81c0902a2b81c0922a4381c0942a5b81c0952a7381c0972a8b81c0982aa381c09a2abb81c09b2acb81c09d2ae381c09e2af381c0a12b0381c0a32b1381c0a62b1b81c0a82b2b81c0ab2b3381c0ae2b3b81c0b02b4381c0b32b4b81c0b62b4b81c0b92b5381c0bc2b5381c0bf2b5381c0c22b5381c0c52b5381c0c82b5381c0cb2b4b81c0cf2b4b81c0d22b4381c0d62b3b81c0da2b3381c0de2b2b8c6c8ea1b13c86c0f91af4006b9071acc39cce070360eab1474b81c0d33a8c6dd8e070340e9b2177b81c0cd3a34a5e2e070330de6e0703289eae0703249eee0703209f2e07031c9f4e0703189f8e0703149fae070349a4c437fb81c0c3280381c0c1280b81c0c0281381c0be282381c0bd282b81c0bb283381c0ba283b81c0b9283b81c0b7284381c0b6284b81c0b5285381c0b5285b81c0b6285b81c0b6285b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b46_ok : Covered b46 := finish b46c0 (by decide)

def b47 : Box := ⟨224,232,192,224,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b47c0 : Segment b47 0 256 26801 :=
  Segment.checked (readColumns 256 0x232e070224a34e0702bd5e7d38d381c0ab559d8e34e0702a5527138d381c0a6531b0e34e070291486838d381c0a251190e32e070285426138c381c09f4f974e2ee0702753a5a38b381c09c4e160e28e07026d3655389381c0994c948e20e0702613050387381c0974b938e16e0702ed76964b131210e0702ed76954a9c0e04a582381c0bb5da552a49480381c0cd66ae974944a11d5f6e0703359ac4622e97493499199eae0703499287439111dce07036192433661085a84116f9005cce0701009d6e0700fc9dee0700fc9e6e0700fc9eee0700fc9f6e0700fc9fee0700fca06e0700fca0ce070100a12e070100a1ae070104a20e070108a26e07010ca2ce070110a32e070114a36e07011ca3ce070120a40e070128a46e070130a4ae070134a4ee070140a50e070148a54e070150a56e07015ca58e070168a5ae070174a5ae070180a5ce07018ca5ce07019ca5ce0701a8a5ce0701b8a5ce0701c8a5ce0701d8a5b0683381c07a39641a0ce0701fce510482381c08338fbfdfee070220e22e070234a16e070248a0ce07025ca04e0702749fee0702889f8e0702a09f2e0702b89ece0702d49e6e0702f09dee07030c9d6e0703309c6e07036c80000000000000000000000000000000000000000001b4d8171b81c0d2274381c0d1275b81c0d1277b81c0d2279b81c0d427b3add6e07035cdeeeb75b95cae0703711f0e517d381c0dc27db81c0d827e381c0d427eb81c0d127fb81c0cd280381c0ca280b81c0c7281381c0c4281b81c0c1282381c0be282381c0bb282b81c0b9283381c0b6283381c0b3283b81c0b1283b81c0ae283b81c0ab283b81c0a9283b81c0a6283b81c0a4283b81c0a2283381c09f283381c09d283381c09b282b81c099282381c097281b81c095281381c093280b81c092280381c09027f381c08f27eb81c08e27db81c08c27d381c08b27c381c08a27b381c08927a381c088279381c087278381c087277381c086275b81c085274b81c085273381c085271b81c0842702105b88416ba105a084163a1457e8515ca185e0e070361648737e381c0d256224e08e070339508c386381c0ca51a3ce24e07031d3e9338c381c0c228f381c0be291b81c0b8294381c0c160ac964a2496b81c0be5f270e64e0702f57a9a39b381c0bd5ea64e74e0702f57a9939f381c0992a1381c09a2a2b81c09b2a4b81c09d2a6381c09e2a7b81c09f2a9381c0a12aab81c0a22abb81c0a32ad381c0a52ae381c0a62af381c0a82b0b81c0aa2b1381c0ad2b2381c0af2b2b81c0b22b3381c0b52b3b81c0b72b4381c0ba2b4381c0bc2b4b81c0bf2b4b81c0c22b4b81c0c52b4b81c0c82b4b81c0cb2b4b81c0ce2b4381c0d12b4381c0d52b3b81c0d82b3381c0dc2b2b806c6e41b13a46c0ef1af3d46b8fb1acc046af081a9c49cae070360e9d1b75381c0d33a3c95dae070340de0e0703389e4e070359accc37a381c0d56ab28deef47a3c5e2eb75b81c0d56ab259f2f57abc9e4ec76381c0d46a31d9f4e0703189f8e0703109fce070308a00f078381c0c03813c5e2e0702f8e06f178b81c0bc382b81c0ba283b81c0b9284b81c0b7285381c0b5286381c0b4287381c0b3288381c0b1289b81c0b028ab81c0ae28c381c0ac28db81c0aa28fb81c0a9291b81c0a8294b81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b47_ok : Covered b47 := finish b47c0 (by decide)

def b48 : Box := ⟨232,240,192,224,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b48c0 : Segment b48 0 256 26756 :=
  Segment.checked (readColumns 256 0x8c381c09f28c381c09b28cb81c0b45a220e32e0702b95c7b38cb81c0aa551d0e32e0702a1506f38cb81c0a5529a8e30e07028d466638c381c0a150988e2ee070281405f38b381c09e4f170e2ae0702753a59389b81c09b4d958e22e0702693454387b81c0bd5ea653252486b81c0bc5e2613050485381c0bc5e25d2e4e483b81c0bb5da592c4c481b81c0bb5da552a4a47fb81c0cd66b1188ba5d251284867d381c0cd63a1d0e4747a381c0d463a190c45476381c0d964110d9a4316a9085c041173381c041275b81c040277b81c040279b81c04027bb81c04027db81c04027fb81c040281381c040283381c041284b81c041286381c042287b81c043289b81c04428ab81c04528c381c04628db81c04728eb81c049290381c04b291381c04c292381c04e293b81c050294381c053295381c055295b81c058296381c05a296b81c05d297381c061297381c064297b81c067297b81c06b297b81c06f297b81c073297c1e0ee0701dce5f0783b81c07b396c1a0ce0701fce570582b81c084392c0a04e070224e24e070238a16e07024ca0ce070260a04e0702749fee07028c9f6e0702a49f0e0702bc9eae0702d89e4e0702f49dce0703149d4e0703388000000000000000000000000000000000000000000001b8d9172381c0d4274381c0d4276381c0d4278381c0d627a3a9d4e070364deaea75395cae271381c0de57b3905f0e07036c9f2e07035c9f4e07034c9f6e0703409fae0703349fce0703289fee07031ca00e070310a02e070304a04e0702f8a06e0702eca06e0702e0a08e0702d4a0ae0702cca0ae0702c0a0ae0702b4a0ae0702aca0ce0702a0a0ce070298a0ce07028ca0ae070284a0ae07027ca0ae070270a08e070268a08e070260a06e070258a04e070254a02e07024ca00e0702449fce0702409fae0702389f8e0702349f4e0702309f0e07022c9eee0702289eae0702249e6e0702209e2e07021c9dee0702189dae0702149d4e0702149d0e0702109cae0702109c4e07020c9bc8316d20c5aa8316720c58c8315f21057085179b81c0d658a18dfce0703455888383381c0cd54228e1ae070325488d38a381c0c650240e34e0703053895390381c0bd292b81c0b7295381c0be5f2b55aa552a85429f4fa71e5ce0702f57a99399b81c0bc5e260e6ee0702f1789739db81c0bc5e25ce7ee0702f178973a1b81c0bc5e260e8ce070268a94e07026ca9ae070274aa0e070278aa6e07027caace070284ab2e070288ab6e07028cabce070294ac0e07029cac4e0702a4ac6e0702b0acae0702b8acce0702c4acee0702ccad0e0702d8ad2e0702e4ad4e0702ecad4e0702f8ad6e070304ad6e070310ad6e07031cad6e070328ad6e070334ad4e070340ad4e07034cad2e07035cad0e070368acee070378acce31b239c6c6ed1b0bcc6bef91ae3fc6b3071ab441cce07035cea51975381c0d33a6c89dae070340e8b2c78381c0cd379b81c0cc27ab81c0d56ab28deee070351a8c837cb81c0d46a31cdf6e07034da6c537e381c0c427f381c0c22803e1f0f078381c0c0480b81c0be281bc5e2e0702f0e0af279381c0ba383381c0b9284381c0b7285381c0b6285b81c0b4286b81c0b3287b81c0b2288b81c0b0289b81c0ae28b381c0ad28c381c0ab28db81c0aa28f381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b48_ok : Covered b48 := finish b48c0 (by decide)

def b49 : Box := ⟨224,232,224,256,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b49c0 : Segment b49 0 256 27218 :=
  Segment.checked (readColumns 256 0x87381c0ae287381c0ae287381c0ad287b81c0ad287b81c0ac287b81c0ab491e0e1ee0702a53871387381c0a6531b0e1ce07030984a45219d21ae07030582a25119121ae07030180a050181218e070301809f4f975216e0702fd7e9d4e969212e0702f97c9c4e161210e0702f97c9b4d9e0f06733955a0ce0702f57a9a4d14d206e0702f57a994c945200e0703399cc562af178984c13d9fae0703258488441351f2e07033d86874392d1e8e0703518887439291dae0703658c4836591c5a44616e9145c6e0701109d0e07010c9dae07010c9e2e07010c9eae0701089f2e0701089f8e070108a00e070108a06e07010ca0ce07010ca14e07010ca1ae070110a20e070114a26e070118a2ae07011ca30e070120a36e070128a3ae07012ca40e070134a44e07013ca48e070140a4ee07014ca52e070154a56e07015ca58e070168a5ce070170a5ee07017ca60e070188a62e070194a64e0701a4a66e0701b0a68e0701c0a68e0701d0a6b0a85381c07839ac2a14e0701f4e690a85381c081399c2612e070218e630884381c08a3974a653249246a350783b81c090687381c095283b81c09a281381c0a027f381c0a627d381c0ac27bb81c0b3279b81c0ba278381c0c2296c7dd6e070330e611671b81c0db398c386610919840c65efd1973e065af41963c4656ee1953b0650eb193ba864ae9191ba0642e719039c63ae718db9c632e818bba0628e9188ba861ceb1853b460cf0180bd04000000000000000000000001c0dc1703784001c6e0703749cce0703649d0e0703589d4e0703509d8e0703449dce0703389dee07032c9e0e0703249e4e0703189e6e07030c9e8e0703009eae0702f89ece0702ec9eee0702e09f0e0702d89f0e0702cc9f2e0702c09f2e0702b89f4e0702ac9f4e0702a49f4e0702989f4e0702909f4e0702889f4e0702809f2e0702789f2e0702709f0e0702689eee0702609ece07025c9eae0702549e8e0702509e6e0702489e4e0702449e0e0702409dee0702389dae0702349d8e0702309d4e07022c9d0e0702289cae0702289c6e0702249c08916ea205b28816a21c59c8716321c57c8715c2185e0e070361668737e381c0d257220e0ae0703395688386b81c0ca54a24e28e070319508a38d381c0c15422ce40e0702e95a9d4ea3124ae0702dd6ea351a39254e0702dd6ea351a65328e597b81c0b85c291489a4d23d668e0702e1708f39c381c0b85c23ce78e0702e1708f3a0381c0b85c23ce88e0702e170903a4381c0b95ca44e96e07024ca9ee070250aa4e070258aaae070260ab0e070264ab4e07026cabae070270ac0e070278ac4e070280ac8e070288acce070294ad0e07029cad2e0702a8ad4e0702b0ad8e0702bcadae0702c8adce0702d4adce0702dcadee0702e8adee0702f4ae0e070300ae0e07030cae0e070318ae0e070328adee070334adee070340adce070350adae070360ad8e07036cad6e01b53906d2ea1b3bc46caf81b1bfc6c30873381c0d83af43dd4e070344eb71577381c0cd3abc71e0e070328ea72279b81c0c83a6ca9eae070318e8b347c381c0c537d381c0c327e381c0c227f381c0c127fb81c0c0280b81c0bf281381c0cf67af8e08e07033d9ebd382b81c0bc283381c0ba283b81c0b9284381c0b7284b81c0b6285381c0b5285b81c0b3286381c0b2287381c0b2287b81c0b1288381c0b1288381c0b1288b81c0b2288b81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b49_ok : Covered b49 := finish b49c0 (by decide)

def b50 : Box := ⟨232,240,224,256,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b50c0 : Segment b50 0 256 27216 :=
  Segment.checked (readColumns 256 0x87381c0b0287381c0b0287381c0b0287381c0b0287381c0b0287381c0b0287381c0af287381c0af499d4e1ae0702bd366f386b81c0af50a190c6a486381c0ad54a211066486381c0c160ac562a150989616e07030180b058281405f585381c0bf5fabd5e9e4f171610e0702fd7eae572753a5a583b81c0be5f2b55a9c4e15d60ae0702f97cb65b2b55a9b4d955a04e070305785337fb81c0c75ea1d0e5147e381c0cc5fa1d0e4f47c381c0d06021d0e4d479381c0d56112cdd6e0703698a4a3659205a64716e9185c6e0701149d0e0701149dae0701109e2e0701109eae07010c9f0e07010c9f8e07010c9fee07010ca06e070110a0ce070110a12e070114a18e070114a1ee070118a24e07011ca2ae070120a30e070124a34e07012ca3ae070130a3ee070138a44e07013ca48e070144a4ce07014ca50e070158a54e070160a58e07016ca5ae070174a5ee070180a60e07018ca62e070198a64e0701a4a66e0701b4a68e0701c4a6b0a85381c07539ac2a14e0701e4e6b0a85381c07d39ac2a14e070208e693198cba5d2994c7e3f0a85381c0867994b2592793c763b0984b81c08b697caa552592c6e370783b81c090694c86431987381c096483b81c09b281381c0a127eb81c0a727d381c0ad27b381c0b4279b81c0bb295495dee070310e5f1b75381c0ce398c4c6630c198c1c66100197be865ef51973c465aee1963b0654ea194ba464ee7193398648e6191394640e518f390638e418d394630e518ab98626e618839c61ae9184bac60aed1803c440000000000000000000000000001c0dd172381c0d9273381c0d7274381c0d4275381c0d1275b81c0ce276b81c0cb277381c0c9277b81c0c6278b81c0c3279381c0c0279b81c0be27a381c0bb27ab81c0b827b381c0b627b381c0b327bb81c0b027bb81c0ae27c381c0ab27c381c0a927c381c0a627c381c0a427c381c0a127c381c09f27c381c09d27bb81c09c27b381c09a27b381c09827ab81c09727a381c095279b81c094279381c092278381c091277b81c08f277381c08e276381c08d275381c08c274381c08b273381c08a272381c089271381c08926fa205b88816c21c5a48716621c5888615ea1856e86179b81c0d658a1cdfce0703455887383381c0cd54a20e1ce070325508838ab81c0c553a24e36e0702fd508a390b81c0b8582793c8b493381c0b65b285428c495b81c0b75ba8944984c235660e0702dd6ea251261308d59ab81c0b75ba8944984c24d268d69cb81c0b75ba8944984c24d269047a35e7ae0702dd6e8e3a0b81c0b75ba38e8ae0702e1708f3a4b81c0b85c240e98e070248aa0e070250aa6e070254aace07025cab2e070260ab8e070268abce07026cac2e070274ac6e07027cacae070284acee070290ad2e070298ad4e0702a4ad8e0702b0adae0702b8adce0702c4adee0702d0ae0e0702d8ae0e0702e4ae2e0702f0ae2e0702fcae2e070308ae2e070318ae2e070324ae2e070330ae0e07033cae0e07034cadee07035cadce070368adae01b638c6d6e91b4bc06d0f71b33fc6c70773b81c0d63b0c39d6e070340ebd1477381c0cd3ad469e2e070328ead1f7a381c0c73a9499ece070318e992d7c381c0c439fcf1f4e07030cdf8e0703089fce070304a00e070300a02e0702fca06e0702f8a08e07033d9ebd382b81c0bc283b81c0cd66b1188ba484381c0b9284b81c0b7285381c0b6285b81c0b5286381c0b4286381c0b3286b81c0b2287381c0b1287b81c0b1288381c0b1288381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b50_ok : Covered b50 := finish b50c0 (by decide)

def b51 : Box := ⟨224,232,192,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b51c0 : Segment b51 0 256 26216 :=
  Segment.checked (readColumns 256 0x8d381c09528d381c0b058200e36e0702ad567538db81c0a7539b8e34e0702954a6938d381c0a351994e34e070285426138cb81c09f4f974e30e0702753a5a38bb81c09c4e15ce2ce070269345438a381c0994c944e24e0702f178984c13d220e0702ed76964b13121ce0702ed76954a929216e0702e974944a121210e0702e97493499b4da46582b81c0ba5d24d2645480381c0cd66b0d86b95ca49244367e381c0cc6220d064147b381c0d3622090440477381c0d8630fcd963e1690f45ba3c172381c03b274b81c03b277381c03b279381c03a27b381c03a27d381c03a27eb81c03b280b81c03b282381c03b284381c03c285b81c03d287381c03d288b81c03e28a381c04028bb81c04128cb81c04228e381c04428f381c046290381c047291381c049292381c04c292b81c04e293381c050293b81c053294381c056294381c059294381c05c294381c060293b81c063293381c067292b81c06b291381c06f28fb81c07328d381c07728b381c07c289381c080287381c085285381c08a283b81c08f282381c095280b81c09a27fb81c0a027e381c0a627d381c0ac27bb81c0b327a381c0ba278381c0c2275b81c0cb271b81c0db200000000000000000000000000000000000000000000703485cce0703449d4e0703449dae0703489e2e0703509e8ea75381c0d737aba9d4e572b81c0dc47ab985ece0703709eee0703609f0e0703509f2e0703449f6e0703389f8e07032c9f8e0703209fae0703149fce0703089fee0703009fee0702f4a00e0702e8a00e0702e0a02e0702d4a02e0702cca02e0702c0a02e0702b8a02e0702aca02e0702a4a02e070298a00e070290a00e070288a00e0702809fee0702789fce0702709fce0702689fae0702609f6e07025c9f4e0702549f2e0702509f0e07024c9ece0702489eae0702409e6e07023c9e2e0702389dee0702389dce0702349d8e0702309d2e07022c9cee07022c9cae0702289c4e0702289c08a16e2285b08a16a22859e8a163a2c57e8c15ba345608f178b81c0d753a48dfae070348a0ce070338a1ae070328a28e07031ca34e070310a40e070304a4ce0702f4a56e0702e8a60e0702dca68e0702d0a72e0702c4a7ae0702b8a82e0702b0a8ae0702a8a90e0702a4a98e0702a0a9ee0702a0aa4e0702a0aaae0702a0ab0e0702a0ab6e0702a4abce0702a8ac0e0702acac6e0702b0acae0702b8acce0702c0ad0e0702c8ad2e0702d4ad4e0702dcad6e0702e4ad8e0702f0adae0702f8adae070304adce070310adce07031cadce070328adce070334adce070340adae07034cadae070358ad8e070368ad6e070378ad4e21b4b9c6ceec1b2bc46c8f71b0bf46bf031ae4286b11473381c0d83aa475d6e874395cae07034969d2777381c0cf3a24d1e2e070330de8ef77ba9d4e070355aaca57b381c0d56ab24df0e070351a8c737d381c0d369b14dfaf57abb9dce070349a4c357fbddeeef77b81c0c2480bc1e0e070300e04f178b81c0be3823c9e4e0702f0e0cf379b81c0ba384381c0b8285381c0b6286381c0b4286b81c0b2287b81c0b1288b81c0b0289b81c0ae28ab81c0ad28c381c0ab28d381c0aa28eb81c0a8290381c0a7291381c0a7292b81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b51_ok : Covered b51 := finish b51c0 (by decide)

def b52 : Box := ⟨232,240,192,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b52c0 : Segment b52 0 256 26155 :=
  Segment.checked (readColumns 256 0x232e070280a32e070278a34e07026ca34e0702b95c954a9f1234e0702a5527238d381c0a6531b0e32e070291486738cb81c0a25118ce30e070281405f38bb81c09e4f16ce2ce070271385838ab81c09b4d954e26e0702693453388b81c0bc5e2613050487b81c0bc5e25d2e4e486b81c0bb5da592c4c485381c0bb5da552a4a483b81c0ba5d2512848482381c0cd66ae97493499195fee07032182bf5faed76b359a8d4683419121f4e07033984834190d1e8e0703518441376381c0d962900d963f1698f85bc3d172381c03c274b81c03c277381c03c279381c03b27b381c03b27d381c03b27eb81c03c280b81c03c282381c03c283b81c03d285b81c03e287381c03e288b81c03f28a381c04028b381c04228cb81c04328db81c04528f381c046290381c048291381c04a292381c04c292b81c04f293b81c051294381c054294381c057294b81c05a294b81c05d294b81c060294381c064293b81c067293381c06b291b81c06f290381c07328e381c07828bb81c07c289381c081287381c086285381c08b283b81c090282381c095280b81c09b27f381c0a127e381c0a727cb81c0ad27b381c0b4279b81c0bb277b81c0c4275381c0ce2000000000000000000000000000000000000000000000071381c0d5273381c0d4275381c0d4277381c0d62793a5d2e070364de6e974b91c8e271381c0de57a3905e8e07036c9eae07035c9eee0703509f0e0703409f2e0703349f4e0703289f6e07031c9f8e0703149f8e0703089fae0702fc9fce0702f09fce0702e89fee0702dc9fee0702d09fee0702c89fee0702bca00e0702b4a00e0702ac9fee0702a09fee0702989fee0702909fee0702849fce07027c9fce0702749fae07026c9f8e0702649f6e0702609f4e0702589f2e0702549f0e07024c9ece0702489eae0702449e6e0702409e4e07023c9e0e0702389dce0702349dae0702309d6e07022c9d0e07022c9cce0702289c8e0702249c08916f2245b68916ba245a689166a2458c8a15ea2856c8b157a345e8e0703594e9037fb81c0d1283b81c0cd287b81c0c928b381c0c628e381c0c3291381c0c0293b81c0bc296381c0b9298b81c0b629b381c0b329d381c0af29f381c0ad2a1381c0aa2a3381c0a82a5381c0a72a6b81c0a72a8b81c0a62aa381c0a62abb81c0a62ad381c0a72ae381c0a82afb81c0a82b1381c0a92b2381c0ab2b3381c0ad2b4381c0af2b4b81c0b12b5b81c0b32b6381c0b62b6b81c0b82b7381c0bb2b7b81c0bd2b7b81c0c02b7b81c0c32b8381c0c52b8381c0c82b8381c0cb2b8381c0ce2b7b81c0d22b7b81c0d52b7381c0d92b6b81c0dc2b63806d6e51b4ba86d0ef1b33d46c8fb1b14086bf091ae449cee070358eb11b75b81c0d23a9c8ddce070338e992d78b81c0cc37a381c0ca27b381c0d46a320df0e07034da6c637dbddeef47a3b5dae07034da6c567ebd5eaee77381c0d26930d5fef77bbbddee070345a2c964b05a00e070300a04e0702f8a08f279381c0bc3833cde6e0702e8e10f47a381c0b8384b81c0b6285b81c0b4286b81c0b2287381c0b1288381c0b0289381c0af28a381c0ad28b381c0ac28c381c0aa28d381c0a928e381c0a828f381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b52_ok : Covered b52 := finish b52c0 (by decide)

def b53 : Box := ⟨224,232,224,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b53c0 : Segment b53 0 256 28107 :=
  Segment.checked (readColumns 256 0x8b381c0a428ab81c0a328ab81c0a1441fce28e070271327538a381c0a854231186f48a381c0a5529a8e26e07028d4666389b81c0a25118ce24e070281405f388b81c09e4f170e20e0702753a59387b81c0be5f2713857487381c0bd5ea693454486381c0bd5ea653252485381c0bc5e2613050484381c0bc5e25d2e723913560ae0702ed76964b1c4e24b581381c0ce672ed76954a9295fee0703198686431211f4e0703358484421191eae0703498645377381c0d86290cd96421699045b840171b81c03f274381c03f276381c03e278381c03e27a381c03e27c381c03e27db81c03e27fb81c03e281381c03e283381c03e284b81c03f286381c040287b81c041289381c04228ab81c04328c381c04428d381c04528eb81c04728fb81c049291381c04a292381c04c293381c04e294381c051295381c053296381c056296b81c058297381c05b297b81c05e298381c061298b81c065299381c068299381c06c299b81c070299b81c074299381c078298cba5d2b95c9a4d1c8e42210e0701f5e5d0783b81c0823954964b209045e2f0582b81c08668f381c08b287b81c091284b81c096282b81c09c280b81c0a227eb81c0a827cb81c0af27b381c0b729648de2e0702fce611b76381c0c939944dc6e070368e670c19941c66502198bf4660fa197bd865cf41963c8656f0194bbc64eee1933b4648ed1913b0640ec18ebb0636ed18cbb462cee189bbc620f01863c8610f51803ec40000000000000000000000001c0dc17037840001c8e0703689cce07035c9d0e0703549d4e0703489d6e07033c9d8e0703309dce0703249dee07031c9e0e0703109e2e0703049e4e0702fc9e6e0702f09e6e0702e49e8e0702dc9eae0702d09eae0702c49ece0702bc9ece0702b09ece0702a89ece07029c9ece0702949ece0702889ece0702809ece0702789eae0702709e8e07026c9e8e0702649e6e07025c9e4e0702589e2e0702509e0e07024c9dce0702449dae0702409d6e07023c9d4e0702389d0e0702309cce07022c9c8e0702289c4e0702289c08916ea205b48816b21c5a48716621c58c8615fa1857486179381c0d75a21cdfce0703455e87384381c0cc55a20e20e070321528838bb81c0c353a28e3ae0702fd4a8b391b81c0b852a34e52e0702e170ae572a552a45223da5ce0702e572a552a45266e0702e974a753a753a9359bb81c0ba5d29d4e9d4ea4d678e0702e974a753a753a984c24da80e07024ca88e07024ca90e07024ca98e070250a9ee070254aa4e07025caace070260ab2e070264ab8e07026cabce070270ac2e070278ac8e07027cacce070284ad0e07028cad4e070298ad8e0702a0adae0702acadee0702b4ae0e0702c0ae2e0702ccae4e0702d4ae6e0702e0ae6e0702ecae8e0702f8ae8e070304ae8e070310ae8e07031cae8e07032cae8e070338ae8e070344ae6e070354ae4e070364ae4e070374ae2e11b7b946dceb1b6bc46d6f71b4bf86cf0673381c0d63b2c35d6e07033cec51477b81c0cb3afc65e6e070320eb71f7b381c0c53abc95f0e07030cea52b7db81c0c13a64d1fae0702fce00e0702f8a04e0702f4a08e0702eca0ce0702e8a0ee0703359ab9384b81c0cc662e0e16e07032d96b6386381c0b5286b81c0b3287b81c0b1288381c0af2894160af97cb81c0ad489b81c0ab28a381c0aa28b381c0a928bb81c0a828cb81c0a828d381c0a828db81c0a928db81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b53_ok : Covered b53 := finish b53c0 (by decide)

def b54 : Box := ⟨224,232,224,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b54c0 : Segment b54 0 256 27354 :=
  Segment.checked (readColumns 256 0x22ee07028ca2ce070288a2ce070284a2ae07027d247338ab81c0a753a29146d48ab81c0a4521a0e28e0702894464389b81c0a150984e26e07027d3e5d389381c09d4e968e22e0702f97c9c4e15d220e0702f97c9b4d95521ce0702f57a994c94921ae0702f178984c141216e0702f178974b9c8e44d584381c0bb5da592c713892d60ce0702ed76954a925206e0703359ac4622e974944a11d9fee0703217e83419191f6e0703358082411111eae0703498242377381c0d862104d94401690fc5b63e171381c03d273b81c03c275b81c03c277b81c03c279b81c03b27bb81c03b27db81c03b27f381c03b281381c03c282b81c03c284381c03d285b81c03e287381c03e288b81c03f28a381c04128bb81c04228cb81c04328e381c04528f381c046290381c048291b81c04a292b81c04c293b81c04f294381c051295381c054295b81c056296381c059296b81c05c296b81c05f297381c063297381c067297381c06a29741e0ee0701b8e5b0683381c073395b81c077293b81c07b290381c08028b381c085288381c08a285b81c08f283b81c095282381c09b280b81c0a127eb81c0a727d381c0ae27b381c0b6279381c0be276381c0c8296469c6e070368e5d1119743065b0819640c656ff195bf0654f91943dc64ef6192bd4646f4190bcc63ef318ebcc636f318cbcc62cf4189bd4620f61863e060cfc10000000000000000000000000000703705c0de10000703745c8e0703649cce0703589cee07034c9d0e0703409d4e0703389d6e07032c9d8e0703209dae0703149dce07030c9dee0703009dee0702f49e0e0702ec9e2e0702e09e2e0702d89e4e0702cc9e4e0702c49e4e0702b89e4e0702b09e6e0702a49e6e07029c9e6e0702909e4e0702889e4e0702809e2e07027c9e2e0702749e0e07026c9dee0702689dce0702609dae07025c9d8e0702549d6e0702509d2e07024c9d0e0702449cce0702409cae07023c9c6e0702389c08d16f2305b88c16ca2c5ac8b16922859c8a1642285848a15e22856c8a179b81c0d658228dfee070341568b384381c0cc53230e22e070321468e38c381c0c44fa40e3ce070300a48e0702f0a54e0702dca5ee0702c0a68e07029ca72e070280a7ae070270a82e070268a8ae070264a92e070264a9ae070264aa2e070268aa8e07026caaee070270ab4e070274abae070278ac0e07027cac6e070280acae070284ad0e07028cad4e070294ad8e07029cadce0702a8adee0702b0ae2e0702b8ae4e0702c4ae6e0702d0ae8e0702d8aeae0702e4aeae0702f0aece0702fcaece070308aece070314aeee070320aece07032caece07033caece070348aeae070358aeae070368ae8e070378ae6e21b939c6e2ec1b7bc86dcf81b63fc6d30773381c0d63b3c3dd8e07033cec91578381c0ca3b0c6de6e07031cebd217b381c0c43ad49df2e070308eab2d7e381c0c03a74d5fce0702fce00e0702f4a06e0702f0a0ae0702e8a0ee0702e4a12e07033198b8385381c0cb65ad8e18e07032d96b5386b81c0b3287b81c0b1288381c0af289381c0ad289b81c0ac28abe9f4e0702a8e2cfb7db81c0a838c381c0a728cb81c0a628d381c0a628e381c0a728e381c0a828eb81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b54_ok : Covered b54 := finish b54c0 (by decide)

def b55 : Box := ⟨232,240,224,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b55c0 : Segment b55 0 256 28138 :=
  Segment.checked (readColumns 256 0x8b381c0a728ab81c0a628ab81c0a628a381c0a628a381c0a5451e8e26e0702912872389b81c0a753a8140994ca29146d689381c0a552a1d0e69489381c0a351994e22e0702854261388381c0c06027d3e5e488381c0bf5fa793c5b487381c0bf5fa753a59486b81c0be5f26d3656485b81c0bd5ea693454484b81c0bd5ea6532753a94560ee0702f178984c1d0e84f582b81c0bc5e25d2e4d480b81c0c35fa150a4b47f381c0ca5fa11084947cb81c0cf60211084847a381c0d360918dd8e0703658a4536590c5a64216e1045c6e0701049cee0701009d8e0700fc9e0e0700fc9e8e0700fc9eee0700fc9f6e0700fc9fee0700fca04e0700fca0ae070100a10e070100a18e070104a1ee070108a24e07010ca28e070110a2ee070114a34e070118a38e070120a3ee070124a42e07012ca48e070134a4ce07013ca50e070144a54e070150a56e070158a58e070164a5ce070170a5ee07017ca60e070188a62e070194a64e0701a4a66e0701b4a66e0701c4a66e0701d4a64e0701e4a62e0701f8a5f2a954964b1b8dc1e0ee070209a592793c8a45198cc1a0ce07021da431f8f47239188c442210080381c08c787b81c092284b81c097282381c09d280381c0a327e381c0a927cb81c0b027ab81c0b8297c7de0e070304e631875b81c0cb399c406670a199c1466500198bec660f7197bd065cf2196bc0656ee1953b4650ec1933ac648ea1913a8640ea18f3a8638ea18d3a862eeb18a3ac624ec1873b8616f01833c8600f710000000000000000000000000000007036c5c8e0703609cce0703549cee0703489d2e07033c9d4e0703309d6e0703249dae07031c9dce0703109dee0703049e0e0702f89e2e0702f09e2e0702e49e4e0702d89e6e0702d09e6e0702c49e8e0702bc9e8e0702b09e8e0702a49eae07029c9eae0702909eae0702889e8e0702809e8e0702789e6e0702709e6e0702689e4e0702649e2e07025c9e0e0702549dee0702509dce0702489dae0702449d8e0702409d4e0702389d2e0702349cee0702309cae07022c9c6e0702289c08916f2245b88816c21c5aa871682185968616221857c8615c2185eae0703556486380381c0d05721ce12e07032d5487388b81c0c754220e30e0703094c8938fb81c0bd53228e4ae0702dd4c8c395381c0b75ba8d468e497b81c0b85c291488f49a381c0b95ca954a9b4da45672e0702e572a552a6d369159eb81c0b95ca954a9b4da592c916a0b81c0b95ca954a9b4da592c9449a45e8ae070244a92e070248a9ae07024caa0e070250aa8e070258aaee07025cab4e070264abae070268ac0e07026cac4e070274acae070278acee070280ad2e070288ad6e070294adae07029cadce0702a8ae0e0702b0ae2e0702bcae4e0702c8ae6e0702d0ae8e0702dcaeae0702e8aeae0702f4aece070300aece07030caece070318aece070328aece070334aeae070340aeae070350ae8e070360ae6e070370ae4e01b8b906e0ea1b7bc06daf61b5bf86d30673b81c0d53b3c35d8e070338ec91278381c0ca3b0c61e6e07031cebd1d7b381c0c43adc89f2e070308eaf287e381c0c03a94b9fce0702fce953780381c0be381381c0bc282381c0bb283381c0ba284381c0b9285381c0cc662dce16e07032d96b6386b81c0ca652d0e1ce0702cca1ee0702c4a22e0702bca24e0702b4a26e0702b0a28e0702a8a2cfb7db81c0a938bb81c0a828c381c0a828cb81c0a928cb81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b55_ok : Covered b55 := finish b55c0 (by decide)

def b56 : Box := ⟨232,240,224,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b56c0 : Segment b56 0 256 27370 :=
  Segment.checked (readColumns 256 0x22ee070294a2ee070294a2ce070294a2ae070294a2ae0702950c7a38a381c0a4481c4e28e07028d306b389b81c0a4522552a864319d626e0702894463389381c0c060281405f488b81c0bf5fa793c5c488381c0bf5fa753a59487b81c0be5f2713857486b81c0bd5ea693454486381c0bd5ea653252485381c0bc5e26130743a13d610e0702f178974b9c8e44d582b81c0be5e211084b481381c0c55da09044947f381c0ca5e209044747d381c0cf5e914de8e07034d8044376381c0d962108d94411691005b63f171381c03e273b81c03e275b81c03d277b81c03d279b81c03d27bb81c03c27d381c03c27f381c03d280b81c03d282381c03d284381c03e285b81c03f287381c03f288b81c04028a381c04228b381c04328cb81c04428db81c04628f381c047290381c049291381c04b292381c04d293381c04f294381c052294b81c055295381c057295b81c05a296381c05d296b81c060297381c064297381c067297381c06b297381c06f296b81c073295b81c078294381c07c291381c08128bb81c086288381c08b285b81c090283b81c096281b81c09c280381c0a227e381c0a927cb81c0b027ab81c0b7278b81c0c029348dd6e07032ce5b1619743c65d0a196c1465b011963f4656fa1953dc652f5193bd064cf21923c4644f11903c063cf018e3c0634f018bbc062af11893c861ef3185bd460cf810000000000000000000000000000000000703645c6e0703589cae07034c9cce0703409cee0703389d2e07032c9d4e0703209d6e0703149d8e07030c9d8e0703009dae0702f49dce0702ec9dee0702e09dee0702d49e0e0702cc9e0e0702c09e0e0702b89e2e0702ac9e2e0702a49e2e0702989e2e0702909e2e0702889e0e0702809e0e0702789dee0702749dce07026c9dae0702649d8e0702609d6e0702589d4e0702549d2e07024c9d0e0702489cce0702449cae0702409c6e07023c9c08e16fa345ba8c16da2c5b08b16aa285a28a16622858e891602245748915a2245ece0703555c8a380b81c0cf54a2ce14e07032d4a8c389381c0c750a38e32e07030d3e8f390381c0bf4da48e4ce0702e8a56e0702d8a60e0702bca6ae070290a74e0702fd7eae572994ca2512813e9d79f381c09a2a1b81c0982a3b81c0972a5b81c0972a7381c0982a9381c0992aab81c09a2acb81c09b2ae381c09c2afb81c09d2b0b81c09e2b2381c09f2b3b81c0a02b4b81c0a22b5b81c0a42b6b81c0a62b7b81c0a92b8381c0ab2b9381c0ae2b9b81c0b02ba381c0b32bab81c0b52bb381c0b82bbb81c0bb2bbb81c0be2bc381c0c12bc381c0c42bc381c0c72bc381c0ca2bc381c0ce2bc381c0d12bbb81c0d52bb381c0d92bb381c0dd2bab846e8e61b93ac6e2f11b83dc6dcff1b641dd0e070350ed30e76381c0ce3b3c51e0e070328ec9197a381c0c63b0c7deee070310ebb247d381c0c13acca9f8e070300ea9307fb81c0be3a6ce202e0702f4e06e0702eca0ae0702e8a0ee0702e4a12e0702dca16e07032d96b6386b81c0ca652d0e1ce07032994b3387b81c0b1288b81c0af289381c0ae289b81c0ac28ab81c0aa28b381c0a828bb81c0a728cb81c0a628d381c0a628db81c0a728db81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b56_ok : Covered b56 := finish b56c0 (by decide)

def b57 : Box := ⟨224,232,192,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b57c0 : Segment b57 0 256 27268 :=
  Segment.checked (readColumns 256 0x242e0702a55271390b81c0a6531b0e42e0702914868390381c0a251190e40e070281406038fb81c09e4f170e3ce0702753a5938eb81c09b4d958e38e070269345338db81c0984c140e32e07025d2e4e38bb81c0964b12ce2ae0702552a49389b81c0ba5d2512847488b81c0ba5d24d2645487381c0b95ca492443485381c0b95ca4522693490560ee0702e17090480fd204e07033198b85c23d1e3e57eb81c0ca62201003c47bb81c0d1618ecddee07035d8a3a3650e45a43816e0dc5c6e0700dc9d0e0700d89dae0700d89e2e0700d89eae0700d89f2e0700d89fae0700d8a00e0700d8a08e0700dca0ee0700e0a14e0700e0a1ce0700e4a22e0700e8a28e0700eca2ce0700f4a32e0700f8a36e070100a3ce070104a40e07010ca44e070114a46e07011ca4ae070128a4ce070130a4ee07013ca4ee070148a4ee070154a4ee070160a4ee07016ca4ce07017ca4ae07018ca46e070198a40e0701a8a3ae0701bca32e0701cca2ce0701dca24e0701f0a1ee070204a18e070218a14e07022ca0ee070240a0ae070258a04e0702709fee0702889f8e0702a09f2e0702bc9ece0702d89e4e0702fc9dae0703249c8e070368800000000000000000000000000000000000000000001c0d2172b81c0d0274b81c0d1276381c0d2278381c0d4279ba5d2e07035cde8ea75395cae0703711e8e617ab81c0dd27ab81c0d827bb81c0d527c381c0d227cb81c0ce27d381c0cb27d381c0c927db81c0c627e381c0c327e381c0c027eb81c0bd27eb81c0bb27f381c0b827f381c0b627f381c0b327f381c0b127f381c0ae27f381c0ac27f381c0a927f381c0a727eb81c0a527eb81c0a327e381c0a027e381c09e27db81c09c27d381c09b27cb81c09927c381c09727bb81c09627ab81c09527a381c093279b81c092278b81c091277b81c090277381c08f276381c08e275381c08d274381c08c273381c08b272381c08b2702285be8a16e2285b28a16aa245a28916622858c8a16022c5728c1592345e6e070359549037fb81c0d050a54e12e070330a22e070320a30e070310a3ce070304a48e0702f8a52e0702eca5ee0702e0a66e0702d8a70e0702cca7ae0702c4a82e0702bca8ae0702b4a92e0702b0a98e0702acaa0e0702a8aa6e0702a8aace0702a8ab2e0702a8ab8e0702a8abee0702acac4e0702acac8e0702b0acee0702b4ad2e0702bcad4e0702c4ad8e0702ccadae0702d8adee0702e0ae0e0702e8ae2e0702f0ae2e0702fcae4e070308ae4e070314ae6e07031cae6e070328ae6e070334ae6e070344ae4e070350ae4e07035cae2e07036cae0e01b7b8c6dce71b6bb06d6f11b53d86d0fb1b34046c7071b0441cee572b8dc6e0703596bb1976381c0d03ac485e0ec763a1d0e0703316a72979b81c0ca3a5cd1ece070351a8c747cbc9e4ec76381c0d369b155f8f57abb9dce070349a4c357f3d9ecef77b81c0d168b05602f078381c0d0682fd206f178b81c0cf67b198cbd582bc9e4e0703399cc562aed60ef379b81c0b9384bd1e8e0702dce18f67b381c0b4387381c0b2288381c0af289381c0ad28a381c0ab28b381c0a928c381c0a728db81c0a628f381c0a4290b81c0a2292b81c0a0294b81c09f299381c09e29fc3e1ee070278e93148a381c09e3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b57_ok : Covered b57 := finish b57c0 (by decide)

def b58 : Box := ⟨224,232,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b58c0 : Segment b58 0 256 27111 :=
  Segment.checked (readColumns 256 0x244e0702a15070391381c0a6531ace42e07028d4666390b81c0a150988e40e07027d3e5e38fb81c09e4f16ce3ce070271385738eb81c09a4d150e38e070265325138db81c0974b938e32e0702592c4c38c381c0954a924e2ce0702e974944a11d226e0702e9749349915222e0702e572924910d21ce0702e5729148905216e0702e17090480fd20ee07033198b85c23d1e3d581b81c0cc6630984b75ba391c3c67f381c0cb609f8fc3a47c381c0d1608e4ddee07035d88383650dc5a43616d8d45c4e0700d49d0e0700d09d8e0700d09e0e0700d09e8e0700d09f0e0700d09f8e0700d0a00e0700d0a06e0700d4a0ce0700d4a14e0700d8a1ae0700dca20e0700e0a26e0700e4a2ae0700eca30e0700f0a34e0700f8a3ae0700fca3ee070104a42e07010ca44e070114a46e070120a48e070128a4ae070134a4ae070140a4ae07014ca48e070158a46e070168a44e070174a40e070184a3ce070194a36e0701a4a32e0701b4a2ce0701c4a26e0701d8a20e0701eca1ce0701fca16e070210a12e070228a0ee07023ca0ae070254a04e07026ca00e0702849fae07029c9f4e0702b89ece0702d89e4e0702f89dae0703209c8e070364800000000000000000000000000000000000000000001bed2172381c0d0274381c0d1275b81c0d2277b81c0d42793a5d2e07035cde6e974b91c8e0703711e4e7179b81c0dd27a381c0d927ab81c0d527b381c0d227bb81c0cf27c381c0cc27c381c0c927cb81c0c627cb81c0c427d381c0c127d381c0be27db81c0bc27db81c0b927db81c0b727db81c0b427db81c0b227db81c0af27db81c0ad27db81c0ab27d381c0a927d381c0a627cb81c0a427cb81c0a227c381c0a027c381c09e27bb81c09c27b381c09b27a381c099279b81c098279381c097278381c096277b81c094276b81c093276381c092275381c091274381c090273381c090272381c08f271381c08e2702345bc8d16da345b08d16aa345a28d166a345908d1612385768f15a24455a93179b81c0d650a68e00e070340a12e07032ca22e070320a30e070310a3ee070304a4ae0702f8a54e0702f0a60e0702e4a6ae0702dca72e0702d4a7ce0702cca84e0702c8a8ce0702c0a94e0702bca9ce0702b8aa4e0702b4aaae0702b4ab0e0702b4ab6e0702b4abce0702b4ac2e0702b4ac8e0702b8acce0702b8ad2e0702bcad6e0702c4adae0702ccadce0702d4ae0e0702dcae2e0702e4ae4e0702ecae6e0702f4ae8e070300ae8e07030caeae070314aeae070320aeae07032caeae070338aeae070344aeae070354ae8e070360ae8e070370ae6e01b93906e2e81b7bb46dcf21b63dc6d4fc1b44086cd081b1c45cee070358ebf1a76b99cce0703412b72278bb1d8e874381c0cc5ab4a9e8ef77ba9d4e07032569f347bbc5e2eb75b81c0d369b199f4f379bb5dae070349a4c457ebd5eaee77381c0d168b095feef77b81c0d068301204f178b81c0cf67af9208f279381c0ce672f120cf379b81c0cd66b1188ba584bd1e8e0702e0e16f57ab81c0b6386bd9ece0702cce1ee0702c4a22e0702b8a26e0702b0a2ae0702a8a30e0702a0a34e070298a38e070290a3ee070288a44e070284a4ce07027ca54e070278a62e070274a7ae070278a93148a381c09e3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b58_ok : Covered b58 := finish b58c0 (by decide)

def b59 : Box := ⟨232,240,192,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b59c0 : Segment b59 0 256 27230 :=
  Segment.checked (readColumns 256 0x90b81c0b0581fce42e0702ad5675390381c0a8541bce40e0702954a6a390381c0a351998e3ee070285426238f381c09f4f978e3ae0702793c5b38e381c09c4e160e36e07026d365538d381c0994c948e30e070261304f38bb81c0974b934e2ae0702ed76954a9c0e05d2e950a84a789381c0ba5d2512848488381c0ba5d24d266d3691961ae0702e57292491acd644585381c0b95ca492443483381c0cd66ae5729148905602e07033198c763b0984b85c241203f77e381c0cd60a01003e47b381c0d2610f0ddae0703618a3b3658e85a63916e8e05c6e0700e09d0e0700dc9dae0700dc9e2e0700dc9eae0700dc9f2e0700dc9fae0700dca00e0700dca08e0700e0a0ee0700e4a14e0700e4a1ae0700e8a20e0700eca26e0700f0a2ce0700f8a32e0700fca36e070104a3ae070108a3ee070110a44e070118a46e070120a4ae070128a4ce070134a4ee070140a4ee07014ca50e070158a50e070164a4ee070170a4ee070180a4ae07018ca48e07019ca42e0701aca3ce0701bca34e0701d0a2ce0701e0a26e0701f4a1ee070208a18e07021ca12e070230a0ee070244a08e07025ca02e0702749fee07028c9f8e0702a49f0e0702c09eae0702e09e2e0703009d8e974b99cce07032d00000000000000000000000000000000000000000000001c0d4173381c0d3274b81c0d4276b81c0d6278ba1d0e070364de4e974b91c8e271381c0de579b945e6e07036c9e8e07035c9eae0703509ece0703449eee0703389f0e07032c9f2e0703209f4e0703149f4e0703089f6e0702fc9f6e0702f49f8e0702e89f8e0702dc9f8e0702d49fae0702c89fae0702c09fae0702b49fae0702ac9f8e0702a49f8e0702989f8e0702909f6e0702889f6e0702809f4e0702789f4e0702709f2e0702689f0e0702609eee07025c9ece0702549e8e0702509e6e07024c9e4e0702449e0e0702409dce07023c9dae0702389d6e0702349d2e0702309cee07022c9cae07022c9c6e0702289c08916f2245b68916c2245a88816822459689162a2457c8915c2285628c17b381c0d555238e04e07033d4293385b81c0cb289381c0c728cb81c0c3290381c0c0292b81c0bd295b81c0ba298381c0b729ab81c0b529d381c0b229f381c0b02a1381c0ae2a3381c0ac2a5381c0aa2a7381c0a92a8b81c0a92aab81c0a82ac381c0a82adb81c0a82af381c0a92b0b81c0a92b1b81c0aa2b3381c0ab2b4381c0ac2b5381c0ae2b6381c0b02b6b81c0b22b7b81c0b42b8381c0b72b8b81c0b92b9381c0bb2b9b81c0be2ba381c0c12ba381c0c32ba381c0c62bab81c0c92bab81c0cc2ba381c0cf2ba381c0d32ba381c0d62b9b81c0da2b9381c0dd2b8b846e0e61b7ba86dcef1b63d06d4fa1b43fc6cd071b1c3dd0e070354ec11776ba5d2e673381c0cf5ae47de0e070330eb1267a3bddeea75381c0c95a94bdece07031ce8f3b7cb81c0d369b151f8f57abb9dce070349a4c357f381c0d168b04e02f87c3c1e0e070341a0bf581be9f4f178b81c0cf67af560af279381c0ce673158abb583bcde6e0702e4e12f47a381c0b7385bd5eae0702d0e1af67b381c0b2387b81c0b0288b81c0ad289b81c0ab28ab81c0a928bb81c0a728d381c0a628e381c0a428fb81c0a2291381c0a0292b81c09f295381c09f297b81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b59_ok : Covered b59 := finish b59c0 (by decide)

def b60 : Box := ⟨232,240,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b60c0 : Segment b60 0 256 27064 :=
  Segment.checked (readColumns 256 0x91381c0b25920ce42e0702ad5675390b81c0a7539b8e42e0702954a69390381c0a251190e3ee070281406038fb81c09e4f170e3ce0702753a5938eb81c09b4d958e38e070269345338d381c0984c140e32e07025d2e4d38bb81c0bb5da592c4b48ab81c0bb5da552a49489b81c0ba5d24d266d36919620e0702e57292491acd644586b81c0b95ca45226a35109614e0702e572914890520ce07033198b85c241203f581381c0c65f9f8fc3d47eb81c0cd5f9f8fc3c47b381c0d2600e8ddae07036188393650e05a63716e0d85c4e0700d89cee0700d49d8e0700d49e0e0700d49e8e0700d49f0e0700d49f8e0700d49fee0700d4a06e0700d8a0ce0700d8a12e0700dca18e0700e0a1ee0700e4a24e0700e8a2ae0700eca30e0700f4a34e0700fca38e070100a3ce070108a40e070110a44e070118a46e070124a48e07012ca4ae070138a4ae070144a4ae070150a4ae07015ca48e070168a46e070178a42e070188a3ee070194a38e0701a4a32e0701b8a2ce0701c8a26e0701dca20e0701eca1ce070200a16e070214a12e07022ca0ee070240a08e070258a04e0702709fee0702889f8e0702a09f2e0702bc9eae0702dc9e2e0703009d8e974b99cce07032d00000000000000000000000000000000000000000000001c0d5172b81c0d3274b81c0d4276381c0d62783a1d0e070364de2e874391c8e271381c0de578b945e2e07036c9e4e07035c9e6e0703509e8e0703449eae0703389ece07032c9eee0703209eee0703149f0e07030c9f2e0703009f2e0702f49f2e0702ec9f2e0702e09f4e0702d89f4e0702cc9f4e0702c49f4e0702bc9f2e0702b09f2e0702a89f2e0702a09f2e0702989f0e07028c9f0e0702849eee07027c9ece0702749eae0702709e8e0702689e6e0702649e4e07025c9e2e0702589dee0702549dce0702509d8e0702489d6e0702449d2e0702409cee07023c9cae07023c9c6e0702389c08d16fa345ba8c16d2305ae8c16a2305a08c16623058e8c160a345748d159a3c5589117b381c0da6d35dacd451259604e07033ca16e070355aad068335226e07031ca34e07030ca42e070300a4ce0702f4a58e0702eca62e0702e4a6ce0702d8a76e0702d0a7ee0702c8a88e0702c4a90e0702bca98e0702b8a9ee0702b4aa6e0702b0aace0702b0ab4e0702acabae0702acac0e0702acac4e0702b0acae0702b0ad0e0702b4ad4e0702b8ad8e0702c0adce0702c8adee0702d0ae2e0702d8ae4e0702e0ae6e0702e8ae8e0702f0aeae0702fcaece070304aece070310aeee07031caeee070328aeee070334aeee070340aece07034caece07035caeae070368aeae070378ae8e21b9b9c6e2eb1b83c06dcf51b6bec6d7001b44206cd1074381c0d53b1461dae07033cebf2078bb1d8e874381c0cb5ad49de8e070320eab2f7bb81c0c63a64edf4f379bb5dae070349a4c467ebd5eaee77381c0d168b095fef77bbbddee070341a0c05813e5f2f178b81c0cf67af9608f279381c0ce672f120cf379b81c0cd66b1188ba5843d1e8e0702e0e14f57ab81c0b6386bd9ece0702cce1ef77bb81c0b1388b81c0ae289b81c0ac28ab81c0aa28bb81c0a828cb81c0a628db81c0a428eb81c0a3290381c0a1291b81c09f293381c09e295b81c09e297381c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b60_ok : Covered b60 := finish b60c0 (by decide)

def b61 : Box := ⟨224,232,224,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b61c0 : Segment b61 0 256 26656 :=
  Segment.checked (readColumns 256 0x8c381c0a128c381c0a128bb81c0a028bb81c09f469c8e2ce07026d326b38ab81c0a4522190c6748ab81c0a150988e28e070281405f389b81c09e4f16ce24e0702f97c9c4e161222e0702f97c9b4d955220e0702f57a9a4d14d21ee0702f178984c14121ae0702f178974b939216e0702ed76964b1c4e24b584b81c0bb5da552a6f3792560ce0703359aba5d2512847581b81c0c25e205024547fb81c0c85e201004347db81c0cd5e908dece0703497e40377381c0d7618fcd923e1688f05b43c1700ec5cce0700e89d4e0700e89dee0700e49e6e0700e49ece0700e49f4e0700e49fae0700e4a02e0700e8a08e0700e8a0ee0700eca16e0700eca1ce0700f0a20e0700f4a26e0700f8a2ce070100a30e070104a36e07010ca3ae070110a3ee070118a42e070120a46e070128a4ae070134a4ce07013ca50e070148a50e070150a52e07015ca54e070168a54e070178a54e070184a52e070194a50e0701a4a4ce0701b4a46e0701c4a3ee0701d4a34e0701e8a2ae0701fca22e070210a1ae070224a14e070238a0ee070250a08e070268a02e0702809fae0702989f4e0702b49ece0702d49e4e0702f89dae0703209c8e070364a4b1b19345464d1019342c64d07192c0c64900191bf8642fd18fbf063cfb18dbec632fb18bbec628fc188bf4618ff100000000000000000000000000000000703705c0de100000703705c6e0703609c8e0703549cce0703489cee07033c9d0e0703309d2e0703289d4e07031c9d4e0703149d6e0703089d8e0702fc9d8e0702f49dae0702e89dae0702e09dce0702d49dce0702cc9dce0702c09dee0702b89dee0702ac9dee0702a49dee07029c9dce0702949dce07028c9dae0702849d8e07027c9d8e0702789d6e0702709d4e07026c9d2e0702649d0e0702609cee07025c9cae0702549c8e0702509c4e07024c9c09216fa445ba9016d2405b08f16aa3c5a48e1672385928e16223857c8e15c2385648e179b81c0d655a3ce00e0703414a91384b81c0cc4f254e22e070320a32e070310a3ee070300a4ae0702f4a56e0702e4a60e0702d4a6ae0702c4a74e0702b4a7ee0702a0a86e070290a8ee070288a96e070280a9ee070280aa4e07027caace07027cab2e07027cab8e070280abee070280ac4e070284acae070288acee07028cad4e070290ad8e070298adce0702a4ae0e0702acae2e0702b4ae6e0702c0ae8e0702c8aeae0702d4aece0702dcaeee0702e8af0e0702f4af0e070300af0e07030caf2e070318af2e070324af2e070330af0e070340af0e07034caf0e07035caeee07036caece01bab8c6e8e81b9bb46e2f31b83e46dd001b6421cee070358ed31076381c0cf3b3459e0e070328ec71c79b81c0c63b0489eee070310eb9287cb81c0c13abcbdf8e0702fcea3377fb81c0be380b81c0bc282381c0ba283381c0b9284381c0b8285381c0cb65ad8e16e07032d96b5386b81c0ca652cce1ee0702c8a20e0702c0a24e0702b8a26e0702b0a2b0783be9f4e0702a922ce0702a0a30fc7e381c0a738cb81c0a528db81c0a428e381c0a428eb81c0a528f381c0a628f381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b61_ok : Covered b61 := finish b61c0 (by decide)

def b62 : Box := ⟨224,228,224,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b62c0 : Segment b62 0 256 27508 :=
  Segment.checked (readColumns 256 0x8db81c09c28db81c09a28d381c0a854269349349a31187068d381c0a552a21106a48cb81c0a351994e32e070285426138c381c09f4f974e2ee0702753a5a38bb81c09b4d958e2ce070269345338a381c0bd5ea653251489b81c0bc5e25d2e4e489381c0bb5da592c4c488381c0bb5da552a6f3792561ce0702e974944a1b8dc47585b81c0ba5d24d2645484b81c0b95ca492443482b81c0cd66ae5729148905602e0703118080401011fae07032d7e3e37bb81c0d1610f4de0e07035d8c3b3670e85ae3916f0e05c6e0700dc9d0e0700dc9d8e0700d89e0e0700d89e8e0700d89f0e0700d89f6e0700d89fee0700d8a04e0700dca0ae0700dca12e0700e0a18e0700e4a1ee0700e8a24e0700eca28e0700f0a2ee0700f4a32e0700fca38e070100a3ce070108a40e070110a44e070118a48e070120a4ce070128a50e070134a52e070140a54e070148a56e070154a56e070160a58e070170a56e07017ca56e07018ca54e07019ca50e0701aca4ae0701bca40e0701d0a36e0701e0a2ce0701f4a24e070208a1ee07021ca16e070234a10e070248a0ae070260a04e0702789fce0702949f6e0702b09f0f2793b1d8e0702d11e8ef77ba9d4e0702f51deeb75b9dcee07031d1c8e070364a4d1619344464d0d192c2464b0619241064502190c0063f0018ebfc636ff18cbfc62cff189c0062102184c18400000000000000000000000000000001c4e0703649c6e0703689c0dd100072381c0dc273381c0d9273b81c0d7273b81c0d4274381c0d2274b81c0cf275381c0cd275381c0ca275b81c0c8275b81c0c5276381c0c3276381c0c0276b81c0be276b81c0bb276b81c0b9276b81c0b7276b81c0b4276b81c0b2276b81c0b0276b81c0ae276b81c0ab276b81c0a9276b81c0a7276381c0a5276381c0a3275b81c0a2275381c0a0274b81c09e274b81c09d274381c09b273b81c09a272b81c099272381c097271b81c096271381c0952702505bc9316ea485b69116ca445ac9016a23c5a28f16723c5948e1632385828e15da385cee070371688f37cb81c0d96cb59acd256a41608e07035daed2693354e91587381c0c950a4ce2ae070314a38e070304a46e0702f8a52e0702e8a5ce0702d8a68e0702cca72e0702b8a7ae0702a8a84e070298a8ce070288a94e070280a9ce070278aa4e070274aaae070274ab2e070274ab8e070278abee07027cac4e07027cacae070280ad0e070288ad4e07028cadae070290adee070298ae2e0702a4ae4e0702acae8e0702b8aeae0702c0aeee0702ccaf0e0702d4af2e0702e0af2e0702ecaf4e0702f8af6e070304af6e070310af6e07031caf6e070328af6e070334af6e070340af6e070350af4e070360af2e07036caf2e01bc38c6ece81babb46e8f21b93e06e0ff1b7421d4e070344ed90f77badd6e773b81c0cb5b4c59e6ee773a5d2e0703196cd1c7b381c0c33b1c89f2e070300ebf287e381c0be3adcb9fee0702f0eab3581381c0ba3a5d0208e0702e4e0ce0702dca13068340e06fe7f3d1e8e0702d9a16e0702d0a1b0783c0602f67b381c0ca652cda1ce07032592b1388381c0c8642c0e250582be5f2e07031d8eae589b81c0ad28ac1e0efa7d381c0ab48b381c0a928c3f1f8e07029ce32fc7e381c0a538db81c0a428e381c0a328f381c0a2290381c0a2290b81c0a3291381c0a3291b81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b62_ok : Covered b62 := finish b62c0 (by decide)

def b63 : Box := ⟨228,232,224,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b63c0 : Segment b63 0 256 27535 :=
  Segment.checked (readColumns 256 0x236e070278a36e070278a34e070271027a38d381c09a481bce32e0702954a87439a5232e070289446438c381c0a050180e2ee0702793c5c38bb81c09d4e964e2ce07026d365638ab81c09a4d14ce26e0702f178984c141224e0702f178974b939220e0702ed76964b1c4e24b587381c0bb5da552a6f37925618e0702e974944a11d214e0702e974934991520ee0703359ab95ca492443581b81c0c25fa01004147fb81c0c95f100df4e07033d7e3e379b81c0d4618f4dd2e07036d943b3698e85b6391700e05cce0700e09d4e0700dc9dce0700dc9e4e0700dc9ece0700dc9f2e0700dc9fae0700dca00e0700dca08e0700dca0ee0700e0a14e0700e4a1ae0700e8a20e0700eca26e0700f0a2ae0700f4a30e0700f8a34e070100a3ae070108a3ee07010ca42e070114a46e070120a4ae070128a4ee070130a50e07013ca52e070144a54e070150a56e07015ca58e070168a58e070178a56e070188a56e070194a52e0701a4a4ee0701b8a46e0701c8a3ce0701d8a32e0701eca28e070200a20e070214a1ae070228a12e070240a0ce070258a06e070270a00e0702889f8e0702a49f2f57abc9e4ec76381c0b157abbddeea75381c0b9478bb1d8e874381c0c3475395cae070340e4d17193c4864d0d19342464b06192c0c64701191400642ff18fbf863afd18dbf4632fd18b3f4626fe1884006150310000000000000000000000000000000071381c0db271381c0dc200071381c0dd272381c0da272b81c0d8273381c0d5273b81c0d3274381c0d0274381c0ce274b81c0cb275381c0c9275381c0c6275b81c0c4275b81c0c1275b81c0bf276381c0bc276381c0ba276381c0b8276381c0b5276b81c0b3276b81c0b1276b81c0ae276381c0ac276381c0aa276381c0a8276381c0a6275b81c0a4275381c0a2275381c0a1274b81c09f274381c09d273b81c09c273381c09a272b81c099272381c098271b81c097271381c0952702505be9316ea485b69116ca445ae9016aa3c5a48f167a3c5988e163a385848e15ea3856e8e17a381c0db6db61b0d55823d600e070361b0d46a33d5290585381c0d56ab41a0cd66b294692689381c0d369b359aca6532190c64e259e34e07030ca42e0702fca4ee0702eca58e0702e0a64e0702d0a6ee0702c0a78e0702b0a80e07029ca8ae07028ca92e070280a9ae070278aa2e070274aa8e070270ab0e070274ab6e070274abce070278ac2e070278ac8e07027cacee070280ad4e070288ad8e07028cadce070294ae0e07029cae4e0702a8ae8e0702b0aeae0702b8aeee0702c4af0e0702ccaf2e0702d8af4e0702e4af6e0702f0af6e0702fcaf8e070308af8e070314af8e070320af8e07032caf8e070338af8e070348af6e070354af6e070364af4e070374af2e11bc3946eeea1bb3bc6e8f41b93ec6e10473b81c0d53b7431dae070334ed91278b81c0c83b4c61eae070310ecd1e7c381c0c13b1c91f6e0702fcebf297f381c0bd3ad4be02e0702ecea93781b81c0b9383381c0b8284381c0b6285381c0b5286381c0b3287381c0c964ac8e1ee07032190b0388b81c0c8642bce26e07031d8ead38a381c0ac28b42210fb7db81c0aa48bb81c0a828cbf1f8e070298e34fd7eb81c0a538db81c0a328eb81c0a228f381c0a2290381c0a2290381c0a3290b81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b63_ok : Covered b63 := finish b63c0 (by decide)

def b64 : Box := ⟨232,240,224,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b64c0 : Segment b64 0 256 26620 :=
  Segment.checked (readColumns 256 0x8cb81c0a428c381c0a428bb81c0a428bb81c0a428b381c0a4409e8e2ae0702911a6f38ab81c0a44a1fcfe6948a381c0a34da010065489b81c0a150a050261489b81c0c06027d3e5d489381c0bf5fab95c9d4e969622e0702f97c9c4e15d21ee0702f97cad56a6d3655587381c0bd5eaad56994c949618e0702f178aa5526130743a13da14e0702f178b359aa954974b9c8e44d784381c0ba5ba05024b482b81c0c05ba010049481381c0c55c201004747f381c0ca5c9fcfe4547d381c0ce5d90cde8e07034d7c42376b81c0d861900d923f1690f85b43d1700f05cce0700ec9d4e0700ec9dce0700ec9e4e0700e89ece0700e89f4e0700e89fae0700e8a00e0700eca08e0700eca0ee0700f0a14e0700f0a1ae0700f4a20e0700f8a26e0700fca2ae070104a30e070108a34e070110a38e070114a3ee07011ca42e070124a46e07012ca48e070138a4ce070140a4ee07014ca50e070154a52e070160a52e07016ca54e07017ca54e070188a52e070198a50e0701a8a4ee0701b8a48e0701c8a40e0701d8a34e0701eca2ae070200a22e070214a1ae070228a12e07023ca0ce070254a06e07026ca00e0702849fae0702a09f2e0702bc9eae0702d89e2e0702fc9d8ea74b99cce070329024f18193c4864f0d193c2064d0419340064afe1923f0644fa1903e463ef818ebe0636f818c3e062cf8189be4620fa1863ec60cff100000000000000000000000000000000000000703605c4e0703549c6e0703489c8e07033c9cce0703309cee0703289cee07031c9d0e0703109d2e0703089d4e0702fc9d4e0702f49d6e0702e89d6e0702dc9d8e0702d49d8e0702c89dae0702c09dae0702b89dae0702ac9dae0702a49dae0702989d8e0702909d8e07028c9d6e0702849d6e07027c9d4e0702749d2e0702709d0e0702689cee0702649cce0702609cae0702589c8e0702549c4e0702509c09316fa485ba9116da405b28f16ba385a88e1682385988d1642345848d15e23456c8d1582385ece070355528f381381c0cf51244e16e07032d3497389b81c0c728d381c0c3290b81c0bf293b81c0bc296381c0b8299381c0b429bb81c0b029db81c0ac2a0381c0a72a2381c0a32a4381c0a02a6381c09f2a8381c09f2aa381c09e2abb81c09e2ad381c09f2aeb81c09f2b0381c0a02b1b81c0a02b3381c0a12b4b81c0a22b5b81c0a42b6b81c0a62b7b81c0a82b8b81c0aa2b9b81c0ac2ba381c0af2bab81c0b12bb381c0b42bbb81c0b62bc381c0b92bcb81c0bc2bd381c0bf2bd381c0c22bd381c0c52bd381c0c82bd381c0cb2bd381c0cf2bd381c0d22bcb81c0d62bcb81c0da2bc381c0de2bbb886ece71babb06e6f21b93e06e1001b7421d0e070350ed90f76b81c0cd3b4c55e2e070324ecd1b7a381c0c63b1c81eee07030cebf267d381c0c13adcadfae0702fcead327fb81c0bd3a7cea04e0702f0e08e0702e8a0ce0702e4a10e0702dca14e0702d8a18e07032d96b5387381c0ca652cce1ee07032592b1388b81c0b0289381c0ae28a381c0ac28ab81c0aa28b381c0a828c381c0a728cb81c0a528db81c0a428e381c0a428eb81c0a528e381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b64_ok : Covered b64 := finish b64c0 (by decide)

def b65 : Box := ⟨232,236,224,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b65c0 : Segment b65 0 256 27525 :=
  Segment.checked (readColumns 256 0x8e381c0a028db81c0a028d381c09f28d381c09e419dce32e0702751e6d38cb81c0a4522552a86431a1630e07028944834198d230e070281405f38bb81c09e4f170e2ce070271385838ab81c0be5f26d365548a381c0bd5ea693453489381c0bc5e2613050488b81c0bc5e25d2e4e487b81c0bb5da592c713892d61ae0702ed76954a9bcde49585b81c0ba5d2512847484381c0ba5d24d2645482381c0c15e2010043480b81c0c85e104df8e0703357a3f37b381c0d2608f8ddce0703618c3d3678ec5ae3a16f0e45c6e0700e49d0e0700e09d8e0700e09e0e0700dc9e8e0700dc9eee0700dc9f6e0700dc9fce0700dca04e0700e0a0ae0700e0a10e0700e4a16e0700e8a1ce0700eca22e0700f0a28e0700f4a2ce0700f8a32e070100a36e070104a3ce07010ca40e070114a44e07011ca48e070124a4ce07012ca4ee070138a50e070144a52e07014ca54e070158a56e070164a58e070174a58e070180a56e070190a54e0701a0a52e0701b0a4ae0701c0a42e0701d0a36e0701e4a2ce0701f8a24e07020ca1ce070220a16e070238a10e07024ca08e070264a02e0702809fce0702989f4e0702b49eef178badd6e0702d51e6ee773a5d2e0702f91dae974b99cce07032924b1a193c4c64f0e193c2864d06192c0c64901191bfc644fe1903f463cfc18ebf0634fb18c3ec62cfc189bf461efe185c04400000000000000000000000000000001c4e07037080001c4e0703709c6e0703649c8e0703589cae0703509cce0703449cee07033c9d0e0703309d0e0703289d2e07031c9d2e0703149d4e0703089d4e0703009d6e0702f89d6e0702ec9d6e0702e49d6e0702d89d8e0702d09d8e0702c89d8e0702bc9d8e0702b49d6e0702ac9d6e0702a49d6e07029c9d6e0702949d4e07028c9d2e0702849d2e0702809d0e0702789cee0702709cce07026c9cae0702689c8e0702609c6e07025c9c4e0702589c09516fa4c5ba9216da445b29116ba405aa8f169a3c5a08e166a385928e16223857e8e15ca385d8e070365648e37e381c0d96cb55aad155a3d60ce070359acd168b314a91587b81c0c84fa50e2ee070310a3ce070300a48e0702f4a54e0702e4a60e0702d4a6ae0702c8a74e0702b4a7ee0702a4a86e070290a8ee070284a98e070278a9ee070274aa6e070270aaee070270ab4e070270abae070274ac0e070278ac6e070278acce07027cad2e070284ad6e070288adce07028cae0e070298ae4e0702a0ae8e0702a8aeae0702b4aeee0702bcaf0e0702c8af2e0702d0af4e0702dcaf6e0702e8af8e0702f4af8e070300af8e07030cafae070318afae070324afae070330afae07033caf8e07034caf8e07035caf6e070368af4e070378af2e21bc39c6eeec1bb3c46e8f71b93fdc6e07036cee10875b81c0d03b743de0ec763a1d0e0703296d91579b81c0c53b4c69eee070308ecd207d381c0bf3b1495fae0702f4ebd2b80381c0bb3ad4c604e0702e8ea93882b81c0b8383b81c0b7284b81c0b5285b81c0b4286b81c0b2287b81c0c964ac4e22e07032190b0389381c0c763ab8e28e0702b4a2ae0702aca2f0984bedf6e0702a5230e07029ca32e070298a36fd7eb81c0a438e381c0a328eb81c0a228fb81c0a228fb81c0a3290381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b65_ok : Covered b65 := finish b65c0 (by decide)

def b66 : Box := ⟨236,240,224,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b66c0 : Segment b66 0 256 27523 :=
  Segment.checked (readColumns 256 0x238e070284a36e070284a34e070284a34e070280a32e070281087438cb81c09f471b0e30e0702752e7f3f99d230e07028542824118922ee070281405f38b381c09e4f16ce2ae0702f97c9c4e161228e0702f97c9b4d955226e0702f57a994c949222e0702f178984c141220e0702f178974b9c8e44d587381c0bb5da592c713892d616e0702ed76954a925212e0702e974944a11d20ce070301748040115204e070319744337f381c0cb5d904df2e0703417c3f378b81c0d5618f8dcae070375943d3698f05b63b1700e85cae0700e49d4e0700e49dce0700e09e4e0700e09eae0700e09f2e0700e09f8e0700e0a00e0700e0a06e0700e4a0ce0700e4a12e0700e8a18e0700eca1ee0700f0a24e0700f4a2ae0700f8a2ee0700fca34e070104a38e07010ca3ce070110a42e070118a46e070120a4ae07012ca4ce070134a50e070140a52e070148a54e070154a56e070160a56e07016ca58e07017ca58e070188a56e070198a54e0701a8a4ee0701b8a48e0701cca3ce0701dca32e0701f0a28e070204a20e070218a18e07022ca12e070244a0ce07025ca04e0702749fee07028c9f8fa7d3e1f0f57abb9dce0702a99f0e0702c89e8ef77ba9d4e0702ed1e0ec763a1d0e0703151cee070350a511419443c64f0a193c1c64d03192c04648ff191bf4642fc1903ec63cfa18e3e8634fa18c3e862afa1893ec61efc185bfc400000000000000000000000000000001c0de1000703785c4e0703689c6e0703609c8e0703549cae07034c9cce0703409cce0703349cee07032c9d0e0703209d0e0703189d2e0703109d2e0703049d2e0702fc9d4e0702f09d4e0702e89d4e0702dc9d6e0702d49d6e0702cc9d6e0702c09d6e0702b89d6e0702b09d6e0702a89d4e07029c9d4e0702949d2e0702909d2e0702889d0e0702809d0e07027c9cee0702749cce07026c9cae0702689c8e0702649c6e07025c9c0961702545be9416ea4c5b89216d2445b09016b23c5a68f168a3859c8e16523858c8d160a345768d15aa345eee070369b4d76bb4d5c8f581381c0d76bb4da6ce53a41618e070355aacf67b3198c950a49a28e070318a36e070308a44e0702f8a50e0702eca5ce0702dca66e0702cca70e0702bca7ae0702a8a84e070298a8ce070288a94e07027ca9ce070274aa4e070270aace07026cab2e070270ab8e070270ac0e070274ac6e070278acae070278ad0e070280ad6e070284adae070288ae0e070290ae4e070298ae6e0702a4aeae0702acaeee0702b8af0e0702c0af2e0702ccaf4e0702d4af6e0702e0af8e0702ecafae0702f8afae070304afae070310afce07031cafce070328afce070334afae070344afae070350af8e070360af8e070370af6e01bd3906f2e91bbbb86ecf41ba3e86e50474b99cce472381c0d35b842ddcea7539dcee0703316dd1179381c0c73b5c5deae07030ced31c7cb81c0c03b2c85f8e0702f8ec5277fb81c0bc3af4b202e0702e8eb33282381c0b93a9cea0ce0702dce12e0702d8a16e0702d0a1ae0702cca1ce0702c8a20e07032190b0389381c0c8642bce26e07031d8ead38ab81c0ac28b381c0aa28bb81c0a828cb81c0a628d381c0a528db81c0a328e381c0a328f381c0a228fb81c0a328fb81c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b66_ok : Covered b66 := finish b66c0 (by decide)

def b67 : Box := ⟨224,240,256,288,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b67c0 : Segment b67 0 256 27126 :=
  Segment.checked (readColumns 256 0x1e6e0703309e6e0703349e4e0703349e4e0703349e2e0703389e2e0703389e4e0703389e4e0703389e6e0703349eae0703349eae0703309ece07032c9eee07032d429337bb81c0cb56228deee07032d668437b381c0cb5c1fcdeae0703317ab55aab55a9d4e9f19e8e07033982bd5eae170af57a753a78779381c0d1621d4ddee0703518e73376381c0d8651c0dcee070371986e3672753a6c2671a85a86817019c5cee0701989d8e0701949dee0701909e6e07018c9eee07018c9f4e0701889fae070188a02e070188a08e070184a0ee070188a14e070188a1ce070188a22e07018ca28e07018ca2ee070190a34e070194a3ae070198a40e07019ca44e0701a0a4ae0701a8a50e0701aca56e0701b4a5ce0701bca60e0701c4a64e0701cca68e0701d8a6ce0701e0a70e0701eca74e0701f8a78e070204a7ce070210a80e07021ca84e070228a88e070234a8ce070244a90e070254a95158ab81c0993a5c562ae070274e99168b381c0a23a6c5a2ce07029ce9b168b381c0ac3a6c5a2ce0702c4e9b168b3edf6e0702d9299168b3edf6e0702f12993198c5a2cfb7db81c0c35a5c8642f776b81c0ca4a5c8a44f973b81c0d24a548a44fb70378e94fb1a4be0690f01a338468ae07036ca88e07035ca86e07034ca84e070340a80e070338a7ee07032ca7ae070324a78e07031ca74e070314a72e07030ca6ee070308a6ae070300a68e0702fca64e0702f8a60e0702f4a5ce0702f0a58e0702eca54e0702eca50e0702e8a4ce0702e8a48e0702e8a44e0702e8a3ee0702e8a38e0702eca32e0702f0a2ae0702f4a24e0702f8a1ee0702fca18e070304a12e07030ca0ce070314a04e07031c9fee0703289f8e0703349f0e0703409eae07034c9e2e07035c9dce0703689d2e01000000000000000000006fb645cce0703489d6e0703349dee0703249e4e0703149eae0703089f0e0702f89f4e0702ec9f8e0702e09fce0702d0a00e0702c4a02e0702b8a06e0702aca08e0702a0a08e070294a08e070288a08e070280a08e070278a08e07026ca08e070264a06e07025ca04e070254a04e070250a02e070248a00e0702409fce0702389fae0702349f6e07022c9f2e0702249f0e0702209eae0702189e6e0702149e0e0702109dae0702089d4e0702049cce0702009c07f16a1f45927c1629ec58c7a176381c0da64285427947ab81c0d465289447947e381c0c6632b15892491e1604e0703198cac561e1210e0703198cac561dd21ce0702b15877389b81c0ac561dce30e0702b1587738eb81c0ac561dce44e0702b15878393381c079295381c07a297381c07b299381c07d29ab81c07e29cb81c08029e381c08229fb81c0842a1381c0862a2381c0882a3b81c08a2a5381c08c2a6381c08e2a7381c0902a8b81c0932a9381c0952aa381c0982ab381c09b2abb81c09e2ac381c0a12acb81c0a42ad381c0a72adb81c0aa2ae381c0ad2ae381c0b02aeb81c0b32aeb81c0b62aeb81c0b92aeb81c0bd2aeb81c0c02aeb81c0c32aeb81c0c72ae381c0ca2adb81c0ce2adb81c0d12ad381c0d52acb81c0da2abb806acee1aa3d06a524923dcaa124923e1c6e07036929d24923edcee070351296fe75381c0d13a4405dae070338e8b0477b81c0cc3a1421e2e070328e7d0d79b81c0c939cc4de8e070320e631b7a381c0c737ab81c0c727a381c0c727a381c0c827a381c0c9279b81c0ca279b81c0cb279b81c0cc279b81c0cd279b81c0ce279b81c0ce279b81c0cd27a381c0cd27a381c0cc27a381c0cc27a381c0cc27a381c0cc27a381c0cc27a381c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b67_ok : Covered b67 := finish b67c0 (by decide)

def b68 : Box := ⟨224,240,288,320,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b68c0 : Segment b68 0 256 27197 :=
  Segment.checked (readColumns 256 0x7a381c0cd279b81c0cd279b81c0ce279381c0ce279381c0ce278b81c0cf278381c0cf278381c0d0277b81c0d1277381c0d1276b81c0d2276b81c0d2276381c0d3276381c0d4276381c0d5276381c0d6276381c0d6276381c0d754248dd6e070361628b375381c0d95c214dd0e07036d7a81372b81c0dd60a7d3e7d4629e8592771679d05b272171381c071273b81c06f275b81c06e277381c06c279381c06b27ab81c06a27c381c06a27db81c06927f381c069280b81c068282381c068283b81c068285381c068286b81c069288381c069289b81c06a28b381c06b28cb81c06c28e381c06d28fb81c06e291381c06f292b81c070294381c072295b81c074296b81c077298381c079299381c07b29a381c07e29b381c08129c381c08329db81c08629eb81c08929fb81c08d2a0b81c0902a1b81c0932a3381c0972a445228e070268e95158ab81c09e3a5c562ae070288e99168b381c0a73a6c5a2ce0702ace9d178bb81c0b03a745e2efb7db81c0b64a7d06833399c5e2efb7db81c0bb6a7cce67178bbedf6e07030969f22913d5dee07032529d22913ddcee07034529d2391be5c0de3a73e869af61a63b4696e070378a96e070364a94e070354a92e070344a90e070334a8ce070328a8ae070320a88e070314a86e070308a82e070300a80e0702f8a7ee0702f0a7ae0702e8a78e0702e0a74e0702dca72e0702d4a6ee0702d0a6ae0702cca68e0702c8a64e0702c0a60e0702c0a5ce0702bca58e0702b8a52e0702b4a4ce0702b4a48e0702b4a42e0702b8a3ce0702b8a36e0702bca30e0702bca2ae0702c0a24e0702c4a1ee0702c8a18e0702cca12e0702d4a0ce0702d8a06e0702e0a00e0702e89fae0702f09f4e0702f89eee0703049e8e07030c9e2e0703189dce0703249d6e0703309d0e07033c9cae070365b2d136eb54400000000000000000000001c6e0703249cee07030c9d6e0702f49dce0702e49e0e0702d49e4e0702c89e6e0702bc9e8e0702b09eae0702a49ece07029c9ece0702909ece0702889ece0702809ece0702749eae07026c9eae0702649e8e07025c9e4e0702549e2e07024c9dee0702489dce0702409d6e0702389d2e0702309cce07022c9c4e0702249b887166a1858c8416120c58481175b81c0db62289448047a381c0d563a8d467f47db81c0cd653198cc160add6ea452245227e880b81c0c8642bd5e7d483381c0c763ab95c7c486381c0ae571f0e22e0702b95c7b38b381c0ae571ece36e0702b95c7b38fb81c0ae571ece48e0702b95c7c394381c07c296b81c07d298b81c07e29ab81c07f29c381c08129e381c0822a0381c0832a1b81c0852a3381c0862a4b81c0882a6381c08a2a7381c08c2a8381c08e2a9b81c0902aab81c0922ab381c0952ac381c0972ad381c09a2adb81c09d2ae381c09f2af381c0a22afb81c0a52b0381c0a82b0381c0ab2b0b81c0af2b1381c0b22b1381c0b52b1b81c0b82b1b81c0bc2b1b81c0bf2b1b81c0c32b1b81c0c62b1381c0ca2b1381c0ce2b0b81c0d22b0b81c0d72b0381c0dd2afba86bcf11ae49e4ef22adc9e4ef372381c0d84acbd1d2e070348eaf2592c321900803e9f4f478b81c0cd7aac6a34fd7eb81c0c94a9c6632fc7e381c0c64a846230fc7e381c0c34a745e2ee070304e97158ab81c0bf3a3c4e26e0702f4e891289381c0bc39fc3e1ee0702ece750d86b81c0ba399c2612e0702e8e471f88381c0ba384b81c0ba283381c0bb282381c0bc281381c0bd280381c0be27f381c0c027e381c0c227d381c0c427c381c0c627bb81c0c827ab81c0ca27a381c0cb27a381c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b68_ok : Covered b68 := finish b68c0 (by decide)

def b69 : Box := ⟨224,240,256,288,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b69c0 : Segment b69 0 256 28252 :=
  Segment.checked (readColumns 256 0x200e0702fc9fee0703009fce0703009fae0703049f8e0703049f6e0703089f6e07030c9f6e0703109f6e0703109f6e0703109f6e070315368837db81c0c552200df6e070319547b37db81c0c7579dcdf4e070321667437cb81c0c95b9c4df0e07032d766e37bb81c0cd5f1acde8e0703418269379381c0d461a552a66477381c0d7632552a64474b81c0db642552a6246498059a5e16a1745bc5c172b81c05b275381c05a277381c059279381c05827ab81c05827cb81c05827e381c05727fb81c057281b81c057283381c057284b81c058286381c058287b81c059289381c05928ab81c05a28c381c05b28db81c05c28f381c05e290b81c05f292381c060293b81c062294b81c064296381c066297b81c068298b81c06a299b81c06d29a381c07029b381c07229c381c07529d381c07829e381c07b29f381c07f2a0381c0822a1381c0862a2381c0892a344e26e070234e8f1389b81c0913a445228e070258e91148a381c09b3a4d0a853b9dcba5d148a381c0a06a4cee772e9745228e0702956933b9dcba5d148a3e9f4e0702ada932e9745228fa7d381c0b05a4cba5d148a3e9f4e0702dd69322913edece0702f52932492401dce0703152910274b81c0ce3a4405c4e070370e90ff1a3be468ef21a33a068ae11a2381c0dc2a1b81c0d92a1381c0d62a0b81c0d329fb81c0d029f381c0ce29eb81c0cc29db81c0ca29d381c0c929c381c0c729b381c0c629ab81c0c5299b81c0c4298b81c0c3297b81c0c2296b81c0c2295b81c0c1294b81c0c1293b81c0c1292b81c0c0291381c0c0290381c0c128eb81c0c228cb81c0c328b381c0c4289b81c0c5288381c0c6286b81c0c8284b81c0ca283381c0cc281b81c0ce27fb81c0d027e381c0d327cb81c0d627ab81c0d9278b81c0dc276b80400000000000000000000001c0d2172b81c0cd274b81c0c8276381c0c4277b81c0c0279381c0bd27a381c0b927b381c0b627c381c0b227cb81c0af27db81c0ac27e381c0a927eb81c0a527eb81c0a327eb81c0a027eb81c09e27eb81c09c27eb81c09a27eb81c09827e381c09627db81c09427db81c09227d381c09027c381c08e27bb81c08d27b381c08b27a381c08a279381c088278381c087277381c086275b81c084274381c083272b81c0822702045b4801681fc5907e1611f45807d178381c0d85f9f4df2e07034d849f4f9f1202e07032d8ea2511f1210e07031d8eae572552a7c587381c0c763ab95c954a9f1628e0702b95c7c38cb81c0ae572552a88441ed63ee0702b95c7b392381c0ae571ece50e0702b95c7c396b81c0ae571f0e64e0702bd5e7d39b381c07f29cb81c08029eb81c0822a0381c0842a1b81c0852a3b81c0872a5381c0892a6381c08b2a7b81c08d2a9381c08f2aa381c0902abb81c0922acb81c0952adb81c0972aeb81c09a2af381c09d2b0381c0a02b0b81c0a32b1381c0a52b1b81c0a82b2381c0ab2b2b81c0af2b3381c0b22b3381c0b52b3381c0b82b3b81c0bb2b3b81c0be2b3b81c0c22b3b81c0c52b3381c0c92b3381c0cc2b2b81c0d02b2b81c0d42b2381c0d82b1b81c0dd2b13906c2ee1afbd46bafa1adbf5cae070360eb32c96401d2e0703492af2c96409d8e0703392a90477b81c0cb3a94b2590778b81c0c84a7cfa7d2d96c2de8e0703196970e7b381c0c43a4449eee07030ce89177cb81c0c239fc75f4e070308e6f257db81c0c237db81c0c227e381c0c227eb81c0c227eb81c0c227f381c0c227fb81c0c227fb81c0c2280381c0c2280b81c0c1280b81c0c0281381c0bf281381c0be281b81c0be281b81c0bd281381c0be281381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b69_ok : Covered b69 := finish b69c0 (by decide)

def b70 : Box := ⟨224,240,256,288,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b70c0 : Segment b70 0 256 27391 :=
  Segment.checked (readColumns 256 0x208e0702eca06e0702f0a04e0702f0a02e0702f4a00e0702f89fee0702fc9fce0703009fce0703049fae0703089fae0703089fae07030d268537eb81c0c44e1f0df8e070315467737e381c0c7541ccdf6e070321586f37d381c0ca589b0df2e070331686937bb81c0ce5c198deae0703457664379381c0d45f2412061477381c0d760241205f474b81c0da61a41205d46316c594591691605b657171b81c056274381c055276381c054278381c05327a381c05327bb81c05327d381c05227f381c052280b81c052282381c053283b81c053285381c053287381c054288b81c055289b81c05628b381c05728cb81c05828e381c05928fb81c05a290b81c05c292381c05e293381c060294b81c062295b81c064296b81c066297b81c069298b81c06c299381c06f29a381c07229b381c07529c381c07829d381c07b29e381c07f29f381c0822a044220e070218e831088381c08a3a144622e07023ce871188b81c0933a1c4622e070260e871188b81c09d3a1cda6d2a9544622e07028d6872a9544622f87c381c0a95a1caa551188be1f0e0702bd6872492415f2e0702d52872693429e6e0702f12890c77381c0c43a242dd2e070334e890871381c0dc3a2414686ff1a13e4684f01a0ba0680e319fb81c0de29f381c0db29eb81c0d929e381c0d629d381c0d429cb81c0d229c381c0d029b381c0cf29ab81c0ce299b81c0cc299381c0cb298381c0ca297381c0c9296381c0c9295b81c0c8294b81c0c8293b81c0c7292b81c0c7291381c0c7290381c0c728eb81c0c828d381c0c928bb81c0ca28a381c0cb288b81c0cc287381c0cd285b81c0cf284381c0d1282381c0d2280b81c0d427f381c0d727d381c0d927bb81c0dc279b81c0de277388400000000000000000000000001b8d1171381c0ca272b81c0c6274381c0c2275b81c0be276b81c0ba277b81c0b7278b81c0b3279381c0b027a381c0ad27ab81c0aa27ab81c0a727b381c0a527b381c0a227b381c0a027b381c09e27ab81c09c27ab81c09a27ab81c09827a381c096279b81c095279381c093278b81c091277b81c090277381c08e276381c08d275381c08b274381c08a272b81c089271381c08826f21c5b286168a14592841612105788315ca0c5e0e0703616c8337d381c0d35aa0ce04e0703396e9d4ea09212e0703217aa050209220e07032592b158a69348258b381c0c964ac5629a4d209636e0702c562994ca351a81590b81c0b158a65328d46a0564ce0702c56281395b81c0b158a04e60e0702c5628139a381c0b158a08e72e0702c9648339e381c0842a0381c0862a2381c0882a3b81c08a2a5381c08b2a6b81c08d2a8381c08f2a9b81c0902ab381c0922ac381c0942adb81c0962aeb81c0982afb81c09a2b0b81c09d2b1381c0a02b2381c0a22b2b81c0a52b3b81c0a82b4381c0ab2b4b81c0ae2b4b81c0b12b5381c0b42b5b81c0b72b5b81c0ba2b5b81c0bd2b5b81c0c02b5b81c0c42b5b81c0c72b5b81c0cb2b5b81c0ce2b5381c0d22b4b81c0d62b4381c0da2b43806cce81b2bc46c8f81b13f86c10272b81c0d73af419d2e070344eb73299425d8e0703352b13299431dee0703292ad329943de4e07031d2a5127a381c0c53a7c59ece070310e971b7c381c0c23a3481f2e070304e83277db81c0c137e381c0c027eb81c0c027f381c0c027fb81c0c0280381c0bf280b81c0bf281381c0bf281b81c0bf282381c0be282381c0bd282b81c0bc283381c0bb283381c0ba283b81c0ba283b81c0b9283381c0ba283381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b70_ok : Covered b70 := finish b70c0 (by decide)

def b71 : Box := ⟨224,240,288,320,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b71c0 : Segment b71 0 256 28257 :=
  Segment.checked (readColumns 256 0x80b81c0c0280b81c0c1280381c0c227fb81c0c227eb81c0c327e381c0c427db81c0c527d381c0c627c381c0c727bb81c0c827ab81c0c927a381c0ca279b81c0cb279b81c0cc279381c0ce278b81c0cf4ea24de2e0703454c82378381c0d256251287c477b81c0d458a552a78476b81c0d65b2552a74475b81c0d85d1c4dcee07036d7c6e3619b05926916819c5b0651701905cae07018c9d2e0701849dae0701809e0e0701809e6e07017c9eee0701789f4e0701789fae070178a00e070174a06e070178a0ce070178a12e070178a18e070178a1ee07017ca24e070180a2ae070184a30e070188a36e07018ca3ce070190a42e070194a48e07019ca4ee0701a4a52e0701aca58e0701b4a5ce0701c0a60e0701cca64e0701d4a68e0701e0a6ce0701eca70e0701f8a74e070204a78e070210a7ee070220a82e07022ca871188b81c08f3a2c4a24e07024ce8d1389b81c0973a3c4e26e070270e91148a381c0a03a4c5228e070294e952f97c562afa7d381c0aa5a5cc261158abe9f4e0702c16993198c5a2cfb7db81c0b65a645a2cfb7dbb5dae0702f169924923f5dee0703112990074b81c0ce3a63fdc4e070370e98fd1a63e0696ef1a5b94694e070378a92e070364a92e070358a90e070348a8ee07033ca8ce070330a8ae070328a88e07031ca84e070314a82e07030ca80e070304a7ce0702fca7ae0702f8a76e0702f0a74e0702eca70e0702e4a6ce0702e0a6ae0702dca66e0702d8a62e0702d4a5ee0702d4a5ae0702d0a54e0702cca4ee0702cca4ae0702d0a44e0702d0a3ee0702d0a38e0702d4a32e0702d4a2ce0702d8a26e0702dca20e0702e0a1ae0702e8a14e0702eca0ee0702f0a08e0702f8a02e0703009fce0703089f4e0703109eee0703189e8e0703249e2e07032c9dce0703389d6e0703409d0e07034c9cae070369b4d436db6040000000000000000000000001bcc4171381c0bd272b81c0b9274381c0b5275381c0b1275b81c0ae276381c0ab276b81c0a8277381c0a5277381c0a3277381c0a0277381c09e277381c09c277381c09a276b81c098276381c096275b81c094274b81c092273b81c090272b81c08f271b81c08d2702305b68a16a22459688162a1857e8515e2145dee070365748437c381c0d45da10dfee07033d80a25120d20ce07032592b158a693482586381c0c964ac5629a4d209624e07032592b158a65328d46a05a2ee0702c160984c231188643201a3ae0702c16080391381c0b0581fce4ce0702c1607f395b81c0b0581fce60e0702c1608039a381c08129c381c08229e381c0832a0381c0842a2381c0852a3b81c0862a5b81c0882a7381c0892a8b81c08a2aa381c08c2ab381c08e2acb81c0902adb81c0922aeb81c0942afb81c0962b0b81c0992b1381c09c2b2381c09e2b2b81c0a12b3381c0a42b3b81c0a72b4381c0aa2b4b81c0ad2b5381c0b02b5b81c0b42b5b81c0b72b6381c0ba2b6381c0be2b6381c0c12b6381c0c52b6381c0c82b6381c0cc2b5b81c0d02b5b81c0d42b5381c0d92b4b806d0eb1b3bcc6ccf61b24b65af772b81c0d74b1cb65af875381c0d04b0cb65af977b81c0cb4afc7e3eff7fbddeeef77b81c0c66aec7a3cff7fb81c0c34adc763afe7f381c0c04acc7238fe7f381c0bd4ab46e36fd7eb81c0bb4aa46a34fd7eb81c0ba4a8c6230fc7e381c0b84a745e2ee0702dce95158ab81c0b63a34b2591389b81c0b54a0c4220e0702d4e771a88b81c0b5386b81c0b5285b81c0b5285381c0b6284381c0b7283b81c0b8283381c0b9282b81c0ba282b81c0ba282381c0bb281b81c0bc281381c0bd280b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b71_ok : Covered b71 := finish b71c0 (by decide)

def b72 : Box := ⟨224,240,288,320,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b72c0 : Segment b72 0 256 27332 :=
  Segment.checked (readColumns 256 0x20ae0702f0a08e0702f4a06e0702f8a04e0702fca02e070300a00e0703049fce0703089fae07030c9f6e0703109f4e0703149f0e0703189eee0703209ece0703249eae0703289e8e0703309e6e070335308e4720d1e4e07033d407c378b81c0d1532391c76478381c0d3561c8ddce070355626f375b81c0d85a9acdd0e07036d746836019858c631669845aa6016e9785c4e0701749cee0701709d6e07016c9dce0701689e4e0701649eae0701649f0e0701649f6e0701609fce070160a02e070160a08e070164a0ee070164a14e070164a1ae070168a20e07016ca24e070170a2ae070174a30e070178a36e07017ca3ce070184a40e07018ca46e070194a4ce07019ca50e0701a4a54e0701b0a56e0701b8a5ae0701c4a5ee0701d0a62e0701dca66e0701e8a6ae0701f8a70e070204a750d86b81c08539e43a1ce070220e7d0f87b81c08c3a044220e070240e831088381c0953a144622e070264e87369b4aa551188b81c09e5a24ae571289381c0a34a2cae5712893e5f2e0702a168d2c9644e26f97cb81c0ae5a3c9249017db81c0b44a3c9a4d067a381c0bb4a4425dce07030ce910874b81c0cd3a4419c4e070370e91021a43f468ef61a3bb068ce41a338068ae07036ca88e07035ca88e070350a86e070348a84e07033ca82e070334a7ee07032ca7ce070324a7ae07031ca78e070314a74e07030ca72e070308a6ee070300a6ce0702fca68e0702f8a66e0702f4a62e0702f0a5ee0702eca5ae0702eca56e0702e8a52e0702e8a4ce0702e8a46e0702e8a40e0702e8a3ce0702e8a36e0702eca30e0702f0a2ae0702f0a24e0702f4a1ee0702f8a18e0702fca12e070304a0ce070308a06e070310a00e0703149fae07031c9f4e0703249eee07032c9e8e0703349e2e07033c9dce0703449d6e0703509d0e0703589cae07035c80000000000000000000000000001a0ca16cb005babb16fadc5c0b3171b81c0b0272381c0ad272b81c0aa272b81c0a7272b81c0a5272b81c0a2272b81c0a0272b81c09e272381c09c271b81c09a271381c09827025c5ba9516d2505ac93168a445949016123c57a8d15ba305668c178381c0d857a30df2e0703515c8c380b81c0d057230e10e07032d669f4fa2d21ce07031174a251229228e07032d96b55aa7d3e944a225a32e0702d1689e4f24d268858fb81c0b45a21ce48e0702cd6686394b81c0b359a14e5ce0702cd6685399381c0b359a14e6ee0702cd668539db81c08629fb81c0872a1b81c0882a3b81c0892a5b81c08a2a7381c08b2a9381c08d2aab81c08e2abb81c08f2ad381c0912ae381c0932afb81c0952b0b81c0972b1b81c0992b2b81c09c2b3381c09e2b4381c0a12b4b81c0a32b5b81c0a62b6381c0a92b6b81c0ac2b7381c0af2b7381c0b22b7b81c0b62b7b81c0b92b8381c0bc2b8381c0c02b8381c0c32b8381c0c72b8381c0ca2b8381c0ce2b7b81c0d22b7b81c0d72b7381c0dc2b738c6daee1b63d46d4fa1b4bf5cce070358ecf32993f9d4e07033d2cb32993fddce0703292c73299405e6e0703192c3329940deee0703092bf48a44c6631a8d43e1f0984c11f8e0702fe2b9309846a350f87c1204e0702f5ab51d8ec361afe7f381c0bb5abc6e370c863f5fae0702e56a91a8d42e16fd7eb81c0b85a8c62311188c361b0a853f1f8e0702d9e9b3198c5a18e0702d5291329947216e0702d52873399c8e16e0702d12732e85b81c0b4385381c0b4285381c0b4285381c0b5284b81c0b5284b81c0b6284b81c0b6284381c0b7284381c0b7284381c0b8283b81c0b8283381c0b9282b81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b72_ok : Covered b72 := finish b72c0 (by decide)

def b73 : Box := ⟨224,240,320,352,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b73c0 : Segment b73 0 256 26998 :=
  Segment.checked (readColumns 256 0x206e0703009fce0703109f4e07031c9eee0703249e8e0703309e4e0703389e2e07033c9e2e0703449e0e0703449dee0703489dce07034c9dae07034c9d8e0703509d6e0703549d4e0703549d4e0703589d2e07035c9d0e0703609cee0703649cce471b81c0da372b81c0db271b81c0dd257a545768c16221c5968316a2005bc7d171b81c07b273b81c079275381c077277381c076278b81c07427a381c07327b381c07227cb81c07127e381c07127fb81c070281381c070282b81c070284381c070285b81c071287381c071288b81c07228a381c07228bb81c07328d381c07428eb81c075290b81c077292381c079293381c07b294381c07d295b81c080296b81c082297b81c085299381c08729a381c08a29bb81c08d29cb81c09029e381c09329fb81c0962a0b81c09a2a1c4622e070274e8b1289381c0a13a3c4e26e070294e91148a381c0a93a4c5228e0702b4e95158ab81c0b23a5c562afa7d381c0b74a645a2cfb7db81c0bc4a645a2cfb7db81c0c24a6c8642f677381c0c94a6c8a44f873b81c0d14a748e46f970378e9cfa1a73d869ceb1a7381c0de2a6b81c0d82a6b81c0d32a6381c0cf2a5b81c0cc2a5381c0c82a4b81c0c52a4381c0c22a3b81c0c02a3381c0bd2a2b81c0ba2a2381c0b82a1b81c0b62a0b81c0b42a0381c0b229fb81c0b029eb81c0ae29db81c0ad29d381c0ab29c381c0aa29b381c0a829ab81c0a7299b81c0a6298381c0a5297381c0a4295b81c0a4294381c0a4293381c0a3291b81c0a3290381c0a328eb81c0a428d381c0a428bb81c0a428a381c0a5288b81c0a5287381c0a6285b81c0a7284381c0a8282b81c0a9280b81c0aa27f381c0ac27db81c0ad27bb81c0ae27a381c0b0278381c0b2276381c0b4274381c0cb65ad8dc6e07036db6d66b33198b856f2f05b6c0172381c0c5273381c0cb273b81c0d1273b81c0d7272b81c0de2000000000000000000000000006c3245bec1171381c0bb272381c0b7272b81c0b3273381c0b0273b81c0ac273b81c0aa273381c0a7273381c0a4272b81c0a2271b81c0a02702785bc9b16c2645989616225057e9115e23c5768e175381c0db5e230de4e07035d80a552a291f2e07034986a65325d2e8857f381c0ca6532190c562afd7eb45a21de08e07032994bf5facd6685584b81c0b25920ce1ce0702c56282389b81c0b158a04e30e0702c5628138e381c0b058200e42e0702c56281392b81c081295381c081297381c082299381c08329b381c08429d381c08529eb81c0862a0b81c0872a2381c0892a3b81c08a2a5381c08b2a6b81c08c2a8381c08e2a9b81c08f2aab81c0912abb81c0932acb81c0952adb81c0972aeb81c09a2af381c09d2b0381c09f2b0b81c0a22b1381c0a52b1b81c0a82b2381c0ab2b2b81c0af2b3381c0b22b3381c0b52b3b81c0b92b3b81c0bc2b3b81c0c02b3b81c0c42b3b81c0c72b3b81c0cc2b3b81c0d02b3381c0d52b3381c0da2b2b9c6c8f01b1bbc6c4ef72b81c0d73b0d0281209040200f078381c0d06afc7e3eff7fb81c0cb4af47e3eff7fb81c0c64ae47a3ce070308eb51d8eb81c0bf3ac47238e0702f0eab1a8d381c0b93a9b81c0b62a8381c0b42a6b81c0b22a5381c0b02a3381c0af2a1381c0ae29f381c0ad29d381c0ac29ab81c0ab298381c0ab295381c0ab291b81c0ab28eb81c0ab28c381c0ac28a381c0ad288381c0ae285b81c0b0283b81c0b4281b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b73_ok : Covered b73 := finish b73c0 (by decide)

def b74 : Box := ⟨224,240,352,384,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b74c0 : Segment b74 0 256 26528 :=
  Segment.checked (readColumns 256 0x95381c0a9293b81c0ad292381c0b228f381c0b628b381c0b9286381c0bd282381c0c027f381c0c427cb81c0c727ab81c0ca279381c0cc278381c0cf277381c0d1276381c0d3275b81c0d5275381c0d6274b81c0d8274381c0d8273b81c0d9273381c0da272381c0dc271b81c0dd2000005ca6c58a931682345b28a1702185cae0702109d0e0702049d6e0702009dce0701f89e2e0701f49e8e0701f09eee0701ec9f2e0701e89f8e0701e89fee0701e8a04e0701e8a0ae0701e8a10e0701e8a16e0701eca1ce0701eca24e0701f0a2ae0701f4a32e0701fca36e070204a3ae070210a40e070218a44e070220a4ae070228a50e070234a56e070240a5ce070248a62e070254a68e070260a6ee07026ca750d86b81c09e39e43a1ce070284e7f0f87b81c0a53a044220e0702a0e851188b81c0ac3a1c4622e0702c0e891289381c0b43a2c4a24f97cb81c0b94a344e26f97cb81c0be4a3c4e26f97cbd5eaf2793b1d8e070311e9120903e5d8e0703292932190be9cee07034929522913edc0de3a53ec696f71a5bb8696e01a5b81c0d92a5b81c0d42a5b81c0d02a5b81c0cc2a5b81c0c82a5381c0c52a5381c0c12a4b81c0be2a4b81c0bb2a4381c0b82a3b81c0b62a3381c0b32a2b81c0b12a1b81c0af2a1381c0ad2a0b81c0ab2a0381c0a929f381c0a729eb81c0a529db81c0a329cb81c0a229bb81c0a029ab81c09f299b81c09e298381c09d297381c09d295b81c09c294b81c09b293381c09b291b81c09b290381c09b28eb81c09b28d381c09b28bb81c09b28a381c09b288b81c09b286b81c09c285381c09c283b81c09d281b81c09d280381c09e27e381c09f27c381c0a027a381c0a1277b81c0a2275381c0c26128cdc8e070349a4c361a951bca716eaa85cee0702b49d6e0702c09dce0702cc9e0e0702dc9e4e0702ec9e6e0702fc9e6e07030c9e6e07031c9e6e0703309e2e0703489dce07036480000000000000000000000000000000000000001d2e0703709e0e0703609ece070355669e37db81c0d15ca60e02e07032d7c93383381c0cc6630984bd5eae17090685b81c0b75ba38e1ee0702d96c8c38a381c0b55aa28e32e0702d56a8938eb81c0b55aa24e42e0702d16888393381c088295381c089297381c089299381c08a29b381c08a29d381c08b29f381c08c2a0b81c08d2a2b81c08e2a4381c08f2a5b81c0902a7381c0912a8b81c0922a9b81c0942ab381c0962ac381c0982ad381c0992ae381c09b2af381c09d2b0381c0a02b0b81c0a22b1b81c0a42b2381c0a72b3381c0aa2b3b81c0ac2b4381c0b02b4381c0b32b4b81c0b72b4b81c0ba2b5381c0be2b5381c0c22b5381c0c62b5381c0ca2b5381c0ce2b5381c0d32b5381c0d92b53946d2ef1b43b86ceed73381c0d73b348e470180bc1e0e07033d6cb229140602e0703252c9229140602e0703112c52190b81c0bf3b0c8240e0702ecebf1f8fb81c0b73aeb81c0b42ad381c0b12ac381c0ae2aab81c0ac2a9b81c0a92a8381c0a72a6b81c0a52a5381c0a32a3b81c0a12a2381c0a02a0b81c09e29eb81c09d29d381c09b29b381c09a299b81c099297b81c098296381c096293b81c095290b81c09428e381c0952) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b74_ok : Covered b74 := finish b74c0 (by decide)

def b75 : Box := ⟨224,240,320,352,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b75c0 : Segment b75 0 256 27897 :=
  Segment.checked (readColumns 256 0x21ae0702e0a12e0702eca0ae0702f8a04e070300a00e0703089fce0703109fae0703189f6e07031c9f4e0703209f0e0703249eee0703289eae07032c9e8e0703349e4e0703389e2e07033c9dee0703409dce0703489d8e07034c9d6e874395cae0703551d2e07035c9d0e070365488a373381c0db57208d6e7d15f9e458e751671cc5a87016d9b85c06d172b81c06b274b81c06a276381c068277b81c067279381c06727ab81c06627c381c06527db81c06527f381c065280b81c065281b81c065283381c065284b81c066286381c066287b81c067289381c06828ab81c06928c381c06a28db81c06b28f381c06d291381c06f292381c072293381c074294381c076295381c079296b81c07c297b81c07f298b81c08129a381c08529b381c08829cb81c08b29dc361ae070238e7d0f87b81c0923a044220e070258e831088381c09a3a1c4622e070278e891289381c0a23a2c4a24e07029ce8d399ccb2591389be5f2e0702b1a8f2d96c4e26f97cb81c0b15a44ba5d148a3e9f4e0702dd6932190be9ece0702f529524923f9dce0703152970174b81c0ce3a6401c4e070370e9afd1a6be069aef1a6b8c69ae070374a98e070360a98e070350a96e070340a96e070334a94e070328a92e07031ca90e070310a8ee070308a8ce0702fca8ae0702f4a88e0702eca84e0702e4a82e0702dca80e0702d4a7ce0702cca7ae0702c8a76e0702c0a72e0702bca70e0702b8a6ce0702b0a68e0702aca62e0702a8a5ee0702a8a58e0702a8a54e0702a4a4ee0702a4a48e0702a4a42e0702a4a3ce0702a4a36e0702a8a30e0702a8a2ae0702aca24e0702aca1ee0702b0a18e0702b4a12e0702b8a0ce0702bca04e0702c09fee0702c49f6e0702cc9f0e0702d09e8e0702d89e2e0702dc9dae0702e49d2e0703359aba371b81c0d86c33d9ebd46eb005b4c5172381c0cb273381c0d2273381c0d7272b81c0dd2000000000000000000000000000000692f85aeb816cacc5b6af16e2ac5b8a816e2945b6a316ca845ae9e16a27059e9a1642605849615f2505729315a2485dce070365629237bb81c0d558244dfce0703456690382381c0cc5d291488e485381c0cb65b0582b65b285428c687b81c0cb65ad96c8b48ab81c0b55aa24e34e0702d1688838fb81c0b359a18e48e0702cd6686394381c0b359a14e5ae0702cd6685398b81c0b359a14e6ce070218a74e07021ca7ce070220a82e070220a8ae070224a92e070228a98e07022ca9ee070230aa6e070234aace07023cab0e070240ab6e070244abae07024cac0e070254ac4e07025cac8e070264acae070270acee070278ad0e070284ad4e070290ad6e07029cad8e0702a8adae0702b4adce0702c0adce0702d0adee0702dcadee0702e8ae0e0702f8ae0e070308ae0e070314ae0e070324ae0e070334ae0e070348adee07035cadee070374adce91b6bc46d92f97bccad72f97bcdcce0703592d52e973cddae0703392d1249240a04f178b81c0c85b3c8e470180b81c0c34b2c8a450180b81c0bf4b1c86430080381c0bb4b148642e0702e0ec12090381c0b53aec7a3ce0702c8eb71d8eb81c0b03ac47238e0702b8eab1a8d381c0ac3a946632e0702ace9f178bb81c0a93a6381c0a82a4381c0a72a2381c0a62a0381c0a529db81c0a429ab81c0a4297381c0a4292b81c0a428fb81c0a428cb81c0a4289b81c0a6287b81c0a8285b81c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b75_ok : Covered b75 := finish b75c0 (by decide)

def b76 : Box := ⟨224,240,320,352,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b76c0 : Segment b76 0 256 26731 :=
  Segment.checked (readColumns 256 0x21ce0702dca16e0702e4a10e0702eca0ae0702f4a06e0702fca02e070304a00e0703089fce0703109fae0703149f6e07031c9f4e0703209f0e0703249ece0703289e8e0703309e6e0703349e2e07033c9dee0703409dae0703489d8e0703509d4e070359288d374b81c0d851a00dcce07036d587a35a9d457a721629bc5966c1691a85b06816f1985c6e0701949cee0701909d4e0701889dae0701849e0e0701849e6e0701809ece0701809f2e07017c9f8e07017c9fee07017ca04e070180a08e070180a0ee070180a14e070184a18e070188a1ee07018ca24e070190a28e070194a2ee07019ca34e0701a4a3ae0701aca3ee0701b4a42e0701c0a46e0701c8a48e0701d4a4ce0701e0a50e0701eca56e0701f8a5ae070204a60e070210a670984b81c08839ac2a14e07022ce710c86381c08f39cc3218e07024ce770d86b81c09739e43a1ce07026ce7b0e87381c0a039fcce672793c3e1ee070295681289444220f87c381c0aa5a0ca251108841208f87c381c0af6a1c9249067c381c0b54a249e4f0a79b81c0bc4a2c2ddce07030ce8f0974b81c0cd3a4419c4e070370e93021a4bf4692f51a53ac692e21a4b81c0dd2a4b81c0d92a4381c0d52a4381c0d22a3b81c0cf2a3381c0cc2a2b81c0c92a2381c0c72a1b81c0c52a1381c0c22a0b81c0c02a0381c0be29fb81c0bc29f381c0bb29e381c0b929db81c0b729cb81c0b629c381c0b529b381c0b329a381c0b2299381c0b1298381c0b0297381c0b0295b81c0af294b81c0af293381c0af291b81c0af290381c0af28f381c0af28db81c0af28c381c0b028ab81c0b0289381c0b1287b81c0b2286381c0b2284b81c0b3282b81c0b4281381c0b627fb81c0b727db81c0b827c381c0b927ab81c0ba278b81c0bc276b81c0bd274b81c0cf67af8dc6e070365b2d168b051b8c416cb285c4e070369b4d3372b81c0d9272381c0dc200000000000000000000000000000000000064ae4594b51652c8590af162ab4582ab15daa856aa9157a9c556a610077b81c0d827c381c0d427fb81c0d1283381c0cd286381c0c9288b81c0c4572954aa150a7162ee0702ed76b75bac964a954a59a38e0702e57292390b81c0b85c23ce4ce0702dd6e8d395b81c0b65b230e60e0702d96c8b39a381c0b65b22ce72e0702d96c8b39eb81c08c2a0b81c08c2a2b81c08d2a4b81c08e2a6381c08e2a8381c08f2a9b81c0902ab381c0912acb81c0922ae381c0932afb81c0942b0b81c0962b2381c0982b3381c0992b4381c09c2b4b81c09e2b5b81c0a12b6381c0a32b7381c0a62b7b81c0a92b8381c0ac2b8b81c0af2b9381c0b22b9381c0b62b9b81c0b92b9b81c0bc2ba381c0c02ba381c0c42ba381c0c72ba381c0cb2ba381c0d02ba381c0d42b9b81c0d92b9b806e4eb1b8bd06e0f71b7cce66f873381c0d54b74ce66f975b81c0cd4b64ca64f979381c0c84b54964b02813c5e2e07030d6d346a3492490281381c0be5b3c8e470180b81c0bb4b2c8a450180b81c0b84b1c8642e0702d4ec32090381c0b23af47e3ee0702c0eb91e8f381c0ae3acc7238e0702b0eab1a8d381c0aa3a946632e0702a4e9d178bb81c0a83a54562ae07029ce8d1389b81c0a63a044220e070294e730c86381c0a5397381c0a5291381c0a528eb81c0a528d381c0a528b381c0a6289b81c0a7287b81c0aa286381c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b76_ok : Covered b76 := finish b76c0 (by decide)

def b77 : Box := ⟨224,240,352,384,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b77c0 : Segment b77 0 256 27641 :=
  Segment.checked (readColumns 256 0x9cb81c0a329c381c0a829c381c0ad29bc2e16e0702c4e6f0b85b81c0b539b482410b85b81c0b849ac8a18e0702ece692782b81c0be399caa02e070304e632d7eb81c0c437d381c0c627bb81c0c827b381c0cb27a381c0cd279381c0cf278381c0d1277b81c0d96cb48ddae0703509d6e0703589d2e07035c9cee0703649cae07036c801529415aa2c57a85162a0459a7d1699e85b27816f1d85c6e0701d09cee0701c89d4e0701c49dae0701c09e0e0701bc9e6e0701b89eae0701b89f0e0701b49f6e0701b49fae0701b4a00e0701b8a06e0701b8a0ce0701bca10e0701bca16e0701c0a1ee0701c4a24e0701cca2ae0701d4a30e0701dca34e0701e4a38e0701f0a3ce0701f8a40e070204a46e07020ca4ce070218a52e070224a58e070230a5f0783b81c08f39942612e070248e6b0a85381c09639bc2e16e070264e730c86381c09d39dc361ae070284e790e87381c0a539ec3a1ce0702a4e7f3399c9e4f0f87bddeee0702b9a81289444220f87c381c0b35a14a6531188c1208fe7f3e1f0e0702e5e872190c01e6e0702fd28b249240ddce07031928d0474b81c0ce3a4409c4e070370e92fe1a4be4694f01a5394696e070378a96e070364a96e070350a96e070340a96e070334a96e070324a94e070318a94e07030ca94e070300a92e0702f4a90e0702eca8ee0702e0a8ce0702d8a8ae0702d0a86e0702c8a84e0702c0a82e0702b8a7ee0702b0a7ce0702a8a78e0702a4a74e07029ca72e070298a6ce070290a68e07028ca64e07028ca5ee070288a58e070284a54e070284a4ee070284a48e070280a42e070280a3ce070280a36e070280a30e070280a2ae070284a24e070284a1ce070284a16e070288a10e070288a08e07028ca00e0702909f8e0702909f0e0702949e8e0702989e0e07029c9d6e07031188a8372381c0d369b158aaa46f2b05b8af173b81c0b2275b81c0b6276b81c0b9278381c0bd278b81c0c1279381c0c5279b81c0c9279381c0ce278b81c0d3277b81c0da20000000000000000000000000000000000000000076b81c0d927ab81c0d527db81c0d3280b81c0cf283b81c0cb286381c0c756a90e22e0702f9749a38b381c0bb5da58e36e0702e97493390381c0b85c240e4ae0702e1708f394b81c0b75ba38e5ce0702dd6e8d399381c08d29b381c08d29d381c08e29f381c08e2a1381c08f2a3381c08f2a4b81c0902a6b81c0902a8381c0912a9b81c0922ab381c0932acb81c0942ae381c0962af381c0982b0381c0992b1381c09b2b2381c09d2b3381c09f2b4381c0a12b5381c0a42b5b81c0a62b6b81c0a92b7381c0ab2b7b81c0ae2b8381c0b12b8b81c0b52b8b81c0b82b9381c0bc2b9381c0c02b9b81c0c32b9b81c0c72b9b81c0cc2b9b81c0d02b9b81c0d52b9b81c0db2b939c6e4f01b8cc662f22b84c260f173381c0d54b7c9e4f0381bc5e2e0703356dd4aa549e4f0381b81c0c65b649a4d0381b81c0c14b5c964b0281381c0bc4b54964ae0702e0ed12492381c0b43b348e46e0702c0ec92291381c0ad3b1381c0aa2b0381c0a72aeb81c0a52adb81c0a22ac381c0a02aab81c09e2a9381c09c2a7b81c09a2a6381c0982a4b81c0962a3381c0942a1381c09329fb81c09129db81c08e29bb81c08c298b81c08a294b81c087291b81c0872) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b77_ok : Covered b77 := finish b77c0 (by decide)

def b78 : Box := ⟨224,240,352,384,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b78c0 : Segment b78 0 256 26973 :=
  Segment.checked (readColumns 256 0x9c381c0a529c381c0aa29bc2e16e0702b4e6b0a85381c0b1399ca634e0702d0e20e0702dca14e0702e8a0ae0702f4a04e0702fc9fce0703089f8e0703109f4e0703189f0e0703249ece07032c9e8e0703349e4e07033c9e0e070361b0d0377381c0d96cb48dd8e0703509d4e0703589d0e0703609cae07036c81448f15721856c8015f1ec58a781661d45a47216c1c05ba6e1701b45cae0701ac9d2e0701a89d8e0701a49dce0701a09e2e0701a09e8e07019c9ece07019c9f2e07019c9f6e0701a09fce0701a0a00e0701a4a06e0701a4a0ae0701a8a10e0701aca14e0701b0a1ae0701b8a20e0701c0a24e0701c8a26e0701d4a28e0701dca2ce0701e8a2ee0701f0a30e0701fca34e070208a36e070214a3ce070220a44e070230a4d0381b81c08f3954160ae07024ce5b0683381c096397c1e0ee070268e630884381c09e39942612e07028ce692994c7e3f0a853d5eae07029da6d2b95c82410a80381c0ac59c48a450d7db81c0b149dc964b107b381c0b749ec45e4e0702f4e7f1077381c0c53a0c35d2e070334e870971381c0dc3a241068afe1a33dc68ced1a3b9068ee070378a90e070364a90e070354a90e070348a90e070338a90e07032ca90e070320a8ee070314a8ce070308a8ce070300a8ae0702f4a88e0702eca86e0702e4a82e0702dca80e0702d4a7ee0702cca7ce0702c4a78e0702bca76e0702b8a72e0702b0a6ee0702aca6ae0702a8a66e0702a4a62e0702a0a5ce07029ca58e07029ca52e070298a4ce070298a48e070298a42e070298a3ce070298a36e070298a30e070298a2ae070298a24e070298a1ce07029ca16e07029ca0ee0702a0a08e0702a0a00e0702a49fae0702a89f2e0702a89e8e0702ac9e0e0702b09d6e07031d8ead372381c0da6d351a8c8642bd5bab116dad05cce0702dc9d4e0702ec9dae0702fc9dee07030c9e0e07031c9e2e07032c9e2e07033c9e0e0703509dce0703688000000000000000000000000000000000000000001dce0703609ece0703549fae070348a06e07033ca12e070330a1ce070324a28e070314a32e070304a3ce0702eca46e07030180b058281250e0702f57a9a396381c0bc5e25ce62e0702ed769539ab81c0ba5d250e74e070250a7ce070250a84e070250a8ce070250a94e070250a9ae070250aa2e070250aa8e070254aaee070254ab4e070258abae07025cac0e070264ac4e070268ac8e070270acee070278ad2e070280ad4e070284ad8e070290adce070298adee0702a0ae2e0702acae4e0702b4ae6e0702c0ae8e0702d0aeae0702dcaece0702e8aece0702f8aeee070308aeee070314aeee070324aeee070338aeee070348aeee07035caece070378aecea1bb3cc6eaf61ba4d268f573381c0d54b9cd268f576b81c0cc4b8ca25104823c9e4e0703196e1289441208e0703012dd2793c0e06e0702ed2db269340e06e0702dd2d72592b81c0b33b4c9248e0702c0ecf2391b81c0ad3b2c8a44e0702a8ec72190b81c0a73b048240e070290ebd1f8fb81c0a23adb81c0a02ac381c09e2aab81c09c2a9381c09a2a7381c0982a5b81c0962a3b81c0952a1b81c09329fb81c09129d381c08e29b381c08c297381c089293381c087290381c0872) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b78_ok : Covered b78 := finish b78c0 (by decide)

def b79 : Box := ⟨224,240,256,288,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b79c0 : Segment b79 0 256 26286 :=
  Segment.checked (readColumns 256 0x210e0702dca0ee0702e0a0ae0702e4a08e0702e8a06e0702eca04e0702f0a02e0702f4a00e0702f8a00e0702fc9fee0703009fee070309148337f381c0c34b1e0dfce070311387337eb81c0c6511b8df8e0703214c6b37db81c0c95599cdf2e0703315c89449911f0e070339648a451851eae0703456a8a4517d1e6e07034d708a451711dee070359765a375381c0da5f160d865616415059e5316c1485c051173381c050275381c04f277381c04e279381c04e27ab81c04e27cb81c04d27e381c04d27fb81c04d281b81c04e283381c04e284b81c04f286381c04f287b81c050288b81c05128a381c05228bb81c05328cb81c05528e381c05628f381c058290b81c059291b81c05b293381c05d294381c060294b81c062295b81c065296381c068296b81c06b297b81c06e298381c071299381c07529a381c07829b381c07c29c43218e0701fce750d86b81c08339dc361ae07021ce790e87381c08c39e43a1ce070244e7930984964b0e87381c09659e4c2612592c3a1ce07026d6792592c3a1cf77bb81c0a159e4964b0f80b81c0a749e459f6e0702b4e79197bb81c0b339e465e4e0702ece7b1777381c0c339ec51d4e070330e7d1071b81c0dc39f43067d0619ec00678f919e3c4676eb19d398674e219cb8066ee070374a6ce07036ca6ae070364a68e07035ca64e070358a62e070350a60e07034ca5ce070348a58e070344a56e070340a52e070340a4ee07033ca4ae07033ca46e07033ca42e070338a3ee070338a3ae07033ca34e07033ca2ee070340a2ae070344a24e070348a1ce07034ca16e070350a10e070358a0ae07035ca04e0703649fce07036c9f6e0703749eee0179b885dce610000000000000000000000000000006db2c5c0c5171b81c0c1272b81c0bd273b81c0b9274b81c0b5275b81c0b2276381c0af276b81c0ac276b81c0aa276b81c0a7277381c0a5277381c0a3276b81c0a1276b81c09f276b81c09d276381c09b275b81c09a275381c098274b81c096274381c095273b81c093272b81c092271b81c0912702405bc8f16d2385ac8e167a345908c16022c5748b15a2285608a178b81c0d75622cdf6e07034d528c382381c0cf53a30e16e07032d508c388b81c0c656230e30e0702fd6aa05022d23ce0702d56aa0502552a8a591b81c0b55aa8140954aa29652e0702d56a89397381c0b45a220e66e0702d1688839bb81c0b45a220e78e0702d1688839fb81c0b55aa28e86e07022ca8ee070234a94e07023ca9ce070240aa2e070248aa8e07024caaee070254ab2e070258ab8e07025cabee070264ac2e07026cac6e070274acae070280acee070288ad0e070294ad4e07029cad6e0702a8ad8e0702b4adae0702c0adce0702ccadce0702d8adee0702e4adee0702f0ae0e0702fcae0e070308ae0e070318ae0e070324adee070334adee070340adce070350adce070360adae070374ad8e31b5bac6d4f31b43ec6cd011b2419cce07035cec50b75381c0d13afc3ddae070330ebb1278381c0c93ad4e2711679381c0c74ab4e2711a7ab81c0c44a9479eee07030ce9d237cb81c0c13a4ca5f6e070300e83327e381c0bf37f381c0bf27fb81c0be280b81c0be281381c0bd281b81c0bd282381c0bc282b81c0bc283381c0bb283b81c0bb284381c0ba284b81c0b9284b81c0b8285381c0b6285b81c0b6285b81c0b5285381c0b6284b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b79_ok : Covered b79 := finish b79c0 (by decide)

def b80 : Box := ⟨224,232,256,288,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b80c0 : Segment b80 0 256 27350 :=
  Segment.checked (readColumns 256 0x218e0702cca16e0702d0a14e0702d0a12e0702d4a10e0702d8a0ee0702dca0ce0702e0a0ce0702e4a0ae0702e90e7e382b81c0bb491d0e08e0702f1326e382381c0be4f1a8e06e0702fd4666381381c0c15398ce02e07030d56854297d1fee0703155e5d37f381c0c8592190c5a47e381c0cb5aa1d0e5847cb81c0ce5c21d0e5547b381c0d15d94cde2e0703557c51376381c0d96113cd904e1681305b24b1701285cae0701249d2e0701209dae0701209e2e07011c9eae07011c9f0e07011c9f8e07011c9fee07011ca04e07011ca0ae07011ca10e070120a16e070120a1ce070124a22e070128a28e07012ca2ce070130a32e070138a36e07013ca3ce070144a40e070148a46e070150a4ae070158a4ee070164a52e07016ca54e070178a58e070184a5ae07018ca5ee070198a60e0701a8a64e0701b4a66e0701c0a6b0a85381c07439b42e16e0701e0e710c86381c07c39c43218e070200e733399cb65b229143218e070211a732d96c8a450c86381c08959c4b65b229143218e070239671229143218e07024d271229145e2f0c86381c09859c47a0ae070278e712080381c0a439c485f6e0702a8e731f7c381c0b139cc75e8e0702e4e751978381c0c139dc51d6e07032ce790e71b81c0db39e41c6790119dbe8676f419d3b8674ea19cb9c670e419bb8866ce019ab81c0de29a381c0dc299b81c0db298b81c0d9298381c0d8297381c0d7296b81c0d6295b81c0d5295381c0d5294381c0d4293381c0d4292381c0d3291b81c0d3290b81c0d328fb81c0d328e381c0d328d381c0d328bb81c0d428ab81c0d4289381c0d5287b81c0d6286381c0d7284b81c0d8283381c0d9281b81c0da280381c0dc27eb81c0dd27d381c0de27bb805e8e217839440000000000000000000000000001b6cb16f3185c0c2171b81c0be272381c0bb273381c0b7273b81c0b4274381c0b1274b81c0af274b81c0ac275381c0aa275381c0a8275381c0a6275381c0a3275381c0a1274b81c0a0274b81c09e274381c09c273b81c09a273381c099272b81c097272381c096271b81c09527024c5c09216ea445b69116c2405a88f167a385928e1612345768d15aa345e0e0703615c8d37db81c0d254a38e08e0703394a8f386381c0ca51240e26e070319429138cb81c0c251240e3ee0702ed4e90392b81c0b85c291488f495381c0b75ba8944984c235660e0702d96ca150a5d2e8c59ab81c0b65b230e72e0702d96c8b39f381c0b65b22ce84e0702d96c8b3a3381c0b65b22ce94e0702d96c8c3a6b81c08e2a8381c0902aa381c0912abb81c0922ad381c0942aeb81c0952afb81c0972b1381c0992b2381c09a2b3b81c09d2b4b81c09f2b5381c0a12b6381c0a42b7381c0a62b7b81c0a92b8381c0ac2b8b81c0af2b9381c0b12b9b81c0b42ba381c0b72ba381c0ba2bab81c0be2bab81c0c12bab81c0c42bab81c0c72bab81c0cb2bab81c0ce2ba381c0d22ba381c0d62b9b81c0da2b9381c0de2b8b8c6e0ea1b73c86dafa1b5c09cce07035ced30875381c0cf3b3435dce070328ec91278b81c0c73b0c59e8e070310ebd1a7bb81c0c13adc79f2e0702fceaf227e381c0bd3a9ca1fce0702f0e9b2e80381c0bb3a24e204e0702e8e06e0702e4a0ae0702e0a0ce0702e0a0ee0702e0a10e0702dca12e0702dca14e0702d8a16e0702d8a18e0702d4a1ae07032994b4386b81c0b4287381c0b3287381c0b2287b81c0b1287b81c0b1287381c0b2287381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b80_ok : Covered b80 := finish b80c0 (by decide)

def b81 : Box := ⟨232,240,256,288,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b81c0 : Segment b81 0 256 27305 :=
  Segment.checked (readColumns 256 0x21ae0702cca18e0702cca16e0702d0a14e0702d4a10e0702d4a0ee0702d8a0ee0702dca0ce0702e0a0ae0702e8a0ae0702eca08e0702f1147b381b81c0bd499cce06e0702fd346d381381c0c14f9a4e02e070309488542995200e0703115085429891fce07031d58864317d1fae0703255e86431711f6e0703316486431691f0e07033d6a5737ab81c0d25c954de0e0703557a53375381c0da61144d904f1681385b24d17012c5cae07012c9d2e0701289dae0701249e2e0701249e8e0701209f0e0701209f6e0701209fce070120a02e070120a0ae070120a10e070124a16e070124a1ce070128a20e07012ca26e070130a2ce070134a30e07013ca36e070140a3ae070148a40e07014ca44e070154a48e07015ca4ee070168a50e070170a54e07017ca56e070188a5ae070190a5ce07019ca60e0701aca62e0701b8a66e0701c4a690a85381c07539b42e16e0701e4e6f0b85b81c07d39bc2e16e070204e710c86381c08539ccb65b229143218e0702296712d96c8a450c86381c08f59c48a450c86381c09449c48a45178bc3218e0702656711d82381c09f39c47dfee070294e711f7db81c0ac39cc79eee0702cce731b79b81c0ba39d45ddee07030ce771275381c0cd39e4306790619dbfc676f819d3c8674ec19cba0672e519c38866ee019b381c0de29ab81c0dc29a381c0db299381c0d9298b81c0d8298381c0d7297381c0d6296b81c0d5295b81c0d4295381c0d3294381c0d2293381c0d2292b81c0d1291b81c0d1290b81c0d128fb81c0d128eb81c0d128d381c0d128bb81c0d228ab81c0d2289381c0d3287b81c0d4286381c0d5285381c0d6283b81c0d7282381c0d8280b81c0d927f381c0da27db81c0dc27c381c0dd27ab805e4e117738c40000000000000000000000000001b2c916eb105bec01702f05c6e0702e09c8e0702d49cae0702c89cce0702bc9cee0702b49cee0702a89cee0702a09d0e0702989d0e0702909cee0702889cee0702809cee0702789cce0702709cce07026c9cae0702649c8e0702609c6e0702589c0951702505bc9316e2485b29116b2405a48f166a3c58c8e15fa345728d159a345e4e070359588e37eb81c0d25323ce0ae0703394490386b81c0ca4fa44e28e0703193c9238d381c0c14fa48e40e0702ed4891393381c0b85c291488f495b81c0b75ba8d46994ca39660e0702dd6ea251261308d59ab81c0b65b230e74e0702d96c8b39fb81c0b55aa28e86e0702d56a8a3a3b81c0b65b22ce96e0702d96c8c3a7381c08e2a9381c08f2aab81c0912ac381c0922adb81c0932af381c0952b0381c0962b1b81c0982b2b81c09a2b4381c09c2b5381c09e2b6381c0a12b6b81c0a32b7b81c0a62b8381c0a82b9381c0ab2b9b81c0ae2ba381c0b12ba381c0b42bab81c0b72bb381c0ba2bb381c0bd2bb381c0c02bb381c0c32bb381c0c72bb381c0ca2bb381c0ce2bb381c0d12bab81c0d52ba381c0d92b9b81c0de2b938c6e2ea1b83cc6defb1b6c09cee070354ed70775b81c0ce3b4c31dee070324ecd1079381c0c63b244deae07030cec3177c381c0c03af4f2791a7d381c0be4ad4f2791e7eb81c0bc4ab4f279237fb81c0bb4a94f67b2880b81c0ba4a64ba04e0702e4e853982381c0b8382b81c0b8283b81c0b7284381c0b7284b81c0b6285381c0b6285b81c0b6286381c0b5286381c0b5286b81c0b4287381c0b4287381c0b3287b81c0b2287b81c0b1287b81c0b1287381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b81_ok : Covered b81 := finish b81c0 (by decide)

def b82 : Box := ⟨224,232,288,320,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b82c0 : Segment b82 0 256 28348 :=
  Segment.checked (readColumns 256 0x214e0702e0a12e0702e0a10e0702e4a0ce0702e8a0ae0702eca08e0702f0a04e0702f4a00e0702f89fee0702fc9fae0703049f8e0703089f6e07030c9f4e0703149f2e07031d2a7c37cb81c0c84e9d4df0e070329467037bb81c0cc541b0deae0703395869379b81c0d158998de2e07034d6a63377381c0d65d180dd4e0703697e5e36317059c5a16b1605ba57171381c055273381c054275381c053277381c053278b81c05227ab81c05227c381c05127db81c05127f381c051280b81c051282381c051283b81c052285381c052286b81c053287b81c054289381c05428ab81c05628c381c05728d381c05828eb81c05a290381c05b291381c05d292b81c05f293b81c062294b81c064295b81c067296b81c069297b81c06c298b81c06f299b81c07229ab81c07629bb81c07929cc3218e0701f4e770d86b81c08039e43a1ce070210e7b0e87381c08839f43e1ee070234e7f3399c9e4f0f87b81c0915a04d269289444220e0702596852994c4622e07026d2872a9544622e0702812892b95c4a24f97cb81c0a55a2c9e4f0a7fb81c0ab4a2c39f2e0702c8e8d0e7a381c0b93a3435dee070304e8d0975b81c0cb3a3411c6e07036ce8cfe1a33dc68cef1a33a068ae31a2b80688e070370a86e070364a86e070358a84e070350a82e070348a80e07033ca7ee070334a7ce070330a78e070328a76e070320a74e07031ca70e070314a6ee070310a6ae07030ca68e070308a64e070304a60e070300a5ee0702fca5ae0702fca56e0702f8a50e0702f8a4ce0702f8a46e0702f8a42e0702f8a3ce0702f8a36e0702f8a32e0702fca2ce0702fca26e070300a20e070304a1ce070304a16e070308a10e07030ca0ae070314a04e0703189fee07031c9f8e0703249f2e07032c9ece0703309e6e0703389e0e0703409dae0703489d2e07034c9cce07036db6d537138040000000000000000000000000001aac116caec5b8b716f2cc5beb01702b45c0aa17029c5c4e0702949c4e07028c9c0a01702785c09c16fa6c5bc9916e2605b49616c2545aa941682485969116224057a8f15ba385dee070361628f37cb81c0d35623ce02e07033d528f384b81c0cb5423ce1ee07031d528e38ab81c0c158a7d3e8d48db81c0b65b285428c490b81c0b65b28542964b22d64ce0702d56aa0502552a8a595b81c0b55aa24e60e0702d1688839ab81c0b45a21ce74e0702d1688739f381c0b45a21ce84e0702d168873a3381c0882a5381c0892a7381c08a2a8b81c08b2aab81c08c2ac381c08e2ad381c08f2aeb81c0912b0381c0922b1381c0942b2381c0962b3b81c0992b4381c09b2b5381c09d2b6381c0a02b6b81c0a32b7b81c0a52b8381c0a82b8b81c0ab2b9381c0ae2b9b81c0b12ba381c0b42ba381c0b72bab81c0ba2bab81c0be2bab81c0c12bab81c0c52bab81c0c82bab81c0cc2bab81c0d02ba381c0d42ba381c0d82b9b81c0dd2b938c6e2ec1b83d46dcfb72b81c0d73b6c01d4e070338ed70277b81c0c93b4cda6d0379b81c0c44b3cda6d057bb81c0c04b2cd66b067db81c0bd4b1cd66b0880381c0ba4b04d2691e8f44e270e874260ae0702e1ebb1e8f43a1d0a8541a0cff7fb81c0b67adc763b0d86bf9fce0702d16b1359ac8e471286b81c0b25aa4d66b269345e1ae0702c56a1369b4a6531d86b81c0b05a648e1ae0702c0e8d389c4c6632a87381c0af587381c0af287381c0af286b81c0af286b81c0b0286b81c0b0286b81c0b1286b81c0b1286381c0b2286381c0b2286381c0b3285b81c0b4285381c0b5284b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b82_ok : Covered b82 := finish b82c0 (by decide)

def b83 : Box := ⟨232,240,288,320,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b83c0 : Segment b83 0 256 28338 :=
  Segment.checked (readColumns 256 0x216e0702dca14e0702e0a12e0702e4a10e0702e8a0ee0702eca0ae0702eca08e0702f0a04e0702f8a02e0702fc9fee0703009fae0703049f8e0703089f6e0703109f4e0703149f2e07031c9f0e0703252c7a37bb81c0cb4f1d0dece070335486f37a381c0cf549b0de6e0703455c68378381c0d459994ddae07035d7262374381c0da5f980d8c5e1671705aa5a16e1645c057173381c056274b81c055276b81c054278381c05427a381c05327bb81c05327d381c05227eb81c052280381c052281b81c053283381c053284b81c053286381c054287b81c055288b81c05628a381c05728bb81c05828d381c05928e381c05b28fb81c05c291381c05e292381c060293381c063294381c065295381c068296381c06b297381c06d298381c070299381c07429a381c07729b381c07a29c43218e0701f8e750d86b81c08239dc361ae070214e790e87381c08939ec3a1ce070238e7d329949a4d0f87b81c09259fcce672793c3e1ee07025d681289444220e070271283289444220e0702852852994c4622f87c381c0a75a1c9e4f0b7f381c0ad4a2439f0e0702cce8b0e79b81c0bb3a2c31dce07030ce8d0874b81c0ce3a340c68cfd1a33d468aed1a2b9868ae11a2381c0de2a2381c0db2a1b81c0d82a1381c0d52a0b81c0d32a0381c0d029fb81c0ce29f381c0cc29eb81c0ca29e381c0c929db81c0c729d381c0c629c381c0c429bb81c0c329ab81c0c229a381c0c0299381c0bf298381c0bf297381c0be296381c0bd295381c0bc294381c0bc292b81c0bc291b81c0bc290381c0bc28f381c0bc28db81c0bc28cb81c0bd28b381c0bd289b81c0be288381c0bf286b81c0bf285b81c0c0284381c0c1282b81c0c3281381c0c427fb81c0c527e381c0c727cb81c0c827b381c0ca279b81c0cc278381c0cd276381c0cf274b81c0d1273381c0d96cb48dbcd6100000000000000000000000000000693005acba16cad85b6b216eabc5bcac16f2a45bea616fa905bea216fa805bc9d16ea705b89a16d2605b09716b2585a49416724c58e92160a445769015aa3c5e2e07035d5c9037db81c0d255240e06e07033d4e91385381c0cb52a40e20e0703194e9038b381c0c056a3ce38e0702dd6ea251235244e0702d96ca150a5d2e8c593b81c0b55aa8140954aa29658e0702d56a89398b81c0b45a220e6ce0702d1688739d381c0b45a21ce7ee0702d168873a1b81c0b45a21ce8ee070220a96e070224a9ce070228aa4e07022caaae070230ab0e070238ab6e07023cabce070244ac2e070248ac6e070250acae070258acee070260ad2e07026cad6e070274adae070280adce070288ae0e070294ae2e0702a0ae4e0702acae6e0702b4ae8e0702c4aeae0702d0aeae0702dcaece0702e8aece0702f4aeee070304aeee070310aeee070320aece070330aece07033caece070350aeae070360ae8e070374ae6e31b9bb46e2f61b83edcee070354edcfe75b81c0cd3b6cda6d0078381c0c74b5cda6d017ab81c0c34b4cd66b1b8dc3a1d0783c1209027d381c0bf8b3d168b2391c4a250984c0602e0702f1ec92291446230180b81c0b95b148643108840200e0702dd6c150a8502812090442210080381c0b47aec7a3cff7fb81c0b34ad4763afe7f381c0b14abc6e36fd7eb81c0b04a9cda6d198cbf1f8e0702bd69f3399c5e2ee0702b9295369b48a26e0702b92872c89381c0ae388b81c0ae288381c0ae288381c0ae287b81c0af287b81c0af287381c0b0287381c0b1286b81c0b1286b81c0b2285b81c0b3285381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b83_ok : Covered b83 := finish b83c0 (by decide)

def b84 : Box := ⟨224,232,288,320,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b84c0 : Segment b84 0 256 27049 :=
  Segment.checked (readColumns 256 0x86b81c0b4286381c0b5285b81c0b6285381c0b7284381c0b8283b81c0b9282b81c0ba281b81c0bb281381c0bd280381c0be27fb81c0c027f381c0c127eb81c0c327db81c0c5489d4df4e07031d306f37cb81c0c94f1a8df0e07032d486637b381c0cd5418cde8e0703415a60379381c0d259174ddee0703556e5b375381c0d95e960d88561661505a65316d9445c050172b81c04f274381c04e276381c04e278381c04d279b81c04c27b381c04c27cb81c04c27e381c04c27fb81c04c281381c04c282b81c04d284381c04d285b81c04e286b81c04f288381c050289b81c05128ab81c05228c381c05428d381c05528e381c05728fb81c059290b81c05b291b81c05d292b81c060293381c063293b81c066294b81c069295381c06c296381c06f296b81c072297b81c076298c2210e0701e4e670984b81c07d399c2612e070204e690a85381c08539acbe5f2a9547e3f0a85381c08a69b4ae57209042e16e07023966f2190c2e16e07024d273229143218e0702612751a83381c09e39e47202e07028ce7d1b7e381c0a939fc69f0e0702c0e7f187a381c0b83a0451e0e070300e831075b81c0ca3a0c29c6e07036ce85041a0bf8682f61a0bbc682e91a0b94680e21a038067ee070370a7ce070368a7ae070360a78e070354a76e07034ca74e070348a72e070340a70e070338a6ee070334a6ce070330a68e070328a66e070324a62e070320a60e07031ca5ce070318a58e070314a56e070314a52e070310a4ce070310a48e070310a44e07030ca3ee07030ca3ae070310a34e070310a30e070310a2ae070314a24e070314a20e070318a1ae070318a14e07031ca0ee070320a08e070324a04e0703289fee07032c9f8e0703309f2e0703389ece07033c9e6e0703449e0e0703489dae0703509d4e0703549cce07036db6d637138040000000000000000000000000000000019cbc168adc5a6b316a2c05aaad16aaa85aaa816aa985a8a4169a885a4a116827c59a9e164a745889c15f27056e9b158a685549c177b81c0d827d381c0d3281b81c0cf285381c0cb288b81c0c828bb81c0c428eb81c0bf291b81c0b9294b81c0be5f2b55aa552a85429c697381c0bb5daa1509f4fa693495699b81c0b95ca48e70e0702e1709039e381c0b75ba38e82e0702dd6e8d3a2b81c0b75ba34e92e0702dd6e8d3a6b81c08e2a8b81c08e2aab81c08f2ac381c0902adb81c0912af381c0932b0b81c0942b1b81c0962b3381c0972b4381c0992b5381c09b2b6381c09e2b7381c0a02b8381c0a22b9381c0a52b9b81c0a72ba381c0aa2bab81c0ad2bb381c0b02bbb81c0b32bc381c0b62bcb81c0b92bcb81c0bc2bcb81c0c02bd381c0c32bd381c0c72bcb81c0ca2bcb81c0ce2bcb81c0d22bc381c0d62bc381c0da2bbb806ece61babbc6e8f71b93f9cce070358ee30375b81c0ce3b7c1ddee070320edb0979b81c0c33b5cee770b7bb81c0bf4b4cee770d7d381c0bc4b34ee77107f381c0b94b24ee771280b81c0b74b0cee771582381c0b54af532993b9dc660ce0702cd6b51d84381c0b13abc8614e0702c0ea72685b81c0af3a74b218e0702bce8d3586b81c0ae387381c0ae287381c0ae287b81c0ae287b81c0ae287b81c0ae287b81c0ae288381c0af288381c0af288381c0af287b81c0b0287381c0b0287381c0b1286b81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b84_ok : Covered b84 := finish b84c0 (by decide)

def b85 : Box := ⟨232,240,288,320,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b85c0 : Segment b85 0 256 26999 :=
  Segment.checked (readColumns 256 0x21ce0702cca1ae0702d0a18e0702d4a16e0702d8a14e0702dca10e0702e0a0ee0702e4a0ae0702eca06e0702f0a04e0702f4a00e0702fc9feef77b81c0c037eb81c0c227e381c0c327db81c0c543200df4e07031d267437cb81c0c94d1b8deee07032d406a37b381c0ce53198de8e0703415663378b81c0d358180ddce0703596c5d374b81c0da5e168d88581661585a65516d14c5be52172381c051274381c050275b81c04f277b81c04e279381c04e27ab81c04e27cb81c04d27e381c04d27fb81c04d280b81c04e282381c04e283b81c04f285381c04f286b81c050287b81c051289381c05228a381c05328bb81c05528cb81c05628e381c05828f381c05a290381c05c291381c05f292381c061292b81c064293381c067294381c06a294b81c06d295b81c070296381c07329741e0ee0701dce610884381c07b398c2210e0701f8e650984b81c082399cc2612d96ca2511e8f42612e07021de672d96ca2511e8f42612e07022da692994c7e3f0a85381c09059acaa551f8fc2a14e07025166f249244a18e0702692731c82b81c09f39d47200e070294e791b7db81c0ab39f465eee0702c8e7f1779b81c0b93a044ddee070308e810f75381c0cd3a0c24683031a0bf0682f41a03b4680e81a0390680e019fb81c0de29f381c0db29f381c0d929eb81c0d629e381c0d429db81c0d229d381c0d129cb81c0cf29c381c0cd29bb81c0cc29ab81c0ca29a381c0c9299381c0c8298b81c0c7297b81c0c6297381c0c5296381c0c4295381c0c3294381c0c3293381c0c2292381c0c2290b81c0c228fb81c0c228e381c0c228d381c0c228bb81c0c228ab81c0c3289381c0c3287b81c0c4286b81c0c4285381c0c5283b81c0c6282381c0c7280b81c0c827f381c0c927e381c0ca27cb81c0cc27b381c0cd279b81c0cf278381c0d0276381c0d2274b81c0d3273381c0da6d350dbad810000000000000000000000000000000000652f059cb71682cc5a2af1692b05a4aa16929c5a2a516829059ea2166284592a0162a7c5809e15d2745669d15727441e4e0703589f8e070348a08e070338a16e07032ca24e07031ca30e07030ca3ce0702fca48e0702e8a52e07030582b158a8525ee0702f1789739a381c0ba5d24ce72e0702e1709039eb81c0b75ba38e84e0702dd6e8d3a3381c0b75ba34e94e0702dd6e8d3a7381c08e2a9381c08f2aab81c0902acb81c0902ae381c0912afb81c0922b1381c0942b2381c0952b3b81c0972b4b81c0992b5b81c09b2b6b81c09d2b7b81c09f2b8b81c0a22b9b81c0a42ba381c0a72bab81c0aa2bb381c0ad2bbb81c0b02bc381c0b32bcb81c0b62bd381c0b92bd381c0bc2bdb81c0bf2bdb81c0c32bdb81c0c62bdb81c0ca2bdb81c0ce2bd381c0d12bd381c0d62bcb81c0da2bc3806f0e61bbbc06eaf81ba3f9cee070350ee50276381c0cc3b8c15e0e07031cedf3b9dc1de8e0703092db3b9dc25f0e0702f92d53a9d429f8e0702ed2d13a9d43200e0702e12cd3a9d43e08e0702d92c73a9d4964b1b8dc5a2d1184381c0b47b04ea752793c763b1485381c0b26aecea752994c82411886b81c0b06ad4ee772b95c8e471c87381c0af6ab4ee772e974861ee0702b96a52788381c0ae3a64ba20e0702b4e833a88b81c0ad388b81c0ad288b81c0ad288b81c0ad288b81c0ad288b81c0ad288b81c0ae288b81c0ae288381c0ae288381c0af287b81c0b0287381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b85_ok : Covered b85 := finish b85c0 (by decide)

def b86 : Box := ⟨224,232,256,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b86c0 : Segment b86 0 256 28264 :=
  Segment.checked (readColumns 256 0x228e0702a8a24e0702aca22e0702b0a1ee0702b4a1ce0702b8a1ae0702bca18e0702c10c7a385b81c0b2479c8e14e0702cd2a6c384b81c0b44d1a0e10e0702d93e65383b81c0b851984e0ce0702e94e5e382b81c0bc5520d065b482381c0bf57164e04e070309628442159200e0703156684421511fce0703216c84421451f6e07033170844213d1f0e07033d744d379b81c0d35f12cddae070361844a3641205a04716c1185be45172381c044274b81c043276b81c043278381c04227a381c04227c381c04227db81c04227f381c042280b81c042282b81c043284381c043285b81c044287381c044288381c045289b81c04728b381c04828c381c04928db81c04b28eb81c04c290381c04e291381c050292381c052293b81c054294381c057295381c05a295b81c05c296381c05f297381c062297b81c065298381c069299381c06c299b81c07029a381c07429ab81c07829b4c2612b95c82410b85b81c07c69b4ae57209042e16e07020166d2b95c82410b85b81c08559bc86430b85b81c08a49bc86430b85b81c08f49bc7a1ee070250e6f2184381c09a39c48a06e070280e73217f381c0a739d479f4e0702b8e751b7b381c0b539dc5de4e0702f8e791276381c0c839ec31c6e070368e7b0619ec00678fa19e3d4676f119dbb4674ea19cb9c670e519bb8c66ce119a380666e070378a64e070374a60e070370a5ee07036ca5ae070368a58e070364a54e070360a50e070360a4ee07035ca4ae07035ca46e07035ca42e07035ca3ee07035ca3ae07035ca34e07035ca2ee07035ca2ae070360a24e070364a1ee070364a18e070368a12e07036ca0ce070370a06e070374a00e0703789fae017d3845eee3179b945dee71000000000000000000000000000006a3345b2c616e3085bcbe1702e85c4e0702d89c6e0702cc9c8e0702c09c8e0702b89cae0702ac9cae0702a49cae07029c9cae0702949cae07028c9cae0702849c8e07027c9c8e0702749c6e07026c9c4e0702649c0981702585be9516ea4c5b89216ca445ae9016a23c5a28f166a385908d1612345788c15b2305e4e07035d608d37f381c0d155238e0ee0703314c8f387b81c0c851240e2ce070311409138eb81c0bf4fa44e46e0702e94291394b81c0ac54244e5ce0702e170a452241266e0702e170a452269348f59c381c0b75ba8d46994ca3967ae0702dd6ea351a65328e5a0b81c08e2a3381c08e2a5381c08e2a6b81c08f2a8b81c0902aa381c0912ac381c0932adb81c0942af381c0952b0381c0972b1b81c0982b3381c09a2b4381c09b2b5b81c09d2b6b81c0a02b7381c0a22b8381c0a52b9381c0a72b9b81c0aa2ba381c0ac2bb381c0af2bbb81c0b22bbb81c0b52bc381c0b82bcb81c0bb2bcb81c0be2bcb81c0c22bd381c0c52bd381c0c82bcb81c0cc2bcb81c0cf2bcb81c0d32bc381c0d72bc381c0db2bbb806ece41babac6e6f21b93e46e10173381c0d63b741dd8e070338ed90c78381c0c83b5445e8e070310ecf157bb81c0c13b2c65f4e0702f8ec51c7eb81c0bc3afc8200e0702e8eb72481381c0b83abca60ae0702dcea72e83b81c0b53a6cd212e0702d0e16e0702cca18e0702cca1ce0702c8a1ee0702c4a22e0702c0a24e0702c0a26e0702bca28e0702b8a2ae07031d8ead38b381c0ac28bb81c0aa28bb81c0a928c381c0a828c381c0a828bb81c0a928b381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b86_ok : Covered b86 := finish b86c0 (by decide)

def b87 : Box := ⟨224,232,256,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b87c0 : Segment b87 0 256 27370 :=
  Segment.checked (readColumns 256 0x8b381c0a928a381c0aa289381c0ab288b81c0ac287b81c0ad287381c0ae286b81c0af421e0e18e0702c11a70385b81c0b2499a8e14e0702cd3066384b81c0b54e188e10e0702dd425f383b81c0b952170e0ce0702f15059382381c0be55a050256481b81c0c1572050254480b81c0c458a05025147f381c0c859a05024f47db81c0cb5a934df0e07033d704b379b81c0d35e124ddae07036182473639185a04516b90c5bc42171b81c042274381c041276381c040278381c040279b81c04027bb81c03f27d381c03f27eb81c040280b81c040282381c040283b81c041285381c041286b81c042287b81c043289381c04428ab81c04628bb81c04728d381c04928e381c04a28f381c04c290b81c04e291b81c050292b81c052293381c055293b81c058294381c05a294b81c05d295381c061295b81c064296381c067296b81c06b29741e0ee0701b8e5ee0701c8a5ee0701d8a5f2a954964b1b8dc1e0ee0701e9a5d2994c92491a8d41e0ee0701fda572190c62310582b81c08358d381c088288381c08e285381c093283381c099281381c09f27f381c0a629949df4e0702b4e6b227b381c0b539bc71e4e0702f4e711776b81c0c839cc41c8e070368e750919d410672fe19cbe4670f519c3c466eee19b3ac66ae919a39c666e5199390662e219838465ce0196b80656e070378a54e070374a50e070370a4ce070370a4ae07036ca46e07036ca42e07036ca3ee070368a3ae070368a36e070368a30e07036ca2ce07036ca26e070370a20e070370a1ae070374a16e070378a10e070378a0ae01813805fee217e38c5f2e417ab985e2e810000000000000000000000000000000006b3105b2bf16daec5bab816f2d45bcb216fabc5bead1702ac5c0a81702985c0a416fa885bea016f27c5ba9d16ea6c5b89a16d2605b29716ba585aa95169a505a09316624c59092161a4457c9115c24056490179381c0d655248dfce0703454695384381c0cc288381c0c828bb81c0c428f381c0c0292381c0bc295381c0b7297b81c0af29ab81c0c0602c160a854291489f69d381c0bc5e2a954a150a71389769f381c0ba5d29d4e9e4f26532946a1b81c0ba5d29d4e9d4ea6130936a3b81c0932a5b81c0922a7b81c0932a9381c0942ab381c0952acb81c0962ae381c0972afb81c0982b1381c0992b2b81c09a2b4381c09c2b5381c09d2b6381c09f2b7b81c0a12b8381c0a42b9381c0a62ba381c0a82bab81c0ab2bb381c0ae2bc381c0b02bcb81c0b32bcb81c0b62bd381c0b92bdb81c0bc2bdb81c0bf2bdb81c0c32be381c0c62be381c0c92be381c0cd2bdb81c0d02bdb81c0d42bd381c0d82bd381c0dc2bcb806f0e61bbbb06ecf31ba3ec6e50273381c0d53b8425d8e070334edd0e78381c0c83b644de8e070310ed5177bb81c0c03b3c6df6e0702f4ec91f7f381c0bb3b0c8e02e0702e4ebb2781b81c0b73accb20ce0702d8ea93184381c0b43a74e214e0702cce18e0702c8a1ae0702c4a1ee0702c4a22e0702c0a24e0702bca26e0702b8a28e0702b4a2ae0702b0a2ce0703198cab38bb81c0aa28c381c0a928cb81c0a728cb81c0a728cb81c0a728cb81c0a828c381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b87_ok : Covered b87 := finish b87c0 (by decide)

def b88 : Box := ⟨232,240,256,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b88c0 : Segment b88 0 256 28214 :=
  Segment.checked (readColumns 256 0x8ab81c0aa28a381c0ab289381c0ac288be1f0e0702b4e1ee0702b8a1ce0702bca1ae0702c0a16e0702c4a14e0702cd0e79384b81c0b4481c4e12e0702d92a6c384381c0b74d1a0e0ee0702e53e64383381c0bb51984e08e0702f94c5e381b81c0c05520d065b480b81c0c356a0d065847fb81c0c65820d065647eb81c0c95914cdf4e0703356a5137bb81c0d05c93cde4e0703517a4d375b81c0d96112cd924a1689205b04716f9185c8e0701149d0e0701149d8e0701109e0e0701109e6e07010c9eee07010c9f4e07010c9fce07010ca02e07010ca08e070110a0ee070110a14e070114a1ae070118a20e07011ca24e070120a2ae070124a30e070128a34e070130a3ae070134a3ee07013ca42e070144a48e07014ca4ce070154a50e070160a52e07016ca54e070174a58e070180a5ae07018ca5ce07019ca60e0701a8a62e0701b4a66e0701c4a68e0701d4a68e0701e4a6b2f97caa551f8fc2a14e0701f5a6d2b95c82410b85b81c08159bcb2592190c2e16e07021966f2190c2e16e07022d26f2190c2e16e07024126f1d87b81c09539bc820ee07026ce712081381c0a139cc7dfce0702a0e751d7cb81c0af39d469eae0702dce771678b81c0c039e445d6e07032ce7b0a19ec10678fe19e3e4676f319dbbc674ec19d3a4672e619c39066ee219ab80668e070378a66e070374a64e070370a60e070368a5ee070364a5ae070360a58e070360a54e07035ca50e070358a4ee070358a4ae070354a46e070354a42e070354a3ee070354a3ae070354a34e070354a2ee070354a2ae070358a24e070358a1ee07035ca18e070360a14e070364a0ee070368a08e07036ca02e0703709fce0703749f6e0703789f0e017ab845e2e3176b98400000000000000000000000000001a4cb16c3105b6bf16eaec5beb71702d05c0b1171381c0ae271381c0ac271381c0aa271b81c0a7271b81c0a5271b81c0a3271381c0a1271381c09f271381c09d27026c5c09a16fa605bc9616ea545b89316d2485b09116aa405a48f167a3c5968e1632345808d15d2305688c17ab81c0d557234e00e070341508e384b81c0cb5223ce20e07031d409138bb81c0c34ea48e3ce0702fd3893392381c0b94ea4ce54e0702b94892397b81c0b95ca954a9149a381c0b85c291489a4d23d672e0702dd6ea351a65328e59f381c0b75ba8d46994ca51288e6a1b81c0b75ba8944984c24d268d6a3b81c08d2a5b81c08e2a7381c08e2a9381c0902aab81c0912acb81c0922ae381c0942afb81c0952b1381c0962b2381c0982b3b81c0992b4b81c09b2b6381c09d2b7381c09f2b8381c0a22b8b81c0a42b9b81c0a72ba381c0a92bb381c0ac2bbb81c0af2bc381c0b22bcb81c0b42bcb81c0b72bd381c0bb2bd381c0be2bdb81c0c12bdb81c0c42bdb81c0c82bdb81c0cb2bdb81c0cf2bd381c0d22bd381c0d62bcb81c0da2bc3806eee41bb3ac6eaf21ba3e86e50174381c0d43b841ddae070330edd0b78b81c0c73b643de8e07030ced5137c381c0c03b3c59f6e0702f4ec9197f381c0bb3b0cfa7d1c80b81c0b94af4fe7f2082381c0b74adcfe7f2483381c0b64abcfe7f2884381c0b54a94b614e0702d0e9b46a3502813386381c0b3586b81c0b2287b81c0b1288381c0b1288b81c0b0289381c0af28a381c0ae28a381c0ae28ab81c0ad28b381c0ac28bb81c0aa28c381c0a928c381c0a828c381c0a828bb81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b88_ok : Covered b88 := finish b88c0 (by decide)

def b89 : Box := ⟨232,240,256,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b89c0 : Segment b89 0 256 27332 :=
  Segment.checked (readColumns 256 0x22ee0702a0a2ce0702a4a28e0702a8a24e0702aca22e0702b0a1ee0702b4a1ce0702bca1ae0702c0a18e0702c50877385b81c0b3469bce14e0702d5266a384b81c0b64c198e10e0702e53862383381c0bb5017ce0ae0702f548804016d208e0703014e8040165204e07030d548040159200e0703195a5337eb81c0c958144df6e070331664f37bb81c0d05b934de4e070351764b375b81c0d960924d90471681185ae4516f1105c6e07010c9cee0701089d6e0701089dee0701049e6e0701049ece0701049f4e0701049fae070104a00e070104a06e070104a0ce070108a12e07010ca18e07010ca1ee070110a22e070114a28e07011ca2ce070120a32e070128a36e07012ca3ce070134a40e07013ca44e070144a48e07014ca4ae070158a4ee070164a50e070170a52e07017ca54e070188a54e070194a56e0701a0a58e0701b0a5ce0701bca5ce0701cca5ce0701dca5d2994c92491a8d41e0ee0701eda5b289448e47198cc1a0ce070201a592291466330683381c08458d381c089287b81c08f285381c094282b81c09a280b81c0a02984a9fae07029ce67247d381c0ae39ac81eae0702d8e6f1b78b81c0bf39c455d6e070328e730e19cc206730219cbf4670f719c3cc66ef019bbb066cea19aba0668e6199b90664e2198b8465ee0197381c0de296b81c0dd295b81c0dc294b81c0db294381c0db293381c0da292381c0da291b81c0d9290b81c0d928fb81c0d928eb81c0d828db81c0d828c381c0d928b381c0d9289b81c0d9288381c0da287381c0db285b81c0db284381c0dc282b81c0dd281381c0de27fb805f8e017cb845ece3179b905dee710000000000000000000000000000000066b2c5a8c216baf45b2b916d2d85b6b316e2c05baae16eaac5baa916ea9c5baa516ea8c5baa116e27c5b69d16da705b49a16c2605ae9716aa585a695168a5059c9316524c58c92160a445769115b24055e9117ab81c0d55424ce00e0703413e97384b81c0cb288b81c0c728c381c0c328fb81c0c0292b81c0bc295b81c0b7298381c0b029b381c0a229db81c0bc5e2a954a150a753a9869fb81c0bb5daa1509f4fa6934956a2381c0932a4381c0922a6381c0922a8381c0922aa381c0932abb81c0942ad381c0952af381c0962b0b81c0972b1b81c0982b3381c09a2b4b81c09b2b5b81c09c2b7381c09e2b8381c0a12b9381c0a32b9b81c0a52bab81c0a82bb381c0aa2bc381c0ad2bcb81c0b02bd381c0b22bdb81c0b52bdb81c0b82be381c0bb2beb81c0bf2beb81c0c22beb81c0c52beb81c0c82beb81c0cc2beb81c0d02be381c0d32be381c0d72bdb81c0db2bd3806f4e51bc3b06eef31bb3ec6e90274381c0d33b9421dae070330ee10d78b81c0c73b7445eae07030ced9157c381c0bf3b4c65f8e0702f0ecd1c7fb81c0ba3b1c8202e0702e0ec12382381c0b63aed0a852783b81c0b54acd0a852b84b81c0b44aa50a853085b81c0b34a750a853786b81c0b2487381c0b1288381c0b0288b81c0af289b81c0ae28a381c0ae28ab81c0ad28b381c0ac28bb81c0ab28c381c0aa28cb81c0a928d381c0a728d381c0a628cb81c0a628cb81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b89_ok : Covered b89 := finish b89c0 (by decide)

def b90 : Box := ⟨224,232,288,320,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b90c0 : Segment b90 0 256 28103 :=
  Segment.checked (readColumns 256 0x22ce0702b0a28e0702b8a26e0702bca22e0702c0a1ee0702c4a1ae0702cca16e0702d0a12e0702d8a0ef379b81c0b7382bc9e4e0702e4e06e0702eca04e0702f51475380b81c0bf491b8dfee070305306937f381c0c34e994df8e070315426237db81c0c85317cdf2e07032d545c37bb81c0cd57164de8e0703456656378b81c0d45c150dd8e0703617c5236294059a4e16a1345b44c16f92c5c8e0701289d0e0701249d6e0701209dee0701209e4e07011c9ece07011c9f2e07011c9f8e07011c9fee07011ca04e07011ca0ae070120a0ee070124a14e070124a1ae070128a1ee07012ca24e070130a28e070138a2ee07013ca32e070144a38e07014ca3ce070154a42e07015ca44e070164a48e070170a4ae070178a4ce070184a4ee070190a52e07019ca54e0701aca56e0701b8a5b0683381c072397381c075297b81c0792984ba5b2b95c9a4d1c8e42210e0701f5e612b95c9a4d1c8e42210e070205a632693472390884381c086599ca2511e8f42612e07022966b1f8fc2a14e07023d2711c88b81c09439d47a12e070268e791d82381c0a039f46dfee070298e7f197db81c0ad3a045dece0702d0e831379381c0bd3a143dd8e070320e850971b81c0da3a140c684fd1a13d8684f11a13b0682e81a0b94680e21a038067ee070374a7ce07036ca7ae070364a78e07035ca76e070354a74e07034ca72e070348a70e070340a6ce07033ca6ae070334a66e070330a64e07032ca60e070328a5ee070324a5ae070320a56e070320a52e07031ca4ee07031ca48e07031ca44e070318a40e070318a3ae070318a36e07031ca30e07031ca2ae07031ca26e070320a20e070320a1ae070324a14e070324a10e070328a0ae07032ca04e0703309fee0703349f8e0703389f2e07033c9ece0703409e6e0703489e0e07034c9dae0703549d4e0703589cee070371b8d737138040000000000000000000000000000000000192b81662cc59aaf167ab059ea9167a9c59ea416728859aa1165a7c5929e1632705869b15f2685729915aa6055c99179381c0d727eb81c0d1283381c0cd287381c0c928ab81c0c528db81c0c1290b81c0bd293b81c0b8296381c0af299381c0c0602c160a85429148a25127de6ee070260a78e0702e974a753a793c994ca5d2e947a0381c0922a2b81c0902a4b81c0902a6b81c08f2a8b81c0902aab81c0902ac381c0912ae381c0922afb81c0932b1381c0942b2b81c0952b3b81c0972b5381c0982b6381c09a2b7381c09c2b8381c09e2b9381c0a12ba381c0a32bb381c0a62bbb81c0a82bc381c0ab2bcb81c0ae2bd381c0b12bdb81c0b42be381c0b72beb81c0ba2beb81c0bd2bf381c0c12bf381c0c42bf381c0c82bf381c0cb2bf381c0cf2beb81c0d32beb81c0d72be381c0db2be3806f6e71bd3bc6f2f71bbbf9cce070354eed0376381c0cc3ba41de2e070318ee50a7ab81c0c13b8431f2e0702f4edd3d9ec35fce0702e52d93d9ec3a04e0702d92d33c9e43e0ce0702cd2cf3b9dc4216e0702c52c93a9d4964b1b8dc5a2d1389c461ee0702be2c3209046231148a442210080381c0ad7af46228e0702b0eb71d8ab81c0ab3ac48a2ce0702a8ea9278b381c0a93a7cb62ee0702a0e91348bb81c0a838c381c0a728c381c0a728c381c0a728c381c0a728cb81c0a628cb81c0a628cb81c0a628c381c0a628bb81c0a728b381c0a828ab81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b90_ok : Covered b90 := finish b90c0 (by decide)

def b91 : Box := ⟨224,232,288,320,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b91c0 : Segment b91 0 256 27368 :=
  Segment.checked (readColumns 256 0x8c381c0ab28b381c0ac28a381c0ad289381c0af288381c0b0287381c0b1286381c0b3285381c0b4284381c0b62833cde6e0702e0e0ae0702e8a06e0702f11272381381c0be481ace00e0703012c6737fb81c0c24d98cdfae0703153e5f37db81c0c752170df4e070329505937bb81c0cd56958deae0703416454378b81c0d45b948dd8e0703617a503621385984c16992c5b24916f1205c6e07011c9cee0701189d6e0701189dce0701149e4e0701149eae0701149f0e0701149f6e0701149fce070114a02e070114a08e070118a0ee070118a12e07011ca18e070120a1ce070124a22e070128a26e070130a2ae070134a30e07013ca34e070144a38e070148a3ce070154a40e07015ca42e070168a44e070174a46e07017ca46e070188a48e070198a4ae0701a4a4ae0701b0a4ce0701c0a4ce0701d0a4ce0701e0a4ae0701f0a44e070200a3ae070210a2ae070224a1ee070238a16e07024ca632a83381c09939bc9606e070278e75217fb81c0a539e479f6e0702b0e7b1b7bb81c0b439f45de4e0702f4e7f1276b81c0c739fc31c8e070368e81061a0400680fa1a03d067ef019fbb067ee819f39467ce319eb80678e070378a76e070370a74e070368a72e070360a70e07035ca6ee070354a6ce07034ca6ae070348a66e070344a64e070340a60e070338a5ee070334a5ae070330a58e070330a54e07032ca50e070328a4ce070328a46e070328a42e070324a3ee070324a38e070324a34e070324a2ee070324a2ae070328a24e070328a1ee070328a1ae07032ca14e07032ca0ee070330a0ae070334a04e0703389fee07033c9f8e07033c9f2e0703409ece0703489e6e07034c9e0e0703509dae0703549d4e07035c9cee070371b8d73713804000000000000000000000000000000000000017ebb1622cc58caf1632b058aaa162aa0586a6160a9457ca415d28c56aa315828c550a41079381c0d727f381c0d1283b81c0cc287381c0c928ab81c0c528e381c0c2291381c0be294381c0ba297381c0b6299b81c0b029c381c0a629eb81c09d2a1381c0992a3381c0962a5381c0942a7b81c0932a9b81c0932ab381c0932ad381c0942aeb81c0942b0b81c0952b2381c0962b3381c0972b4b81c0982b6381c09a2b7381c09c2b8381c09e2b9381c0a02ba381c0a22bb381c0a42bbb81c0a72bcb81c0a92bd381c0ac2bdb81c0af2be381c0b22beb81c0b52bf381c0b82bfb81c0bb2bfb81c0be2c0381c0c22c0381c0c52c0381c0c82c0381c0cc2c0381c0d02bfb81c0d42bfb81c0d82bf381c0dc2bf3846fae81be3c06f6f81bcbfdcee070354ef10576381c0cc3bb425e2e070314ee90c7ab81c0c03b943df4e0702f0ee140a0441fce0702e52dd40a044a04e0702d92d73f9fc520ae0702cd2d33f9fc5612e0702c52cd3f9fc6218e0702bd2c71a87b81c0ad3b047a24e0702acebb2289b81c0aa3acc9a2ae0702a4eab2b8b381c0a83a84c62ee07029ce91398c381c0a738c381c0a628cb81c0a628cb81c0a528d381c0a528d381c0a528d381c0a528d381c0a528d381c0a528cb81c0a528c381c0a628bb81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b91_ok : Covered b91 := finish b91c0 (by decide)

def b92 : Box := ⟨232,240,288,320,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b92c0 : Segment b92 0 256 28076 :=
  Segment.checked (readColumns 256 0x22ee0702aca2ce0702b4a2ae0702b8a26e0702bca22e0702c4a1ee0702c8a1ae0702cca16e0702d4a12e0702d8a0ee0702e0a0af279381c0ba381bc5e2e0702ece04e0702f4a00e0702fd167437fb81c0c1499b8dfae070311326937e381c0c64f194df4e070321466137c381c0cb54178dece070339585b379b81c0d158964de0e0703556e56375381c0d95e950d8a521669405a64f16c9385bc4c171b81c04b273b81c04b275381c04a277381c049278b81c04927ab81c04927c381c04827db81c04827f381c049280b81c049282381c049283b81c04a284b81c04b286381c04b287381c04c288b81c04e289b81c04f28b381c05028c381c05228db81c05428eb81c056290381c058290b81c05a291381c05d292381c060292b81c062293381c065293b81c069294b81c06c295381c06f296381c073296b81c077297381c07a297381c07e2974a653249246a350783b81c083697c964b1b8dc1e0ee07021d6612693472390884381c08c599c7a3d0984b81c09149b47e1ce070258e711f83b81c09b39dc7604e070284e7b1b7f381c0a739f461f4e0702b8e81157ab81c0b63a0449e2e0702fce830d75b81c0ca3a0c20685021a13ec682f51a0bbc682eb1a0b9c680e41a038467ee070378a7ce070370a7ae070368a7ae070360a78e070358a76e070350a72e070348a70e070340a6ee07033ca6ce070338a68e070330a66e07032ca62e070328a60e070324a5ce070320a58e07031ca54e070318a52e070318a4ce070314a48e070314a42e070314a3ee070314a3ae070314a34e070314a2ee070314a2ae070314a24e070318a20e070318a1ae07031ca14e070320a0ee070320a08e070324a04e0703289fee07032c9f8e0703309f2e0703349ece0703389e6e0703409e0e0703449dae07034c9d2e0703509cce070369b4d436eb6440000000000000000000000000000000000018ab91642cc594af165aac598a8166298596a4165288590a016327c5869e1602705769b15b26856499154a6c5e8e0703549fee070340a0ee070330a1ee070320a2ce070310a38e070304a44e0702f4a50e0702e0a5ae0702c4a66e070288a70e0702f57aab55a89449e4f271389979e381c0952a0b81c0922a3381c0912a5381c0902a7381c0902a9381c0902ab381c0912acb81c0912aeb81c0922b0381c0932b1b81c0942b3381c0952b4381c0962b5b81c0982b6b81c09a2b7b81c09c2b8b81c09e2b9b81c0a02bab81c0a32bbb81c0a52bc381c0a82bcb81c0aa2bdb81c0ad2be381c0b02be381c0b32beb81c0b62bf381c0ba2bf381c0bd2bfb81c0c02bfb81c0c42bfb81c0c72bfb81c0cb2bfb81c0ce2bfb81c0d22bf381c0d72bf381c0db2beb806f8e71bdbbc6f4f81bcbf9d0e07034ceef0376b81c0cb3bb419e4e070314ee9087b381c0c03b94f67b087db81c0bc4b84f2790980381c0b84b749e4f158ac32190381b81c0b56b5c964b1389c0a04e0702cd6d346a3492491389c0a04e0702c1acd2391c4a250180b81c0ae5b248a451188c0602e0702b16c3209040200e0702ad2bd1f8fbfdfee0702a92b71d8eb81c0a93abce6732a9546e36e0702a16a73c9e4c261258eb81c0a75a74f67b2d8db81c0a74a34fa7d368db81c0a648db81c0a628d381c0a628d381c0a628d381c0a628d381c0a528d381c0a528cb81c0a628c381c0a628b381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b92_ok : Covered b92 := finish b92c0 (by decide)

def b93 : Box := ⟨232,240,288,320,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b93c0 : Segment b93 0 256 27351 :=
  Segment.checked (readColumns 256 0x8cb81c0aa28c381c0ab28b381c0ac28ab81c0ae289b81c0af288b81c0b0287b81c0b2286381c0b3285381c0b5284381c0b72833cde6e0702e0e08f279381c0ba381b81c0bc280b81c0be451c4e00e070301226b37f381c0c34b998dfae070315386237db81c0c85097cdf2e07032d4c5b37bb81c0ce55964de8e0703456056378381c0d45b150dd4e070365785136213c5984e1691305b04b16e9285c4e0701249cce0701209d4e07011c9dae07011c9e2e0701189e8e0701189eee0701189f4e0701189fae070118a00e070118a06e07011ca0ce07011ca10e070120a16e070124a1ae070128a20e07012ca24e070134a28e070138a2ee070140a32e070148a36e070150a3ae070158a3ee070160a40e07016ca42e070178a42e070184a44e070190a46e07019ca46e0701a8a48e0701b8a48e0701c4a48e0701d4a48e0701e4a46e0701f4a3ee070204a32e070218a26e070228a1ce07023ca12e070254a0ae070268a692681381c0a039c489fce070298e751e7d381c0ad39e469ece0702d4e7b1678b81c0be39f445d6e070328e7f0b19fc1467eff19fbe067ef319fbb867cea19f39c67ce419eb84678e019db81c0dd29db81c0db29d381c0d929cb81c0d729c381c0d529b381c0d429ab81c0d229a381c0d1299b81c0d0298b81c0ce298381c0cd297381c0cc296b81c0cb295b81c0ca294b81c0ca293b81c0c9292b81c0c8291b81c0c8290381c0c828f381c0c828e381c0c828cb81c0c828bb81c0c828a381c0c8289381c0c8287b81c0c9286381c0c9285381c0ca283b81c0ca282381c0cb280b81c0cc27fb81c0cd27e381c0ce27cb81c0cf27b381c0d0279b81c0d1278381c0d2276b81c0d4275381c0d5273381c0db6db54c000000000000000000000000000000000000000017cb4160ac0582ad1602ac57ea915e2a0572a715aa9855ea610007ab81c0d527fb81c0d0284381c0cc288381c0c828bb81c0c428eb81c0c1291b81c0be294b81c0ba297b81c0b629a381c0b129cb81c0a829f381c09f2a1b81c09a2a3b81c0962a5b81c0952a7b81c0942a9b81c0942abb81c0942adb81c0942af381c0942b1381c0952b2b81c0962b3b81c0972b5381c0982b6b81c0992b7b81c09b2b8b81c09d2b9b81c09f2bab81c0a12bbb81c0a42bcb81c0a62bd381c0a92bdb81c0ab2beb81c0ae2bf381c0b12bfb81c0b42bfb81c0b72c0381c0bb2c0381c0be2c0b81c0c12c0b81c0c52c0b81c0c82c0b81c0cc2c0b81c0cf2c0b81c0d32c0381c0d82c0381c0dc2bfb846fce81bebc06f8f81bdbfdd0e07034cef30476b81c0ca3bc421e4e070310eed0a7b381c0bf3ba502810c7db81c0bb4b94fe7f0d7fb81c0b84b84fa7d0d82381c0b54b6cf67b0e85381c0b24b5d22912592c4e270281381c0b06b4492491389c0a04e0702b96cb2291446230180b81c0ac5b1d6ab552a950a852190c42210080381c0aa8afc7e3f0f87bfdfee0702a56b93d9ecb65b1e8f43a1cff7fb81c0a87ac4fa7d3198c9236e07029d6a92b8db81c0a63a7d0281389c4c636e07029968b3c8db81c0a538db81c0a528db81c0a528db81c0a428db81c0a428db81c0a428db81c0a428db81c0a428cb81c0a428c381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b93_ok : Covered b93 := finish b93c0 (by decide)

def b94 : Box := ⟨224,232,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b94c0 : Segment b94 0 256 26635 :=
  Segment.checked (readColumns 256 0x8bb81c0a728ab81c0a828a381c0a9289381c0aa288b81c0ab288381c0ac287381c0ae409d8e1ae0702bd146d386381c0b1481a0e16e0702cd2a64385381c0b44d180e12e0702d93c5d384381c0b951168e0ce0702ed4a57382b81c0be541f8fc54481b81c0c1559f8fc51480b81c0c4571fcfe4f47fb81c0c858934df8e07032d664b37c381c0cf5b924de8e07034d7647376b81c0d860114d8e441679085ac4116e9005c4e0700fc9cee0700fc9d6e0700f89dee0700f89e6e0700f49ece0700f49f2e0700f49fae0700f4a00e0700f8a06e0700f8a0ce0700fca12e0700fca18e070100a1ee070104a22e070108a28e07010ca2ce070114a30e070118a36e070120a3ae070128a3ee070130a42e070138a46e070140a48e07014ca4ae070158a4ce070164a4ce070170a4ee07017ca4ee070188a4ee070194a4ee0701a4a4ee0701b4a4ce0701c0a4ae0701d0a44e0701e4a38e0701f4a2ce070208a22e07021ca18e070234a12e070248a0ae070260a04e0702789fce0702949f4e0702b09eee0702d0a5f2579381c0bd399c71dae07031ce6b1572381c0d939b43866d0819b40c66cfe19abe466af619a3c8666f0199bb8664ec1983a865ee819739c65ae5196390654e3194b8864ee1193384648e0191380640e018fb8063ae070378a36e070378a32e070378a2ce018a380622e0187380618e1184b8460ce2181b8c600e417eb945f4e617b3a05e4ea1000000000000000000000000000000000000683105a8bf16b2ec5aeb716c2d45b2b216cabc5b2ad16d2ac5b4a916ca9c5b2a516ca8c5b0a116ba7c5ac9e16aa705a89b1692685a099166a6059498163a5c5869715ea585709615925855697179b81c0d627fb81c0d0284381c0cc288381c0c828c381c0c428f381c0c1292b81c0bd295b81c0b9298381c0b529b381c0b029db81c0a82a0381c0a02a2381c09b2a4b81c0992a6b81c0982a8381c0982aa381c0982ac381c0982adb81c0992af381c09a2b0b81c09a2b2381c09b2b3b81c09c2b4b81c09d2b6381c09f2b7381c0a12b8381c0a32b9381c0a52ba381c0a72bb381c0aa2bbb81c0ac2bcb81c0af2bd381c0b12bdb81c0b42be381c0b72be381c0ba2beb81c0bd2beb81c0c02bf381c0c32bf381c0c72bf381c0ca2bf381c0ce2beb81c0d12beb81c0d52be381c0d92be381c0dd2bdb886f4e71bcbb46f0f41bb3f06e90473b81c0d53b9c29d8e070334ee11078b81c0c73b7451e8e07030ced9197c381c0c03b4c75f6e0702f4ecd217f381c0ba3b1c9602e0702e0ebf2a82381c0b63adcbe0ce0702d4ead3484b81c0b33a7cee16e0702c8e1ae0702c4a1ee0702c0a20e0702bca24e0702b8a26e0702b8a2ae0702b4a2ce0702b0a2ee0702aca30e0702a8a32e07031188a838d381c0a728db81c0a628db81c0a528db81c0a528d381c0a628d381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b94_ok : Covered b94 := finish b94c0 (by decide)

def b95 : Box := ⟨224,232,256,272,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b95c0 : Segment b95 0 256 27528 :=
  Segment.checked (readColumns 256 0x232e070290a30e070294a2ee070294a2ce070298a2ae07029cfc7638ab81c0a8449b0e28e0702a51e67389b81c0aa4a988e24e0702ad325e388b81c0ac4f16ce20e0702b94458387b81c0b05329148a150a713892491f8fc55887381c0b354948e18e0702d9567d3e93d214e0702e95c7e3f135210e0702f9607d3e92920ce070309647d3e921206e070319684637fb81c0ca5b110df6e070339724237b381c0d25e904ddee07035d823f3640f859e3d16b8f05bc3b172381c03a274381c03a276381c039278381c03927a381c03927c381c03927db81c03927fb81c039281381c039282b81c03a284381c03a286381c03b287381c03c288b81c03d28a381c03f28b381c04028c381c04128d381c04328e381c04528f381c047290381c049291381c04b291b81c04e292381c050292b81c053292b81c056292b81c059292b81c05c292b81c05f292b81c063292381c067291381c06a290381c06e28eb81c07228cb81c07728b381c07c289381c081287381c086285b81c08b284381c091282b81c097281381c09d27f381c0a427db81c0ab27bb81c0b3279bc1e0ee773a5d2e0702f16572476b81c0c7398469c8e070364e65131994346650819940c664fe1993e8662f7198bd0660f2197bc065cee196bb0658eb1953a8652e819439c64ce6192b94646e5191390640e318f38c63ae318db88632e218bb8862ae2189388620e3186b8c616e418439060ae5181398600e717eba05f2e917b3ac4000000000000000000000000000001aecc16cb1c5b6c316eb005bcbd16fae85beb71702d45c0b21702c05c0ae1702b05c0aa1702a05bea616fa905bca316ea845b8a016e2785b49d16ca6c5b09a16b2645aa9816925c5a097166a58594961632585829615e25856c9615825855298179b81c0d6280381c0d0285381c0cb289381c0c728cb81c0c4290381c0c0293b81c0bd296b81c0ba299381c0b629c381c0b229eb81c0ae2a0b81c0aa2a3381c0a52a5381c0a12a7381c09f2a9381c09e2ab381c09d2acb81c09c2aeb81c09c2b0381c09c2b1b81c09d2b3381c09d2b4b81c09e2b6381c09f2b7381c0a02b8381c0a22b9381c0a42ba381c0a62bb381c0a82bc381c0aa2bcb81c0ac2bdb81c0af2be381c0b22beb81c0b42bf381c0b72bf381c0ba2bfb81c0bd2bfb81c0c12c0381c0c42c0381c0c72c0381c0cb2c0381c0ce2c0381c0d22bfb81c0d62bfb81c0da2bf381c0de2beb8c6f8e81bdbb86f4f51bcbf06ef0473b81c0d53bac29d8e070330ee70f78b81c0c63b8c51eae070304edd197c381c0be3b6475f8e0702e8ed3217fb81c0b83b349a04e0702d8ec52a82b81c0b43af4be0ee0702c8eb53484b81c0b13aa4ea18e0702bce1ce0702b8a20e0702b4a22e0702b0a26e0702aca2ae0702a8a2ce0702a4a2ee0702a4a32e0702a0a34e07031188a738db81c0a628e381c0c2612cd66a448eb81c0a328eb81c0a328eb81c0a328eb81c0a428e381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b95_ok : Covered b95 := finish b95c0 (by decide)

def b96 : Box := ⟨224,232,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b96c0 : Segment b96 0 256 27584 :=
  Segment.checked (readColumns 256 0x8d381c0a528c381c0a628b381c0a728ab81c0a828a381c0aa289381c0ab288b81c0ac401cce20e0702b9126b387b81c0b047998e1ce0702c52861386b81c0b34c1ecf65d485b81c0b64e1ecf65a485381c0b8501f0f857484b81c0bb519f0f854483b81c0bd53144e0ae070305524f381b81c0c456130e02e07031d5e4a37eb81c0cb59920df4e07033d6c4637ab81c0d35d910ddce07035d804236310459c4016b0fc5b83e171381c03d273381c03c275381c03c277381c03b279381c03b27b381c03b27cb81c03b27eb81c03b280381c03b281b81c03c283381c03c284b81c03d286381c03e287b81c03f288b81c04028a381c04128b381c04328c381c04428d381c04628e381c04828f381c04a28fb81c04c290b81c04e291381c051291381c054291b81c057291b81c05a291b81c05d291b81c060291381c063291381c067290381c06b28f381c06f28e381c07328cb81c07728b381c07c289381c080287b81c085286381c08b284381c090282b81c096281381c09c27fb81c0a327db81c0aa27bb81c0b2297c99e6e0702ece691d76b81c0c739b459c8e070364e6f0f19bc2866f0419bbfc66efa19bbd866ef219b3c066aed19abac668e9199b9c664e5198b8c660e2197b8465ae0196381c0de295b81c0dd294b81c0dc294381c0db293381c0da292b81c0d9291b81c0d9290b81c0d8290381c0d828f381c0d728db81c0d728cb81c0d728bb81c0d728ab81c0d7289381c0d7288381c0d8287381c0d8285b81c0d8284b81c0d9283381c0d9282381c0d9280b81c0da27fb81c0da27e381c0db27d381c0db27bb81c0dc27ab81c0dd279381c0dd277b81c0de276b81c0de2753805cee0172380400000000000000000000000000019ac0167af05a2b81692d45a6b2169ac05a6ae169aac5a6a9169a9c5a4a6168a905a2a216828459c9f1662785949e1642745889d160a705789c15b2705609d154a7c41e6e070358a00e070340a12e070330a24e070320a32e070310a40e070304a4ce0702f8a58e0702e8a64e0702dca6ee0702cca78e0702bca82e0702a8a8ce070294a94e070280a9ee070274aa6e07026caace07026cab4e070268abae070268ac2e070268ac8e07026cacee07026cad4e070270ad8e070274adee070278ae2e070280ae6e070288aeae07028caeee070298af2e0702a0af6e0702a8af8e0702b4afae0702bcafce0702c8afee0702d4b00e0702e0b02e0702ecb02e0702f8b04e070308b04e070314b04e070320b04e070330b04e070340b04e070350b02e070360b02e070370b00e01bfb986fcec1bebcc6f8fb1bd409cee070350ef30876b81c0cb3bbc35e2e070314eeb127ab81c0c03b9c55f2e0702f0ee1197eb81c0b83b747600e0702d4ed72081b81c0b33b44920ce0702c0ecb2784b81c0af3b0cae18e0702b4ebb3087381c0ac3accd620e0702a8ea73b89381c0a938a381c0a828ab81c0a828bb81c0a728c381c0a628cb81c0a628d381c0a528db81c0a528e381c0a428eb81c0a428eb81c0a328eb81c0a328eb81c0a328e381c0a428db81c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b96_ok : Covered b96 := finish b96c0 (by decide)

def b97 : Box := ⟨232,240,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b97c0 : Segment b97 0 256 26592 :=
  Segment.checked (readColumns 256 0x8cb81c0a728bb81c0a828ab81c0a828a381c0aa289381c0ab288b81c0ac287b81c0ad287381c0af286b81c0b0411d4e18e0702c9166d385b81c0b4481a0e14e0702d92a7c3e18d210e0702e13460383b81c0ba4f1f4fa5c483381c0bd509f4fa59482381c0bf529f8fc56481381c0c254150e00e070315565137f381c0c85713cdf6e070331644c37bb81c0d05a928de6e0703517448376381c0d96011cd8e451679105ac4316e9085c4e0701049cce0701009d4e0700fc9dce0700fc9e4e0700fc9eae0700fc9f2e0700f89f8e0700fc9fee0700fca04e0700fca0ae070100a10e070100a16e070104a1ce070108a20e07010ca26e070114a2ae070118a30e070120a34e070124a38e07012ca3ce070134a40e07013ca44e070148a46e070150a48e07015ca4ae070168a4ae070174a4ce070180a4ce07018ca4ce070198a4ce0701a8a4ce0701b8a4ae0701c8a48e0701d8a42e0701e8a38e0701f8a2ae07020ca20e070220a18e070238a10e07024ca08e070264a02e07027c9fae0702989f4e0702b49ece0702d4a612278b81c0bf399c69d8ea74b99cce07032966b1319b43066d0719ac0466afc19abe0668f419a3c4666ee1993b0662ea1983a065ee719739465ae4195b8c654e1194b8064ee0192b80648e070378a44e070378a40e070374a3ee070374a3ae070374a36e070370a32e070370a2ce070374a28e070374a22e070374a1ce070378a18e070378a12e0183380606e0180b845fce217db8c5eee517a3985e0e8100000000000000000000000000000000000067b085a4bd169ae45aab616b2cc5acb016bab85aeac16baa45aea716ba945aca316b2845aaa016a2785a69d16926c5a09a1672645969816426058a9716025c5769615aa58560961542605ece070354a02e07033ca14e07032ca24e07031ca32e07030ca40e070300a4ce0702f4a58e0702e4a62e0702d4a6ee0702c0a78e0702a4a82e070280a8ae07026ca94e070260a9ce07025caa4e07025caaae070260ab2e070260ab8e070260abee070264ac4e070268acae07026cad0e070270ad6e070274adae070278adee070280ae4e070288ae6e070290aeae07029caeee0702a4af0e0702acaf4e0702b8af6e0702c4af8e0702ccafae0702d8afce0702e4afce0702f0afee070300afee07030cafee070318afee070324afee070334afee070340afee070350afce070360afae070370afae11be3986f6ed1bcbd06f0fc1bb411d0e07034cee90a76b81c0cc3b943de2e070318ee1137ab81c0c23b745df2e0702fced71b7e381c0bc3b447dfee0702e8ecb2281381c0b73b149a0ae0702d8ebd2a83b81c0b43ad4be14e0702cceab3486381c0b23a7cee1ce0702c4e1ee0702c0a22e0702bca26e0702b8a28e0702b4a2ae0702b0a2ce0702aca30e0702a8a32e0702a4a34e07031188a838d381c0a728db81c0a628e381c0a528db81c0a528d381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b97_ok : Covered b97 := finish b97c0 (by decide)

def b98 : Box := ⟨232,240,256,272,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b98c0 : Segment b98 0 256 27478 :=
  Segment.checked (readColumns 256 0x236e070290a32e070294a30e070298a2ee070298a2ce07029ca2ae0702a0a28e0702a50272389b81c0ab451ace26e0702b12066389381c0ae4a984e22e0702bd325e387b81c0b14e968e1ce0702d14257386b81c0b6521f0f854485b81c0b9539f0f851485381c0bc551f4fa4f483b81c0c0561f0f84c482b81c0c357928e04e07031d624837f381c0cb5a118df4e07033d704437a381c0d35e108ddae07036182413640fc5a03e16b8f45bc3c171b81c03c274381c03b276381c03a278381c03a27a381c03a27bb81c03a27db81c03a27f381c03a280b81c03b282b81c03b284381c03c285b81c03c287381c03d288381c03e289b81c04028ab81c04128c381c04328d381c04428e381c04628f381c048290381c04a290b81c04c291b81c04f291b81c051292381c054292b81c057292b81c05a292b81c05d292b81c060292381c064291b81c068291381c06b28fb81c06f28eb81c07328cb81c07828ab81c07d288b81c081287381c087285381c08c283b81c092282381c098280b81c09e27f381c0a527d381c0ac27b381c0b42793bddeed76ba5d2e0702f965b2176381c0c93984606651119943066506199404664fc198be0662f51983c8660f0197bb865cec196bac656e91953a0652e719439864ce5192b90646e3191388640e218f38463ae118db80632e018bb80628e0189380620e1186b84616e118438860ae3181b8c600e417eb945f4e617bb9c5e6e910000000000000000000000000000006ab245b0c516cb045b6be16e2ec5bab816f2d45bcb216f2c05bcae16f2b05bcaa16f2a05baa616ea905b8a316da845b6a016d2785b29d16ba6c5ac9a16aa645a698168a5c59c97165a585909616225457e9515d2545689615725854c9817b381c0da6d35dacd4481381c0cf285b81c0d56ab41a0cd48a381c0c728db81c0c3291381c0c0294381c0bc297381c0b9299b81c0b629cb81c0b229f381c0ae2a1b81c0a92a3b81c0a52a5b81c0a12a7b81c09f2a9b81c09d2abb81c09c2adb81c09c2af381c09c2b0b81c09c2b2381c09c2b3b81c09d2b5381c09e2b6b81c09e2b7b81c0a02b8b81c0a12ba381c0a32bb381c0a52bbb81c0a72bcb81c0a92bd381c0ac2be381c0ae2beb81c0b12bf381c0b42bfb81c0b72c0381c0ba2c0381c0bd2c0b81c0c02c0b81c0c32c0b81c0c62c0b81c0ca2c0b81c0ce2c0b81c0d12c0b81c0d52c0381c0d92c0381c0dd2bfb886fce81bebb86f8f51bd3f06f30474381c0d33bbc29dae07032ceeb0f79381c0c53b9c4dece070300ee1177cb81c0bd3b746df8e0702e8ed71f80381c0b73b448e06e0702d4ecb2782b81c0b33b14ae10e0702c4ebd3085381c0b03accd61ae0702bcea73c87b81c0ae388b81c0ad289381c0ac28a381c0ab28ab81c0aa28bb81c0a928c381c0a828cb81c0a728d381c0a628db81c0a628e381c0c2612cd66a448eb81c0a328eb81c0a328eb81c0a328eb81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b98_ok : Covered b98 := finish b98c0 (by decide)

def b99 : Box := ⟨232,240,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b99c0 : Segment b99 0 256 27501 :=
  Segment.checked (readColumns 256 0x8db81c0a528d381c0a628c381c0a728bbedf6e0702a0e2ae0702a4a28e0702a8a24e0702b0a22e0702b4a20e0702bd0272387b81c0b1449a8e1ae0702cd1e65386381c0b549980e16e0702dd305d385381c0b94e164e10e0702f13e56383b81c0bf5194ce0ae0703094c51381381c0c555138e00e0703215a4c37eb81c0cc58928df2e07033d6a4837a381c0d35d118dd8e070365804436390c59c4116a9005b83f1700f85cce0700f89d4e0700f49dce0700f49e2e0700f09eae0700f09f2e0700f09f8e0700f09fee0700f0a04e0700f4a0ae0700f4a10e0700f8a16e0700fca1ce070100a20e070104a26e070108a2ae070110a2ee070114a32e07011ca36e070124a3ae07012ca3ee070134a40e07013ca42e070148a44e070154a44e070160a44e07016ca44e070178a44e070184a44e070190a42e0701a0a3ee0701b0a3ae0701c0a36e0701d0a30e0701e0a2ae0701f4a24e070204a1ce070218a16e070230a10e070244a08e07025ca02e0702789fce0702909f4e0702b09ece0702d0a6124793bddeed76ba5d2e0702f5a671c76381c0c939ac5066d0e19b42066d0319b3f466cf919b3d466cf119abb866aec19a3a8666e7199398662e419838865ee119738065ae070378a58e070374a54e070370a52e07036ca4ee070368a4ce070364a48e070360a46e07035ca42e07035ca3ee070358a3ae070358a36e070358a32e070358a2ce070358a28e070358a24e070358a1ee070358a1ae070358a16e070358a10e07035ca0ce07035ca06e070360a02e0703609fce0703649f8e0703649f2e0703689eee0703689e8e07036c9e4e0703709dee0703709d8e0703749d4e0703789cee0703789c8e0100000000000000000000000000000652fc598ba1672dc59eb41682c45a0af1682b05a0aa1682a05a0a6167a9059ca3166a84598a016527c5909e162a745849d15f2745729d159a7455a9e1007b381c0da6d35daed4481381c0cf285b81c0cb289b81c0c728d381c0c3290b81c0c0293b81c0bd296b81c0ba299b81c0b629c381c0b329eb81c0af2a1381c0aa2a3b81c0a52a5b81c0a02a8381c09d2aa381c09b2abb81c09b2adb81c09a2af381c09a2b1381c09a2b2b81c09a2b4381c09b2b5b81c09c2b6b81c09d2b8381c09e2b9381c09f2ba381c0a12bb381c0a32bc381c0a52bd381c0a72be381c0aa2beb81c0ac2bf381c0af2c0381c0b12c0b81c0b42c0b81c0b72c1381c0bb2c1b81c0be2c1b81c0c12c1b81c0c42c2381c0c82c2381c0cb2c1b81c0cf2c1b81c0d32c1b81c0d72c1381c0db2c1380702e51c03b06fef41bf3ec6f90274381c0d23bd421dce070328ef30c79381c0c43bbc41ece0702fceeb147d381c0bb3b945dfce0702dcee11a80b81c0b43b6c7608e0702c8ed52083b81c0b03b3c9214e0702b8ec92786b81c0ac3b0d1a8d2b87b81c0ab4aed1a8d2f88b81c0aa4ac51a8d3489b81c0a94a951a8d3a8ab81c0a848b381c0a728bb81c0a628cb81c0a628d381c0a528db81c0a528db81c0a428e381c0a428eb81c0a328f381c0a328f381c0a328eb81c0a328e381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b99_ok : Covered b99 := finish b99c0 (by decide)

def b100 : Box := ⟨224,232,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b100c0 : Segment b100 0 256 26811 :=
  Segment.checked (readColumns 256 0x232e0702a4a30e0702a8a2ce0702b0a28e0702b4a24e0702b8a20e0702c0a1ce0702c4a16e0702cca12e0702d4a10f47a381c0b7383381c0b9282381c0bb441bce06e0702f51e68380b81c0bf4a190dfee070305326037f381c0c44f170df8e07031d445937d381c0ca53958df0e070335565437ab81c0d058144de2e0703516c4f376381c0d85e134d864b1659245a44816c11c5ba46171381c045273381c044275381c043276b81c043278b81c04227a381c04227bb81c04227d381c04227eb81c042280381c043281b81c043283381c044284381c045285b81c046286b81c047288381c048289381c04928a381c04b28b381c04d28c381c04e28d381c05028e381c05328eb81c05528f381c05828fb81c05b28fb81c05e28fb81c061290381c06428fb81c06728fb81c06b28f381c06e28eb81c07228db81c07628cb81c07a28b381c07e289b81c083288381c088286381c08d284b81c092283381c098281381c09d2984b5fee070290e6d257db81c0ab39c481eee0702cce751c79381c0bc39dc59dae07031ce791072381c0d939ec2867b0419ebf867af819ebcc67aef19e3b0678e919db98676e419d384672e019c381c0dd29bb81c0dc29b381c0da29ab81c0d829a381c0d7299b81c0d5299381c0d4298381c0d3297b81c0d2296b81c0d1296381c0d0295381c0cf294b81c0ce293b81c0cd292b81c0cd291381c0cd290381c0cc28f381c0cc28db81c0cc28cb81c0cc28b381c0cc28a381c0cc288b81c0cd287b81c0cd286381c0cd285381c0ce283b81c0ce282381c0cf281381c0cf27fb81c0d027e381c0d127cb81c0d227b381c0d3279b81c0d4278381c0d5276b81c0d6275381c0d7273b81c0dc6e360dc4e01000000000000000000000000000000000000000000000000000079381c0d627f381c0d1283b81c0cc287b81c0c828b381c0c528eb81c0c2291b81c0bf294b81c0bc297b81c0b829a381c0b429cb81c0b029f381c0aa2a1b81c0a32a4381c09d2a6381c09a2a8381c0982aa381c0972ac381c0972ae381c0972afb81c0972b1381c0972b2b81c0982b4381c0992b5b81c09a2b6b81c09b2b8381c09d2b9381c09f2ba381c0a12bb381c0a32bc381c0a52bcb81c0a82bdb81c0aa2be381c0ad2beb81c0b02bf381c0b32bfb81c0b62c0381c0b92c0b81c0bc2c0b81c0bf2c1381c0c32c1381c0c62c1381c0c92c1381c0cd2c1381c0d12c0b81c0d52c0b81c0d92c0381c0dd2c038c6fee91bf3c46faf91bdc01cee070354ef50676b81c0cb3bc42de2e070314eed0e7b381c0c03ba445f4e0702f0ee5147f381c0b83b850a851580b81c0b54b6d0a851782b81c0b24b550a851a84b81c0b04b450a851c86381c0ae4b2d0a851f87b81c0ac4b0c8a22e0702acebd2689b81c0a93ad4aa2ae0702a0ead2f8b381c0a73a8cd62ee070298e8f408c381c0a638cb81c0a528d381c0a528db81c0a428db81c0a428e381c0a428e381c0a328e381c0a328e381c0a328db81c0a328cb81c0a428c381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b100_ok : Covered b100 := finish b100c0 (by decide)

def b101 : Box := ⟨224,232,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b101c0 : Segment b101 0 256 26591 :=
  Segment.checked (readColumns 256 0x8db81c0a728cb81c0a928bb81c0aa28ab81c0ac289b81c0ad288b81c0af287b81c0b0286b81c0b2285bd5eae0702d0e12f47a381c0b6383b81c0b8282b81c0ba431b0e08e0702f11a66381381c0be49984e00e070305305d37fb81c0c34e168dfae070319425737db81c0c952950df0e070331545137ab81c0d05793cde4e07034d684d376381c0d85d928d844916511c5a24616b9105b8431701085cae0701089d2e0701049dae0701009e0e0701009e6e0701009eee0701009f4e0701009fae070100a00e070100a04e070104a0ae070108a0ee070108a14e07010ca18e070114a1ce070118a20e07011ca26e070124a28e07012ca2ce070130a30e070138a34e070144a36e07014ca36e070158a38e070164a38e070170a38e07017ca38e070188a36e070194a36e0701a4a34e0701b4a30e0701c4a2ee0701d4a2ae0701e4a24e0701f4a20e070208a1ae070218a16e07022ca10e070244a0ae070258a04e0702709fee07028c9f6e0702a89eee0702c8a692279b81c0bb39b46ddae070318e711472381c0d939cc386750819d408674fc19d3e0674f319d3c0672ed19cba8670e819c39466ee319b38466ae019a381c0de299b81c0dc299381c0da298b81c0d9298381c0d8297b81c0d6296b81c0d5296381c0d4295381c0d3294b81c0d2293b81c0d1292b81c0d1291b81c0d0290b81c0d028fb81c0cf28eb81c0cf28d381c0cf28c381c0cf28b381c0cf289b81c0cf288b81c0cf287381c0cf286381c0cf284b81c0d0283b81c0d0282381c0d1280b81c0d127fb81c0d227e381c0d227cb81c0d327b381c0d4279b81c0d5278b81c0d6276b81c0d7275381c0d8273b81c0dc6e360dc4e01000000000000000000000000000000000000000000000000000079b81c0d627fb81c0d0284381c0cc288381c0c828bb81c0c528f381c0c2292381c0bf295381c0bc298381c0b929ab81c0b629db81c0b32a0381c0af2a2381c0ab2a4b81c0a62a7381c0a22a9381c09f2ab381c09d2ad381c09b2aeb81c09a2b0b81c09a2b2381c09a2b3b81c09a2b5381c09b2b6b81c09c2b7b81c09d2b9381c09f2ba381c0a02bb381c0a22bc381c0a42bd381c0a62bdb81c0a92beb81c0ab2bf381c0ae2bfb81c0b12c0381c0b42c0b81c0b72c1381c0ba2c1b81c0bd2c1b81c0c02c2381c0c32c2381c0c72c2381c0ca2c2381c0ce2c2381c0d22c1b81c0d62c1b81c0da2c1380704e41c0ba8700f21bfbe86fb0173b81c0d43be41ddae07032cef50c79381c0c53bc441ece070300eed137d381c0bb3ba459fce0702e0ee31981381c0b53b7d168b1b82b81c0b24b6512891d84381c0af4b4d12892086381c0ad4b3512892387381c0ac4b1d12892688b81c0aa4afcaa26e0702a4eb72e8ab81c0a73abcce2ee070298ea3398c381c0a638cb81c0a528d381c0a428db81c0a428e381c0a328e381c0a328eb81c0a228eb81c0a228f381c0a128eb81c0a228e381c0a228db81c0a328d381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b101_ok : Covered b101 := finish b101c0 (by decide)

def b102 : Box := ⟨232,240,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b102c0 : Segment b102 0 256 26893 :=
  Segment.checked (readColumns 256 0x8db81c0a828cb81c0a928c381c0ab28b381c0ac28a381c0ad289381c0af288381c0b0287381c0b2285b81c0b4284b81c0b5283b81c0b72833cde6e0702e4e08e0702eca04e0702f5126e380b81c0c0481a0dfee0703092c6337eb81c0c54d97cdf8e07031d405c37d381c0ca52964deee070335545637a381c0d15794cde0e0703516a51375b81c0d95d93cd864d16592c5a24a16b9245b8471701185cae0701189d2e0701149d8e0701109e0e0701109e6e0701109ece0701109f2e0701109f8e0701109fee070110a04e070114a0ae070114a0ee070118a14e07011ca18e070120a1ee070124a22e07012ca26e070130a2ae070138a2ee070140a32e070148a36e070150a38e070158a3ae070164a3ce070170a3ce07017ca3ce070188a3ce070194a3ce0701a0a3ce0701b0a3ae0701c0a36e0701cca34e0701dca2ee0701eca2ae070200a24e070210a1ce070224a16e070238a10e07024ca0ae070264a02e07027c9fce070294a69257d381c0ad39bc7dece0702d4e731a78b81c0be39d455d8ea74b99cce0703296770e19e4206790219e3f0678f719e3c8678ee19e3ac676e819db94674e319cb80670e070378a70e070370a6ee07036ca6ce070364a6ae07035ca66e070358a64e070350a62e07034ca60e070348a5ce070344a5ae07033ca56e070338a54e070338a50e070334a4ce070330a48e070330a44e07032ca3ee07032ca3ae07032ca36e07032ca30e07032ca2ce07032ca26e07032ca22e07032ca1ce07032ca18e070330a12e070330a0ce070330a08e070334a02e0703389fce0703389f8e07033c9f2e0703409ece0703449e6e0703489e0e07034c9dae0703509d4e0703589cce07036db6d63000000000000000000000000000000000000000000000000000007ab81c0d5280381c0d0284b81c0cb288b81c0c828c381c0c428f381c0c1292381c0be295381c0bb298381c0b829ab81c0b429d381c0b029fb81c0ab2a2381c0a52a4b81c09f2a6b81c09b2a8b81c0992aab81c0982acb81c0972aeb81c0972b0381c0972b1b81c0972b3381c0982b4b81c0992b6381c09a2b7b81c09b2b8b81c09d2b9b81c09e2bab81c0a02bbb81c0a32bcb81c0a52bdb81c0a72be381c0aa2beb81c0ac2bfb81c0af2c0381c0b22c0b81c0b52c0b81c0b82c1381c0bb2c1b81c0bf2c1b81c0c22c1b81c0c52c1b81c0c92c1b81c0cd2c1b81c0d02c1b81c0d42c1381c0d92c1381c0dd2c0b8c700e91bfbc46fcf91bec01d0e070348ef70677381c0ca3bd429e4e070310ef10d7bb81c0bf3bb43df6e0702ecee942a1441fee0702dd2e341a0c4a06e0702d12df41a0c4e10e0702c92db40a045218e0702bd2d540a045a20e0702b52cf188a381c0ab3b24fe7f2d96c92491f8fc6e2ce0702a9ec3208c381c0a93af49232e07029ceb5298d381c0a63aacbe34e070298ea1368db81c0a538e381c0a428e381c0a428e381c0a428e381c0a328eb81c0a328eb81c0a328eb81c0a228e381c0a228db81c0a328cb81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b102_ok : Covered b102 := finish b102c0 (by decide)

def b103 : Box := ⟨232,240,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b103c0 : Segment b103 0 256 26671 :=
  Segment.checked (readColumns 256 0x8e381c0a628db81c0a828cb81c0a928c381c0ab28b381c0ac289b81c0ae288b81c0af287b81c0b1286b81c0b2285bd5eae0702d0e12f47a381c0b6383bcde6e0702e0e0ae0702e8f677381b81c0bd441ace04e0702fd1c65380381c0c14a180dfce070311325d37e381c0c74f164df4e070329465637c381c0cd5494cdeae0703415c51378b81c0d45a13cdd6e070365744c3611285944916811c5ac4616d9145c044172381c043274381c042276381c042277b81c042279b81c04127b381c04127cb81c04127e381c04127fb81c042280b81c042282381c043283b81c044284b81c045285b81c046286b81c047288381c048289381c04a28a381c04c28ab81c04e28bb81c05028cb81c05228d381c05428d381c05728db81c05a28db81c05d28db81c06028db81c06328d381c06728cb81c06a28c381c06e28bb81c07228ab81c076289b81c07a288b81c07e287b81c083286381c088285381c08d283b81c092282381c098280b81c09e27f381c0a527d381c0ac296ca9ece0702d0e672179381c0bd39b469d8e070324e6f1319c4346730719cc04672fb19cbd8672f219cbbc672ec19c3a4670e619bb9066ce219ab8066ae070378a68e070370a66e07036ca62e070364a60e070360a5ee070358a5ce070354a5ae070350a56e07034ca54e070348a50e070344a4ce070340a4ae07033ca46e07033ca40e070338a3ce070338a38e070338a34e070338a2ee070334a2ae070334a26e070334a20e070334a1ce070338a16e070338a12e070338a0ce07033ca06e07033ca02e07033c9fce0703409f6e0703449f2e0703449ece0703489e6e07034c9e0e0703509dae0703549d4e0703589cce07036db6d63000000000000000000000000000000000000000000000000000007b381c0d5280b81c0cf285381c0cb288b81c0c728c381c0c428fb81c0c1292b81c0be295b81c0bc298b81c0b929b381c0b629e381c0b32a0b81c0af2a2b81c0ab2a5381c0a72a7381c0a32a9b81c0a02abb81c09d2ad381c09c2af381c09b2b1381c09a2b2b81c09a2b4381c09a2b5b81c09b2b7381c09c2b8381c09d2b9b81c09e2bab81c0a02bbb81c0a22bcb81c0a42bdb81c0a62be381c0a82bf381c0ab2bfb81c0ad2c0b81c0b02c1381c0b32c1b81c0b62c1b81c0b92c2381c0bc2c2b81c0c02c2b81c0c32c2b81c0c62c2b81c0ca2c2b81c0ce2c2b81c0d12c2b81c0d52c2381c0da2c2381c0de2c1b90704ea1c0bc8700fa1bfc09d0e070348efb0777381c0ca3be42de4e07030cef50f7bb81c0bf3bc445f6e0702e8eed147fb81c0b73b9d12891581b81c0b44b8d12891783b81c0b14b750e871985b81c0af4b650e871b87381c0ad4b4d0e871d88b81c0ab4b3552a943a1c8628e0702a56c5248b381c0a83afca630e07029ceb72d8cb81c0a63ab4ce36e070294ea13a8db81c0a438e381c0a328eb81c0a328eb81c0a228f381c0a228f381c0a228f381c0a128f381c0a128f381c0a128eb81c0a128db81c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b103_ok : Covered b103 := finish b103c0 (by decide)

def b104 : Box := ⟨224,232,320,352,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b104c0 : Segment b104 0 256 27815 :=
  Segment.checked (readColumns 256 0x222e0702cca1ce0702d4a18e0702dca12e0702e4a0ee0702eca0ce0702f0a08e0702f8a06e070300a02e0703049fee07030c9fae0703109f6e0703149f2e07031c9eee0703209eae0703289e8ef77ba9d4e0703311e4e974b81c0ce378ba1d0e0703412e7f477b81c0d2501e0ddce0703515073375b81c0d7579b8dd0e0703696e6b35f9a058e6516698c5a86116d17c5be5e171b81c05c273b81c05b275381c05a276b81c059278b81c05927a381c05827bb81c05827cb81c05827e381c05727fb81c058281381c058282381c058283b81c059285381c05a286381c05a287b81c05b289381c05d28a381c05e28bb81c05f28d381c06128eb81c06328fb81c065290b81c067291381c06a292381c06d293381c06f294381c072295381c075296381c079297b81c07c298c2210e0701fce670984b81c08339ac2a14e07021ce6d0b85b81c08b39bc2e16e07023ce733399cb65b229143218e07024da752e9748e470d86b81c09859e4964b0e87381c09c49ec964b0e87381c0a149fc92490982b81c0a74a0445fae0702b4e85127c381c0b33a1c41e8e0702e8e8b0e77b81c0c23a3429d6e07032ce8f0471b81c0db3a43f8690f61a43b4690e61a4384690e070374a90e070368a8ee070358a8ee070350a8ce070344a8ae070338a8ae070330a88e070324a86e07031ca84e070314a82e07030ca80e070304a7ee0702fca7ae0702f8a78e0702f0a74e0702eca72e0702e4a6ee0702e0a6ce0702dca68e0702d8a64e0702d4a60e0702d0a5ce0702cca56e0702cca52e0702c8a4ce0702c8a48e0702c8a42e0702c8a3ce0702c8a38e0702c8a32e0702c8a2ce0702cca26e0702cca20e0702d0a1ae0702d0a14e0702d4a0ee0702d8a06e0702dca00e0702e09fae0702e49f2e0702ec9ece0702f09e4e0702f49dce0702fc9d2e070341a0c0372381c0dd6eb65b2d26930d5b8c7171b81c0cb273381c0d0273b81c0d4273381c0da20000000000000000000000000000000000000612e858ab51622c4586af1602b4576ab15aaa855caa10077381c0d827c381c0d4280381c0d0283b81c0cd286b81c0c9289b81c0c528cb81c0c028fb81c0b8582a552a552a8d46a1692381c0bc5e2a954a150a713897694b81c0ba5d24ce5ce0702e17090399b81c0b75ba38e6ee0702dd6e8d39e381c0b65b230e80e0702d96c8b3a2381c08c2a4381c08c2a6381c08d2a8381c08e2a9b81c08f2ab381c0902ad381c0902aeb81c0922b0381c0932b1381c0942b2b81c0962b3b81c0972b4b81c0992b5b81c09b2b6b81c09d2b7b81c0a02b8b81c0a22b9381c0a52b9b81c0a82ba381c0ab2bab81c0ae2bb381c0b12bbb81c0b42bc381c0b72bc381c0bb2bcb81c0be2bcb81c0c22bcb81c0c52bcb81c0c92bcb81c0cd2bcb81c0d12bc381c0d52bc381c0da2bbb806ecea1bb3cc6e8f973381c0d63b9bedd6e070334ee5369b3ede2e0703192e1289441208fb7dbc9e4e070305add2793c0e06e0702f52db49a4c9a4d0381b81c0b95b5d22912592c0a04e0702d56d357abd1a8d249240a04e0702c9acd2391c0602e0702bd2c92291381c0ad3b148642e0702a8ebf1f8fb81c0a83ae47a3ce07029ceb31c8e381c0a53aac6a34e070290ea5198cb81c0a33a6c5a2ce070288e91148a381c0a13a0c4220e070280e6d0b85b81c0a0392381c0a028fb81c0a028e381c0a028cb81c0a128bb81c0a228a381c0a4288b81c0a8287b81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b104_ok : Covered b104 := finish b104c0 (by decide)

def b105 : Box := ⟨232,240,320,352,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b105c0 : Segment b105 0 256 27722 :=
  Segment.checked (readColumns 256 0x22ce0702bca26e0702c4a1ee0702d0a1ae0702d8a14e0702e0a10e0702e8a0ce0702f0a08e0702f8a06e0702fca02e0703049fee070345a2c237eb81c0c427db81c0c627cb81c0c727bb81c0c927ab81c0ca27a3bddeea75381c0cc4793a5d2e070338de0e874381c0d0377b9dcee070349387d476b81c0d4529dcdd6e07035d5a72373b81c0da5a9b8d7c6a1631a05986516918c5b06116e9805c05e172b81c05d274b81c05c276381c05b277b81c05a279381c05a27ab81c05927c381c05927db81c05927f381c059280b81c059281b81c05a283381c05a284b81c05b285b81c05c287381c05d288381c05e289b81c05f28b381c06028cb81c06228e381c06428eb81c06628fb81c069290b81c06b291b81c06e292b81c071293381c074294b81c077295b81c07a29741e0ee0701f4e610884381c08139942612e070210e670984b81c08839ac2a14e070230e6d0b85b81c09039bcc6632c96486430b85b81c09469c4b65b229143218e0702656752391c361ae07027927724924361af67b381c0a359ec964b0d81381c0a849fc49f8e0702b8e81127bb81c0b43a1441e6e0702ece870d77381c0c43a2425d2e070338e8d031a33f468ef51a3bb068ee51a3b8068ee070370a8ee070364a8ee070358a8ce07034ca8ae070340a8ae070334a88e07032ca86e070324a84e070318a82e070310a80e070308a7ee070300a7ce0702fca7ae0702f4a76e0702eca74e0702e8a70e0702e0a6ee0702dca6ae0702d8a66e0702d4a62e0702cca5ee0702cca5ae0702c8a56e0702c8a50e0702c4a4ce0702c4a46e0702c4a40e0702c0a3ce0702c0a36e0702c4a30e0702c4a2ae0702c4a24e0702c8a1ee0702c8a18e0702cca12e0702cca0ce0702d0a06e0702d4a00e0702d89f8e0702dc9f2e0702e49eae0702e89e2e0702ec9dae0702f49d0e07033d9ebe371381c0dd6eb65b2d168b055bac4172b81c0c8274381c0cc274b81c0d0275381c0d5274b81c0da2000000000000000000000000000000000000000000000078381c0d727cb81c0d3280b81c0cf284381c0cc287381c0c928a381c0c528d381c0c028fb81c0ba292b81c0bd5ea68e54e0702e97494397b81c0b95ca44e66e0702e1708f39c381c0b75ba34e78e0702d96c8c3a0b81c0b65b230e8ae070230a92e070234a9ae070238aa0e070238aa8e07023caaee070240ab4e070244abae070248ac0e07024cac6e070250acce070258ad0e07025cad4e070264ad8e07026cadce070274ae0e070280ae2e070288ae6e070294ae8e0702a0aeae0702acaece0702b8aeee0702c4af0e0702d0af2e0702dcaf2e0702ecaf4e0702f8af4e070308af4e070314af4e070324af4e070334af4e070344af2e070358af2e070368af0e11bc3ac6eef41bb3e5cee070350ee9379bbe9d8e07032d2e7369b3e5e6e0703152e3289441208f279381c0c05b84a2510482381c0bb4b749e4f0381b81c0b84b649a4d0381b81c0b44b54964b0281381c0b14b449248e0702b8ecd2391b81c0ac3b1c8642e0702a4ec32090381c0a73af47e3ee070294eb71d8eb81c0a43abc6e36e07028cea91a8d381c0a13a846230e070280e97158ab81c09f3a344e26e07027ce7f0f87b81c09e39a381c09e294381c09e291381c09e28f381c09e28db81c09f28bb81c0a128a381c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b105_ok : Covered b105 := finish b105c0 (by decide)

def b106 : Box := ⟨224,232,320,352,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b106c0 : Segment b106 0 256 27007 :=
  Segment.checked (readColumns 256 0x89b81c0b1288b81c0b3287381c0b4286381c0b6285381c0b8284b81c0b9283b81c0bb282b81c0bd281b81c0cf67af8e04e070300a00e0703089fae07030c9f6e0703149f2e0703189eee0703209eceb75b81c0ca37a3a9d4e070330de4e974b81c0ce4b9d91e2e0703453e70377b81c0d3531acdd8e0703595a68374b81c0d95a990d7a6116297c5965d16916c5ae5916e9605c057172b81c056274b81c055276381c054277b81c053279381c05327ab81c05227c381c05227db81c05227f381c052280381c053281b81c053282b81c054284381c055285381c056286381c057287b81c058288b81c059289b81c05b28b381c05c28c381c05e28d381c06128db81c06328e381c06628eb81c06928f381c06c28fb81c06f28fb81c072290381c075290b81c078291381c07c29240a04e070200e4b0281381c084392c0a04e070220e490281381c08c389b81c090286381c095284381c09a281b81c09f299499fee070294e6f227db81c0ab39d479f0e0702c4e791a7a381c0b839f459e0e070300e811075b81c0cb3a1429c6e07036ce87041a1bf4688f41a23b4688e71a238c688e01a2381c0dc2a1b81c0d92a1b81c0d62a1381c0d42a1381c0d12a0b81c0cf2a0381c0cd29fb81c0cb29f381c0c929eb81c0c729e381c0c529db81c0c329d381c0c229c381c0c029bb81c0bf29ab81c0be29a381c0bc299381c0bb298381c0ba297381c0b9296381c0b9295381c0b8294381c0b8292b81c0b7291b81c0b7290381c0b728f381c0b728db81c0b728c381c0b728ab81c0b7289b81c0b8288381c0b8286b81c0b9285381c0ba283b81c0ba281b81c0bb280381c0bc27eb81c0bd27cb81c0be27b381c0bf279381c0c1277381c0c2275381c0d26930cdc8e070369b4d369b191b6d369b289c6e07033c9cae0703509cce0703609c6e010000000000000000000000000000000000000000000000077b81c0d827cb81c0d3280b81c0cf284381c0cc287b81c0c928ab81c0c628db81c0c3290b81c0bf293381c0ba296381c0b5298b81c0c361a94e6ce0702f97c9b39d381c0bc5e25ce7ee0702e974943a1b81c0ba5d24ce8ee0702e572923a5b81c0922a7b81c0922a9b81c0932abb81c0932ad381c0932aeb81c0942b0381c0952b1b81c0962b3381c0972b4b81c0982b5b81c09a2b6b81c09c2b7b81c09e2b8b81c0a02b9b81c0a22bab81c0a52bb381c0a72bbb81c0aa2bc381c0ad2bcb81c0b02bd381c0b32bdb81c0b62be381c0b92be381c0bd2beb81c0c02beb81c0c42beb81c0c72beb81c0cb2beb81c0cf2beb81c0d32be381c0d72be381c0dc2bdb8c6f4ed1bcbd46f0fc73381c0d63bbc01d6e070330eeb3b9dc05e0e0703192e93b9dc09ece0703012e5399cc763b0f87c22110482409f8e0702f22e1289441208e0702e12dd4aa549e4f0381b81c0b45b649a4d0381b81c0b14b54964b0281381c0ae4b3c8e470180b81c0ac4b2c8a44e0702a8ec52190b81c0a83afc7e3ee070298eb91e8f381c0a53ac47238e07028cea91a8d381c0a23a7c5e2ee070284e912e9745228e0702852792f93b81c0a0390381c0a028f381c0a028e381c0a028db81c0a028cb81c0a128c381c0a228ab81c0a4289b81c0a7288b81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b106_ok : Covered b106 := finish b106c0 (by decide)

def b107 : Box := ⟨232,240,320,352,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b107c0 : Segment b107 0 256 27039 :=
  Segment.checked (readColumns 256 0x8bb81c0ad28a381c0af288b81c0b1287b81c0b3286b81c0b5285b81c0b7284b81c0b9283b81c0bb283381c0bc282381c0be281381c0c0280381c0c227f381c0c327db81c0c527cb81c0c727bb81c0c927ab81c0ca27a3a9d4e070334de4e974b81c0cf481f91e0e874381c0d14d9d51dce07034d486f376381c0d6559acdd0e070369666735e1905886116517c5a05d16b16c5b65a1701645c6e07015c9cee0701589d6e0701589dce0701549e2e0701509e8e0701509eee0701509f4e0701509f8e0701509fee070150a02e070154a08e070154a0ce070158a12e07015ca16e070160a1ae070164a20e070168a24e070170a2ae070178a2ee070180a30e070188a32e070194a36e07019ca38e0701a8a38e0701b4a3ae0701c0a3ce0701cca3ce0701d8a3ee0701e8a3ee0701f4a40e070204a430080381c08539040200e070224e34fd7eb81c08d388381c092285381c096283381c09b281381c0a127f381c0a629a48df4e0702b0e711f7bb81c0b339d469e6e0702e8e7b1577b81c0c239fc41d4e070334e81091a0c0c684fb1a1bcc686eb1a1b98686e21a1b81c0de2a1b81c0db2a1b81c0d82a1381c0d52a1381c0d32a0b81c0d12a0381c0ce29fb81c0cc29fb81c0ca29f381c0c829eb81c0c629db81c0c429d381c0c329cb81c0c129c381c0bf29b381c0be29ab81c0bd299b81c0bb299381c0ba298381c0b9297381c0b8295b81c0b8294b81c0b7293b81c0b7292381c0b6291381c0b628fb81c0b628eb81c0b628d381c0b628c381c0b628ab81c0b6289381c0b6287b81c0b7286381c0b7284b81c0b8283381c0b9281b81c0ba280381c0ba27e381c0bb27cb81c0bd27ab81c0be278b81c0bf276b81c0c0274b81c0d168b04dc4e070375bad96cb49a4c456eb1c5cae07032c9d0e07033c9d2e0703509d2e0703609cce01000000000000000000000000000000000000000000000078b81c0d727db81c0d2281b81c0ce285381c0cb288381c0c928b381c0c628e381c0c3291381c0bf293b81c0bb296381c0b6298b81c0ad29b381c0bf5fa78e76e0702f178983a0381c0bb5da54e88e0702e974943a4381c0ba5d24ce98e07024caa0e07024caa8e07024caaee07024cab6e070250abce070250ac2e070254ac8e070258acee07025cad2e070264ad8e070268adce070270ae0e070274ae4e070280ae8e070288aeae070290aeee07029caf0e0702a8af2e0702b4af4e0702c0af6e0702ccaf8e0702d8afae0702e4afae0702f0afce070300afce07030cafce07031cafce07032cafce07033cafce07034cafae070360afae070374af8e31be3b86f6f61bcbf1cee07034cef0ff76381c0cb3bbcee76ff79381c0c54bacea74ff7c381c0bf4b9ca65304823c9e4e0702ed6e54da6ca6530482381c0b75b853299289441208e0702cd6dd4aa549e4f0381b81c0b05b5c964b0281381c0ad4b4c92490281381c0ab4b3c8e46e0702a4ec92291381c0a73b0c8240e070294ebd1f8fb81c0a43ad4763ae070288ead1b8db81c0a13a946632e070280e99168b381c09f3a2c4a24e07027ce6f0b85b81c09f392b81c09e290b81c09e28fb81c09f28eb81c09f28db81c0a028c381c0a228ab81c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b107_ok : Covered b107 := finish b107c0 (by decide)

def b108 : Box := ⟨224,240,352,384,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b108c0 : Segment b108 0 256 26054 :=
  Segment.checked (readColumns 256 0x26ce070298a66e0702a8a50e0702b4a36e0702c0a26e0702cca1ce0702d8a14e0702e4a0ce0702eca06e0702f8a00e0703009fce0703089f8e0703109f4e07031c9f0e0703249ece07032c9e8e0703349e4e070361b0cf377b81c0d1276b81c0d3275b81c0d5274b81c0d8273381c0da2053a045607b15b9dc57c731629c05966d1689ac5ac6916d99c5c066172381c065273b81c064275381c063276b81c062278381c062279b81c06127ab81c06227bb81c06227cb81c06227e381c06327f381c063280381c064281381c065282381c066283b81c067284b81c069285b81c06b286381c06e286b81c070287381c073287b81c075287b81c078288381c07b288381c07e288381c082287b81c085287b81c088287381c08c286381c090285381c093284381c097282b81c09c281381c0a027fb81c0a527e381c0aa27c381c0af27ab81c0b529848de4e0702f0e6d1c77381c0c339d45dd4e070334e7b1171b81c0dc39fc2c681051a0bf8684f51a1bb0686e51a2380688e07036ca8ae07035ca8ae070350a8ae070340a8ae070334a88e070328a88e070320a86e070314a84e07030ca82e070300a80e0702f8a7ee0702f0a7ce0702e8a7ae0702e0a78e0702dca74e0702d4a72e0702cca6ee0702c8a6ce0702c0a68e0702bca64e0702b8a5ee0702b4a5ae0702b4a56e0702b0a50e0702b0a4ae0702aca46e0702aca40e0702aca3ae0702aca34e0702aca2ee0702aca28e0702aca22e0702b0a1ce0702b0a16e0702b0a0ee0702b4a08e0702b4a00e0702b89fae0702b89f2e0702bc9eae0702c09e0e0702c09d6e07032592b1372381c0db6db55aaca652cd5bab516d2e45cce0702f09d4e0703009d8e0703149dce0703249dee0703309e0e0703409dee0703549dae07036c80000000000000000000000000000000000000000001dee0703609eee0703509fce070344a0ae070338a14e070330a20e070328a2ce07031ca36e070310a40e070304a4ae0702f4a54e0702e0a5ee0702c8a68e0702aca72e070290a7ae07027ca82e070274a8ae07026ca92e070268a9ae070268aa2e070264aa8e070264ab0e070264ab6e070264abce070268ac2e070268ac8e070270acce070274ad0e07027cad6e070280adae070288adee070290ae0e070298ae4e0702a0ae8e0702a8aeae0702b4aece0702bcaeee0702c8af0e0702d8af2e0702e4af4e0702f0af4e070300af6e070310af6e07031caf6e07032caf6e070340af6e070350af6e070368af4e11bd3b46f2f51bc3e46ef389c3e9cce0703512ed389c3edd8e0703312eb379bbe9e6e0703152e72994c1208f279381c0c05b95369b2994c1208e0702ed6e1289441208e0702dd2dd2793c0e06e0702cd2db2693381c0af3b5c964ae0702b0ed12492381c0a93b348e46e07029cec72190b81c0a43b0c8240e070288ebd1f8fb81c0a03adc763ae070278eaf1b8db81c09c3aa381c09a2a8381c0982a6381c0972a3b81c0952a1b81c09329f381c09129c381c08f299381c08d295381c08a291b81c08828f381c0892) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b108_ok : Covered b108 := finish b108c0 (by decide)

def b109 : Box := ⟨224,232,352,384,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b109c0 : Segment b109 0 256 28117 :=
  Segment.checked (readColumns 256 0x27d0f87b81c0a539f43e1ee0702a0e7d269343e1ee0702ad27f318fb81c0ae3a0cd62ee0702c0e873589381c0b33a2cd61ce0702d4e8f3485381c0b83a44ce0ee0702e8e913282381c0bc3a44ca04e0702f8e8f3380381c0c13a34d1fae07030ce8d347db81c0c53a2ccdf2e07031ce8b327b381c0c93a2cc1e8e070359accc4a2cb5e4e07035daece4a2ca9dee070361b0d04a2c9ddae070369b4d34a2c8dd4e07035930804a2c7dcee0703654a774a2c695e722a1c696e6e2a0c697a6b29f471886829dc79926529bc819e63298c99a86126c9805ba5e1701745cae0701709d0e07016c9d6e0701689dce0701689e2e0701689e6e0701649ece0701649f0e0701689f4e0701689f8e07016c9fee07016ca02e070170a06e070174a0ae070178a0ee070180a12e070184a16e07018ca1ae070194a1ce07019ca1ee0701a8a20e0701b4a20e0701bca22e0701c8a22e0701d4a22e0701e4a22e0701f0a20e0701fca1ee07020ca1ce07021ca18e07022ca14e07023ca10e07024ca0ce070260a06e070270a00e0702849fae07029c9f4e0702b09eee0702cca61257a381c0b939b471e0e070304e751575b81c0cb39ec35c6e07036ce7f061a03fc682f61a13b8684e81a1b8c688e01a2381c0dc2a2381c0d82a2b81c0d52a2b81c0d22a2381c0cf2a2381c0cd2a1b81c0ca2a1b81c0c82a1381c0c62a0b81c0c32a0381c0c129fb81c0bf29f381c0bd29eb81c0bc29e381c0ba29d381c0b829cb81c0b729bb81c0b529b381c0b429a381c0b3299381c0b2297b81c0b1296b81c0b0295b81c0af294b81c0ae293381c0ae291b81c0ae290b81c0ad28f381c0ad28db81c0ad28c381c0ad28ab81c0ad289381c0ad287b81c0ad286381c0ae284b81c0ae282b81c0af280b81c0af27f381c0b027d381c0b127ab81c0b2278b81c0b3276381c0ca652d0dc8e070359accb65ad91bab9173381c0bb275381c0be276b81c0c2277b81c0c5278381c0c9278b81c0cc278b81c0d1278381c0d6276b81c0dd200000000000000000000000000000000000000000077381c0d827c381c0d327fb81c0d0283381c0cd286b81c0ca289b81c0c828c381c0c528f381c0c3291b81c0c0294b81c0bd297381c0b9299b81c0b529bb81c0af29e381c0a82a0381c0a12a2b81c09d2a4b81c09b2a6b81c09a2a8b81c0992aa381c0982ac381c0982adb81c0982afb81c0992b1381c0992b2b81c09a2b3b81c09b2b5381c09c2b6381c09e2b7381c09f2b8b81c0a12b9b81c0a32ba381c0a52bb381c0a72bc381c0a92bcb81c0ac2bdb81c0ae2be381c0b12beb81c0b42beb81c0b72bf381c0bb2bfb81c0be2bfb81c0c22bfb81c0c52c0381c0c92c0381c0cd2c0381c0d12bfb81c0d62bfb81c0db2bfb846fceb1bebd06f8fa73381c0d53bdbf5d8e07032cef53b9dbf5e4e0703112f32c9641a0cfc7e3cde6e0702f9aef2b95c160ae0702e52ed50a84ae570582b81c0b55ba53e9f2a954160ae0702c56e52994c1208e0702b52e12894381c0a93b749e4ee070298ed92693381c0a43b4c9248e070284ecf2391b81c09e3b248a44e070270ec32090381c09a3af47e3ee070260eb51d8eb81c0963ab46e36e070250ea5198cb81c0933a745e2ee070244e93148a381c08f3a1b81c08d29eb81c08b29b381c089297b81c086294381c083291b81c08328fb81c0822) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b109_ok : Covered b109 := finish b109c0 (by decide)

def b110 : Box := ⟨232,240,352,384,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b110c0 : Segment b110 0 256 28248 :=
  Segment.checked (readColumns 256 0x9fb81c09e29fc3e1ee070288e811088381c0a53a0c4220e0702a4e852a91b81c0ac3a24c632e0702b8e8d3289b81c0b13a44ca1ce0702d0e933285b81c0b63a54c60ee0702e4e953182b81c0bb3a54c604e0702f4e933180381c0c03a44c9fae070308e91327db81c0c43a44c5f2e07031ce91307b381c0c93a44b9e8e07032ce912b78b81c0d76bb392912877b81c0d86c34128f2576381c0da6d34d28f217539dcee572b81c0db6db59a8f1c73381c0da501f528f17561d8a8b17599c4a87175d1b8a8318601aca7d19631a0a771b66198a6f1e68990a65236b1889b66016f97c5c6e0701789cce0701749d4e0701709dae0701709dee07016c9e4e07016c9e8e07016c9eee07016c9f2e0701709f6e0701709fae0701749fee070178a02e07017ca08e070180a0ce070184a10e070188a14e070190a16e070198a18e0701a4a1ae0701aca1ce0701b8a1ce0701c4a1ee0701d0a1ee0701dca1ee0701e8a1ee0701f4a1ce070204a1ae070210a18e070220a16e070230a12e070240a0ee070250a08e070264a04e0702789fee07028c9f8e0702a09f2e0702b89ece0702d09e6e0702eca671d77b81c0c339c455d4e070334e770c19ec1467cfe19fbd4680ee1a0ba0684e31a1380686e07036ca86e070360a86e070354a86e070348a86e07033ca86e070330a84e070328a84e07031ca82e070314a80e07030ca7ee070304a7ce0702fca7ae0702f4a78e0702eca76e0702e4a72e0702dca70e0702d8a6ce0702d0a6ae0702cca66e0702c8a62e0702c4a5ee0702c0a58e0702bca54e0702b8a50e0702b8a4ae0702b4a46e0702b4a40e0702b0a3ae0702b0a34e0702b0a30e0702b0a2ae0702b0a22e0702b0a1ce0702b0a16e0702b4a10e0702b4a08e0702b4a02e0702b89fae0702bc9f2e0702bc9e8e0702c09e0e0702c49d4e07032592b2371381c0b426f2d85d0e0702e49d8e0702f09dee0702fc9e2e0703089e4e0703189e8e0703249e8e0703349e8e0703489e4e07035c9dee070378800000000000000000000000000000000000000001e0e07035c9f2e070348a02e07033ca0ee070330a1ae070328a26e07031ca32e070314a3ee07030ca48e070300a52e0702f4a5ce0702e8a66e0702d8a70e0702c4a7ae0702aca82e070294a8ae070280a92e070274a9ae07026caa2e070268aaae070264ab2e070264ab8e070264abee070264ac4e070268acae070268ad0e070270ad4e070274adae070278adee070280ae2e070284ae6e07028caeae070294aeee07029caf0e0702a8af4e0702b0af6e0702b8af8e0702c4afae0702d0afce0702dcafee0702ecb00e0702f8b00e070308b00e070314b02e070324b02e070334b02e070344b00e070358b00e07036cb00e21bfbb06fcf51bebe9cee07034cef93b9dbeddae0703292f73a9d3e9eae07030d2f52d96c1a0cf379b81c0bd5bc4b2590683381c0b84bbd46a32b95c160ae0702d16eb2a954160ae0702c12e72994b81c0ac3b8ca250e0702a4edf2793b81c0a53b6c9a4ce07028ced72592b81c0a03b449248e070278ecb2291381c09b3b148642e070264ebf1f8fb81c0973ae47a3ce070254eb11c8e381c0933aac6a34e070244ea1188c381c0903a6381c08e2a3b81c08c2a1381c08a29e381c08729ab81c084296b81c082293b81c0812) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b110_ok : Covered b110 := finish b110c0 (by decide)

def b111 : Box := ⟨224,232,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b111c0 : Segment b111 0 256 26519 :=
  Segment.checked (readColumns 256 0x8b381c0ae289b81c0b0288b81c0b2287b81c0b3286b81c0b5286381c0b7285381c0b8284381c0ba283381c0bc282381c0cf67af4e04e0702fca00e0703049fae07030c9f6e0703149f2e07031c9eee0703249eceb75b81c0cb461d91e8ea75381c0cd4b1b91e4e0703413c69378381c0d252994ddae0703555861374b81c0d959978d765b162164594571681545ac5416d9485be51171b81c050273b81c04f275b81c04e277381c04e278b81c04d27a381c04d27bb81c04d27cb81c04d27e381c04d27fb81c04e280b81c04e281b81c04f282b81c050284381c051285381c052286381c053287381c055288381c056289381c05828a381c05a28ab81c05d28ab81c05f28b381c06228b381c06528bb81c06828bb81c06b28b381c06e28b381c07128ab81c07528a381c079289b81c07d288b81c081287b81c085286381c089285381c08e283b81c093282381c098280b81c09d27f381c0a327db81c0a927c381c0b027ab81c0b729a489e2e0702fce711a76381c0ca39dc49c6e070368e7b0b19f41067efc19fbd0680ee1a03a4680e51a038867ee019fb81c0dc29fb81c0da29f381c0d729f381c0d529eb81c0d329e381c0d129db81c0cf29db81c0cd29d381c0cb29c381c0c929bb81c0c829b381c0c629ab81c0c5299b81c0c3299381c0c2298381c0c1297b81c0c0296b81c0bf295b81c0be294381c0be293381c0bd292381c0bd291381c0bc28fb81c0bc28eb81c0bc28d381c0bc28bb81c0bc28ab81c0bc289381c0bc287b81c0bd286381c0bd284b81c0be283381c0be281b81c0bf280381c0c027eb81c0c127d381c0c227b381c0c3279381c0c4277381c0c4275381c0d369b18dc8e07036db6d56ab251b4cd171381c0d3272381c0d7272381c0dc200000000000000000000000000000000000000000000000078381c0d727d381c0d2281b81c0ce285381c0cb288b81c0c828bb81c0c628eb81c0c3291b81c0c0294b81c0bd297381c0ba299b81c0b629c381c0b229eb81c0ad2a1381c0a72a3381c0a12a5b81c09d2a7b81c09b2a9b81c0992ab381c0992ad381c0982af381c0982b0b81c0982b2381c0992b3b81c0992b5381c09a2b6381c09b2b7b81c09d2b8b81c09e2b9b81c0a02bab81c0a22bbb81c0a42bcb81c0a72bd381c0a92bdb81c0ac2be381c0af2beb81c0b22bf381c0b52bfb81c0b82c0381c0bb2c0381c0bf2c0b81c0c22c0b81c0c62c0b81c0c92c0b81c0cd2c0b81c0d12c0b81c0d52c0381c0da2c03806fee51bf3bc6faf71be3f9cce070354ef70376381c0cc3bcc19e0e070314eef3f9fc21eae0703012ed3f9fc25f4e0702ed2e93f9fc29fee0702dd2e33d9ec2a0ce0702d12df4ba5c9e4f158ac0e06e0702c5adb49a4c9a4d148a40e06e0702b9ad52592c0a04e0702ad2d1249240a04e0702a52cb229140602e07029d2c52190c0200e0702952bd1f8fb81c0a43ad4ee771d8eb81c0a34ab4e2711b8db81c0a24a84a248e070284e8d3790381c0a038f381c0a028eb81c09f28eb81c09f28e381c09f28db81c0a028d381c0a028cb81c0a128bb81c0a328ab81c0a528a381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b111_ok : Covered b111 := finish b111c0 (by decide)

def b112 : Box := ⟨232,240,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b112c0 : Segment b112 0 256 26570 :=
  Segment.checked (readColumns 256 0x232e0702aca2ce0702b4a28e0702bca24e0702c4a1ee0702c8a1ce0702d0a18e0702d8a14e0702e0a10e0702e8a0ce0702eca08e07033d9ebd381381c0d0682fce00e0703049fae07030c9f6e0703149f2e07031c9eee0703249eaea75381c0cb379ba5d2e07033522744793a5d2e070341366d477b81c0d3519a0ddae0703595464374381c0da59184d765e16116c5905916715c5a85616c9505bc53171381c052273381c051274b81c050276b81c050278381c04f279b81c04f27ab81c04f27c381c04f27db81c04f27eb81c04f280381c050281381c050282381c051283381c052284b81c053285b81c055286b81c056287b81c058288381c059289381c05b289b81c05e28a381c06028ab81c06328ab81c06628ab81c06928ab81c06c28ab81c06f28a381c07328a381c076289b81c07a288b81c07e287b81c082286b81c086285b81c08a284b81c08f283381c094281b81c099280381c09e27eb81c0a427d381c0aa27bb81c0b127a381c0b9298c89e0e070304e6d1975381c0cc39cc446770a19e40c67afb19f3cc67eed19fba067ee419fb8467ee070378a7ce07036ca7ce070364a7ae07035ca7ae070350a78e070348a76e070340a76e070338a74e070330a72e070328a70e070324a6ce07031ca6ae070314a68e070310a66e070308a62e070304a60e070300a5ce0702fca58e0702f8a54e0702f4a50e0702f4a4ae0702f0a46e0702f0a42e0702eca3ce0702eca38e0702eca32e0702eca2ee0702eca28e0702eca22e0702eca1ee0702eca18e0702f0a12e0702f0a0ce0702f4a06e0702f49fee0702f89f8e0702fc9f2e0703009eae0703049e2e0703089dae07030c9d2e070349a4c4371381c0dd6eb69b4d369b195b8ca172b81c0ce273b81c0d3274381c0d7273b81c0dc20000000000000000000000000000000000000000000000079381c0d627e381c0d1282381c0ce285b81c0cb289381c0c828c381c0c528f381c0c3292381c0c0295381c0bd297b81c0ba29a381c0b729cb81c0b329f381c0ae2a1b81c0a92a3b81c0a32a5b81c09f2a7b81c09c2a9b81c09b2abb81c09a2adb81c0992af381c0992b1381c0992b2b81c0992b4381c09a2b5b81c09a2b6b81c09b2b8381c09d2b9381c09e2ba381c0a02bb381c0a22bc381c0a42bcb81c0a62bdb81c0a92be381c0ac2beb81c0af2bf381c0b22bfb81c0b52c0381c0b82c0b81c0bb2c0b81c0be2c1381c0c22c1381c0c52c1381c0c92c1381c0cd2c1381c0d12c1381c0d52c0b81c0da2c0b80700e61bfbc06fcf81bebf9cee07034cef90276b81c0ca3bd415e2e070310ef33f9fc19eee0702fd2ef3e9f419f8e0702e92eb2a9545e2f0e87426130582b81c0b67b9d3a9d2994c1208e0702cd6e34ca64a2510482381c0b05b7d2e972793c0e06e0702b56d9269340e06e0702a92d52592c0a04e0702a12cf2391b81c0a63b248a44e070294ec32090381c0a33aec7a3ce070288eb11c8e381c0a13a9c6632e070280e9b3198c5a2ce07027d27f3993b81c09f391b81c09e290b81c09e28fb81c09e28f381c09e28eb81c09f28e381c0a028cb81c0a128bb81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b112_ok : Covered b112 := finish b112c0 (by decide)

def b113 : Box := ⟨224,232,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b113c0 : Segment b113 0 256 28096 :=
  Segment.checked (readColumns 256 0x26ee070290a58e07029ca44e0702a8a38e0702b0a2ee0702bca26e0702c4a913c87b81c0b33a5cea18e0702d8e993884b81c0b83a6cde0ce0702e8e9b3782381c0bc3a64de04e0702fce9b377fb81c0c13a6cd9fae07030ce9b357d381c0c53a74c9f0e070320e9d307ab81c0d56ab2929d2d79b81c0d66b33129f2a78381c0d86c33d29f26773a9d4e773b81c0d96cb4918807a7c89d6e572b81c0db6db5536756a7c75d0e472381c0dc6e3614c6e6a7c615e6a2a745d6e662a64597a632a5c5986612a4c5d925f2a3c5d9c5d2a2c61a65b2a1469b05929fc71b85829e479c05729c485c8e070158e652773b81c055375381c055276b81c054278381c054279381c05427ab81c05427bb81c05427cb81c05527db81c05527eb81c05627fb81c057280b81c058281381c059282381c05b283381c05c284381c05e284b81c061285381c063285b81c066285b81c069286381c06b286381c06e286381c072286381c075286381c078286381c07c285b81c080285381c084284b81c088283b81c08c283381c090282381c095281381c09a27fb81c09f27eb81c0a527d381c0ab27c381c0b127a381c0b8278381c0c0295c95d8e070328e691771b81c0da39c4386730719dbfc678f719f3c067eea1a0398680e21a0b81c0de2a0b81c0db2a0b81c0d82a0b81c0d52a0b81c0d32a0381c0d02a0381c0ce29fb81c0cb29fb81c0c929f381c0c729eb81c0c529e381c0c329db81c0c129d381c0bf29c381c0be29bb81c0bc29b381c0bb29a381c0b9299381c0b8298381c0b7297381c0b6296381c0b5295381c0b4294381c0b4292b81c0b3291b81c0b2290381c0b228f381c0b228db81c0b228c381c0b128ab81c0b1289381c0b1287b81c0b2286381c0b2284381c0b2282b81c0b3280b81c0b327f381c0b427d381c0b527b381c0b5278b81c0b6276381c0cc662dcdcae07035daecd66ae51b8bc172b81c0bf274b81c0c2276381c0c5277381c0c9277b81c0cd278381c0d1277b81c0d5276b81c0dc2000000000000000000000000000000000000000000077b81c0d727cb81c0d2280b81c0cf284381c0cc287381c0c928ab81c0c728db81c0c5290381c0c3293381c0c1295b81c0bf298381c0bc29ab81c0b929d381c0b629fb81c0b22a2381c0af2a4381c0aa2a6381c0a62a8381c0a32aa381c0a02ac381c09f2ae381c09e2afb81c09d2b1381c09d2b2b81c09d2b4381c09d2b5b81c09e2b7381c09f2b8381c0a02b9381c0a22ba381c0a32bb381c0a52bc381c0a72bd381c0a92be381c0ab2beb81c0ae2bf381c0b02c0381c0b32c0b81c0b62c0b81c0b92c1381c0bd2c1b81c0c02c1b81c0c42c1b81c0c72c1b81c0cb2c1b81c0cf2c1b81c0d32c1b81c0d82c1b81c0dd2c138c704ed1c0bd8700fc73381c0d53bfc05d8e07032cefd0278b81c0c43be4fe7f027c381c0be4bdcb65b06833f1f8f379b81c0b86bccb2590683381c0b44bbd46a32b95c160ae0702c16eb2a954160ae0702b12e72994c1208e0702a52e3289441208e0702992df2793b81c0a33b649a4ce070280ed52592b81c09e3b3c8e46e070270ec92291381c09a3b048240e070260eb91e8f381c0963ac47238e070250ea91a8d381c0933a745e2ee070244e91148a381c08f3a0381c08e29b381c08c298381c08a295b81c088293381c085291381c08528fb81c0862) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b113_ok : Covered b113 := finish b113c0 (by decide)

def b114 : Box := ⟨232,240,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b114c0 : Segment b114 0 256 28239 :=
  Segment.checked (readColumns 256 0x9e381c09e29d381c0a2299381c0a5292381c0a828eb81c0aa28c381c0ad2a34f626e0702c0e953a88381c0b23a64e218e0702d0e9b3784b81c0b73a74da0ee0702e4e9d3682381c0bb3a74da04e0702f8e9d367fb81c0c03a74d5fae07030ce9f337d381c0c53a7cc5f0e07031ce9f2e7ab81c0ca3a84ade6e070359accc4a84a1e0e070361b0cf4a8491dae070365b2d24a8481d6e572b81c0db6db552c7b6a846dcee371b81c0dd6eb6544736a84595a6d2a7c55686a2a745174662a645180642a54518c612a4c55965f2a3c55a05d2a245daa5c2a1461b45a29fc69bc5929e471c4e070160e711f72b81c057399491d2e07015cdd8e0701589dce0701589e2e0701589e6e0701589eae0701589eee0701589f2e07015c9f6e0701609fae0701649fee070168a02e07016ca06e070170a0ae070178a0ce070180a0ee070188a10e070194a12e07019ca14e0701a8a14e0701b4a16e0701c0a16e0701cca16e0701d8a16e0701e8a14e0701f4a14e070204a12e070214a10e070224a0ce070234a0ae070248a06e070258a02e07026c9fee0702849f8e0702989f4e0702b09eee0702cc9e6e0702e89dee0703089d4e070334a631719ac3866f0619cbf8674f619e3bc67aea19f39467ce119fb81c0de29fb81c0db2a0381c0d82a0381c0d52a0381c0d229fb81c0cf29fb81c0cd29f381c0cb29eb81c0c929eb81c0c629e381c0c429db81c0c229d381c0c029cb81c0bf29bb81c0bd29b381c0bb29ab81c0ba299b81c0b8298b81c0b7297b81c0b6296b81c0b5295b81c0b4294b81c0b3293b81c0b3292381c0b2291381c0b128fb81c0b128eb81c0b128d381c0b128bb81c0b028a381c0b0288b81c0b0287381c0b1285b81c0b1284381c0b1282381c0b2280b81c0b227eb81c0b327cb81c0b327ab81c0b4278381c0b5275381c0cb65ad8dc4e070379bcdb6db59accc662dd9bcba173b81c0bd275b81c0c0277381c0c3278381c0c6279381c0c9279b81c0cd279b81c0d1279381c0d6277b81c0dd200000000000000000000000000000000000000000078b81c0d627d381c0d2281381c0ce284b81c0cb287b81c0c928ab81c0c628db81c0c4290b81c0c2293b81c0c1296381c0bf298b81c0bc29b381c0ba29db81c0b72a0381c0b32a2381c0b02a4b81c0ac2a6b81c0a82a8b81c0a52aab81c0a22acb81c0a02ae381c09f2b0381c09e2b1b81c09d2b3381c09d2b4b81c09e2b6381c09f2b7381c0a02b8b81c0a12b9b81c0a22bab81c0a42bbb81c0a52bcb81c0a72bdb81c0a92be381c0ac2bf381c0ae2bfb81c0b02c0381c0b32c0b81c0b62c1381c0b92c1b81c0bd2c2381c0c02c2381c0c32c2381c0c72c2381c0cb2c2381c0cf2c2381c0d32c2381c0d82c2381c0dd2c1b90706ee1c13dc702fc74381c0d23c0401dae070324eff3f9fc01e6e0703092fb3e9f3fdf6e0702f12f92e9741e0ef379b81c0b75bd4b65b0683381c0b34bc4b2590683381c0af4bbd46a32b95c160ae0702ad6eb62b153e9f2a954160ae0702a1ae52994b81c0a53b84a250e070288edd2793b81c0a03b5c964ae070274ed12492381c09b3b2c8a44e070264ec52190b81c0973af47e3ee070254eb51d8eb81c0933ab46e36e070248ea3188c381c0903a645a2ce070238e8d1389b81c08d39fb81c08b29bb81c088298b81c086295381c083292b81c0832) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b114_ok : Covered b114 := finish b114c0 (by decide)

def b115 : Box := ⟨224,232,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b115c0 : Segment b115 0 256 26159 :=
  Segment.checked (readColumns 256 0x230e0702b0a2ce0702b4a28e0702bca24e0702c0a20e0702c8a1ce0702d0a1ae0702d8a16e0702dca10e0703359ab9383381c0bb282381c0bd281381c0bf27fb81c0c127eb81c0c327db81c0c527cbb1d8e07031cdeeeb75b81c0c9461b91eaea75381c0cc4a99d1e6e07033d3a62378b81c0d15197cddce070355545b375381c0d859160d745616114c590511671405a84e16c9345bc4c171381c04b273381c04a274b81c049276b81c049278381c048279b81c04827ab81c04827c381c04827db81c04827eb81c04927fb81c049280b81c04a281b81c04b282b81c04c283b81c04d284b81c04f285b81c050286b81c052287381c054288381c056288381c058288b81c05b288b81c05e289381c061289381c064289381c067288b81c06a288b81c06e288381c072287b81c075287381c079286b81c07e285b81c082284b81c086284381c08b283381c090281b81c095280b81c09b27fb81c0a127e381c0a727cb81c0ae27ab81c0b5278b81c0be276381c0c9298479c6e070368e691519b4346710519cbf4674f719dbc4676ed19dba4676e619db8c676e019d381c0de29d381c0dc29cb81c0d929cb81c0d729c381c0d529bb81c0d329b381c0d129b381c0d029ab81c0ce299b81c0cc299381c0cb298b81c0c9298381c0c8297381c0c7296b81c0c6295b81c0c5294b81c0c4293b81c0c3292b81c0c3291b81c0c2290381c0c228f381c0c128e381c0c128cb81c0c128bb81c0c128a381c0c1289381c0c1287b81c0c1286381c0c1284b81c0c1283381c0c2281b81c0c2280381c0c327eb81c0c427d381c0c527b381c0c5279381c0c6277381c0c7275381c0d46a320dc8e07036db6d66b32d1b0d11703685c6e07036c80000000000000000000000000000000000000000000000001e0e07035c9f6e070348a08e070338a18e070328a26e070320a32e070314a3ee07030ca4ae070304a56e0702f8a62e0702f0a6ce0702e4a76e0702dca80e0702cca8ae0702c0a92e0702b4a9ce0702a4aa4e070294aace07028cab4e070280abce07027cac2e070278ac8e070274ad0e070274ad6e070274adae070274ae0e070278ae6e07027caeae070284aeee070288af2e070290af6e070298af8e0702a4afce0702acafee0702b8b00e0702c4b02e0702d0b04e0702dcb06e0702e8b08e0702f4b08e070300b0ae070310b0ae07031cb0ae07032cb0ae07033cb0ae07034cb08e07035cb08e070370b06e11c1ba0704f11c0be47010173381c0d53bf419d8e07032cefb0a78b81c0c53bdc35eae0702fcef30f7cb81c0ba3bbd1289117f381c0b64bad0e871281381c0b34b9d0e871483b81c0b04b850e871685b81c0ad4b6d0a852c96486431c8e45e20e0702aded756ab50a852d96c8e47198a381c0a87b457abd54aa506832d96c6a32e070299ec941a0cc2611f8d381c0a55b0d0a853399c9236e07028d6bb43a1caa38e0702892af43a1cc238e0702852a1398eb81c0a038eb81c09f28eb81c09f28eb81c09e28eb81c09e28eb81c09e28e381c09e28e381c09f28db81c0a028cb81c0a128c381c0a328b381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b115_ok : Covered b115 := finish b115c0 (by decide)

def b116 : Box := ⟨232,240,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b116c0 : Segment b116 0 256 26278 :=
  Segment.checked (readColumns 256 0x236e0702a4a32e0702a8a2ce0702b0a28e0702b8a24e0702c0a20e0702c8a1ee0702cca1ae0702d4a16e0702dca12e0702e4a0ce0703399cbb382381c0bd281381c0bf27fb81c0c127eb81c0c327db81c0c527cbb1d8e070351a8ce6731d5eeeb75b81c0ca429d91eaea75381c0cc489b11e6e974b81c0cf4d1991e2e0703494262377381c0d554978dd2e070365625b35c9605825616395059a521691405ae4f16e1385c04c172381c04c274381c04b275b81c04a277381c04a278b81c04a27a381c04a27bb81c04a27cb81c04a27e381c04a27f381c04b280381c04c281381c04c282381c04e283381c04f284381c050285381c052285b81c053286b81c055287381c057287b81c05a288381c05c288381c05f288381c062288381c065288381c068288381c06c288381c06f287b81c073287381c077286b81c07b286381c07f285381c083284b81c088283b81c08c282b81c092281381c097280381c09c27f381c0a227db81c0a927c381c0b027a381c0b7278381c0c0275b81c0cb296c786651519a43066d0419c3f0672f619cbc0674ec19d3a0674e519d388674e019cb81c0dd29cb81c0db29c381c0d929c381c0d629bb81c0d429b381c0d229b381c0d129ab81c0cf29a381c0cd299381c0cc298b81c0ca298381c0c9297b81c0c7296b81c0c6296381c0c5295381c0c4294381c0c3293381c0c2292381c0c2291381c0c128fb81c0c128eb81c0c028db81c0c028c381c0c028b381c0bf289b81c0bf288b81c0bf287381c0c0285b81c0c0284381c0c0282b81c0c1281381c0c127fb81c0c227e381c0c227cb81c0c327ab81c0c4279381c0c5276b81c0c5274b81c0d369b18dc4e06fb75bada6d351a8c856db305c8e0703449cce0703589cee0703688000000000000000000000000000000000000000000000001e6e07036db6d86bb551fae070344a0ae070334a1ae070328a28e07031ca34e070314a40e070308a4ce070300a58e0702f8a62e0702f0a6ee0702e4a78e0702dca82e0702d0a8ce0702c4a94e0702b4a9ee0702a8aa6e07029caaee070290ab6e070284abce070280ac4e070278acae070278ad0e070274ad6e070274adce070278ae2e070278ae6e070280aece070284af0e070288af4e070290af8e070298afae0702a0afee0702acb00e0702b8b02e0702c4b04e0702ccb06e0702d8b08e0702e8b0ae0702f4b0ae070300b0ce070310b0ce07031cb0ce07032cb0ce07033cb0ce07034cb0ce07035cb0ae070370b0ae11c23a0706f21c13e87030174381c0d33c0419dae070328efd0979381c0c33be42dece0702f8ef744a2435f6e0702e52f343a1c3a00e0702d92ed42a143e0ae0702c92e94fa7caa55178bc3a1d0582b81c0af7b95369b2994c5a2d0482381c0ac6b7c9e4f158ac0e06e0702a96db269340e06e0702a12d52592c0a04e0702992cf2391c0602e0702912c742a148642e07028d2bf3f9fc7e3ee0702852b73c9e4b2591d8eb81c0a05aacba48e07027ce993a91381c09f390b81c09e290b81c09e290381c09d28fb81c09d28fb81c09e28f381c09e28eb81c09f28db81c0a028cb81c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b116_ok : Covered b116 := finish b116c0 (by decide)

def b117 : Box := ⟨224,232,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b117c0 : Segment b117 0 256 28285 :=
  Segment.checked (readColumns 256 0x96381c0a3293381c0a6290381c0a828e381c0ab28c381c0ad28a381c0af2a4d1222e0702c4e9d3f87381c0b43a84f616e0702d8ea33c84b81c0b83a8cf20ce0702e8ea53b82381c0bd3a9cea02e0702fcea7387fb81c0c13aa4d9f8e070310eab337cb81c0c63ab4c1eee070351a8c84ab4b5e8e070359accb4abca9e2e07035daece4abc99deeb75b9dcee070365b2d1491cdeaf2176399cce070369b4d44e9b1aaf1c74391c8e070371b8d853199aaf1757988aad155b97caab145e174aa91361168aa71364160aa51366958aa11369154a9f136b94ca9b146d948a97156f944a931671b81c0503a3c5dcce070140e891974b81c04f3a0c6dd8e07013ce7d1d77b81c04f39dc81e2e07013ce6b2579b81c04f37ab81c04f27bb81c05027cb81c05027db81c05127eb81c05227f381c053280381c055281381c056282381c058282b81c05a283381c05c283b81c05f284381c062284b81c064284b81c067285381c06b285381c06e285381c071285381c075284b81c079284b81c07c284381c081283b81c085283381c089282b81c08e282381c093281381c098280381c09d27f381c0a327db81c0a927c381c0af27ab81c0b7278b81c0bf276381c0c9271b81c0da29547466112199c2466d0019c3e4672f319dbb4676e919e39467ae119eb81c0de29eb81c0db29eb81c0d929eb81c0d629eb81c0d429e381c0d129e381c0cf29db81c0cd29d381c0cb29cb81c0c929c381c0c729bb81c0c529b381c0c329ab81c0c229a381c0c0299381c0bf298b81c0bd297b81c0bc296b81c0bb295b81c0ba294b81c0b9293b81c0b8292381c0b8291381c0b728fb81c0b728eb81c0b628d381c0b628c381c0b628ab81c0b6289381c0b6287b81c0b6286381c0b6284381c0b6282b81c0b6281381c0b727f381c0b727d381c0b827b381c0b8278b81c0b9276381c0cd66ae8dcae070371b8d76bb399cbc56e2fc5cae0703089d2e0703149d8e0703249dae0703309dce0703409dce0703549d8e070368800000000000000000000000000000000000000000001e0e07035c9f4e070348a04e070338a14e07032ca20e070320a2ee070318a3ae070310a46e070308a50e070300a5ce0702fca66e0702f4a70e0702eca7ae0702e4a84e0702d8a8ee0702d0a96e0702c4aa0e0702b8aa8e0702acab0e0702a0ab8e070298abee070290ac6e070288acce070284ad2e070284ad8e070284adee070284ae2e070288ae8e07028caece070290af0e070298af4e07029caf8e0702a4afce0702acb00e0702b4b02e0702c0b04e0702c8b08e0702d4b08e0702e0b0ae0702ecb0ce0702fcb0ce070308b0ee070318b0ee070324b0ee070334b0ee070344b0ee070354b0ee070368b0ee01c339870aef1c2be0708ff73b81c0d53c1411d8e070328f030778b81c0c33c051289087bb81c0bd4bf50e87097e381c0b84be5068324924562b0e8742a150782b81c0b38bd4b65b0683381c0af4bc4b2590683381c0ac4bb4ae570582b81c0a84ba4aa550582b81c0a54b957ebf4da6ca6530482381c0a26b7c9e4ee070280ed92693381c09d3b4c9248e07026cecd2391b81c0993b148642e07025cebd1f8fb81c0963ad4763ae070250ea91a8d381c0933a745e2ee070244e871188b81c09039a381c08e297b81c08d295b81c08b294381c08a292b81c088291381c08a28fb81c08e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b117_ok : Covered b117 := finish b117c0 (by decide)

def b118 : Box := ⟨232,240,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b118c0 : Segment b118 0 256 28406 :=
  Segment.checked (readColumns 256 0x268e070278a5ae070284a4ee070290a42e07029ca38e0702a4a30e0702aca28e0702b8a994188b81c0b03a7cfa1ce0702c8ea33d85b81c0b53a8cf212e0702dcea53b83381c0ba3a9cee08e0702f0ea73980b81c0be3aa4e1fee070304eab357e381c0c33ab4cdf2e070318ead307bb81c0c83abcb1e8e070359accb4abca1e2e07035daece4ac491dce070361b0d0451f16b12076399cce070369b4d44c9c1ab11b73b81c0dc6e361466a5ac4555a662abc4d68622ab44974602aac49805d2aa4458a5b2a9c4596592a8c45a0572a8445a8562a7449b2542a6449ba532a544dc0522a4455c8e070144e8d1674381c0513a1c61d6e070144e811a76b81c05039ec71e0e070140e731f79381c050399c99e8e070144dece0701449f0e0701489f2e07014c9f6e0701509fae0701549fee070158a00e070160a04e070164a08e07016ca0ae070178a0ce070180a0ee07018ca0ee070198a10e0701a4a10e0701b0a12e0701bca12e0701cca12e0701d8a10e0701e8a10e0701f8a0ee070208a0ce070218a0ae070228a08e07023ca06e070250a02e0702649fee0702789fae0702909f4e0702a89eee0702c49e8e0702e09e0e0703049d6e07033080259131984246670019abe066ef219c3b4672e919d394676e119db81c0de29e381c0db29e381c0d829e381c0d629db81c0d329db81c0d129d381c0cf29d381c0cc29cb81c0ca29c381c0c829bb81c0c629b381c0c429ab81c0c329a381c0c1299b81c0bf298b81c0be298381c0bd297381c0bb296381c0ba295381c0b9294381c0b8293381c0b8291b81c0b7290b81c0b628f381c0b628e381c0b528cb81c0b528bb81c0b528a381c0b5288b81c0b5287381c0b5285b81c0b5283b81c0b5282381c0b5280b81c0b627eb81c0b627cb81c0b727ab81c0b7278381c0b8275381c0cd66ae4dc4e070371b8d76bb359aba56eaf45cee0703009d6e07030c9dce0703189e0e0703249e2e0703349e2e0703449e2e0703549dee07036c80000000000000000000000000000000000000000001e4e07036db6d86c3551f8e070344a08e070334a16e070328a22e070320a30e070318a3ce070310a46e070308a52e070300a5ee0702f8a68e0702f4a72e0702eca7ce0702e4a86e0702dca90e0702d0a98e0702c8aa0e0702bcaa8e0702b0ab0e0702a4ab8e07029cac0e070294ac6e07028cacee070288ad4e070284adae070284ae0e070288ae4e070288aeae07028caeee070294af2e070298af6e0702a0afae0702a4afee0702acb00e0702b4b04e0702c0b06e0702c8b08e0702d4b0ae0702e0b0ce0702ecb0ee0702f8b0ee070308b10e070314b10e070324b10e070334b10e070344b10e070354b10e070368b10e01c3b9870ef01c33e470aff74381c0d23c240ddae070324f050679b81c0c23c0d0e87067c381c0bc4bfd0a850580381c0b74bf4be5f0783b81c0b24be556ab2e9741e0ee0702b96f553a9cb65b0683381c0ab5bc54aa52c9641a0ce07029d6eb2a954160ae0702912e72994b81c0a23b8ca250e07027cedd2793b81c09d3b5c964ae07026ced12492381c0993b248a44e07025cec12090381c0953ae47a3ce07024ceaf1b8db81c0923a946632e070240e97158ab81c08f3a0b81c08d29c381c08c299381c08a296b81c088294b81c086292b81c0882) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b118_ok : Covered b118 := finish b118c0 (by decide)

def b119 : Box := ⟨224,240,384,416,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b119c0 : Segment b119 0 256 27014 :=
  Segment.checked (readColumns 256 0x276e070260a76e070270a76e070280a76e070294a76e0702a4a76e0702b0a76e0702c0a76e0702d0a76e0702dca770d86b81c0bb39dc361ae0702f8e770d86b81c0c139d48e470c80381c0c549d4964b1a8d441f0e0703216731179b81c0cb39c445dee070338e6d1176381c0d0399c49d4e07034ce611474381c0d6396c59cce070360e531972b81c0da391c71c6e070370c000000000017ca01652605a89316ea3c5c6e0702309cce0702289d2e0702209d8e07021c9dee0702189e2e0702149e8e0702149eee0702149f4e0702149fae070214a00e070214a06e070218a0ee070220a12e070228a16e070230a1ce070238a20e070240a24e070248a2ae070250a30e07025ca36e070264a40e07026ca4ae070278a530482381c0a1396c1a0ce07028ce610884381c0a6399c2612e0702a4e6d0b85b81c0ad39bc2e16e0702c0e730c86381c0b439dc361b0180bd9ece0702e16790e8740a04f77bb81c0bc59ebf5ece070304e7cfe78381c0c63a047e3efe75b81c0cc4a0c8240ff73381c0d34a1bfdc0de2a23f868afa1a2bc468ce11a3381c0db2a3381c0d62a3b81c0d22a3b81c0ce2a3b81c0ca2a3b81c0c72a3b81c0c32a3b81c0c02a3b81c0bd2a3381c0ba2a3381c0b62a3381c0b42a2b81c0b12a2381c0ae2a2381c0ab2a1b81c0a92a1381c0a62a0381c0a429fb81c0a229f381c0a029e381c09e29d381c09d29c381c09b29b381c09a29a381c099299381c098297b81c097296b81c096295381c095293b81c095292381c094291381c09428fb81c09328db81c09328c381c09328ab81c093289381c093287381c093285b81c093283b81c093281b81c09327fb81c09427db81c09427b381c095279381c096276381c096272381c0ce672f1789746f2645bc9b174b81c09d277381c09f278b81c0a227ab81c0a427bb81c0a727cb81c0aa27db81c0ad27eb81c0b027f381c0b327fb81c0b627fb81c0b927fb81c0bd27fb81c0c127fb81c0c527eb81c0ca27db81c0cf27c381c0d5279381c0de200000000000000000000000000000000074381c0dc276b81c0da279381c0d727bb81c0d527e381c0d2280b81c0ce283381c0ca285381c0c35a28ce1ee0702f97cb65b2b55a9c589b81c0bd5ea64e30e0702ed769638e381c0ba5d250e42e0702e97493392b81c092294b81c092296b81c092298b81c09329ab81c09329cb81c09329eb81c0932a0b81c0942a2381c0942a3b81c0952a5b81c0962a7381c0972a8381c0982a9b81c09a2aab81c09c2abb81c09d2acb81c09f2adb81c0a12aeb81c0a32afb81c0a52b0b81c0a72b1381c0a92b2381c0ac2b2b81c0ae2b3381c0b12b4381c0b42b4b81c0b72b5381c0ba2b5b81c0bd2b5b81c0c12b6381c0c52b6381c0c92b6b81c0cd2b6b81c0d22b6b81c0d82b638c6d8ee1b64b258ed2b5cae56ec73381c0d64b54964b02813c5e2e0703396d3249240a04e07031d2d1249240a04e0703092cf2391b81c0bd3b2c8a44e0702e0ec72190b81c0b43b1381c0b12b0381c0ad2af381c0aa2adb81c0a72acb81c0a42abb81c0a12aa381c09f2a9381c09c2a7b81c09a2a6b81c0982a5381c0962a3b81c0942a2381c0922a1381c09029fb81c08e29e381c08c29cb81c08a29ab81c088298b81c086296b81c0862) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b119_ok : Covered b119 := finish b119c0 (by decide)

def b120 : Box := ⟨224,240,416,448,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b120c0 : Segment b120 0 256 27280 :=
  Segment.checked (readColumns 256 0x288e070234a8ae070244a8ce070254a8ce070264a8ee070274a90e070284a90e070294a92e0702a0a92e0702b0a94e0702c0a94e0702cca96e0702dca97158ab81c0ba3a5c562ae0702f8e97158ab81c0c13a5c562afa7d381c0c54a54562afa7d381c0c84a548e47108841a0cfd7a381c0cb6a4bf9dce07033ce90fd74b81c0d23a33f5cce070358e8afd71b81c0da3a23f4686fa1a0bd867ef319ebbc676ec19cbac66ceb199bb0660ef1963cc64ef8190bfc62f09100005f29458c9f171381c0dd66a6cdc6e070371aa98372381c095272b81c094273b81c093275381c093276b81c093278381c095279381c09727a381c09927b381c09a27c381c09c27d381c09e27e381c0a027eb81c0a127f381c0a327fb81c0a5280381c0a7280381c0a9280381c0ab280381c0ad27fb81c0b027eb81c0b328fc49f6e0702d4e490f7cb81c0b9394431ece0702f0e550b79b81c0c0396429e0e070310e5f2592c72390976381c0c85994763b0974b81c0ce49a421cce070350e6f0670378a730319dbf8678f719eba067ce070378a7ee070364a80e070354a82e070344a82e070334a82e070328a84e070318a84e07030ca84e070300a84e0702f4a84e0702e4a84e0702d8a84e0702cca84e0702c0a82e0702b8a82e0702aca80e0702a0a7ee070298a7ce07028ca7ae070284a78e070278a76e070270a74e070268a70e070260a6ce07025ca68e070254a64e070250a5ee07024ca5ae070248a54e070244a4ee070240a4ae07023ca44e07023ca3ee070238a36e070238a30e070234a2ae070234a22e070234a1ce070230a14e070230a0ce070230a04e0702309fae0702309f0e0702309e6e0702349dae0702349cae07033198b75ba391be8f16f2405d4e0702489e0e07024c9e8e0702549f0e07025c9f6e0702649fce070270a00e070278a06e070280a0ae070288a0ce070294a10e0702a0a12e0702a8a14e0702b4a16e0702c0a16e0702cca18e0702d8a18e0702e4a16e0702f4a14e070304a12e070314a10e070324a0ae070338a04e0703509fae0703689e6e510000000000000000000000000073381c0dc275381c0da277381c0d8279381c0d727b381c0d627d381c0d427f381c0d2281b81c0cf283b81c0cc286381c0c9288381c0c428ab81c0be28cb81c0b428f381c0a8291381c0a4293b81c0a1295b81c0a0297b81c09f299b81c09e29bb81c09d29db81c09d29fb81c09d2a1381c09d2a3381c09d2a4b81c09e2a6381c09f2a7b81c0a02a8b81c0a12a9b81c0a32ab381c0a42ac381c0a62ad381c0a72ae381c0a92aeb81c0ab2afb81c0ad2b0b81c0af2b1381c0b12b2381c0b42b2b81c0b62b3381c0b92b3b81c0bc2b4381c0bf2b4b81c0c22b5381c0c62b5b81c0ca2b5b81c0ce2b6381c0d32b6381c0d82b6b8c6daee1b6cb65aed2b63adcee070358ed9269340e06f178b81c0cd5b5c964b0281381c0c64b54964b0281381c0c04b4c9248e0702eced12492381c0b73b3381c0b22b2b81c0ae2b1b81c0aa2b0b81c0a72afb81c0a32aeb81c0a02adb81c09d2acb81c09a2abb81c0982aab81c0952a9381c0922a8381c0902a6b81c08d2a5b81c08b2a4b81c0892a3381c0862a2381c0842a0b81c08229f381c08029d381c07e29bb81c07d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b120_ok : Covered b120 := finish b120c0 (by decide)

def b121 : Box := ⟨224,240,384,416,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b121c0 : Segment b121 0 256 28449 :=
  Segment.checked (readColumns 256 0x28ce070244a8ee070258a90e07026ca90e070280a92e070294a94e0702a4a94e0702b4a97158ab81c0b03a5c562ae0702d0e97158ab81c0b73a645a2ce0702ece99168b3edf6e0702f92972b95c6e370b81b81c0c15a5cb2591d8ec562b0e7db81c0c46a543deee07031ce931079b81c0ca3a4441e0e070334e8f2c96445dce07033d28b2b95c45d8e0703492891275381c0d53a1c45cee07035ce830f72b81c0da3a043067f0819ec146750619bc206670a197438651151582585768e161a2059684168a045b07f16e9f05c4e0701ec9cae0701e89d0e0701e49d6e0701e09dae0701e09e0e0701dc9e4e0701dc9eae0701dc9f0e0701e09f4e0701e09fae0701e4a00e0701e8a06e0701f0a0ae0701f8a0ee070200a10e070208a14e070214a16e07021ca1ae070228a1ce070230a20e07023ca22e070248a26e070254a2ee070260a43108840200e07026d24d148a40e06e0702792530482381c0a139641a0ce070294e5d0783b81c0a93984b65b2b95c9a4d1c8e42210f47a381c0ad89949a4d1b8dc15fee0702c566928944763b077d381c0b659bc8241097ab81c0bb49cc86430a78b81c0c149e42ddae07031ce7d0974b81c0cf3a0415c4e070370e85011a1bec688f31a2ba468ce01a3381c0db2a3b81c0d72a3b81c0d22a3b81c0cf2a4381c0cb2a4381c0c82a4381c0c52a3b81c0c12a3b81c0be2a3b81c0bb2a3b81c0b82a3381c0b62a2b81c0b32a2b81c0b02a2381c0ae2a1b81c0ab2a1381c0a92a0381c0a729fb81c0a529eb81c0a429e381c0a229d381c0a029bb81c09f29ab81c09e299b81c09d298381c09c297381c09b295b81c09b294381c09a293381c09a291b81c099290381c09928e381c09928cb81c09828b381c098289b81c098287b81c098285b81c098284381c099282381c099280381c09927db81c09a27bb81c09a279381c09b276381c0be5f26cdcae07033d9ebe5f2711bc9e16ea805d2e0702889dae0702949e2e07029c9e8e0702a89eee0702b49f2e0702c09f6e0702cc9f8e0702d89fce0702e49fce0702f49fee0703009fee0703109fce0703209fae0703349f6e0703489f0e0703649e2e21000000000000000000000000000000000076381c0d9279381c0d627c381c0d327f381c0d1281b81c0cf284381c0cd286b81c0ca289381c0c628b381c0c228db81c0bb290381c0c361ad168a5492381c0c06027ce52e0702f97c9c396b81c0bd5ea64e64e070260a6ce070260a74e07025ca7ce07025ca84e07025ca8ce07025ca92e07025ca9ae07025caa0e07025caa6e070260aace070264ab2e070268ab8e070270abce070274ac0e07027cac4e070284ac8e07028cacce070290ad0e070298ad2e0702a4ad6e0702acad8e0702b4adce0702c0adee0702ccae0e0702d8ae2e0702e4ae4e0702f0ae6e0702fcae8e07030cae8e070318aeae07032caeae07033caeae070350aeae070368aeae61babc06e932993c0ae73198bbdcce0703512e52994c1208f279381c0cb5b8ca2510482381c0c54b84a2510482381c0bf4b7c9e4ee0702e8edd2793b81c0b53b649a4ce0702c4ed72592b81c0ad3b4b81c0a92b3b81c0a62b2b81c0a32b1b81c09f2b0b81c09d2af381c09a2ae381c0972acb81c0952abb81c0922aa381c0902a8b81c08d2a7381c08b2a5b81c0882a4381c0862a2b81c0832a1381c08129f381c07e29cb81c07c29a381c07b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b121_ok : Covered b121 := finish b121c0 (by decide)

def b122 : Box := ⟨224,240,384,416,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b122c0 : Segment b122 0 256 27851 :=
  Segment.checked (readColumns 256 0xa4381c0922a4b81c0982a5381c09d2a5b81c0a12a6381c0a52a6381c0a92a6c5a2ce0702b4e9d178bb81c0b13a7c5e2ee0702d0e9f178bb81c0b73a846230fc7e381c0ba4a84c6631382b81c0bd4a84ca652391c7239157fb81c0c06a8459f6e07030ce9f167bb81c0c63a7459e8e070324e9b1678b81c0cc3a64c6631777b81c0ce4a5c5ddae070344e971675b81c0d43a5451d0e070358e931172b81c0da3a443468f091a3418689061a0c1867f0719e4246730b57234a6b0f5c218a61135fa08a511a631f899a7b1699e05b07616e9d05c073172b81c072273b81c071275381c071276381c071277381c071278b81c071279b81c07127ab81c07227c381c07227d381c07327eb81c07527fb81c077280381c079281381c07b281b81c07e282381c080282b81c083283381c085283b81c088283b81c08b283b81c08e283b81c091283b81c094283381c097282b81c09b281b81c09e281381c0a227fb81c0a627eb81c0aa27d381c0af27bb81c0b427a381c0b9295c85e0e0702fce651a76b81c0c639bc51d2e070338e750e71381c0dc39ec2067d011a03e8682f11a13a0684e11a1b81c0dc2a2381c0d82a2381c0d42a2b81c0d02a2b81c0cd2a2b81c0ca2a2b81c0c72a2b81c0c42a2b81c0c12a2381c0be2a2381c0bb2a1b81c0b82a1b81c0b52a1381c0b32a0b81c0b02a0381c0ae29fb81c0ac29eb81c0ab29e381c0a929d381c0a729c381c0a629b381c0a429a381c0a3299381c0a2298381c0a2296b81c0a1295381c0a0294381c09f292b81c09f291381c09e28fb81c09e28e381c09e28cb81c09e28b381c09e289381c09e287b81c09e285b81c09e284381c09e282381c09e280381c09e27e381c09f27bb81c09f279381c0a0276381c0c060280dcae070345a2c160a851bca316e2945d0e0702a09dae0702a89e2e0702b49e8e0702c09ece0702cc9f0e0702d89f4e0702e49f6e0702f09f8e0702fc9fae07030c9fae07031c9fae07032c9f8e07033c9f4e0703549ece0703708000000000000000000000000000000000001dae0703609e8e0703549f4e0703489fee070340a0ae070338a14e070330a1ee070328a28e070320a32e070314a3ce070308a46e0702f8a50e0702e4a58e0702cca62e0702b0a6ae070298a74e070288a7ce07027ca84e070278a8ce070274a94e070270a9ae07026caa2e07026caa8e07026caaee07026cab6e070270abae070278ac0e07027cac4e070280ac8e070288acce07028cad0e070294ad4e07029cad8e0702a4adce0702acadee0702b4ae2e0702c0ae4e0702c8ae6e0702d4ae8e0702e0aeae0702ecaece0702f8aeee070304af0e070314af0e070320af2e070334af2e070344af2e070358af2e070374af2e91bc3c86f0f41bbcd66af473381c0d44bb4d2691389c0a04fa7d3d9ecf47a3c9dee07032e6eb2a954160af279381c0c45ba53e9f2a954160ae0702f96e52994c1208e0702e52e32894381c0b43b84a250e0702c0edd2793b81c0ac3b649a4ce0702a4ed52592b81c0a53b4381c0a22b3381c09f2b1b81c09c2b0b81c0992af381c0972ae381c0942acb81c0912ab381c08f2a9b81c08c2a8381c08a2a6b81c0872a5381c0852a3b81c0822a1b81c07f29f381c07d29cb81c07a299b81c0792) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b122_ok : Covered b122 := finish b122c0 (by decide)

def b123 : Box := ⟨224,240,416,448,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b123c0 : Segment b123 0 256 26663 :=
  Segment.checked (readColumns 256 0xa3b81c08f2a4381c0932a4b81c0972a5381c09b2a5b81c09f2a6381c0a32a6b81c0a62a7381c0aa2a7b81c0ad2a846230e0702c4ea3188c381c0b43a946632e0702dcea7198cb81c0bb3a9c6632fc7e381c0be4aa4be5f1d8ec2dfee0703056a9309847a3d158ac31f0e070311aa70c79b81c0c83a9c2ddee07032cea50b76381c0ce3a94ba5d0a74b81c0d24a8cb65b0973b81c0d54a8c21c8e070368ea1051a7c0469efc1a6be0698f51a53c4692ef1a3bb868aee1a1bbc682f019f3cc676f519c3e066afc55a80a62ff5d254a59046123ca490d63a3099689171381c0de67a1cdc6e070371a686372b81c0db6db55aaca652cd6685673381c084274381c084274b81c084275381c084276381c085277381c087278381c08a278b81c08c279b81c08e27a381c09127ab81c09327b381c09627bb81c09827c381c09b27c381c09d27cb81c0a027cb81c0a227c381c0a527c381c0a827bb81c0ab27b381c0ae27ab81c0b127a381c0b5279381c0b8278381c0bc277381c0c1276381c0c6275381c0cc273b81c0d3271381c0dd2092c5c6570d197c08664f419a3a066ce019c381c0dc29cb81c0d829d381c0d429db81c0d129db81c0cd29e381c0ca29eb81c0c729eb81c0c429eb81c0c129eb81c0be29eb81c0bb29eb81c0b829eb81c0b529e381c0b329e381c0b029db81c0ad29db81c0ab29d381c0a929cb81c0a629bb81c0a429b381c0a229a381c0a1299381c0a0298381c09e297381c09d295b81c09c294b81c09b293381c09b292381c09a290b81c09928f381c09928db81c09828c381c09828a381c097288b81c097286b81c097285381c097283381c096281381c09627eb81c09627cb81c096279b81c097276b81c0bc5e25cdcae0703399cbc5e2611bc9916ea685d4e0702709dee0702789e6e0702809eee0702889f4e0702949fae07029c9fee0702a8a02e0702b0a06e0702bca0ae0702c4a0ce0702d0a0ee0702dca0ee0702e8a10e0702f4a10e070300a0ee070310a0ce070320a0ae070330a06e070344a00e07035c9f6e0703748000000000000000000000000000001d0e0703689dae0703609e2e0703589eae0703509f2e07034c9fce070348a06e070344a0ee070340a18e070338a22e070330a2ce070328a36e070320a40e070314a4ae070308a54e0702f8a5ce0702e8a66e0702d8a6ee0702c4a78e0702b4a80e0702a8a88e0702a0a90e070298a96e070294a9ee070290aa4e070294aaae070294ab0e070298ab4e07029cab8e0702a0abee0702a4ac2e0702a8ac6e0702b0acae0702b8acce0702bcad0e0702c4ad4e0702ccad6e0702d4ad8e0702e0adce0702e8adee0702f4ae0e070300ae2e07030cae2e070318ae4e070328ae6e070338ae6e070348ae8e07035cae8e070374ae8eb1ba3cc6e9349a3d0ae6f472b81c0d53b9cce66f477381c0cc4b94a65304823c9e4e0703156e3289441208e0703012e1289441208e0702e92dd2793b81c0b63b6c9a4ce0702c4ed72592b81c0ad3b4b81c0a92b3b81c0a62b2b81c0a22b1b81c09f2b0381c09c2af381c0992adb81c0972acb81c0942ab381c0912a9b81c08f2a8381c08c2a6b81c08a2a5381c0882a3b81c0852a2381c0832a1381c08029f381c07e29d381c07c29b381c07b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b123_ok : Covered b123 := finish b123c0 (by decide)

def b124 : Box := ⟨224,240,384,416,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b124c0 : Segment b124 0 256 27784 :=
  Segment.checked (readColumns 256 0x294e070250a96e070264a98e070278a9ae070288a9d178bb81c0a63a7c5e2ee0702a8ea1188c381c0ad3a8c6230e0702c0ea5198cb81c0b43a9c66330a853f1f8e0702dd6a9379bc6e12e0702e92a91c81b81c0bd3aa471fee0702fcea91c7db81c0c23a9c71f0e070314ea71c7ab81c0c83a9471e6e070328ea51c78381c0cd3a8c6ddce070340ea31975b81c0d33a845dd2e070354ea11373381c0d93a7c3c69f0a1a7418699061a5414691064ea44a8d0655a18a89075a200a83095d9eca7f0b611e0a770d641d4a7110671c8a6714699c0a5b196c1bc9ba6d1701b05c8e0701ac9cee0701ac9d2e0701ac9d6e0701a89dae0701ac9dee0701ac9e2e0701ac9e8e0701b09ece0701b49f0e0701b89f4e0701bc9f8e0701c49fae0701d09fee0701d8a00e0701e4a02e0701eca04e0701f8a04e070204a06e070210a06e07021ca06e070228a06e070234a06e070244a04e070250a02e070260a00e0702709fee0702809fae0702909f6e0702a09f2e0702b49ece0702c89e8e0702dc9e2e0702f89dce0703149d4e070334a611a71b81c0dc39ac446710919d408676f919ebc067ce819fb88680e070378a82e070368a82e070358a84e07034ca84e07033ca84e070330a84e070324a84e070318a84e07030ca84e070300a82e0702f4a82e0702eca80e0702e0a7ee0702d8a7ce0702d0a7ae0702c8a78e0702c0a74e0702b8a72e0702b0a6ee0702aca6ae0702a8a66e0702a4a62e0702a0a5ee07029ca58e070298a54e070294a4ee070294a48e070290a44e070290a3ee07028ca38e07028ca32e07028ca2ce07028ca24e07028ca1ee07028ca16e07028ca10e07028ca08e07028ca00e07028c9f8e0702909eee0702909e4e0702909d8e07030d86a5372b81c0d26930d86a646ea9c5b8aa174381c0ac276b81c0af278381c0b2279b81c0b527b381c0b827c381c0bb27cb81c0bf27d381c0c227db81c0c527db81c0c927db81c0cd27d381c0d227c381c0d727a38040000000000000000000000000000000000001dce0703609eae0703509f6e070344a02e07033ca0ee070334a18e07032ca22e070328a2ee070320a38e070318a42e070310a4ce070304a56e0702f8a60e0702eca68e0702dca72e0702cca7ae0702bca84e0702a8a8ce07029ca94e070290a9ae070288aa2e070284aaae070280ab0e07027cab6e07027cabee070280ac2e070284ac8e070288acce07028cad0e070290ad6e070298adae07029cadee0702a4ae0e0702acae4e0702b4ae6e0702bcaeae0702c8aece0702d0aeee0702dcaf0e0702e8af2e0702f4af4e070300af6e07030caf8e07031caf8e070328afae07033cafae07034cafae070364afae01be3b06f8f41bdbe06f5399cbe1cce0703512f3389c3e1dae07032d2f12c9641a0cfc7e3cde6e070311aef51a8cae570582b81c0be5bb542a12b95c160ae0702e56e92a954160ae0702d12e72994b81c0b03b8ca250e0702b0edf2793b81c0a83b6c9a4ce070294ed72592b81c0a13b4c9248e070278ecd2391b81c09c3b2381c0992b0b81c0962af381c0942adb81c0912ac381c08f2aab81c08c2a9381c08a2a7381c0872a5b81c0842a3b81c0812a2381c07e29f381c07b29c381c079299381c0772) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b124_ok : Covered b124 := finish b124c0 (by decide)

def b125 : Box := ⟨224,240,384,416,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b125c0 : Segment b125 0 256 27863 :=
  Segment.checked (readColumns 256 0xa5b81c0962a6381c09b2a745e2ee07027ce9f178bb81c0a33a846230e07029cea5198cb81c0aa3a9c6632e0702b4ea91a8d381c0b03ab47a2ae0702cceaf3c9e48a18e0702d92b12383b81c0b93ac48e06e0702f0eb1227fb81c0be3ac489f8e070304eb1227cb81c0c43ac4f279217b381c0c74ac485e8e070324eb12078b81c0cc3abc79dee07033ceaf1c76381c0d23abc65d2e070354eaf1573381c0d83ab4406ad0b1aac1c6a9061a941538882a8c15507f2a7c1560792a6c156e752a64197c722a4c1d886f2a3c21946d2a2c299e6b2a1431a86929fc39b06729e441ba6629c44dc06529a45dc8e070194e552173381c064374381c064275381c064276381c065277381c065278381c066279381c06627a381c06727b381c06927c381c06a27d381c06c27db81c06f27eb81c07127f381c07427fb81c077280381c07a280381c07d280b81c080280b81c083280b81c086280b81c08a280b81c08d280381c091280381c09527fb81c09927f381c09d27e381c0a127db81c0a627cb81c0ab27bb81c0b027ab81c0b6279381c0bc277b81c0c3275381c0cc271b81c0db20974546650c19a40c66efa19cbc4674ea19e394678e019eb81c0dc29f381c0d929f381c0d529fb81c0d229fb81c0cf29fb81c0cc29fb81c0c929fb81c0c629fb81c0c329fb81c0c029f381c0be29eb81c0bb29e381c0b929db81c0b729d381c0b529cb81c0b329c381c0b229b381c0b029a381c0af299381c0ae298381c0ad297381c0ac295b81c0ab294b81c0aa293381c0aa292381c0a9290b81c0a928f381c0a828db81c0a828c381c0a828ab81c0a8289381c0a8287b81c0a8285b81c0a8284381c0a8282381c0a8280381c0a827e381c0a827bb81c0a8279381c0a8276b81c0c562aa4dcae07034da6c562aa91baac16dab85d0e0702c49d8e0702d09e0e0702dc9e6e0702e89eae0702f89eee0703049f0e0703109f2e07031c9f2e07032c9f2e07033c9f0e07034c9ece0703649e2e110000000000000000000000000000000000000077b81c0d727b381c0d327eb81c0d0281b81c0ce284b81c0cc287381c0ca28a381c0c928cb81c0c728f381c0c6292381c0c5294b81c0c3297381c0c1299b81c0be29c381c0bc29e381c0b92a0b81c0b62a2b81c0b22a4b81c0af2a6b81c0ac2a8b81c0a92aab81c0a72acb81c0a52ae381c0a42afb81c0a32b1b81c0a32b2b81c0a42b4381c0a52b5381c0a62b6b81c0a72b7b81c0a82b8b81c0a92b9b81c0ab2ba381c0ad2bb381c0af2bc381c0b12bcb81c0b42bd381c0b62bdb81c0b92beb81c0bc2beb81c0bf2bf381c0c22bfb81c0c52c0381c0c92c0381c0cd2c0381c0d12c0b81c0d62c0381c0db2c038c700ee1c03d86fefb1bf3f5cee070350efb3d9ebf5d8e0703292f93c9e3f5e6e07030d2f52d96c1a0cf379b81c0bd5bcd4aa52c9641a0ce0702e16f152a94b2590683381c0b35bb4ae570582b81c0af4ba4aa54e0702acee52994b81c0a83b84a250e070290edd2793b81c0a13b649a4ce070278ed32492381c09b3b348e46e070264ec92291381c0963b0381c0932aeb81c0912ad381c08e2abb81c08c2a9b81c0892a7b81c0872a5b81c0842a4381c0812a1b81c07d29eb81c07a29b381c078297b81c0762) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b125_ok : Covered b125 := finish b125c0 (by decide)

def b126 : Box := ⟨224,240,416,448,65536,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b126c0 : Segment b126 0 256 26584 :=
  Segment.checked (readColumns 256 0x28ee07024ca90e07025ca94e07026ca96e070278a9ae070288a9f178bb81c0a53a846230e0702a0ea5198cb81c0ab3aa46a34e0702bcead1b8db81c0b23ac472390d86bf9fce0702d56b33a9d46e14e0702e12b53b9dcae571c81b81c0bb5adc71fce0702f8eb71a7d381c0c13ae465ece070310eb91879b81c0c73ae4e6731778381c0ca4ae4e6731676b81c0cd4ae451d6e070344eb91274381c0d43ae43dcae070364eb90a1ae4146b7001ad3f06b2f81ac3d46aef21ab3c06a8ef1a9bbc6a2ef1a7bc148922a6bc960882a5bcd72832a4bd57e7f2a33dd8a7c2a23e5967a2a0bf99a7829ec0da07729c425c4e070375a676499c41c8e07036dae7649546dcce070369b4d369b198cab559d5dd0e0701d49d4e0701d89d6e0701d89dae0701dc9dee0701e49e0e0701ec9e2e0701f49e4e0702009e6e07020c9e8e0702189eae0702249ece0702309eee07023c9eee0702489f0e0702549f0e0702609f0e07026c9f0e07027c9f0e0702889eee0702949eee0702a49ece0702b49eae0702c49e8e0702d49e4e0702e49e0e0702f89dce07030c9d8e0703289d2e0703449c4e0703748000022f101923e8654ef196b9c65ee2198b81c0dd299b81c0da29a381c0d629ab81c0d329b381c0d029bb81c0cc29c381c0c929c381c0c629c381c0c329c381c0c029c381c0be29c381c0bb29c381c0b829bb81c0b629bb81c0b329b381c0b129ab81c0af29a381c0ad299381c0ab298381c0aa297381c0a9296381c0a8295381c0a7294381c0a6292b81c0a5291b81c0a4290381c0a328eb81c0a328d381c0a228bb81c0a228a381c0a1288b81c0a1286b81c0a1285381c0a0283381c0a0281381c0a027eb81c0a027cb81c0a027a381c0a0277381c0c060280dcae070361b0d06830180a056ea885b8a4174b81c0a6277b81c0a8279b81c0aa27b381c0ad27cb81c0af27e381c0b227f381c0b5280381c0b7280b81c0ba281381c0bd281b81c0c0282381c0c3282381c0c6281b81c0ca281381c0ce280b81c0d327f381c0d827cb804000000000000000000000000000000001d4e0703649e0e0703589e8e07034c9f2e0703449fae070340a04e07033ca0ee070338a18e070334a22e070330a2ee07032ca38e070328a44e070324a4ee070320a58e070318a62e070310a6ce070308a76e0702fca7ee0702f4a88e0702e8a90e0702dca98e0702d0aa0e0702c4aa8e0702bcaaee0702b4ab6e0702b0abce0702b0ac0e0702b0ac6e0702b4acae0702b4acee0702b8ad4e0702bcad8e0702c0adae0702c8adee0702ccae2e0702d4ae4e0702dcae6e0702e4aeae0702f0aece0702f8aeee070304af0e070310af2e07031caf2e070328af4e070338af6e070348af6e070358af6e07036caf6e31bdbc06f6f81bdbec6f53b9dbf5cce0703552f53c9e3f9d6e0703312f33c9e3fde4e0703152ef2b95c160afb7dbc9e4e0702fdaed2b95c160ae0702e92e92a954160ae0702d52e72994b81c0b13b8ca250e0702b4edf2793b81c0a93b6c9a4ce070294ed72592b81c0a23b449248e07027cecb2291381c09c3b1381c0992afb81c0972ae381c0942ac381c0922aab81c08f2a8b81c08d2a6b81c08a2a5381c0882a3381c0852a1b81c08329fb81c08029db81c07e29b381c07b299381c07a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b126_ok : Covered b126 := finish b126c0 (by decide)

def b127 : Box := ⟨224,240,384,416,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b127c0 : Segment b127 0 256 27977 :=
  Segment.checked (readColumns 256 0xa6381c0982a6c5a2ce070270e9f178bb81c0a03a846230e07028cea5198cb81c0a73aa46a34e0702a8ead389c46e36e0702b52b1278bb81c0af3acca622e0702c8eb52a85b81c0b53adca60ee0702e0eb92881b81c0bb3ae4a200e0702f4eb9277eb81c0c03aed0a85277d381c0c34aec99f0e070314ebb257ab81c0c83aec91e6e07032cebb2178381c0ce3aec7ddae070344ebb1b75381c0d43aec5dcee070360ebb121aec306b9081adc1932812ad41548792acc1158742abc1166702ab40d746c2aa411806a2a9c118a672a8c1594652a7c199e632a6c1da8622a5c21b2612a4425ba602a342dc05f2a1c35c6e070178e7f1173381c05e39dc5dd0e070178e6b1e74b81c05f375b81c05f276b81c060277b81c060278b81c061279b81c06227ab81c06327bb81c06527cb81c06827d381c06a27db81c06d27eb81c06f27f381c07227fb81c07527fb81c079280381c07c280381c07f280b81c083280b81c086280381c08a280381c08e280381c09227fb81c09627f381c09a27eb81c09f27e381c0a427d381c0a927c381c0ae27b381c0b4279b81c0bb277b81c0c2275b81c0cb271b81c0db200094c4865d06198bf0668f419b3b466ee819cb8c674e019d381c0dc29db81c0d829db81c0d529e381c0d229e381c0cf29e381c0cc29e381c0c929e381c0c629e381c0c329db81c0c129d381c0bf29cb81c0bd29c381c0bb29bb81c0b929b381c0b729a381c0b6299b81c0b4298b81c0b3297b81c0b2296381c0b1295381c0b0294381c0af293381c0af291b81c0ae290381c0ae28f381c0ad28db81c0ad28c381c0ad28ab81c0ac289381c0ac287381c0ac285b81c0ac284381c0ac282381c0ac280381c0ac27e381c0ac27bb81c0ac279381c0ac276b81c0c763ab4dcae070369b4d46a31d8eae56eac05b4b2173b81c0b5276381c0b9277b81c0bc279381c0bf27a381c0c327b381c0c627bb81c0c927bb81c0cc27bb81c0d027b381c0d527a381c0db277b904000000000000000000000000000000000000001e0e07035c9f0e07034c9fce070340a0ae070334a16e07032ca20e070324a2ce070320a38e070318a42e070314a4ee070310a58e07030ca62e070308a6ce070300a76e0702f8a80e0702f0a88e0702e8a92e0702dca9ae0702d0aa2e0702c8aaae0702bcab2e0702b4abae0702a8ac0e0702a4ac6e07029cacee07029cad2e07029cad8e0702a0adce0702a0ae2e0702a4ae6e0702a8aeae0702b0aeee0702b4af2e0702bcaf4e0702c4af8e0702ccafae0702d8afce0702e0afee0702ecb02e0702f8b02e070304b04e070310b06e07031cb08e07032cb08e07033cb08e07034cb08e070360b08e070374b08e61c23c0706f81c13f47030173b81c0d33c0506830376381c0ca4bfd06830379381c0c34bf50281037cb81c0bd4be4ba5d0783bcde6e0702e16f754aa4b65b0683381c0b35bccb2590683381c0af4bbcae570582b81c0ab4bacaa550582b81c0a74b9ca652e070290ee32894381c0a13b7c9e4ee070278ed92693381c09b3b4c9248e070260ecd2391b81c0963b1c8642e07024cebf1f8fb81c0913ae47a3ce07023ceb11c8e381c08c3aa381c08a2a8381c0872a5b81c0842a3b81c0812a1381c07d29d381c07a299b81c077296b81c0762) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b127_ok : Covered b127 := finish b127c0 (by decide)

def b128 : Box := ⟨224,240,416,448,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b128c0 : Segment b128 0 256 29093 :=
  Segment.checked (readColumns 256 0xab381c08a2ac381c08f2ad381c0932adb81c0982aec7a3ce070270ebf1f8fb81c09f3b0c8240e07028cec52190b81c0a63b248a44e0702a4ecb2291381c0ad3b348e470180b81c0b04b3c8e47128940602e0702cd6d140a04b2591884b81c0b65b446606e0702e4ed3197fb81c0bd3b4c61f4e070300ed340a0461eee07030d2d340a045de8e0703192d31678b81c0ca3b5451dce070338ed51175381c0d23b4c39cee07035ced3091b4c0c6d2fd1b43e46cef61b33cc6caf01b23bc6c6ee5020cac2ed549f0ac0ed589dcabcee5b9d0abaef5e9c4ab6f0611b8ab2f1639b0aaef2659acaaaf4679a4aa4f7689a4aa0fb699a0a9b0071b81c0dd6b1a12950472b81c0dd6eb6db6d96cb45a2c26129148689a3425d0e070365b2d168b0984a4521a1e850e75381c06839f451d8e0701a4e731b77b81c069398495e2e0701a8de6e0701b09eae0701b89ece0701c49f0e0701cc9f2e0701d89f4e0701e49f6e0701f09f8e0701fc9fae0702089fae0702189fce0702249fce0702349fce0702409fce0702509fce07025c9fae07026c9fae07027c9f8e07028c9f4e0702a09f2e0702b09eee0702c49eae0702dc9e4e0702f49dee0703109d6e0703309c6e07036c8000023d0e193c00656f71973c0660ea199398668e119ab81c0dd29b381c0da29bb81c0d629c381c0d329c381c0cf29cb81c0cc29cb81c0c929cb81c0c629cb81c0c329cb81c0c129cb81c0be29c381c0bb29bb81c0b929bb81c0b629b381c0b429a381c0b2299b81c0b0298b81c0af297b81c0ae296b81c0ad295b81c0ac294381c0ab293381c0aa291b81c0a9290b81c0a828f381c0a728db81c0a728c381c0a628ab81c0a6288b81c0a6287381c0a5285381c0a5283381c0a5281381c0a427f381c0a427cb81c0a427a381c0a4277381c0c261290dcae070365b2d168b0984a456ea985b6a8174b81c0aa277381c0ac279381c0af27b381c0b227cb81c0b427db81c0b727eb81c0ba27fb81c0bc280381c0bf280b81c0c2281381c0c5281381c0c9281381c0cc280b81c0d1280381c0d627eb81c0dc27c39040000000000000000000000000000000001dee07035c9ece07034c9f6e070340a02e070338a0ce070330a16e070328a22e070324a2ce07031ca38e070318a42e070318a4ce070314a58e070314a62e070310a6ce070310a76e07030ca80e070304a88e070300a92e0702f8a9ae0702f0aa2e0702e8aaae0702dcab2e0702d4ab8e0702ccac0e0702c0ac6e0702bcacce0702bcad2e0702bcad6e0702bcadce0702bcae0e0702c0ae4e0702c4ae8e0702c8aece0702ccaf0e0702d4af2e0702dcaf6e0702e4af8e0702ecafae0702f4afce070300afee07030cb00e070318b02e070324b04e070330b04e070340b06e070350b06e070360b08e070378b08e61c23c0708f81c1bf47070073b81c0d33c1506830176b81c0c94c0d06830179b81c0c24c050281209044221088441209007e381c0bb8bfcbe5f0783b81c0b64becba5d0783b81c0b14be556ab2e9741e0ee0702b16f52d96c1a0ce0702a12f12c96381c0a43bbcae56e070280ee92a95381c09d3b94a652e070264ee12894381c0963b6c9a4ce07024ced52592b81c0903b4381c08d2b2b81c08a2b0b81c0872af381c0842adb81c0812ac381c07e2aa381c07a2a8b81c0772a6b81c0742a4381c0712a1381c06e29e381c06c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b128_ok : Covered b128 := finish b128c0 (by decide)

def b129 : Box := ⟨224,240,384,416,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b129c0 : Segment b129 0 256 28117 :=
  Segment.checked (readColumns 256 0xa645a2ce070264e9b168b381c09d3a7c5e2ee070280ea5198cb81c0a33aa4de6f1a8d381c0a64ab4e2712994c6e36e0702a56b12f8db81c0ac3adcc22ae0702bceb93188381c0b13af4c218e0702d0ebf2f84381c0b73b04ba08e0702e4ec12d80b81c0bc3b0d1a8d2c7f381c0bf4b0cb1f8e070304ec32b7cb81c0c43b14a5ece07031cec5277a381c0ca3b1c91e2e070334ec72177381c0d03b1c75d6e07034cec71873b81c0d73b1c4c6c70d1b1c252c7b2b141d40742b0c15506e2b04115e6a2afc0d6a672af40976642ae40982622adc098c602acc09965e2ac40da05d2ab40da85b2aa411b25a2a9415ba592a8419c0592a741dc6e070160e970b72b81c0583a443dcee070164e891474b81c0593a0465d4e070164e772076381c05a377381c05b278381c05c279381c05d27a381c05f27b381c06027c381c06327cb81c06527db81c06827e381c06b27eb81c06e27f381c07127fb81c075280381c078280381c07b280b81c07f280b81c083280b81c087280b81c08b280381c08f280381c09327fb81c09827f381c09d27eb81c0a227db81c0a727cb81c0ac27b381c0b327a381c0b9278381c0c1276381c0cb271b81c0db20000092c3065700197be0662f2199bb0668e819b38c66ee019bb81c0dc29c381c0d829cb81c0d529cb81c0d229cb81c0cf29cb81c0cc29cb81c0c929cb81c0c729c381c0c529bb81c0c229b381c0c029ab81c0be29a381c0bd299b81c0bb298b81c0ba297b81c0b8296b81c0b7295b81c0b6294b81c0b5293b81c0b4292b81c0b4291381c0b3290381c0b228eb81c0b228d381c0b128bb81c0b128a381c0b1288b81c0b1287381c0b1285b81c0b1283b81c0b1282381c0b1280381c0b027e381c0b027bb81c0b0279b81c0b0276b81c0c8642c0dcae07036db6d56ab2592b156e2cc5b2b6173b81c0b9275b81c0bd277b81c0c1278b81c0c4279b81c0c727ab81c0ca27ab81c0ce27b381c0d127ab81c0d6279b81c0dc275b9c40000000000000000000000000000000000000001e2e0703589f2e070348a00e07033ca0ce070330a1ae070328a26e070320a30e07031ca3ce070314a48e070310a52e07030ca5ee070308a68e070308a72e070304a7ce0702fca86e0702f8a90e0702f0a98e0702e8aa2e0702e0aaae0702d8ab2e0702d0abae0702c4ac0e0702bcac8e0702b4acee0702b0ad4e0702acadae0702acae0e0702acae4e0702acaeae0702b0aeee0702b4af2e0702b8af6e0702bcafae0702c4afce0702ccb00e0702d4b02e0702dcb04e0702e8b06e0702f4b08e0702fcb0ae070308b0ce070318b0ee070324b0ee070334b10e070344b10e070354b10e070368b10e01c43a070ef31c3be870d001c2c11cee07034cf090776381c0ca3c1d1a8d0979381c0c24c0d168b097bb81c0bc4c05168b0a7eb81c0b74bf55aad2f97c6e371188c1e0ee0702cdef955aacba5d1a8d41e0ee0702b9af52d96c1a0ce0702a92f12c9641a0ce07029d2ed2b95c160ae0702912e92a95381c0a03b8ca250e070278edd2793b81c09b3b5c964ae070260ed12492381c0963b2c8a44e07024cec32090381c0913aec7a3ce07023ceb31c8e381c08c3aa46a34e070228e9f178bb81c0873a5381c0842a2b81c08129fb81c07e29bb81c07a298381c077295b81c0762) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b129_ok : Covered b129 := finish b129c0 (by decide)

def b130 : Box := ⟨224,240,416,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b130c0 : Segment b130 0 256 29267 :=
  Segment.checked (readColumns 256 0x2b0e070230ab2e070240ab91e8f381c0953af47e3ee070264ec12090381c09c3b0c8240e070280ec72190b81c0a33b2c8a44e070298ecf2391b81c0a93b4492490281381c0ac4b54964b1c8e44e270281381c0b06b5d12893198c7a1ae0702cd6d91f84381c0b63b647e06e0702e4edb45a2c79fee0702f12db45a2c75f6e0702fd2dd45a2c75f0e0703092dd1c7a381c0c63b7469e2e070324edd1777381c0cd3b7c51d6e070344edf1073b81c0d63b7c2c6dd051b73fc6dafb1b6bdc6d8f41b5bc924862b53c1407a2b4bbd50752b43b95e702b33b56a6d2b2bb9766a2b1bb980682b13bd88662b03c192652af3c59a632ae3c9a0622ad3d5a4622abbe5a8612aabf5c6e070375ae614a9405cce070375badb6db65b2d168b0582a15098669f0674381c0d96cb45a2c160a8542627a642dd6e070188e910f76b81c0633a2455e0e070190e7f1a79381c06539cc89e8e07019cdece0701a49f0e0701b09f2e0701b89f4e0701c49f6e0701d09fae0701dc9fae0701ec9fce0701f89fee0702089fee0702149fee070224a00e0702349fee0702409fee0702509fee0702609fce0702709fae0702849f8e0702949f4e0702a89f0e0702bc9ece0702d49e6e0702ec9e0e0703089d6e07032c9c6e07036c800000023d081923f4650f6195bbc65cea198394662e1199b81c0dd29a381c0da29ab81c0d629ab81c0d329b381c0d029b381c0cc29b381c0c929b381c0c629b381c0c429b381c0c129b381c0be29ab81c0bc29a381c0b9299b81c0b7298b81c0b6298381c0b4297381c0b3296381c0b2295381c0b0294381c0af292b81c0ae291b81c0ae290381c0ad28eb81c0ac28db81c0ab28c381c0ab28ab81c0aa288b81c0aa287381c0aa285381c0a9283381c0a9281381c0a827f381c0a827cb81c0a827a381c0a7277381c0c46229cdcae070365b2d26931188a856eaa45b4ac174b81c0ae277381c0b1279381c0b427ab81c0b627c381c0b927d381c0bc27e381c0be27f381c0c127fb81c0c4280381c0c7280381c0cb280381c0ce27fb81c0d327eb81c0d827d381c0de278ba8400000000000000000000000000000000001e0e0703589eee0703489fae07033ca06e070359acd168b3d9ecc584381c0cb287381c0c9289b81c0c728cb81c0c628f381c0c5292381c0c4294b81c0c4297b81c0c329a381c0c329cb81c0c329f381c0c32a1b81c0c22a4381c0c12a6381c0c02a8b81c0be2aab81c0bd2acb81c0bb2aeb81c0b92b0381c0b62b2381c0b42b3b81c0b32b5381c0b22b6b81c0b22b7b81c0b12b9381c0b22ba381c0b22bb381c0b32bc381c0b42bd381c0b52be381c0b72beb81c0b92bfb81c0bb2c0381c0bd2c0b81c0bf2c1381c0c22c1b81c0c52c2381c0c72c2b81c0cb2c3381c0ce2c3381c0d22c3b81c0d62c3b81c0db2c3b8070ee81c3bcc70efa1c3bfc70d0373b81c0d33c3419dae070324f0945a2c1de4e07030530745a2c1df0e0702ed30544a24964b158ac361b0984c1a02e0702d630158ac4c2610884381c0b05bfd5eaf2f97c1e0ee0702b16fb2e9741e0ee0702a12f72d96c1a0ce0702912f32c96381c0a03bbcae56e070270eeb2a95381c0993b94a652e070258ee12894381c0933b6c9a4ce070240ed52592b81c08d3b3c8e46e070228ec72190b81c0873b0381c0842ae381c0812ac381c07e2aab81c07a2a8b81c0762a6b81c0732a3b81c06f2a0381c06c29d381c06a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b130_ok : Covered b130 := finish b130c0 (by decide)

def b131 : Box := ⟨224,240,448,480,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b131c0 : Segment b131 0 256 27344 :=
  Segment.checked (readColumns 256 0xa5381c0872a5b81c08a2a6b81c08e2a7381c0912a7b81c0952a8381c0992a8b81c09d2a8b81c0a02a9381c0a42a9b81c0a82aa381c0ab2aa381c0af2aab81c0b32aab81c0b62ab381c0ba2ab46e36e0702f8ead1b8db81c0c23ab46e36fd7eb81c0c64aac6a34fd7eb81c0ca4aac6a34fd7ebb9dce0703396a8f475381c0d33a9bcdc8e070360ea72391bccaa4f31a8bb869ee51a7381c0de2a6381c0db2a5b81c0d92a4b81c0d82a3b81c0d72a2b81c0d62a1b81c0d62a0b81c0d629f381c0d629e381c0d729cb81c0d929b381c0da299b81c0dd298384658e8193bc8640fc71b81c0de389435c8e070370dcae07036c9cce0703689cee0703649d0e0703609d0e07035c9d2e07035c9d4e0703589d4e07036db6d86c3551d6e0703109d8e0702f09d8e0702e09d8e0702dc9dae0702d89dce0702d49dee0702d49e0e0702d89e2e0702d89e2e0702dc9e2e0702e09e4e0702e89e2e0702ec9e2e0702f49e0e0702fc9dee0703089dae0703149d8e0703209d4e0703309d0e0703409cae0703589c0de19244465508196c0465ef7198b98666e070378a6ae070368a6ee070358a70e070348a72e070338a74e07032ca76e070320a76e070310a78e070304a78e0702f8a78e0702eca7ae0702e0a7ae0702d4a7ae0702c8a78e0702bca78e0702b0a78e0702a4a76e070298a74e070290a74e070284a72e07027ca6ee070270a6ce070268a68e070264a66e07025ca62e070254a5ee07024ca5ae070248a56e070240a52e07023ca4ce070234a48e070230a42e07022ca3ae07022ca34e070228a2ee070224a26e070224a20e070220a18e070220a10e07021ca06e07021c9fee07021c9f4e07021c9e8e07021c9dce07021c9cae07032994b45a21d1be8816fa245d6e0702289e2e07022c9ece0702349f4e0702389fce070240a02e070248a08e07024ca0ee070254a14e07025ca18e070264a1ce07026ca20e070278a22e070280a26e070288a28e070290a2ae07029ca2ce0702a4a2ee0702b0a2ee0702bca2ee0702c8a30e0702d4a2ee0702e0a2ee0702eca2ce0702fca2ae070308a28e07031ca22e07032ca1ce070340a14e070354a08e07036c9f6e310000000000000000000072381c0dc273381c0da274381c0d9275381c0d8276b81c0d7277b81c0d6279b81c0d527bb81c0d527db81c0d4280381c0d3282b81c0d1284b81c0cf287381c0cc289b81c0c928c381c0c528eb81c0c0291381c0bb293b81c0b6295b81c0b2297b81c0ae29a381c0ab29c381c0aa29e381c0a82a0381c0a72a1b81c0a82a3381c0a82a4b81c0a92a6381c0aa2a7381c0aa2a8381c0ab2a9b81c0ac2aab81c0ae2abb81c0af2acb81c0b02ad381c0b22ae381c0b42af381c0b62afb81c0b82b0b81c0ba2b1381c0bc2b1b81c0bf2b2b81c0c22b3381c0c52b3b81c0c82b3b81c0cb2b4381c0cf2b4b81c0d42b5381c0d92b53946d4ee1b5cb258ed2b53b1cce070358ed52592c0a04f178b81c0ce5b54964b0281381c0c74b54964b0281381c0c14b4c9248e0702eced12492381c0b63b3b81c0b22b3381c0ad2b2b81c0a92b1b81c0a52b1381c0a12b0381c09e2af381c09a2ae381c0972ad381c0942ac381c0912ab381c08e2aa381c08c2a8b81c0892a7b81c0872a6b81c0842a5b81c0822a4381c07f2a3381c07d2a1b81c07b2a0381c07929eb81c0772) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b131_ok : Covered b131 := finish b131c0 (by decide)

def b132 : Box := ⟨224,240,480,512,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b132c0 : Segment b132 0 256 27693 :=
  Segment.checked (readColumns 256 0x29ce070208aa0e070214aa2e070224aa4e070230aa8e070240aaae07024caace07025caaee070268ab0e070278ab2e070288ab4e070298ab6e0702a4ab8e0702b4abae0702c4abae0702d4abce0702e4abd1f8fb81c0bd3af47e3ee070308ebd1f8fbfdfee0703192bd1f8fbfdfee07032d2bd1f8fbfdfeef77b81c0d05aebb9cce07035cebb2592bb8ab8f01adbac6b4e070378ab2e070364ab0e070358aace07034caaae070344aa6e07033caa4e070338aa0e070330a9ce07032ca98e07032ca94e070328a90e070328a8ce070328a88e07032ca82e070330a7ee070334a78e07033ca72e070344a6ae070350a64e070358a5ce070364a54e070368a4ae070364a3af174b81c0d8374b81c0d7275381c0d6275381c0d6275b81c0d5275b81c0d5275b81c0d5276381c0d4276381c0d4276381c0d4276b81c0d4276b81c0da6d34cddae0703409dae0703349dae07032c9dae0703289d8e0703249d8e0703249d8e0703289d6e07032c9d4e0703309d2e0703389d0e0703409cee0703509cae0703609c0de1000008e3c8644e3193381c0de294b81c0d9295b81c0d6296b81c0d2297b81c0ce298b81c0cb299381c0c8299b81c0c429a381c0c129ab81c0be29ab81c0bb29b381c0b829b381c0b529b381c0b229b381c0af29b381c0ac29b381c0a929ab81c0a629ab81c0a329a381c0a1299381c09f298b81c09d297b81c09b297381c099296381c097295381c095294381c093293381c091292381c090291381c08e28fb81c08d28eb81c08b28d381c08a28bb81c08928a381c088288b81c086286b81c085284b81c085282b81c084280381c08327db81c08327ab81c083277b81c083272b81c0c964ac9648346fa0c5c084176381c085279381c08627bb81c08727e381c088280381c089282381c08b283b81c08c285381c08e286b81c090288381c091289381c09328a381c09528b381c09728c381c09928d381c09b28e381c09d28eb81c09f28f381c0a128fb81c0a3290381c0a6290b81c0a8291381c0ab291381c0ad291b81c0b0291b81c0b3291b81c0b6291381c0ba290b81c0bd28fb81c0c128f381c0c428e381c0c828cb81c0cc28b381c0d0289b81c0d4287381c0d9284381c0de27eb9c400000000000001c8e0703709cce0703689cee0703649d0e0703609d2e07035c9d2e0703589d4e0703589d4e0703549d4e0703549d8e673381c0d5377381c0d4279b81c0d427cb81c0d427fb81c0d4283381c0d4286381c0d3289b81c0d028cb81c0ce28fb81c0ca292381c0c7294b81c0c3297381c0bf299b81c0bb29bb81c0b829db81c0b729fb81c0b62a0b81c0b52a2381c0b52a3b81c0b52a4b81c0b52a6381c0b62a7381c0b62a8381c0b72a9381c0b82aa381c0b92ab381c0ba2ac381c0bb2acb81c0bd2adb81c0bf2ae381c0c12af381c0c32afb81c0c52b0381c0c82b1381c0ca2b1b81c0ce2b2381c0d12b2381c0d52b2b81c0db2b339c6ccef1b3caa54ee2b3caa54ed73381c0d74b3c8e470180bc1e0e07033d6cf2391c0602e0703212cd2391c0602e0703092cd2391b81c0bd3b348e46e0702e0ecb2291381c0b33b2381c0af2b1b81c0ab2b1381c0a62b0381c0a22afb81c09e2af381c09b2ae381c0972adb81c0932acb81c0902ac381c08c2ab381c0892aa381c0862a9381c0842a8381c0812a7381c07f2a5b81c07c2a4b81c07a2a3b81c0772a2381c0752a0b81c0732) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b132_ok : Covered b132 := finish b132c0 (by decide)

def b133 : Box := ⟨224,240,448,480,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b133c0 : Segment b133 0 256 27080 :=
  Segment.checked (readColumns 256 0x29ae07021ca9ee070228aa0e070238aa4e070248aa6e070258aa8e070268aace070274aaee070284ab0e070294ab2e0702a0ab6e0702b0ab91e8f381c0af3aec7a3ce0702ccebb1e8f381c0b73af47e3ee0702e8ebd1f8fbfdfee0702f92bd1f8fc3e1eff7fb81c0c25af4b65b158ac2612fd7db81c0c66af401e2e070328ebcff76381c0ce3af4ba5cff74381c0d24aecb65afe72b81c0d84aebf06b8f91ae3d06b6ed1ad3946b0e11abb81c0de2ab381c0dc2aa381c0db2a9b81c0da2a8b81c0d92a7b81c0d92a6b81c0d92a5b81c0da2a4b81c0db2a3b81c0dc2a2b81c0de2a138467ee519dbb1c4e070378e70f372381c0dd399be9cae07036ce5d0273b81c0d9393c31d0e07036150a4474b81c0d758270dd6e0703556a99376381c0d45d260ddae07034d7c9b377381c0d86c351a8d06833198c864301809f877b81c0d96cb45a2c160a895dee0702909e0e0702989e2e07029c9e2e0702a09e4e0702a89e4e0702ac9e4e0702b09e4e0702b49e6e0702bc9e6e0702c09e4e0702c89e4e0702d09e4e0702d89e2e0702e49e2e0702ec9e0e0702f89dee0703049dae0703149d8e0703249d4e0703389cee0703509c4e07037480000242fb1933b0654e4196b81c0de297b81c0da298b81c0d7299b81c0d329a381c0d029ab81c0cc29b381c0c929bb81c0c629c381c0c329c381c0c029c381c0bd29c381c0ba29c381c0b729c381c0b429c381c0b129c381c0ae29bb81c0ac29b381c0a929ab81c0a729a381c0a5299381c0a3298b81c0a1297b81c09f297381c09e296381c09c295381c09b294381c099292b81c098291b81c097290381c09628eb81c09528d381c09428bb81c093289b81c093288381c092286381c092284381c091282381c09127fb81c09127d381c09127ab81c090277381c090272b81c0cd66ae5729146f2445ba93175b81c094278b81c09627ab81c09727d381c09927eb81c09b280381c09d281b81c09f283381c0a1284381c0a3285381c0a5286381c0a7287381c0a9287b81c0ac288381c0ae288b81c0b1289381c0b3289b81c0b6289b81c0b9289b81c0bc289b81c0c0289381c0c3288b81c0c7288381c0cb287381c0cf286381c0d4283b81c0da280b804000000000000000000000001cee371b81c0da375395cae070360ddae0703589dee0703549e4e07034c9eae0703489f0e0703449f8e070344a02e070340a0ce070340a16e07033ca20e07033ca2ce070338a36e070330a42e07032ca4ce070320a56e070318a60e07030ca68e0702fca72e0702f0a7ae0702e4a82e0702d4a8ae0702cca92e0702c0a9ae0702c0aa0e0702bcaa6e0702bcaaae0702c0ab0e0702c0ab4e0702c4ab8e0702c4abce0702c8ac0e0702ccac4e0702d4ac8e0702d8acae0702e0acee0702e8ad0e0702f0ad4e0702f8ad6e070300ad8e07030cadae070314adce070320adee070330ae0e07033cae0e07034cae2e070360ae2e070378ae4ec1b93d06e53399bd4ae53399bd5cae0703592e2f576b81c0cd3b8d3299289441208fb7dbc9e4e070319ee1289441208e0703012df2793c0e06e0702e92df2793b81c0b53b749e4ee0702c0ed92693381c0ac3b5b81c0a72b4b81c0a32b3b81c0a02b2b81c09c2b1b81c0992b0b81c0962af381c0932ae381c0902ad381c08d2abb81c08a2aa381c0882a9381c0852a7b81c0822a6b81c0802a5381c07d2a4381c07a2a2381c0782a0b81c07629eb81c0742) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b133_ok : Covered b133 := finish b133c0 (by decide)

def b134 : Box := ⟨224,240,480,512,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b134c0 : Segment b134 0 256 27240 :=
  Segment.checked (readColumns 256 0xa9381c0812a9b81c0852aab81c0882abb81c08c2ac381c0902ad381c0932adb81c0972aeb81c09b2af381c09e2b0381c0a22b0b81c0a62b1381c0a92b1b81c0ad2b248a44e0702c4ecb2291381c0b53b348e46e0702e4ecd2391b81c0bd3b3c8e470180b81c0c14b3c8e470180b81c0c64b3d2e972f97c4e270582bf9fcf879381c0cb8b3cbe5ef875381c0d04b33e1cae07035cecd2e973dcaccf51b2bc06c8e51b1b81c0de2b1381c0da2b0b81c0d72b0381c0d52afb81c0d32aeb81c0d12ae381c0d02ad381c0cf2acb81c0ce2abb81c0cd2aab81c0cd2a9b81c0cd2a8b81c0ce2a7b81c0cf2a6381c0d02a5381c0d22a3b81c0d42a2381c0d62a0b81c0d829f381c0d829db81c0d729bb81c0d6298c2210f47a3a9d4e07035165304823c9e4e974b81c0d358b43ddae070348ddce0703489dee0703449dee0703449e0e0703409e0e0703409e2e0703409e2e07033c9e2e070359accc379381c0d56ab24de4e07031c9e4e0703149e4e07030c9e2e07030c9e2e07030c9e0e0703109e0e0703149dee0703189dce0703209dae0703289d6e0703349d2e0703449cee0703589c4e07037480000000228f218e39c640e1192381c0dc293b81c0d8295381c0d5296381c0d1296b81c0cd297b81c0ca298381c0c7298b81c0c3298b81c0c0299381c0bd299381c0ba299381c0b7299381c0b4299381c0b1299381c0ae298b81c0ac298381c0aa297b81c0a7297381c0a5296381c0a3295b81c0a1294b81c09f293b81c09e292b81c09c291b81c09a290b81c09928fb81c09728e381c09628d381c09428bb81c09328a381c092288381c091286b81c090284b81c08f282b81c08e280381c08d27db81c08d27ab81c08d277b81c08c273381c0cb65ad96c8c46f2345ba8e175b81c08f279381c09027bb81c09127db81c09327fb81c094281b81c096283381c097284b81c099286381c09b287381c09c288b81c09e289b81c0a028ab81c0a228b381c0a428c381c0a628cb81c0a828d381c0ab28db81c0ad28e381c0af28eb81c0b228eb81c0b528eb81c0b728eb81c0ba28eb81c0bd28eb81c0c128e381c0c428d381c0c828c381c0cc28b381c0d1289b81c0d5287b81c0da284b80602e9100000000000000000073381c0da274381c0dc6e35cdd4e0703589d6e0703549d8e0703509dae07034c9dce0703489dee773b81c0d1378ba1d0e070344de6e974b81c0d037bb81c0d027e381c0d0281381c0d0284b81c0d0288b81c0d028c381c0d028f381c0d0292381c0d0295381c0ce297b81c0cc29a381c0ca29cb81c0c729f381c0c42a1381c0c12a3381c0bf2a4b81c0bd2a6381c0bc2a7b81c0bb2a8b81c0bb2aa381c0ba2ab381c0ba2ac381c0bb2ad381c0bb2ae381c0bc2af381c0bd2b0381c0be2b0b81c0bf2b1b81c0c12b2381c0c32b3381c0c42b3b81c0c72b4381c0c92b4b81c0cc2b5381c0cf2b5b81c0d22b6381c0d52b6b81c0da2b6b806dced1b73d46dcf71b74ca64f772b81c0d64b74ca64f775b81c0ce4b752a952793c0e06fa7d3c5e2e07031dedb269340e06e0703092db269340e06e0702f12d92693381c0b73b5c964ae0702cced52592b81c0ae3b4b81c0aa2b4381c0a52b3381c0a12b2b81c09d2b1b81c0992b0b81c0962afb81c0922aeb81c08e2adb81c08b2acb81c0872abb81c0852aab81c0822a9381c07f2a8381c07c2a7381c0792a5b81c0772a4381c0742a2b81c0722a1381c0702) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b134_ok : Covered b134 := finish b134c0 (by decide)

def b135 : Box := ⟨224,240,448,480,65536,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b135c0 : Segment b135 0 256 27198 :=
  Segment.checked (readColumns 256 0x2a0e070224aa2e070234aa6e070244aaae070250aaee070260ab2e070270ab4e07027cab8e07028cabd1f8fb81c0a63b048240e0702a4ec32090381c0ad3b1c8642e0702c0ec9229140602e0702d12cb229140602e0702dd2cd2391c4a250180b81c0ba5b34e6732391c62310d7fb81c0be6b3d42a13a9d435f2e0703056cf0c7a381c0c53b3ce6730b78381c0c94b3ce2710a76381c0cd4b3c25d2e070348ecf0772b81c0d73b3c0c6cefe1b33e06ccf21b2bb06c8e71b1b8c6c4e01b03806bee070374abce070370ab8e070370ab6e070370ab2e070370aaee070370aaae070374aa6e070378aa2e153a58a9ce45723ca98e971b81c0de59231290ee72b81c0dc5aa2528af473b81c0da5ba1d284fa74381c0d85ca1927d0075381c0d65da152730776381c0d45f2152670f76b81c0d3612112531b77b81c0d1642151e0e070355aaca652d16887578b81c0d66b32d96b55aa295e4e070359accc662dd6e8e579b81c09127a381c09427a381c09727ab81c09a27b381c09d27b381c0a027b381c0a227bb81c0a427bb81c0a727bb81c0a927b381c0ac27b381c0ae27b381c0b127ab81c0b427a381c0b7279b81c0ba279381c0be278381c0c2277381c0c6276381c0cc274381c0d2271381c0dd2000000008bbe863eef1923a064ee2195381c0dd296381c0da297381c0d6298381c0d2298b81c0cf299381c0cc299b81c0c8299b81c0c529a381c0c229a381c0bf29a381c0bc29a381c0b929a381c0b7299b81c0b4299381c0b2298b81c0af298381c0ad297b81c0ac296b81c0aa296381c0a8295381c0a6294381c0a5293381c0a3292381c0a2291381c0a028fb81c0a028e381c09f28cb81c09e28b381c09d289b81c09d287b81c09c286381c09b284381c09b282381c09a27fb81c09a27d381c09a27ab81c099277381c0bd5ea64dcae07033d9ebd5ea651bc9a16e2705d4e0702789e0e07027c9eae0702849f2e07028c9f8e0702949fee07029ca04e0702a4a08e0702b0a0ee0702b8a10e0702c0a14e0702c8a16e0702d4a18e0702dca1ae0702e8a1ce0702f4a1ce070300a1ce07030ca1ae07031ca1ae07032ca16e07033ca14e07034ca0ee070360a06e0703789f8e7100000000000000000000000000074b91c8e070364ddae673381c0d6378b81c0d427a381c0d227bb81c0d027d381c0cf27f381c0ce281381c0cd283b81c0cd286b81c0cc289381c0cc28c381c0cb28f381c0cb292381c0cb294b81c0cb297b81c0ca29a381c0c929cb81c0c729eb81c0c52a1381c0c32a3381c0c12a5b81c0be2a7b81c0bc2a9381c0b92ab381c0b72acb81c0b62ae381c0b62af381c0b52b0b81c0b52b1b81c0b52b2b81c0b62b3b81c0b62b4b81c0b72b5b81c0b92b6b81c0ba2b7381c0bc2b8381c0be2b8b81c0bf2b9381c0c22ba381c0c42bab81c0c72bb381c0c92bb381c0cc2bbb81c0d02bc381c0d32bc381c0d82bcb81c0dd2bcb946f2f11bcbe06f2fc1bcbf9cae070354ef13b9dbfdd6e0703352ef3b9dbfde2e0703152ef3a9d472390d86c160afe7db81c0bf7bb542a12b95c160ae0702e96eb2a954160ae0702d52e92a95381c0b03b94a652e0702acee32894381c0a73b7c9e4ee07028cedb2693381c09f3b54964ae070270ed12492381c0993b2b81c0962b1381c0932b0381c0902aeb81c08d2ad381c08a2ab381c0872a9b81c0842a8381c0822a6b81c07f2a5381c07c2a3b81c0792a2381c07629fb81c07429db81c0722) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b135_ok : Covered b135 := finish b135c0 (by decide)

def b136 : Box := ⟨224,240,480,512,65536,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b136c0 : Segment b136 0 256 26862 :=
  Segment.checked (readColumns 256 0xaab81c0822abb81c0862acb81c08a2adb81c08d2aeb81c0912af381c0952b0381c0982b1381c09c2b2381c09f2b348e46e07028cecf2391b81c0a63b4c9248e0702a8ed52592b81c0ae3b649a4ce0702c4edb269340e06e0702d52db269340e06e0702e52dd2793c562b0381b81c0bd5b74e2711d8ec4221037db81c0c16b7ce6730479b81c0c64b7ce6730377381c0ca4b7ce2710275381c0d04b7c05cce070358edefe1b7be86def41b73b06dae31b6b81c0de2b6381c0db2b5b81c0d82b5381c0d62b4381c0d42b3b81c0d32b3381c0d12b2381c0d12b1b81c0d02b0b81c0d02afb81c0d02aeb81c0d02adb81c0d12acb81c0d22abb81c0d42aa381c0d62a8b81c0d72a7b81c0d82a6381c0d62a4381c0d52a2b81c0d32a0c4220f87c3b1d8e0703456770d86bd9eceb75b81c0d0599c2612f47a3a9d4e07033d651057a3bddeea75381c0ce579bc1e0ee773a5d2e0703355e6e0703349e8e0703309e8e070359acd168b2d1eae070351a8c837ab81c0d269310dece070345a2c137b381c0cf67af8dece0702f09ece0702ec9ece0702ec9eae0702ec9eae0702f09e8e0702f49e6e0702fc9e4e0703049e2e0703109e0e0703189dce0703289d6e0703389d0e07034c9c4e07037480000000000214fc18b3b8638e7190384646e070370a4ce070360a50e070350a54e070344a56e070334a58e070324a5ae070318a5ce07030ca5ce070300a5ee0702f4a5ee0702e8a5ce0702dca5ae0702d0a58e0702c8a56e0702c0a54e0702b8a52e0702b0a50e0702a8a4ce0702a0a48e070298a44e070290a40e07028ca3ce070284a38e070280a32e070278a2ce070274a26e070270a20e070268a1ae070264a12e070260a0ae07025ca00e07025c9f6e0702589ece0702549dee0702ed7695373381c0ce672ed769546f2585b897175b81c098278b81c09927b381c09b27db81c09d27f381c09e281381c0a0282b81c0a2284381c0a3285381c0a5286b81c0a7287b81c0a9288b81c0ab289381c0ad28a381c0af28ab81c0b228b381c0b428bb81c0b628bb81c0b928c381c0bc28c381c0bf28c381c0c228bb81c0c528bb81c0c928b381c0cc28a381c0d0289381c0d5287381c0da285380606e91000000000000000000000073b81c0dc6e360dd6e874395cae070369b4d4576ba5d2e673381c0d96cb495dee773b81c0d96cb451e2e874381c0d86c351a8d05793a5d2e070361b0d46a33d5e8ea75381c0cf37b3add6e070338df0ec76381c0cd37e3b9dce070334e00e070334a0ce070330a1ae070330a28e070330a38e070330a46e070334a52e070334a5ee070334a6ae070338a74e070338a7ee070334a86e07032ca90e070324a98e07031caa0e070314aa6e07030caace070308ab2e070300ab6e0702fcabce0702fcac0e0702f8ac4e0702f8ac8e0702fcacce070300ad0e070304ad2e070308ad6e07030cad8e070314adae070318adee070320ae0e07032cae2e070334ae4e070340ae6e07034cae6e070358ae8e070368aeae01baba06eaf31babe86eafe1bac01cae070358eeb3b9dc05d4e0703352e93b9dc09e0e07031d2e93b9dc7a3d1088426130582c09ece0703062e72994c1208f279381c0bc5b94a6530482381c0b74b8ca2510482381c0b24b84a250e0702b8edf2793b81c0a93b6c9a4ce070294ed92693381c0a13b54964ae070274ed12492381c0993b2b81c0952b1b81c0912b0b81c08e2afb81c08a2ae381c0872acb81c0842ab381c0812aa381c07e2a8b81c07b2a7381c0782a6381c0752a4b81c0722a2b81c0702a0b81c06d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b136_ok : Covered b136 := finish b136c0 (by decide)

def b137 : Box := ⟨224,240,448,480,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b137c0 : Segment b137 0 256 27330 :=
  Segment.checked (readColumns 256 0x2a0e070234aa4e070240aa8e070250aaee07025cab31c8e381c09b3ae47a3ce070278ebd1f8fb81c0a13b0c8240e070290ec72190b81c0a73b2c8a44e0702a8ed1249240a04e0702b52d3249244e270281381c0b05b5d0e871b86381c0b44b65128930984720ae0702dd6db1b80381c0ba3b7465f6e0702f8edd187bb81c0c13b7d0a851679b81c0c54b850a851578381c0c84b844ddae070334ee11175381c0d13b8c35cce07035cee3081b8c0c6e0fd1b83dc6def11b7bb06dce81b6b906d8e21b5b806d4e01b4381c0de2b3b81c0de2b3381c0dd4f22cec8e07037952823b1381c0de581f8ec2e05b1e8abce15c9e0ab8e35d9dcab2e771b81c0dd5e1d92aeeb72b81c0db5e9d52a8ef74381c0d95f9d12a2f475381c0d6601d129af976381c0d4611d1294ff77381c0d2631d528b0578381c0d86c351a8d26933d9a757a0c31e2e07034da6c6632ad567669d451e6e070351a8c763ab55a7967a381c0d46a31d8eae571f15eae070351a8c8642c1607f57b381c08327bb81c08627c381c08a27cb81c08d27cb81c09127d381c09527d381c09827d381c09b27d381c09f27d381c0a227d381c0a527cb81c0a827cb81c0ab27c381c0af27bb81c0b227b381c0b627a381c0ba279381c0be278381c0c3276b81c0c9275381c0d0271b81c0dc20000000000008bbd863ced19139c64ae2194381c0dd295381c0d9295b81c0d6296b81c0d2297381c0cf297381c0cb297b81c0c8297b81c0c5298381c0c2297b81c0bf297b81c0bc297381c0ba296b81c0b8296381c0b6295b81c0b4295381c0b2294381c0b0293b81c0ae292b81c0ad291b81c0ab290b81c0aa28f381c0a928e381c0a828cb81c0a728b381c0a6289b81c0a6287b81c0a5286381c0a4284381c0a4282381c0a327fb81c0a227d381c0a227ab81c0a1277b81c0c160a84dcce070345a2c160a851baa216da905d4e0702989dee0702a09e8e0702a89f0e0702b49f6e0702bc9fce0702c4a00e0702cca06e0702d8a08e0702e0a0ce0702e8a0ee0702f4a10e070300a12e07030ca12e070318a12e070324a10e070334a0ee070344a0ae070358a06e07036c9fce21000000000000000000000000000000075b95cae070371b8d74783a1d0e070369b4d76bb4d5e8e070365b2d56ab451f0e070361b0d46a33d1f8e070338a00e070359acd168b3d9ccc582381c0cb284381c0ca287381c0ca289b81c0c928cb81c0c928fb81c0c8293381c0c8296381c0c8298b81c0c829bb81c0c929e381c0c92a0b81c0c92a3381c0c82a5b81c0c72a7b81c0c52a9b81c0c32abb81c0c12adb81c0bf2afb81c0be2b1381c0bc2b2b81c0bb2b3b81c0ba2b5381c0ba2b6381c0ba2b7381c0ba2b8381c0ba2b9381c0bb2ba381c0bc2bab81c0be2bbb81c0bf2bc381c0c12bd381c0c32bdb81c0c52be381c0c82beb81c0ca2bf381c0cd2bf381c0d02bfb81c0d42c0381c0d82c0381c0dc2c0388700eb1c03d8700fd1c04086ff0673381c0d53bfc25d6e070330efd44a2429e0e0703152fb44a242deae0702fd2f944a2431f6e0702e52f743a1c9e4f198cc4a250c81381c0b47bccb259198cc1a0ce0702bd6f12c9641a0ce0702ad2ed2b95c160ae07029d2e92a95381c0a33b94a652e07027cedf2793b81c09c3b649a4ce070264ed32492381c0963b348e46e07024cec52190b81c0903afb81c08d2adb81c08b2abb81c0882a9b81c0852a7b81c0822a5b81c07f2a3b81c07c2a2381c0792a0381c07729db81c07429bb81c0722) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b137_ok : Covered b137 := finish b137c0 (by decide)

def b138 : Box := ⟨224,240,480,512,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b138c0 : Segment b138 0 256 26791 :=
  Segment.checked (readColumns 256 0x2ace070214ab2e070224ab6e070234abce070240ac0e070250ac6e07025cacae070268acf2391b81c09d3b54964ae070284ed92693381c0a43b749e4ee07029cee12894381c0ab3b8ca2510482381c0ae4b9ca6530482381c0b24ba4aa55178bc160ae0702d56eb42a14a6531c8e44204e0702e5aed5cae50e87107e381c0bd5bb43dece070304eef42a1439e4e0703152ef41a0c31dce0703292f10b75381c0cf3bc421cce070358ef1041bc3fc6f0f81bc3c46eee91bbb8c6ece01bab81c0dc2ba381c0d92b9b81c0d72b9381c0d62b8b81c0d42b7b81c0d32b7381c0d22b6381c0d22b5b81c0d22b4b81c0d22b3b81c0d32b2b81c0d42b1381c0d62b0381c0d74e240ebae070361408b3adb81c0d751a24eb0e07035548883aab81c0d352a1cea4e0703454c873a6c5a2cfb7dbb5dae07033d4e876a445228fa7d3b5dae0703354e896a1c4622f87c3b1d8e070331488f69dc361af67b3add6e07032d6650984bd1e8e0703291f6f47a3b5dae070351a8ce673219f2f2793b1d8e070349a4cb65b119f2f57abc9e4ec76381c0cf67af59f2f57abc9e4ec76381c0cc662dd9f2e07032994b337cb81c0c964ac4df2e07032592b137cb81c0b127cb81c0b127cb81c0b227cb81c0b427c381c0b527bb81c0b727b381c0ba27ab81c0bc27a381c0bf279381c0c2278381c0c6276b81c0cb275381c0d1271b81c0dc200000000000000087bdc62eed18e398640e0191b81c0dc292b81c0d7293b81c0d3294381c0d0294b81c0cc295381c0c9295381c0c5295381c0c2295381c0c0294b81c0bd294b81c0bb294381c0b8293b81c0b6293381c0b4292381c0b2291b81c0b0290b81c0ae28fb81c0ac28eb81c0ab28db81c0a928cb81c0a828b381c0a6289b81c0a5288381c0a3286b81c0a2284b81c0a1282b81c0a0280381c09f27db81c09e27b381c09d277b81c0bf5fa74dcce070341a0bf5fa751ba9e16da7c5d4e0702849e2e0702889ece0702909f4e0702989fae0702a0a02e0702a8a08e0702b0a0ce0702b4a12e0702bca16e0702c4a18e0702cca1ce0702d8a1ee0702e0a20e0702e8a22e0702f4a24e070300a24e07030ca24e070318a24e070324a22e070334a20e070340a1ee070354a18e070364a12e070378a08e510000000000000000000000000074b91c8e07036db6d5476b99cce070365b2d14783a1d0e07035daece479ba5d2e07035daecd47aba9d4e070359accb47c3b1d8e070359accb47d3b5dae070355aaca47ebb9dce070355aad068329600f078381c0ca382bc9e4e070328e14e070324a22e070324a30e070324a3ee070324a4ee070324a5ae070324a68e070328a72e07032ca7ee07032ca88e070330a92e070334a9ae070334aa2e070330aaae07032cab2e070324abae070320abee070318ac4e070314acae07030cacee07030cad2e070308ad6e070308adae070308adee07030cae2e070310ae4e070314ae8e07031caeae070320aece070328af0e070330af2e070338af2e070344af4e070350af6e07035caf8e07036caf8e01be3946faee1bebe06faff1bec106f90873381c0d53be42dd6e070334ef744a2435dee0703192f544a2439e8e0703012f344a243df2e0702ed2f144a2441fee0702d92ef42a14a2511b8dc3a0ee0702c9aed2b95c160ae0702b52e92a954160ae0702a52e72994c1208e0702952e32894381c0a13b7c9e4ee070274ed92693381c0993b4c9248e070258ecf2391b81c0923b2381c08e2b0b81c08a2af381c0872ad381c0842abb81c0812a9b81c07e2a8381c07b2a6b81c0772a5381c0742a3381c0712a1381c06f29fb81c06c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b138_ok : Covered b138 := finish b138c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨224,240,0,512,32768,98304⟩ := (cutB 256 (cutB 128 (cutB 64 (cutF 65536 (cutF 49152 (cutB 32 b0_ok b1_ok) (cutB 32 b2_ok b3_ok)) (cutF 81920 (cutB 32 b4_ok b5_ok) (cutB 32 b6_ok b7_ok))) (cutF 65536 (cutF 49152 (cutB 96 b8_ok b9_ok) (cutB 96 b10_ok (cutF 57344 b11_ok b12_ok))) (cutF 81920 (cutB 96 b13_ok (cutF 73728 b14_ok b15_ok)) (cutF 90112 (cutB 96 b16_ok b17_ok) (cutB 96 b18_ok b19_ok))))) (cutF 65536 (cutB 192 (cutF 49152 (cutB 160 b20_ok b21_ok) (cutB 160 (cutF 57344 b22_ok b23_ok) (cutF 57344 b24_ok b25_ok))) (cutF 49152 (cutB 224 b26_ok b27_ok) (cutB 224 (cutF 57344 b28_ok b29_ok) (cutF 57344 b30_ok b31_ok)))) (cutB 192 (cutF 81920 (cutB 160 (cutF 73728 b32_ok b33_ok) (cutF 73728 (cutA 232 b34_ok b35_ok) (cutA 232 b36_ok b37_ok))) (cutB 160 (cutF 90112 b38_ok b39_ok) (cutF 90112 (cutA 232 b40_ok b41_ok) (cutA 232 b42_ok b43_ok)))) (cutF 81920 (cutF 73728 (cutB 224 (cutA 232 b44_ok b45_ok) b46_ok) (cutB 224 (cutA 232 b47_ok b48_ok) (cutA 232 b49_ok b50_ok))) (cutF 90112 (cutB 224 (cutA 232 b51_ok b52_ok) (cutA 232 (cutF 86016 b53_ok b54_ok) (cutF 86016 b55_ok b56_ok))) (cutB 224 (cutA 232 (cutF 94208 b57_ok b58_ok) (cutF 94208 b59_ok b60_ok)) (cutA 232 (cutF 94208 b61_ok (cutA 228 b62_ok b63_ok)) (cutF 94208 b64_ok (cutA 236 b65_ok b66_ok))))))))) (cutB 384 (cutF 65536 (cutB 320 (cutF 49152 (cutB 288 b67_ok b68_ok) (cutB 288 (cutF 57344 b69_ok b70_ok) (cutF 57344 b71_ok b72_ok))) (cutF 49152 (cutB 352 b73_ok b74_ok) (cutB 352 (cutF 57344 b75_ok b76_ok) (cutF 57344 b77_ok b78_ok)))) (cutB 320 (cutF 81920 (cutB 288 (cutF 73728 b79_ok (cutA 232 b80_ok b81_ok)) (cutF 73728 (cutA 232 b82_ok b83_ok) (cutA 232 b84_ok b85_ok))) (cutF 90112 (cutB 288 (cutA 232 (cutF 86016 b86_ok b87_ok) (cutF 86016 b88_ok b89_ok)) (cutA 232 (cutF 86016 b90_ok b91_ok) (cutF 86016 b92_ok b93_ok))) (cutB 288 (cutA 232 (cutF 94208 b94_ok (cutB 272 b95_ok b96_ok)) (cutF 94208 b97_ok (cutB 272 b98_ok b99_ok))) (cutA 232 (cutF 94208 b100_ok b101_ok) (cutF 94208 b102_ok b103_ok))))) (cutF 81920 (cutB 352 (cutF 73728 (cutA 232 b104_ok b105_ok) (cutA 232 b106_ok b107_ok)) (cutF 73728 b108_ok (cutA 232 b109_ok b110_ok))) (cutF 90112 (cutB 352 (cutA 232 b111_ok b112_ok) (cutA 232 b113_ok b114_ok)) (cutB 352 (cutA 232 b115_ok b116_ok) (cutA 232 b117_ok b118_ok)))))) (cutB 448 (cutF 65536 (cutF 49152 (cutB 416 b119_ok b120_ok) (cutB 416 (cutF 57344 b121_ok b122_ok) b123_ok)) (cutF 81920 (cutB 416 (cutF 73728 b124_ok b125_ok) b126_ok) (cutF 90112 (cutB 416 b127_ok b128_ok) (cutB 416 b129_ok b130_ok)))) (cutF 65536 (cutF 49152 (cutB 480 b131_ok b132_ok) (cutB 480 b133_ok b134_ok)) (cutF 81920 (cutB 480 b135_ok b136_ok) (cutB 480 b137_ok b138_ok))))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
