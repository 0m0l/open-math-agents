import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
def b0 : Box := ⟨48,64,288,320,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14415 :=
  Segment.checked (readColumns 128 0x24ae070298a4ae07028ca4ae070280a48e070278a48e07026ca46e070260a44e070258a42e070250a40e070248a3ce070240a3ae07023ca36e070234a32e070230a2ee070228a2ae070224a26e070220a22e070218a1ee070214a18e070210a14e07020ca0ee070208a08e070204a02e0702009fce0701fc9f4e0701f89ece0701f49e4e0701f49dae0701f49cee0701f09ba7c1689f05a4a7539f09d2e07036daca9549f11e6e070351a8c8642bd5e7d57d381c0c8642bd5e7d480381c0c8642bd5e7e482b81c0af579f8e14e0702c1607f387b81c0b058200e26e0702c5628138bb81c08328db81c08428f381c086290b81c088292381c08a293b81c08b295381c08d296b81c08f297b81c091299381c09329a381c09529b381c09729c381c09a29d381c09c29e381c09e29f381c0a129fb81c0a42a0b81c0a72a1381c0aa2a1381c0ae2a1b81c0b12a1b81c0b42a1b81c0b82a1b81c0bb2a1b81c0be2a1381c0c12a1381c0c52a0b81c0c82a0381c0cb29f381c0cf29eb81c0d229db81c0d629c381c0da29b381c0de299b9065eed194be46430710000071b81c0dd273381c0dd6eb68dd0e070371b8d8374b81c0d7275381c0d6276381c0d5276b81c0d4276b81c0d2277381c0d1277b81c0d0278381c0cf278bb1d8e874381c0cf478b81c0ce279b81c0cd27ab81c0cd27bb81c0cc27d381c0cc27f381c0cb281381c0ca284381c0c8287381c0c628ab81c0c328eb81c0bf292381c0bc296381c0b9299381c0b629bb81c0b429db81c0b229fb81c0b12a1381c0b02a2b81c0af2a4381c0af2a5b81c0af2a7381c0af2a8b81c0af2a9b81c0b02ab381c0b12ac381c0b22ad381c0b32aeb81c0b52afb81c0b72b0381c0b92b1381c0bb2b2381c0be2b2b81c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13717 :=
  Segment.checked (readColumns 128 0x7db81c05927bb81c058279b81c056276b81c09b4d954dcae07033d9ebd5ea69345456f1505be53175381c053278381c05227b381c05227d381c05227fb81c052281b81c053283b81c053285b81c054287b81c054289381c05528b381c05628cb81c05728eb81c058290381c059291b81c05a293381c05c294b81c05d296381c05f297381c060298b81c062299b81c06429ab81c06729bb81c06929cb81c06b29db81c06e29e381c07129f381c07429fb81c0772a0381c07b2a0b81c07e2a1b81c0822a2381c0852a2b81c0892a3381c08d2a3b81c0912a4b81c0952a5381c0992a5b81c09e2a645a2ce070288e99168b381c0a63a6c5a2ce0702ace9b168b381c0b03a6c5a2ce0702d0e99168b3edf6e0702e5299168b3edf6e0702f9296f97b381c0c43a5c8e46fc76b81c0ca4a548e46fd74381c0d04a53fdc8e070364e92fe1a43ec68ef61a2bb8688e51a1380682e070374a7ee070368a7ae070364a76e07035ca72e070358a6ce070354a68e070350a64e070350a5ee070350a5ae070350a54e070350a4ee070354a48e070358a42e07035ca3ce070364a36e070368a2ee070374a26e0187390610ea1000000000000007034c5c6e07033c9cce0703349cee0703309d2e0703309d2e0703349d2e0703389d2e0703409cee0703489cae0703589c6e07036880020cee185b81c0de287381c0d9288b81c0d628a381c0d228bb81c0cf28cb81c0cb28db81c0c828e381c0c528f381c0c228fb81c0be290b81c0bb291381c0b8291b81c0b5291b81c0b2292381c0af292381c0ac292b81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨48,64,288,320,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14041 :=
  Segment.checked (readColumns 128 0x8e381c0ac28e381c0a928e381c0a728e381c0a428e381c0a128db81c09f28d381c09d28cb81c09b28c381c09928bb81c09728b381c09628a381c094289381c093288b81c091287b81c090286b81c08f285b81c08e284b81c08d283381c08c282381c08b280b81c08a27f381c08927db81c08827c381c08727ab81c087278b81c086276b81c085274381c085271381c085269a14596851652145d4e0703719caa552151e8e070355aad06832994b359a71388577e381c0ca652cd6686481381c0ca652cd6686484381c0b45a21ce1ae0702d16887389381c0b45a220e2ce0702d56a8938d381c0b55aa28e3ce0702d96c8b390b81c08d292b81c08f294381c090295b81c092297381c094298b81c09629a381c09829b381c09a29cb81c09c29db81c09e29eb81c0a029fb81c0a22a0b81c0a52a1b81c0a72a2381c0aa2a3381c0ad2a3381c0b02a3b81c0b42a4381c0b72a4381c0ba2a4381c0bd2a4381c0c02a4381c0c42a3b81c0c72a3381c0ca2a2b81c0ce2a2381c0d12a1b81c0d52a0b81c0d929fb81c0dd29e388672e819b3c0662fa195c184000001c6e0703709cee070371b8d8375381c0db6db58dd8e070369b4d4376b81c0d3277b81c0d1278381c0d0278b81c0cf279381c0cd27a3bddeea75381c0cc47abbddeea75381c0cb47b3add6e070328df0ec76381c0c937cb81c0c827db81c0c727eb81c0c6280381c0c6281b81c0c6283381c0c5285b81c0c5288381c0c428bb81c0c228fb81c0c1294381c0bf298b81c0bd29cb81c0bb29f381c0b92a1381c0b72a3381c0b62a4b81c0b52a6b81c0b42a8381c0b32a9b81c0b22ab381c0b22acb81c0b22adb81c0b32af381c0b32b0381c0b42b1b81c0b52b2b81c0b62b3b81c0b82b4b81c0ba2b5b81c0bc2b6381c0be2b7381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13190 :=
  Segment.checked (readColumns 128 0x1f6e0701449eee07013c9e6e0701389dae07025d2e4d372b81c0ce672ed76964b1315ba4b16f12c5d4e0701289e0e0701289eae0701289f4e0701289fce070128a04e07012ca0ce07012ca14e070130a1ce070130a22e070134a2ae070138a30e07013ca36e070140a3ce070144a42e07014ca48e070150a4ee070158a54e070160a58e070164a5ce07016ca60e070178a64e070180a68e070188a6ce070194a6ee0701a0a72e0701aca74e0701b8a76e0701c4a78e0701d4a7ae0701e4a7ee0701f0a80e070200a82e070210a86e070220a88e070234a8ae070244a8f1389b81c0953a445228e070268e91148a381c09f3a4c5228e07028ce93148a381c0a83a4c5228fa7d381c0ad4a4452290783be9f4e0702c9691389c4a251087db81c0b75a44a6530a7ab81c0bc4a3ca6530c78b81c0c24a3c3ddae070320e8f0e74b81c0cf3a3431cae070360e8d091a3410689001a1be8684f41a03b467ee819eb94678e219d380670e019b381c0de29a381c0de298b81c0dd297b81c0dd296b81c0dd295381c0dd294381c0de292b80644e018fb84638e318cb9862ae9188bb4616f2100000000000000703305c6e0703289cae0703249cce0703249cee0703249d0e0703289d0e0703309cee0703389cce0703449cae0703549c6e070364800001e8e617fb81c0de282381c0d9284381c0d5285b81c0d2287381c0ce288381c0cb289381c0c828a381c0c428b381c0c128bb81c0be28c381c0bb28cb81c0b828d381c0b528db81c0b228db81c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨48,64,320,352,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14274 :=
  Segment.checked (readColumns 128 0x8d381c0ae28db81c0ab28db81c0a828e381c0a528e381c0a328e381c0a028db81c09d28d381c09b28cb81c09928c381c09728bb81c09528b381c09328a381c092289b81c090288b81c08e287b81c08d286b81c08b285b81c08a284b81c089283b81c087282381c086281381c08527fb81c08427e381c08227cb81c08127ab81c080278b81c07f276b81c07e273b81c07d26e9f05a27c169a9d4e7b274b81c0db6b1ecde6e070351a8c763ab55a944a1e99f6e07031d8ead569e9202e0702b95c7b383b81c0ae571ece18e0702b95c7c388b81c0ae571f0e2ae0702bd5e7d38cb81c07f28eb81c080290b81c082292381c083293b81c085295b81c086297381c088298381c08a299b81c08b29b381c08d29c381c08f29db81c09129eb81c09329fb81c0952a0b81c0972a1b81c09a2a2b81c09c2a3b81c09f2a4381c0a22a4b81c0a52a4b81c0a82a5381c0ac2a5b81c0af2a5b81c0b22a5b81c0b52a5b81c0b82a5b81c0bb2a5b81c0bf2a5b81c0c22a5381c0c52a4b81c0c82a4381c0cc2a3b81c0cf2a3381c0d32a2381c0d62a1381c0da2a0381c0de29f394676ef19c3e466b0119842064d16171b81c0dc273381c0d8274381c0d5275381c0d3275b81c0d2276381c0d1276b81c0d1277381c0d1277b81c0d1278381c0d1278b81c0d0278b81c0d0279381c0cf279381c0ce279381c0ce279b81c0cd279b81c0cd279b81c0cc279b81c0cc279b81c0cc27a381c0cc27ab81c0cb27bb81c0cb27db81c0cc280b81c0cc286381c0cb28e381c0c9293b81c0c7297381c0c5299b81c0c329c381c0c129e381c0c02a0381c0be2a1b81c0bd2a3381c0bc2a4b81c0bc2a6381c0bb2a7b81c0bc2a9381c0bc2aa381c0bd2ab381c0be2acb81c0bf2adb81c0c12aeb81c0c32af381c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 14253 :=
  Segment.checked (readColumns 128 0x7c381c06027ab81c05e278b81c05d276381c09e4f170dc8e070341a0bf5fa753a5a56e9645be59174b81c058277b81c05727a381c05727c381c05727eb81c057280b81c057282381c057284381c057286381c058287b81c058289b81c05928b381c05a28cb81c05a28eb81c05b290381c05c291b81c05e293381c05f294b81c060296381c062297b81c064298b81c06529a381c06729bb81c06929cb81c06b29db81c06d29eb81c07029fb81c0722a0b81c0752a1b81c0782a2381c07c2a3381c07f2a3b81c0832a4b81c0862a5381c08a2a6381c08e2a6b81c0922a7381c0962a8381c09a2a8c6230e07027cea5198cb81c0a33a9c6632e0702a0ea7198cb81c0ac3a9c6632e0702c4ea7198cbf1f8e0702d92a7198cbf1f8e0702f12a7198cbf1f8e0703052a724923d9e2e0703212a72592be1d2e07033d2a52592be5c8e0703612a4fa1a8bdc6a0f11a7b9469ce070378a9ae070368a98e07035ca96e070350a92e070344a8ee07033ca8ce070334a88e070330a84e070328a80e070324a7ce070320a78e07031ca74e070318a70e070318a6ce070314a66e070314a62e070314a5ce070314a58e070318a52e070318a4ee07031ca48e070320a40e070324a38e07032ca30e070334a28e07033ca20e070348a16e070354a0ce070360a02e0703709f4e0178b944000001c4e0703789c6e0703789c6e0703749c8e0703749c8e0703749c8e0703749c8e07036c9c6e07036c9c4e07037480000001dce217c381c0db27f381c0d7281b81c0d3283b81c0cf285381c0cc286b81c0c8288381c0c5289381c0c228a381c0be28b381c0bb28bb81c0b828c381c0b528d381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨48,64,320,352,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13940 :=
  Segment.checked (readColumns 128 0x220e0702d8a22e0702cca22e0702c0a24e0702b4a24e0702a8a24e07029ca24e070294a24e07028ca22e070284a20e07027ca1ee070274a1ce07026ca1ae070264a18e070260a14e070258a12e070254a0ee07024ca0ae070248a06e070244a02e07023c9fee0702389f8e0702349f2e0702309ece07022c9e6e0702289e0e0702249d8e0702209cee07021c9c086169a1459884165a0c5d4e0703719ea954a0d1e8e070355aacf67b2592b25926d368377e381c0c964ac96483481b81c0c964ac96483484b81c0b25920ce1ce0702c96483389b81c0b259210e30e0702c9648438e381c0b359a14e40e0702d16887392381c088294381c08a295b81c08b297381c08d298b81c08e29a381c09029bb81c09229d381c09329eb81c09529fb81c0972a0b81c0992a1b81c09b2a3381c09d2a3b81c09f2a4b81c0a22a5b81c0a52a6381c0a82a6b81c0ab2a7381c0ae2a7b81c0b12a7b81c0b42a8381c0b72a8381c0bb2a8381c0be2a8381c0c12a7b81c0c42a7b81c0c72a7381c0cb2a6b81c0ce2a6381c0d22a5b81c0d52a4b81c0d92a4381c0dd2a3388686e91a0bc867afb19d41066b0d196c5c41c6e07036c9cee0703589d4e07034c9d8e0703409dce07033c9dee0703349e2e0703309e4e0703309e6e07032c9e8e070359accb37ab81c0d66b32cdece070355aad0683291eee0703289eee0703249f0e0703209f0e0703209f2e07031c9f2e07031c9f2e0703189f4f379bb5dae0703191f4ed76b81c0c637e381c0c627f381c0c6280b81c0c6282b81c0c6286b81c0c728f381c0c7297381c0c629b381c0c529db81c0c42a0381c0c32a2b81c0c22a4b81c0c12a6381c0c02a7b81c0bf2a9381c0be2aab81c0be2ac381c0be2adb81c0be2aeb81c0be2afb81c0bf2b1381c0c02b2381c0c12b3381c0c32b3b81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13877 :=
  Segment.checked (readColumns 128 0x1f0e07015c9eae0701549e2e0702693454376381c09a4d14cdc8e070361b0cf67af57a994c9499b85116f1405d2e07013c9dce07013c9e6e07013c9f0e0701389f8e070138a00e07013ca08e07013ca0ee07013ca16e070140a1ce070140a22e070144a2ae070148a30e07014ca36e070150a3ce070154a42e070158a48e070160a4ee070164a52e07016ca58e070174a5ee07017ca62e070184a68e07018ca6ce070194a70e07019ca74e0701a8a78e0701b4a7ce0701c0a7ee0701cca82e0701d8a84e0701e8a88e0701f8a8ae070204a8ee070214a92e070228a94e070238a99168b381c0923a745e2ee070258e9f178bb81c09b3a7c5e2ee070280ea1188c381c0a53a846230e0702a4ea1188c3f1f8e0702bd2a3349a46230fc7e381c0b45a8ca653017db81c0b94a8caa550379b81c0bf4a8cae570677381c0c64a8c1dd2e070338ea30672b81c0d73a84106a0ff1a7be869cf21a6ba4698e21a5b81c0de2a5381c0db2a4b81c0d92a3b81c0d72a2b81c0d52a2381c0d32a1381c0d22a0381c0d129fb81c0cf29eb81c0cf29db81c0ce29cb81c0cd29bb81c0cd29ab81c0cd299b81c0cd298381c0cd297381c0cd296381c0ce294b81c0ce293b81c0cf291b81c0d0290381c0d228e381c0d328c381c0d528a381c0d7288381c0da285b81c0dc283b81c0de280b845f6e5100000703785c4e0703789c6e0703749c8e0703709cae0703709cae0703709cae070379bcdb372b81c0da272381c0da271b81c0dc20000000000079b81c0dc27cb81c0d727eb81c0d2280b81c0ce282381c0ca283b81c0c7284b81c0c3285b81c0c0286b81c0bd287381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨48,56,288,320,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14430 :=
  Segment.checked (readColumns 128 0x22ae0702c0a2ae0702b4a2ae0702aca2ae0702a0a2ae070298a28e070290a28e070288a26e070280a24e070278a20e070270a1ee07026ca1ce070264a18e070260a16e070258a12e070254a0ee070250a0ae07024ca06e070248a02e0702449fee0702409f8e07023c9f4e0702389eee0702389e8e0702349e2e0702309dae0702309d4e0702309cae0702309c08c16a2305968c174381c0dc63a30de6e07035990ab55a351f8e07033198b75ba35206e07033198b75ba8d468e584b81c0cc662dd6ea351a3961ee0702dd6ea351a65328e58a381c0b75ba8d46994ca51289148a39e30e0702e1708f38eb81c0b85c23ce42e0702e17090392b81c0b95ca44e50e0702e57292396381c094297b81c095299381c09729ab81c09929c381c09a29d381c09c29eb81c09e29fb81c0a02a0b81c0a22a2381c0a52a2b81c0a72a3b81c0aa2a4b81c0ac2a5381c0af2a5b81c0b22a6381c0b52a6b81c0b82a6b81c0bc2a7381c0bf2a7381c0c22a7381c0c52a6b81c0c82a6b81c0cc2a6381c0cf2a5b81c0d32a5381c0d72a4381c0db2a3380688e31a0ba467cf019d3dc66b01197434400001c4e0703749d0e0703589d8e974b99cce070365b2d2577381c0d86c340de0e07035daece379381c0d76bb34de8ea75381c0d66b3311eceb75b81c0d56ab41a0ca57c3b1d8e070355aacf67b255f2ec76381c0c837dbb5dae07031cdfaee77381c0c537fb81c0c4280b81c0c3281b81c0c2283381c0c1284b81c0c0286381c0c0288381c0bf28a381c0bf28d381c0be290b81c0be295381c0bd299b81c0bc29db81c0ba2a1381c0b92a3b81c0b72a5b81c0b62a7b81c0b52a9b81c0b42ab381c0b22acb81c0b22ae381c0b12afb81c0b02b1381c0b02b2b81c0b02b3b81c0b02b5381c0b12b6381c0b22b7381c0b32b8381c0b42b9381c0b62ba381c0b82bab81c0ba2bbb81c0bd2bc381c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13573 :=
  Segment.checked (readColumns 128 0x7eb81c04627cb81c04527a381c044277381c0924910cdcae07035daecd66ae572924910d9ba42174b81c042277b81c04127a381c04127cb81c04127f381c041281381c041283381c042285381c042287381c043288b81c04428a381c04428c381c04528db81c04728f381c048290b81c049291b81c04b293381c04c294b81c04e295b81c050296b81c052297b81c054298b81c057299381c05929a381c05c29ab81c05e29bb81c06129c381c06529cb81c06829d381c06c29db81c06f29e381c07329eb81c07729f381c07b2a0381c07f2a0b81c0832a1c4622e070220e891289381c08c3a244a24e070244e8b1289381c0963a2c4a24e070268e892b95c7a3d188c44a24e07027da89389c4b65b1683b81c0a45a24ba5d1980b81c0a94a24c2611c7e381c0ae4a2479f0e0702d0e8b1e7ab81c0b93a2c71e2e0702fce8b1a77381c0c63a2c59d6e070334e8d1173381c0d63a342c68b061a2400686fa1a13d4682f01a03b467eea19eba0678e619d394670e419b390668e319938c660e319738c658e319539064ee5192b98644e818fba4638eb18cbb462af01883d0610f910000000069b185b8c01702f85c6e0702f49cae0702f49cee0702f89d0e0702fc9d2e0703009d4e0703089d4e0703109d4e0703189d2e0703289d0e0703349cce0703489c8e070360800001eee417eb81c0de280b81c0da282381c0d7283b81c0d3284b81c0d0285b81c0cd286b81c0ca287b81c0c7288381c0c4288b81c0c1289381c0be289b81c0bb28a381c0b828ab81c0b528ab81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨56,64,288,320,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14429 :=
  Segment.checked (readColumns 128 0x226e0702cca28e0702c0a28e0702b4a28e0702aca26e0702a0a26e070298a26e070290a24e070288a22e070280a20e070278a1ee070270a1ce07026ca18e070264a16e070260a12e070258a10e070254a0ce070250a08e07024ca04e070248a00e0702449fae0702409f6e07023c9f0e0702389ece0702349e6e0702349e0e0702309d8e0702309d0e07022c9c8e07022c9ba8b168a2c5928b175b81c0db6322cdeae07035590aa552311fce07032d96b65b231208e07033198b75ba89448d585381c0cc662dd6ea251235620e0702dd6ea251261308d58ab81c0b75ba38e34e0702dd6e8e38f381c0b75ba38e44e0702e1708f393381c0b85c240e54e0702e57291396b81c093298381c09429a381c09629b381c09829cb81c09929e381c09b29f381c09d2a0b81c09f2a1b81c0a12a2b81c0a32a3b81c0a62a4b81c0a82a5b81c0ab2a6381c0ae2a6b81c0b12a7381c0b42a7b81c0b72a7b81c0ba2a8381c0bd2a8381c0c12a8381c0c42a8381c0c72a7b81c0ca2a7381c0ce2a6b81c0d12a6381c0d52a5b81c0d92a4b81c0dd2a3b8468ae61a13b067ef319dbf066b06196c4c40001c8e0703689d2e0703549d8e0703449dce070361b0cf378381c0d76bb38de4e070359accc37a381c0d66b32cdecf0783add6e070355aaca57bbc5e2eb75b81c0c947cbb1d8e070320df6ed76b81c0c737e3b9dce070314dfcef77b81c0c4380381c0c3281381c0c2282381c0c1283b81c0c0284b81c0c0286b81c0bf288b81c0bf28b381c0be28eb81c0be292b81c0bd297b81c0bc29c381c0bb2a0381c0ba2a2b81c0b92a4b81c0b72a6b81c0b62a8b81c0b52aab81c0b42ac381c0b32adb81c0b22af381c0b22b0b81c0b12b2381c0b12b3381c0b12b4b81c0b22b5b81c0b32b6b81c0b42b7b81c0b52b8b81c0b72b9b81c0b92bab81c0bb2bb381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13653 :=
  Segment.checked (readColumns 128 0x1fee0701209f8e07011c9f0e0701189e6e07024d2645376381c0b95ca492444471b81c0dc6e35daecd66ae572924910ddbe43175381c042278381c04227ab81c04227d381c04227f381c042281381c042283381c042285381c043286b81c043288b81c04428a381c04528c381c04628db81c04728f381c048290381c04a291b81c04b293381c04d294381c04e295b81c050296b81c052297b81c054298b81c057299b81c05929a381c05c29b381c05f29bb81c06229c381c06529cb81c06829d381c06c29db81c06f29e381c07329eb81c07729fb81c07b2a0381c07f2a1381c0842a1c4622e070220e891289381c08c3a2c4a24e070244e8b1289381c0963a2c4a24e07026ce8b389c4ae5712893e5f2e07027da8b2d96c560ee07029128b2e9746202e0702a928b1b7e381c0af3a2c75f0e0702d0e8d1c7a381c0ba3a346de2e070300e8d1877381c0c73a3451d4e070338e8d0f72381c0d93a342468d041a2bf8688f81a1bc8684ee1a0bac67ee819f398678e419d38c672e219bb8466ae1199b80662e0197b8065ae1195384650e219338c646e419039863ce718dba462eec1893b861af2182bdc400000001a4ca16e30c5c0c1171b81c0c1272b81c0c1273b81c0c1274381c0c2274b81c0c4274b81c0c6274b81c0c8274381c0cb273b81c0cf273381c0d3271b81c0da20000079b945f4e017f381c0db281381c0d7282b81c0d4283b81c0d0284b81c0cd285b81c0ca286b81c0c7287381c0c4287b81c0c1288381c0be288b81c0bb289381c0b8289b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨48,64,320,352,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13488 :=
  Segment.checked (readColumns 128 0x81381c0c1282381c0bd282b81c0ba283381c0b7283b81c0b4284381c0b1284381c0ae284381c0ac283b81c0aa283b81c0a7283381c0a6282b81c0a4282381c0a2281b81c0a1281381c09f280b81c09e27fb81c09c27eb81c09b27e381c09a27d381c09927c381c09827ab81c097279b81c096278381c095276b81c094275381c093273381c0922702445ac9016523c5888e1612385d4e070371868d37b381c0d663aa9548d47f381c0cb65ad96ca150a3160ae07032d96b65b285428c585b81c0cb65ad96ca150a5d2e8c688b81c0b65b230e2ce0702d96c8c38db81c0b75ba34e3ee0702dd6e8d391b81c0b75ba38e4ee0702e1708f395b81c090297b81c092299381c09329ab81c09529c381c09629db81c09829f381c0992a0b81c09b2a1b81c09d2a3381c09e2a4381c0a12a5381c0a32a6381c0a52a7381c0a82a7b81c0aa2a8381c0ad2a8b81c0b02a9381c0b32a9b81c0b62a9b81c0b92aa381c0bd2aa381c0c02aa381c0c32aa381c0c62a9b81c0ca2a9b81c0cd2a9381c0d02a8b81c0d42a8381c0d82a7381c0dc2a6b80696e61a43b068cf41a1bf067f0619d43c6671a10072381c0db274b81c0d4276381c0d0277381c0cd278381c0cb279381c0ca27a381c0c827b381c0c727bb81c0c727c381c0d369b18df2e07034da6c637db81c0d369b14df6e0703149f8e0703109fae0703109fae07030c9fcfa7d3d9ecef77b81c0c257f381c0c227fbddeeef77b81c0c14803c1e0e070304e02f078381c0c0381381c0c0282381c0c0283b81c0c1285381c0c1288381c0c228fb81c0c329ac2a14e07030ce7d0f87b81c0c33a2381c0c32a4b81c0c32a6b81c0c22a8b81c0c22aab81c0c12ac381c0c12adb81c0c02af381c0c02b0b81c0bf2b1b81c0bf2b3381c0c02b4381c0c02b5381c0c12b6381c0c22b7381c0c42b8381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13395 :=
  Segment.checked (readColumns 128 0x7bb81c04e27a381c0974b934de0e0702592c4c376381c0bb5da552a4a472381c0d76bb399cbb5da552a4966d9205ba48174381c047277381c047279b81c04627bb81c04627db81c04627fb81c046281b81c047283381c047284b81c048286b81c048288381c049289b81c04a28b381c04b28cb81c04c28e381c04e28f381c04f290b81c051292381c052293381c054294b81c056295b81c058296b81c05a297b81c05c299381c05f29a381c06129ab81c06429bb81c06729c381c06a29cb81c06e29d381c07129e381c07529eb81c07929fb81c07d2a0b81c0812a1b81c0852a344e26e070228e8f1389b81c08e3a4c5228e07024ce93148a381c0983a54562ae070274e95158abe9f4e0702892973c9e4b65b1083b81c0a75a5cba5d1280381c0ac4a64c261147db81c0b14a6cc663167b381c0b74a6c5de4e0702f4e9b1677b81c0c43a6c51d6e070330e9d1173381c0d63a743469d081a6c0c698fd1a63d4696ee1a53a4692e51a438868ce01a2b81c0dd2a2381c0db2a1381c0da2a0b81c0d929fb81c0d729eb81c0d629e381c0d629d381c0d529c381c0d529b381c0d429a381c0d4299381c0d4298381c0d4297381c0d4296381c0d5295381c0d5293381c0d6291b81c0d7290381c0d928e381c0da28c381c0db28ab81c0dd288b8061ae118438c606e517eba440001c4e0703789c6e0703749c8e0703709cae07036c9cae07036c9cce07036c9cce070375bad9373381c0d8272b81c0d9271b81c0db200000000000000076b81c0dd279b81c0d627c381c0d027db81c0cc27f381c0c8280381c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨48,56,288,320,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13997 :=
  Segment.checked (readColumns 128 0x85381c0b9285381c0b7285381c0b4285381c0b2285381c0af285381c0ad285381c0ab284b81c0a9284381c0a7283b81c0a5283381c0a4282b81c0a2282381c0a1281381c09f280b81c09e27fb81c09d27eb81c09c27e381c09b27d381c09a27bb81c09927ab81c098279b81c098278381c097277381c097275b81c096273b81c096272381c09626fa585ae96165a5c58697174381c0dc5f25cdeae07035d769837eb81c0d15da64e0ae07032988af57a69216e07033d9ebd5eab1589a588b81c0bd5eab158a351a6962ce0702f57aab55a89449e4f265a36e0702f57a99390381c0bc5e260e48e0702f17898394381c0bd5ea64e58e0702f57a99397b81c0bd5ea68e66e070270a6ce070274a72e07027ca78e070280a7ee070288a82e070290a88e070298a8ce0702a0a90e0702a8a94e0702b0a98e0702bca9ae0702c4a9ee0702d0aa0e0702dcaa2e0702e8aa2e0702f4aa4e070300aa4e07030caa4e07031caa4e070328aa4e070334aa2e070344aa0e070354a9ee070360a9ce070370a98e01a5394690eb1a2bc4684f819f4006710a197c5c400001c6e0703709d4e572b81c0d437739dcee070340de2e874381c0d76bb351e6e974b81c0d66b32d1eceb75b81c0d56ab251f0ec76381c0d46a3211f4ed76b81c0d369b191f8ee77381c0d369b151fcef77b81c0d26932d96c45803c1e0e07030ce04f178b81c0c1382381c0c0283b81c0bf284b81c0be285b81c0bd287381c0bc288b81c0bb28ab81c0ba28cb81c0ba28f381c0ba292b81c0ba297381c0b929c381c0b92a0b81c0b82a4381c0b82a6b81c0b72a9381c0b72ab381c0b62ad381c0b52aeb81c0b52b0b81c0b42b2381c0b32b3b81c0b32b5381c0b32b6381c0b22b7b81c0b32b8b81c0b32ba381c0b32bb381c0b42bc381c0b52bd381c0b72be381c0b92beb81c0bb2bfb81c0bd2c0381c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12470 :=
  Segment.checked (readColumns 128 0x1fae0700fc9f2e0700f49e8e0702391c3c377381c0b75ba391c3b472b81c0d66b33198b75ba391c3b66e8e85d0e0700e89dee0700e49e8e0700e49f2e0700e49fae0700e4a02e0700e8a0ae0700e8a12e0700eca1ae0700eca20e0700f0a26e0700f4a2ce0700f8a32e0700fca38e070104a3ee070108a42e070110a48e070114a4ce07011ca50e070124a54e07012ca56e070138a58e070140a5ce07014ca5ee070158a60e070160a60e070170a60e07017ca60e070188a60e070198a60e0701a8a5ee0701b8a5ce0701c8a58e0701d8a50e0701e8a46e0701fca3ae070210a2ee070220a24e070234a1ce070248a14e07025ca0ce070270a04e0702849fee0702989f8e0702b09f2e0702c49ece0702dc9e6e0702f4a752d78381c0c439f495d8e07032ce811e73b81c0d53a0c58683111a04306810719fc0867cfe19ebe8678f719dbd0674f219cbc466eef19b3b8668ee1993b4660ed197bb465aed195bb4650ed1933b8648ef1913c063ef118e3c8632f418abd8620f91843f840000019cc016baec5bab81702dc5c6e0702e09cae0702e09cce0702e49d0e0702ec9d2e0702f09d4e0702fc9d4e0703049d4e0703109d2e0703209d2e0703309cee0703449cae07035c8000000001e8e117c381c0dc27e381c0d827f381c0d4280381c0d1281381c0ce282381c0cb282b81c0c8283b81c0c5284381c0c2284b81c0bf284b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨56,64,288,320,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13961 :=
  Segment.checked (readColumns 128 0x20ee0702f0a10e0702e4a10e0702dca10e0702d0a10e0702c8a10e0702bca10e0702b4a10e0702aca0ee0702a4a0ce07029ca0ae070294a08e070290a06e070288a04e070284a02e07027c9fee0702789fce0702749f8e0702709f4e07026c9f0e0702689ece0702649e8e0702609e2e0702609dee07025c9d8e07025c9d2e0702589cce0702589c4e0702549ba9616a258590961612585d6e07036d7a9737bb81c0d65d260dfee0703417498383381c0c9622bd5e99486b81c0cf67af57aab55a65624e0702f57aab55a89449958c381c0bc5e2a954a150a753a9868e381c0bc5e260e42e0702f17898392b81c0bc5e260e52e0702f17898396b81c0bc5e260e62e0702f57a9939a381c09b29bb81c09c29d381c09e29eb81c09f2a0381c0a12a1b81c0a32a2b81c0a42a4381c0a62a5381c0a92a6381c0ab2a7381c0ad2a7b81c0b02a8b81c0b32a9381c0b62a9b81c0b92a9b81c0bc2aa381c0bf2aa381c0c22aab81c0c52aa381c0c92aa381c0cc2aa381c0cf2a9b81c0d32a9381c0d72a8b81c0da2a7b81c0de2a6b8c696e81a4bb868cf41a13f067d0419c43c6591f1000072b81c0d9275b95cae07034cddce773b81c0cf378ba1d0e070359accc47a3a9d4e070355aaca47b3add6e070351a8c847c3b1d8e070351a8c747d3b5dae07034da6c647e3b9dce07034da6c547f3bddee070349a4cb65b0d600f078381c0d168b2994c25813c5e2e070304e08f279381c0c0383381c0bf283b81c0be285381c0bd286381c0bc287b81c0bb289381c0ba28b381c0ba28d381c0ba290b81c0b9294b81c0b929a381c0b929f381c0b92a3381c0b82a6381c0b82a8381c0b72aa381c0b72ac381c0b62ae381c0b62b0381c0b52b1b81c0b42b3381c0b42b4b81c0b42b5b81c0b42b7381c0b42b8b81c0b42b9b81c0b42bab81c0b52bbb81c0b62bcb81c0b82bdb81c0b92beb81c0bb2bf381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 12564 :=
  Segment.checked (readColumns 128 0x7fb81c04027e381c03f27c381c08f478f8de6e07023d1e3d376b81c0b75ba391c3c471b81c0de6eb6db6d66b33198b75ba391c3b86f0ec5d2e0700e89dee0700e89e8e0700e89f2e0700e89fae0700e8a02e0700e8a0ae0700eca12e0700eca18e0700f0a20e0700f4a26e0700f8a2ce0700fca32e070100a38e070104a3ce07010ca42e070110a46e070118a4ce070120a50e070128a54e070130a56e070138a5ae070140a5ce07014ca5ee070158a60e070164a60e070170a62e07017ca62e07018ca62e070198a60e0701a8a5ee0701b8a5ce0701c8a5ae0701d8a54e0701eca48e0701fca3ce070210a2ee070220a24e070234a1ce070248a12e07025ca0ce070270a04e0702849fee07029c9f8e0702b09f2e0702c89ece0702e0a713179b81c0be39eca5dee070314e7f2275b81c0cd3a0c6dcae070360e85141a0c3c6830a1a04146810019fbec67cf719ebd0678f219d3c0672ee19bbb466cec19a3ac666eb198ba865eea196ba8656ea194bac64eeb192bb0644ed1903b863aef18dbc062ef21893d061af7182bf440000019cc416c2f85babc1702ec5c8e0702ec9cae0702f09cee0702f49d0e0702fc9d2e0703049d2e07030c9d2e0703189d2e0703249d0e0703349cee0703489c8e0703648000000001e0e317ab81c0dd27cb81c0d927db81c0d527f381c0d1280381c0ce281381c0cb281b81c0c8282381c0c5282b81c0c2283381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨48,56,320,352,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13898 :=
  Segment.checked (readColumns 128 0x7c381c0c827d381c0c527e381c0c127eb81c0be27f381c0bb27fb81c0b827fb81c0b527fb81c0b327fb81c0b127fb81c0af27f381c0ac27f381c0ab27eb81c0a927e381c0a727db81c0a527d381c0a427cb81c0a227bb81c0a127b381c0a027a381c09e279381c09d278381c09c277381c09b276381c09b274b81c09a273381c099271b81c09826f2605ae97165a5858895174381c0dc60254deae0703597a9437f381c0d15fa50e0ce0703359aba5d29d4e94586381c0cd66ae974a753a51624e0702e974a753a51230e0702e9749438eb81c0ba5d24ce42e0702e97493393381c0ba5d24ce54e0702e97493397381c0ba5d250e64e0702ed769539ab81c09629cb81c09729e381c09929fb81c09a2a1381c09c2a2381c09d2a3b81c09f2a4b81c0a12a6381c0a32a7381c0a52a8381c0a72a9381c0aa2a9b81c0ac2aab81c0af2ab381c0b22abb81c0b52ac381c0b82ac381c0bb2acb81c0be2acb81c0c12acb81c0c42acb81c0c82acb81c0cb2ac381c0ce2ac381c0d22abb81c0d52ab381c0d92aa381c0dd2a9b846a2e61a7bb0698f21a53e468d021a142c6791519948841c6e0703709d2e07034c9dae0703389e0e0703289e6f0783b9dce974b81c0c757ab81c0c527bb81c0c327cb81c0c227d381c0c127e381c0c027eb81c0d0682fcdfef77bbbddee07033d9ebe580381c0cf67af8e02f87c3c1e0e07033d9ebe5813e5f2f178b81c0cf67af5606f178b81c0cf67b198cbd5823c9e4e0702f4e0cf379b81c0bc383bcde6e0702f0e10f47a381c0bb385381c0bb286381c0ba287b81c0ba289b81c0ba28cb81c0ba295381c0bb29e43a1ce0702f0e891289381c0bd3a5381c0bd2a7b81c0be2aa381c0be2ac381c0be2ae381c0be2afb81c0bd2b1381c0bd2b2b81c0bd2b4381c0bc2b5b81c0bc2b6b81c0bc2b8381c0bc2b9381c0bd2ba381c0be2bb381c0bf2bc381c0c02bcb81c0c22bdb81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13668 :=
  Segment.checked (readColumns 128 0x1f2e0701109ece0702452242379381c09148904ddae0702e17090481011cae070359accc662e17090480fd9b83e173b81c03e276b81c03d279381c03d27bb81c03d27db81c03d27fb81c03d281b81c03d283381c03e285381c03e286b81c03f288381c040289b81c04028b381c04128cb81c04328db81c04428f381c045290381c047291b81c049292b81c04a293b81c04c294b81c04e295b81c051296b81c053297b81c055298b81c058299381c05b299b81c05e29a381c06129ab81c06429ab81c06829b381c06c29bb81c07029c381c07429d381c07829e43a1ce0701f0e7f2793c3e1ee070205283289444220e0702152852994c4622e070229285309849e4f2391c7e32e07023da873a9d4ca652288381c0945a24d2692485b81c0994a2c9e0ce070278e8d2881381c0a33a44a1fce0702a4e93267db81c0ae3a5491eee0702d4e97227a381c0bb3a6479e0e070308e9b1a76381c0ca3a7451cee070354e9d0d1a741c69d011a6bec69af41a63bc696ec1a5ba0694e61a4b8c690e11a338068ae070378a88e070374a84e070370a82e07036ca7ee070368a7ce070364a78e070364a74e070360a70e070360a6ee070360a6ae070360a66e070360a62e070360a5ce070360a58e070364a52e070364a4ce070368a46e07036ca3ee070370a38e070374a32e070378a2ae018938461ce3184b94608e817e3bc5c4e0703789c8e0703709cae07036c9cce0703689cee0703649d0e070371b8d86c3411d2e070371b8d76bb391d2e0703389d2e07033c9d0e0703449cee0703509cae070364800000000000000001cee0177b81c0d7279b81c0d127b381c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨56,64,320,352,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13770 :=
  Segment.checked (readColumns 128 0x1e4e07033c9e8e0703289eee0703189f0e07030c9f4e0702fc9f6e0702f09f8e0702e49f8e0702d89f8e0702d09f8e0702c49f8e0702bc9f8e0702b49f6e0702ac9f6e0702a49f4e0702a09f2e0702989f0e0702909eee07028c9ece0702849e8e0702809e4e07027c9e2e0702789dee0702749d8e0702709d4e07026c9cee0702689c8e0702649c09916e2605a69716425858496175b81c0db5f254deee0703557895380381c0d05f250e0ee0703359aba5d29d4e94587381c0ba5d29d4e9448a381c0ba5d29d4e9348cb81c0ba5d29d4e9d4ea4d63ce0702e97493391b81c0b95ca48e4ee0702e57292395b81c0ba5d24ce5ee0702e97493399b81c0ba5d250e6ee070254a74e07025ca7ae070260a80e070264a86e07026ca8ce070270a92e070278a96e070280a9ae070288a9ee070290aa4e070298aa6e0702a4aaae0702acaace0702b8ab0e0702c4ab2e0702d0ab4e0702dcab4e0702e8ab6e0702f4ab6e070300ab6e07030cab6e070318ab6e070328ab6e070334ab4e070344ab2e070350ab0e070360aaee070370aaae01aa3906a4ea1a83c069af71a53fc68d071a14406791a1072b81c0d9275381c0d1277381c0cd278bbddcec763a1d0e0703255e6e0703189eae0703109eee0703089f2e0703049f6e0703009f8e0702fc9fce0702f89fee07033d9ebe380381c0cf67af4e02e07033d9ebd381381c0cf67af4e06fa7d3c5e2e07033d9ec6632f5a08fb7dbc9e4e0703399cc562af1a0af279381c0bc3833cde6e0702ece0ef379b81c0bb384bd1e8e0702e8e14e0702e8a18e0702e8a1ee0702e8a26e0702e8a36e0702eca670984b81c0bc3a044220e0702f4e91148a381c0be3a6b81c0be2a9381c0be2ab381c0be2ad381c0be2af381c0be2b0b81c0be2b2381c0be2b3b81c0bd2b5381c0bd2b6381c0bd2b7b81c0bd2b8b81c0be2b9b81c0bf2bab81c0bf2bbb81c0c12bcb81c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13788 :=
  Segment.checked (readColumns 128 0x7db81c04627c381c09249110deae0702492443378b81c09148908dd6e0702e57291489051c4e070379ba4036e8fc5d0e0700f89dce0700f89e6e0700f89eee0700f89f6e0700f49fee0700f8a04e0700f8a0ce0700f8a12e0700fca18e0700fca20e070100a26e070104a2ae070108a30e07010ca36e070110a3ae070118a40e07011ca44e070124a4ae07012ca4ee070134a52e07013ca56e070144a5ae07014ca5ce070158a60e070160a64e07016ca66e070178a68e070184a6ae070194a6ae0701a0a6ce0701b0a6ee0701c0a70e0701d0a74e0701e0a7b2592c3a1ce0701f127f2793c3e1ee070205283289444220e0702152852994c4622e0702292851f8c381c08f3a1cea75329948620e070251689349a49214e07026528b2783381c09e3a34a202e070290e91277f381c0a93a4c99f4e0702bce95237bb81c0b53a5c81e6e0702f0e991d77b81c0c33a6c61d6e070330e9d1272b81c0d83a743069d061a6c0069af91a6bcc698ee1a5ba8696e71a5390690e21a3b8068ce070378a8ae070374a88e070370a84e070368a82e070364a7ee070360a7ce070360a78e07035ca74e07035ca70e070358a6ee070358a6ae070358a66e070358a62e070358a5ce070358a58e07035ca52e07035ca4ce070360a46e070364a40e070368a38e07036ca32e070370a2ce070374a24e070378a1ce018538860ce41803a05ecf2171b81c0dd272381c0db273381c0da273b81c0d9274381c0d9274381c0da6d350dd0e070365b2d1374381c0d2273b81c0d3273381c0d6272381c0da200000000000000000073b81c0dc277381c0d42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨48,64,288,352,32768,81920⟩ := (cutF 57344 (cutB 320 (cutF 45056 b0_ok b1_ok) (cutF 45056 b2_ok b3_ok)) (cutF 69632 (cutB 320 (cutA 56 b4_ok b5_ok) b6_ok) (cutB 320 (cutA 56 b7_ok b8_ok) (cutA 56 b9_ok b10_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
