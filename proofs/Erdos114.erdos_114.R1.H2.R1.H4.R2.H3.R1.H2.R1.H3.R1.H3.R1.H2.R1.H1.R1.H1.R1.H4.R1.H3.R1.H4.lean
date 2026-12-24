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
def b0 : Box := ⟨48,64,416,464,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26698 :=
  Segment.checked (readColumns 256 0x72381c0dc271b81c0dd5aa6cdc4e0703797e92370379908d2672205a88516ca045c07f172381c07c273381c07a274381c078275b81c077276b81c076277b81c074279381c07427ab81c07327bb81c07227d381c07227eb81c071280381c071281381c071282b81c071284381c071285b81c072287b81c072289381c07328ab81c07428c381c07528e381c076290381c077292381c078294381c07b295b81c07d297381c07f298381c082299b81c08529ab81c08729c381c08a29db81c08c29f381c08f2a0381c0922a1b81c0952a3381c0982a4b81c09b2a5b81c09e2a6c5a2ce070284ea1188c381c0a53a946632e0702a4ea7198cb81c0ad3aac6a34e0702c4ead1b8dbf5fae0702d52af1b8dbf5fae0702e92b11c8e3f9fce0703012b31c8e3f9fcf67b3bddee070319ab526933cdd6e0703352b728943d5c8e07035d2b8f61aebd06baec1aeb81c0de2aeb81c0d82ae381c0d32ae381c0cf2adb81c0cb2ad381c0c82acb81c0c42ac381c0c12abb81c0bf2ab381c0bc2aa381c0b92a9b81c0b72a9381c0b52a8381c0b32a7b81c0b12a6b81c0af2a5b81c0ad2a4b81c0ab2a4381c0a92a3381c0a82a2381c0a62a1381c0a529fb81c0a429eb81c0a229d381c0a229bb81c0a129a381c0a1298381c0a1296b81c0a0295381c0a0293b81c0a1291b81c0a1290381c0a128e381c0a228cb81c0a228ab81c0a3288b81c0a4287381c0a5285381c0a7283381c0a8281381c0c562aa8dfee07031d8ead37db81c0c8642c0deee07032994b4379b81c0cd66ae8ddee07035998c4375381c0db272b81c0de200000000000000000000000000000000000071b81c0cb273b81c0c4275381c0bf275b81c0ba276381c0b6276381c0b3276381c0b0276381c0ad275b81c0aa274b81c0a7274381c0a4272b81c0a2271381c09f26da7059e99165a5c594b0582549cee0703759eb158a4d1dee070355a4b259289449157b381c0cc662e1708f47e381c0cc662dd6e8d480b81c0b65b230e0ce0702d96c8b385b81c0b55aa28e1ee0702d56a8938a381c0b55aa24e30e070224a38e070224a40e070224a48e070224a50e070228a58e070228a5ee07022ca66e07022ca6ce070230a74e070234a7ae070234a80e070238a86e070240a8ce070244a92e070248a96e070250a9ce070254aa0e07025caa4e070264aa6e07026caaae070278aace070284ab0e070290ab2e07029cab2e0702a8ab4e0702b4ab6e0702c0ab8e0702ccab8e0702d8ab8e0702e8abae0702f4abae070300abae070310abae070320ab8e07032cab8e07033cab8e07034cab6e070360ab4e070378ab4ea1acbcc6aef81ab49e4ef871b81c0db4aa49a4cf874381c0d24a93e5dae070330ea33a9d492490e8740e06fd7ebe9f4f87a381c0c79a7c5e2efb7db81c0c34a6c5a2cfb7db81c0bf4a5c562afa7d381c0bc4a445228e0702e4e8d1389b81c0b63a1c4622e0702d0e811088381c0b139e43a1ce0702bce710c86381c0ae39942612e0702b0e570582b81c0ab38eb81c0a9289b81c0a8287b81c0a7286381c0a6284b81c0a6283b81c0a5282b81c0a4281381c0a3280381c0a227f381c0a127db81c09e27c381c09f27ab81c0a3279b81c0b0278b81c0c0278381c0c8277b81c0cd277381c0d0276b81c0d1276b81c0d2276381c0d3275b81c0d4275381c0d5275381c0d6274b81c0d7274381c0d8273b81c0d9273381c0da273381c0db272b81c0dc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨48,64,416,440,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27982 :=
  Segment.checked (readColumns 256 0x1cce0703619075373381c0d866add6ea0501c95cce070365a270372b81c0db6a1b4dc4e06b9ac9b26916d9a05c8e0701989d0e0701949d6e07018c9dce07018c9e2e0701889e8e0701849ece0701849f2e0701809f8e0701809fee070180a04e070180a0ae070180a0ee070184a14e070184a1ae070188a20e070188a26e07018ca2ae070190a30e070194a36e07019ca3ce0701a0a42e0701a4a48e0701aca4ee0701b4a54e0701bca5ae0701c4a5ee0701d0a62e0701dca68e0701e4a6ce0701f0a72e0701fca78e070208a7ee070214a84e070220a8ae070230a90e07023ca97158ab81c0933a6c5a2ce070258e9f178bb81c09a3a8c6230e070278ea7198cb81c0a33aac6a34e07029cead1b8dbf5fae0702b12af1b8dbf5fae0702c52b33a9d47238fe7f381c0b65ad4763afe7f3d9ecef77b81c0bc6adcb258fd78381c0c34ae4b65aff75381c0cb4aebfdcae070358ebafe1aebe86baf31aeb9c6bae070378abae070364ab8e070354ab8e070344ab6e070334ab4e070328ab2e07031cab0e070310aaee070308aace0702fcaaae0702f4aa6e0702e8aa4e0702e0aa0e0702d8a9ee0702d0a9ae0702c8a98e0702c4a94e0702bca90e0702b8a8ce0702b0a88e0702aca84e0702a8a80e0702a4a7ae0702a0a74e07029ca6ee07029ca6ae07029ca64e07029ca5ce07029ca56e07029ca50e07029ca4ae0702a0a42e0702a0a3ce0702a4a36e0702a4a2ee0702a8a26e0702b0a1ee0702b4a18e07032190af384381c0c964ac8e06e07032d96b537fb81c0cd66ae8df6e070349a4cb65b0d1ece0703509e4e0703609d8e07036c9cce0703748000000000000000000000000000000001c0d0172b81c0c8274381c0c2275381c0be276381c0ba276b81c0b7276b81c0b4276b81c0b1276b81c0ae276381c0ac275b81c0aa274b81c0a8274381c0a5272b81c0a3271381c0a126f27c5a89d16526858a98161a585d2e0703718cae572551e4e07035d96af57a4d1f4e0703359ab95ca954a91580381c0cc662e17090483381c0b75ba38e16e0702dd6e8d388381c0b65b230e2ae0702d96c8b38d381c0b55aa28e3ee0702d56a8a391b81c08b293b81c08b295b81c08b297b81c08c299b81c08c29b381c08d29d381c08e29eb81c08f2a0381c0902a1b81c0902a3381c0922a4b81c0932a6381c0942a7381c0962a8b81c0972a9b81c0992aab81c09c2ab381c09e2ac381c0a02acb81c0a32adb81c0a62ae381c0a82aeb81c0ab2af381c0ae2af381c0b12afb81c0b42b0381c0b82b0381c0bb2b0381c0be2b0381c0c12b0381c0c52b0381c0c82b0381c0cc2b0381c0d02afb81c0d42afb81c0d92af381c0de2aeb986b8f21adbe46b4ff1ac40dc6e070368ead0574381c0d13aa4b65b0776381c0ca4a94b65b0878381c0c54a84b259097a381c0c04a6cae570a7bb81c0bc4a5431f6e0702e0e8f0e7fb81c0b53a244604e0702c8e831482b81c0af39ec620ee0702b0e6f1e84381c0aa384b81c0a8284b81c0a6284b81c0a4284381c0a3284381c0a1283b81c0a0283381c09f282b81c09e282381c09d281381c09c280b81c09b280381c09a27f381c09827e381c09627db81c09627cb81c09927bb81c0c160a84dece0702e49eae0703049e8e0703189e6e0703289e4e0703309e2e0703389e0e07033c9dee0703409dce0703449dae07034c9d8e070350a691875b81c0d539dc3dd4e07035ce810874b81c0d83a2409d0e070364e90fd74381c0da3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨48,64,440,464,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28391 :=
  Segment.checked (readColumns 256 0x72b81c0db5aa1cdc8e0703717a82371b81c0dd619f8dc4e070379927a3671dc5a67516c1c85c070172381c06e273381c06d274b81c06b275b81c06a277381c069278381c068279b81c06827ab81c06727c381c06727d381c06727eb81c067280381c067281381c067282b81c067284381c068285381c068286b81c069288381c06a289b81c06b28ab81c06c28c381c06e28db81c06f28f381c071291381c073292381c075293b81c078294b81c07a296381c07d297381c080298b81c08329ab81c08629c381c08829e381c08c29fb81c08f2a1b81c0922a344e26e070254e93148a381c0993a5c562ae070274e9d178bb81c0a03a7c5e2ee070290ea3188c381c0a93a9c6632fc7e381c0ad4aa46a34fd7eb81c0b24ab4e2711b8dbf5fae0702dd6af2a953f5eee0702f52b32c963fde0e0703112b52d96c01d4e0703312b70072b81c0d63ae3f86b8fa1aebcc6bae71aeb81c0de2aeb81c0d92aeb81c0d42aeb81c0d02ae381c0cc2ae381c0c92adb81c0c62ad381c0c32acb81c0c02ac381c0bd2abb81c0bb2ab381c0b82aa381c0b62a9b81c0b32a9381c0b12a8381c0af2a7b81c0ad2a6b81c0ac2a5b81c0aa2a4b81c0a82a4381c0a72a3381c0a52a1b81c0a42a0b81c0a329f381c0a229db81c0a129c381c0a129ab81c0a1299381c0a0297b81c0a0296381c0a0294b81c0a0293381c0a0291381c0a028fb81c0a028db81c0a128bb81c0a2289b81c0a3287b81c0a4285b81c0c361a94e0ee07031188a7381b81c0c562aa4dfce07031d8ead37d381c0c964ac4de8e070359acd168b3d9ecc662dd9dee0703649d0e070374800000000000000000000000000000000000000001b6c916f3105bebf16faf05bcb916e2d85b2b41682c458cad160aa457ea615e2905d0e0703717ca1378b81c0d8622c5629e47c381c0d1652cd66a753a6d5fee07033d9ebd5ea65208e0703399cbb5da59214e0702e97494387b81c0b95ca48e26e0702e5729138c381c0b85c240e38e0702e1708f390b81c08f292b81c08f294b81c08f296b81c090298b81c09029a381c09029c381c09129db81c09129fb81c0922a1381c0932a2b81c0942a4381c0952a5b81c0962a6b81c0972a8381c0992a9381c09a2aa381c09c2ab381c09e2ac381c0a02ad381c0a22adb81c0a52aeb81c0a72af381c0aa2afb81c0ad2b0381c0b02b0b81c0b32b0b81c0b62b1381c0b92b1381c0bc2b1b81c0c02b1b81c0c32b1b81c0c72b1b81c0ca2b1b81c0ce2b1b81c0d22b1381c0d72b1381c0dc2b0b8c6c2ef1b03e06befd1aec01c6e070368eb92e97405d0e0703412b52e97409dae0703252b12d96c09e4e07030d2af2c96409eee0702f92a91a8d42e1704823f5fae0702e5aa5198cc2a14fc7e381c0b55a8462310a853f1f8e0702c569d178bb81c0ae3a5c562ae0702a8e93148a381c0a73a2c4a24e070290e83289444220e0702892792592c3a1ce07027d26b0a85381c09d394b81c09b28eb81c09928c381c09728b381c09528a381c093289381c090288381c08e287381c08c286381c08a285381c088284381c085282b81c084281b81c083280381c08227f381c08227e381c08127cb81c08127bb81c0b158a04deae0702c56281379b81c0b158a04de2e07032592bd5eac56281577b81c0c959a08ddce0703396283376b81c0d157a10dd8e07034d5c85375b81c0d556a1cdd4e0703595889374381c0d755230dcee0703615090399c51cce07036946974) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨48,64,464,512,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26779 :=
  Segment.checked (readColumns 256 0x98c05c8e070370e5b0471b81c0dd393c21c4e070378e3d101000000005da745c4e07037982ac562591c6e0703758a92371b81c0dc64238dc8e070375bada67a2d1cae0702249cee0702209d2e0702189d8e0702149dee0702109e4e07020c9e8e07020c9eee07020c9f4e07020c9fae07020ca00e07020ca06e07020ca0ee070210a14e070214a1ee07021ca24e070228a2ae070230a30e07023ca36e070244a3ce07024ca44e070254a4ce070260a56e070268a5ee070270a68e070278a70e070284a790e87381c0a339fc3e1ee070298e851188b81c0a93a2c4a24e0702b0e8f1389b81c0af3a4c5228e0702c8e97158ab81c0b63a6c5a2cfb7db81c0ba4a7d06833399c5e2efb7db81c0be6a846230fc7e381c0c34a949248f778381c0c84a9c964af874b81c0cf4aa49a4cf872381c0d84ab3e46aef61abbb86b0e01ac381c0da2acb81c0d52acb81c0d02acb81c0cc2acb81c0c82acb81c0c52ac381c0c12ac381c0be2abb81c0ba2abb81c0b72ab381c0b42aab81c0b12aa381c0ae2a9b81c0ac2a9381c0a92a8381c0a72a7b81c0a52a6b81c0a32a5b81c0a12a4b81c09f2a3b81c09d2a2b81c09c2a1b81c09a2a0b81c09929f381c09829db81c09729c381c09629ab81c095299381c095297b81c094296381c094294381c093292b81c093290b81c09328f381c09328d381c09328b381c093289381c094287381c094285381c095283381c0bb5da58e04e0702f1789737f381c0bc5e260df2e0702f57a9a37a381c0cf67af97c9c477b81c0d0682fd7e9e474381c0db6b284da4bb5da9099ca71692a85baae171381c0b3272b81c0b7273381c0bb273b81c0c0273b81c0c4272b81c0ca271381c0d1200000000000000000000000000000000000000000073381c0dd276381c0da279381c0d5632b4deee070349a4cb65b1188a757db81c0d168b0582a2480381c0c06027ce08e0702f97c9c384b81c0bd5ea68e1ae0702f17898388b81c0bc5e25ce2ae070258a32e070258a3ae070254a42e070254a4ae070254a52e070254a5ae070254a60e070254a68e070254a6ee070254a76e070258a7ce070258a82e07025ca88e070260a8ee070264a94e07026ca98e070270a9ce070278aa0e070280aa4e070288aa8e070290aace070298ab0e0702a0ab2e0702a8ab6e0702b0ab8e0702bcabae0702c4abce0702d0abee0702dcac0e0702e8ac2e0702f4ac2e070304ac4e070310ac4e070320ac4e070330ac4e070344ac4e070354ac2e07036cac2e61b0bc46c0f51afca652f371b81c0da4af4a250f374b81c0d04aecf67b1e8f3fdfef77bbbddee070325eb71d8ebf9fce07030d2b51d8ebf9fce0702f92b31c8e3f9fce0702e92af1b8db81c0b63aac6a34e0702c8ea7198cb81c0ae3a8c6230e0702ace9f178bb81c0a83a6381c0a52a5381c0a22a3b81c0a02a2381c09d2a0381c09b29eb81c09829d381c09629b381c094299b81c092297b81c08f296381c08d294381c08b292b81c088290b81c08628e381c08328c381c082289b81c081287b81c081286381c080284381c080282b81c07f281381c07f27fb81c07f27e381c07f27cb81c08027b381c08027a381c081278b81c0b158a08ddce0702c96483376381c0b259210dd2e07032994b359a151cee0703558887372b81c0d961224dc8e07036d828c3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨48,64,464,512,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26265 :=
  Segment.checked (readColumns 256 0xa1405cae07036ce810172381c0dc39f409c6e070374e770371381c0de39bc146690819743464b16156a64570a45224097ca552a2c984a552a1c9c0de62a954a84371381c0dd63208dc6e070371907f372381c0db651f4dcae070369b4d46a31d8eae571f19cce0701ec9d0e0701e89d4e0701e49d8e0701e09dce0701e09e0e0701e09e6e0701e09eae0701e09f0e0701e09f4e0701e49fae0701e89fee0701e8a04e0701eca08e0701f4a0ee0701fca12e070208a14e070214a18e070220a1ae07022ca1ee070234a20e070240a22e07024ca24e070254a26e070260a28e070268a2ee070274a611c8e42210e07028126d209042e16e07028d2772492462310d86b81c0a559f43e1ee0702a4e8310883e1f0e0702b1289128942e170582be5f2e0702bda8d269345a2d0e8742a150780b81c0b37a441df6e0702dce972994c1deee0702f129b2a9541de4e07030529f2b95c1ddce07031d2a30774b81c0ce3a9c15cae07035cea9021ab3f46acf61abbac6b0e11ac381c0db2acb81c0d72acb81c0d22acb81c0cf2acb81c0cb2acb81c0c72acb81c0c42ac381c0c12ac381c0bd2abb81c0ba2abb81c0b72ab381c0b42aa381c0b22a9b81c0b02a9381c0ae2a8381c0ac2a7b81c0aa2a6b81c0a82a5b81c0a62a5381c0a42a4381c0a22a2b81c0a12a1b81c0a02a0381c09f29f381c09e29db81c09d29c381c09c29ab81c09c299381c09b297381c09b295b81c09b294381c09a292381c09a290381c09a28eb81c09a28cb81c09b28ab81c09b288b81c09c286b81c0be5f270e10e0702fd7e9e382381c0c06027cdfee07030582a137db81c0c261290deae070349a4c46229d1dee070355a2ce6732592bf5faad9d0e0703719ab13602e440000000000000000000000000000000000000000000000000001cce0703749dae0703689e6e07035c9f2e07034c9fce07033ca06e07031d84b4383b81c0c6632ace18e07030d86a6388381c0c26128ce2ae07030582a138cb81c0c06027ce3ae0702fd7e9e390b81c09d292b81c09c294b81c09c296b81c09b298b81c09b29ab81c09b29c381c09b29e381c09b29fb81c09c2a1381c09c2a3381c09d2a4b81c09e2a5b81c09f2a7381c0a02a8381c0a22a9381c0a42aa381c0a52ab381c0a72ac381c0a92ad381c0ab2ae381c0ad2aeb81c0af2af381c0b22b0381c0b42b0b81c0b62b1381c0b92b1b81c0bc2b2381c0bf2b2381c0c22b2381c0c62b2b81c0c92b2b81c0cd2b2b81c0d12b2381c0d62b2381c0db2b23846c6ee1b1bdc6c4fc1b0bf9c6e070368ebf2f97bfdd2e07033d2bd2e973fddce0703212b92d96bf9e8e0703092b73c9e4763afe7f381c0bd5acc7238fe7f381c0b84abc6e36fd7eb81c0b44ab46e36e0702c0ea91a8d381c0ac3a946632e0702a4e9f178bb81c0a53a645a2ce070288e93148a381c09f3a2b81c09d2a0b81c09a29eb81c09829bb81c095299381c093296381c090293b81c08e291b81c08b290381c08928eb81c08628db81c08328c381c08028a381c07d288b81c07c287381c07a285b81c079284381c079282b81c078281381c077280381c07627eb81c07627d381c07627c381c07627ab81c0ab559d8de6e0702ad5676378b81c0ab559d8ddce0702b15877376381c0c6632b15877475381c0cf611e0dd0e0703518079373b81c0d75f9e8dcce0703657e7c3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨48,64,416,464,57344,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26990 :=
  Segment.checked (readColumns 256 0x1cce0703657276372b81c0db5f9c8dc6e070371886f371381c0dd649b4d9c9c4e1a89a46816c1985be65171b81c063272b81c062273b81c061275381c060276381c05f277381c05e278381c05e279b81c05d27ab81c05d27c381c05d27d381c05d27eb81c05d27fb81c05e281381c05e282381c05f283b81c060285381c060286b81c061287b81c063289381c06428ab81c06528cb81c06728e381c068290381c06b291b81c06e293381c071294381c073295b81c076297381c079299381c07d29b381c08029d381c08329f381c0862a0c4220e070224e8b1289381c08d3a3c4e26e070240e95158ab81c0943a645a2ce070260e9d178bb81c09c3a850a85349a46230e0702816a5359ac6632fc7e381c0a45a9cda6d198cbf1f8e0702a56ab379bc6a34fd7eb81c0ae5abc6e36fd7eb81c0b34accb65b017cb81c0b94ad4be5f0579381c0c04adc19dae070324eb90473b81c0d43aec006bcfb1af3d06beea1afb886bce070374abce070360abae070354abae070344ab8e070338ab6e07032cab4e070320ab2e070314ab0e07030caaee070300aace0702f8aaae0702f0aa6e0702e8aa4e0702e0aa0e0702d8a9ee0702d4a9ae0702cca96e0702c8a92e0702c0a8ee0702bca8ae0702b8a86e0702b4a80e0702b0a7ae0702b0a74e0702aca6ee0702aca68e0702aca62e0702aca5ce0702aca54e0702aca4ee0702b0a46e0702b0a40e0702b4a38e0702b8a30e0702bca28e0702c0a20e0702c8a18e07032994b4384381c0cc662e0e08e0703399cbc380381c0d369b14df6e0703449eee0703549e4e0703609dae0703689cee07037080000000000000000000000000000000000000000000000000016ab21074b81c0db279b81c0d727d381c0d25fad168ae572a1600e070345a2c964b0582b2592a954a65328a20ce070341a0bf5fa79218e0702f97c9b388b81c0bc5e260e2ce0702ed769638db81c0bb5da54e3ee0702e97494392381c0ba5d250e50e07024ca58e07024ca60e070250a68e070250a70e070250a78e070250a7ee070254a86e070254a8ce070258a92e07025ca98e070260a9ee070264aa2e070268aa8e070270aace070278ab0e07027cab4e070284ab8e070290abae070298abee0702a4ac0e0702b0ac2e0702bcac4e0702c4ac4e0702d0ac6e0702e0ac6e0702ecac8e0702f8ac8e070304ac8e070314ac8e070320ac8e070330ac8e07033cac8e07034cac6e07035cac6e070370ac4e21b0ba46c0f21afbe86bd011ae419c8e070360eb50a75381c0ce3ac435dee07031cead3299439e6e0703092a73198c3dece0702f52a12f97c3df4e0702e529b2e97441fce0702d52951181381c0b13a3c4e0ae0702b8e891584381c0ab3a0c6216e0702a4e7b1c86b81c0a639b4921ae070290e1ae070288a1ae070280a18e07027ca18e070274a16e07026ca16e070268a14e070260a12e070258a10e07024ca0ee070240a0ce070230a08e070220a04e07020ca02e0702049fee0702c5628137f381c0b058200df8e0702c1608037db81c0b058200df4e0702ed548037cb81c0d168b054a8047bb81c0c551204dece07031d428237ab81c0c94fa0cde6e07032d3c84379381c0cd4ea492486478b81c0ce4da24ddee0703412e8e377381c0d229949dd8e070350e791b75b81c0d53a144dd4e07035ce8f0d74381c0d83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨48,64,416,464,63488,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26909 :=
  Segment.checked (readColumns 256 0x73b81c0d95d1b8dcae0703697e6b372381c0dc621a4dc4e07037592663669905a26216c1805bc5f171b81c05d272b81c05c273b81c05b274b81c05a275b81c05a277381c059278381c059279381c05827a381c05827bb81c05827cb81c05927e381c05927f381c059280b81c05a281b81c05b282b81c05b284381c05c285b81c05d286b81c05f288381c060289b81c06128ab81c06328c381c06528db81c06828f381c06a290381c06d290b81c070291b81c073293381c077294381c07a296381c07d299381c08029c43218e070210e7b0e87381c0873a0c4220e07022ce891289381c08e3a344e26e070248e93148a381c0963a5c562ae070268e9b3f9fcc663168b381c09e5a84d269188c3f1f8e0702896a5359ac6632fc7e381c0a75aa4de6f1a8d42e16fd7eb81c0ac6ab4c2610a7eb81c0b24ac435eee0702e0eb30d79381c0bf3ad42ddae070320eb90873b81c0d33aec0c6bcfe1af3dc6bcef1af3986bce01af381c0dc2aeb81c0d82aeb81c0d42ae381c0d12adb81c0ce2adb81c0cb2ad381c0c92acb81c0c62ac381c0c42ab381c0c12aab81c0bf2aa381c0bd2a9b81c0bb2a8b81c0ba2a7b81c0b82a7381c0b62a6381c0b52a5381c0b42a4381c0b22a3381c0b12a2381c0b02a0b81c0af29f381c0af29e381c0ae29cb81c0ae29ab81c0ae299381c0ae297b81c0ae296381c0af294381c0af292b81c0af290b81c0b028f381c0b128d381c0b228b381c0b4289381c0cb65ad8e1ce07033198b8385381c0cf67af4e0ae070349a4c3380b81c0cd27e381c0d327c381c0d6279b81c0d8277381c0da274381c0dc20000000000000000000000000000000000000000000000000000075381c0db27a381c0d727db81c0d3280b81c0ce283b81c0c562aa4e1ae07030984a3389381c0c06027ce2ee0702f97c9c38e381c0bd5ea68e42e0702f57a99392b81c0bc5e260e54e0702f17897397381c097299381c09729b381c09729d381c09729f381c0972a0b81c0982a2b81c0982a4381c0992a5b81c09a2a7381c09b2a8b81c09c2a9b81c09d2ab381c09e2ac381c0a02ad381c0a22ae381c0a42af381c0a62afb81c0a92b0381c0ab2b1381c0ae2b1b81c0b12b1b81c0b42b2381c0b72b2b81c0ba2b2b81c0bd2b3381c0c02b3381c0c42b3381c0c72b3381c0cb2b3381c0ce2b3381c0d22b2b81c0d62b2b81c0da2b23806c6e51b1bb46c4f61b0bf46bf041aec25cae070360eb70e75b81c0cd3ac449dee070318ead1679b81c0c13a9c61eee0702f0ea1359ac69f4e0702dd2993399c6dfae0702d12933399c7600e0702c12893b9dcca652081b81c0ad59fc920ce0702a8e752984381c0a7385381c0a5285b81c0a2285b81c0a0285b81c09f286381c09d285b81c09b285b81c099285b81c098285381c096285381c093284b81c091284381c08d283b81c089283381c084282381c080281b81c07d280b81c0ae571f0e00e0702b95c7c37fb81c0ae571ecdfae0702b55a7a37e381c0b9549e8df6e070341a0bf521e91f2e07030d447a37c381c0c5501ecdece07031d407b37ab81c0c94f9f0de6e07032d3e7d379381c0cd4f1f8de0e07033d3c8039b4b1dee07034538824a0c81dae07034d34854a3461d8e0703512e8a4a5c49d4e070358e9f0c74b81c0d83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨48,64,416,464,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26864 :=
  Segment.checked (readColumns 256 0x9e49dcee070361726749acb1cce0703697c65472381c0dc61988dc6e07037590603669785a0964b1709ae5b16e9645c6e0701609cae07015c9cee0701589d2e0701549d6e0701549dae0701509dee0701509e2e0701509e8e0701509ece0701509f0e0701509f6e0701509fae0701549fee070158a04e070158a08e07015ca0ce070160a12e070168a16e07016ca1ce070170a20e070178a24e070180a2ae070184a2ee070190a32e07019ca34e0701a8a38e0701b4a3ae0701c4a3ce0701d0a3ce0701dca3ee0701e8a40e0701f8a44e070204a5b0683381c08539cc8a450c86381c08849ec964b0e87381c08c4a0c4220e070240e893d9ecde6f2b95c4a24e070251a8f3a9d4b65b1389b81c0985a54be5f158abe9f4e07027169b2e9744218e0702852a13198c4e0ae0702992a53399c5600e0702ad2a9157e381c0b13ab451eee0702dceb11279b81c0be3ad441dce07031ceb70c73b81c0d33ae41c6bb011af3ec6bcf31af3ac6bce41af3806bae07036cabae070360ab8e070354ab8e070348ab6e07033cab4e070330ab2e070324ab0e07031caaee070314aace07030caaae070304aa6e0702fcaa4e0702f4aa0e0702eca9ee0702e8a9ae0702e0a96e0702dca92e0702d4a8ee0702d0a8ae0702cca84e0702c8a80e0702c8a7ae0702c8a74e0702c4a6ee0702c4a68e0702c4a60e0702c4a5ae0702c8a54e0702c8a4ce0702c8a46e0702cca3ee0702cca36e0702d4a2ee0702dca26e0703359ab9387b81c0ce672f0e16e070345a2c2383b81c0ca281381c0d027eb81c0d427cb81c0d627a381c0d8277381c0da274381c0dc20000000000000000000000000000000000000000000000000000075381c0db27a381c0d727e381c0d3281381c0cf284b81c0ca287381c0c964af57ab148a381c0c4622a0e32e07030984a338f381c0c060280e46e0702fd7e9e393b81c0be5f270e58e0702f97c9b398381c09b29a381c09a29c381c09a29e381c09a2a0381c09a2a1b81c09b2a3b81c09b2a5381c09c2a6b81c09c2a8381c09d2a9b81c09e2aab81c0a02ac381c0a12ad381c0a32ae381c0a52af381c0a72b0381c0a92b0b81c0ab2b1381c0ae2b1b81c0b12b2381c0b42b2b81c0b72b3381c0ba2b3b81c0bd2b3b81c0c02b3b81c0c32b4381c0c62b4381c0ca2b4381c0cd2b3b81c0d12b3b81c0d52b3b81c0d92b3381c0dd2b2b8c6cae91b23c46c6f91b14006c1071af435cae070360eb71375b81c0cd3acc5de0e070318ead1c7a381c0c03a9c81eee0702ece9f237d381c0b63a549dfae0702c8e8b2c80381c0af39d4d606e0702b0e0ae0702a4a10e070298a12e07028ca14e070284a16e07027ca18e070274a18e07026ca18e070264a18e07025ca18e070254a16e07024ca16e070244a14e070238a14e070228a12e070218a10e070204a0ee0701f0a0ae0702b55a79382381c0ac561e0e04e0702b15877380b81c0ab559d8dfee0702ad567537f381c0b6541d4df8e0703399cbc519d11f6e070345a2c1509d11f2e070311407437c381c0c64f9d0dece0703213e7537ab81c0ca4f9d4de6e070331407639c4c9e4e07033940774a2495e0e07034140784a5475dce0703493e794a745ddae0703513c7b4a9445d6e0703553a7e4ab431d2e07035d38814) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨48,64,416,464,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26851 :=
  Segment.checked (readColumns 256 0xa4c7dd0e07036172614a3c81cce0703697c5f4a2485c8e07036d865c4a1489c6e0703758e5a49fc8d985929d499a05726b9545ba54171381c053272b81c052273b81c051274b81c050275b81c050276b81c04f277b81c04f278b81c04f279b81c04f27ab81c04f27bb81c05027d381c05027e381c05127f381c051280b81c052281b81c053282b81c054283b81c056285381c057286381c059287381c05a288381c05c289381c05e28a381c06128b381c06428bb81c06728bb81c06a28c381c06e28cb81c07128cb81c07428cb81c07828cb81c07b28c381c07f28c381c08328b381c08628ab81c08a289b81c08e29acb220e070248e7d3399ca21ae070259289359ac9a14e07026d2932483b81c09f3a6c8a06e070290ea12080381c0aa3a9c75f8e0702bceab1b7c381c0b63abc61e6e0702f4eb31477381c0c63ad43dd0e070348eb90a1ae4146bafe1af3dc6bcef1af3a46bce31aeb806bae07036cab8e070360ab8e070354ab6e070348ab4e07033cab2e070334ab0e070328aaee070320aace070318aaae070310aa8e070308aa6e070300aa2e0702f8aa0e0702f4a9ce0702eca98e0702e8a94e0702e4a92e0702dca8ce0702d8a88e0702d4a82e0702d4a7ce0702d0a76e0702d0a70e0702d0a6ae0702d0a64e0702d0a5ee0702d0a56e0702d4a50e0702d4a48e0702d8a42e0702d8a3ae0702dca32e0702e4a2ae0703399cbc388b81c0c1286381c0c7284381c0cd281b81c0d127fb81c0d527d381c0d727a381c0d8277b81c0d9274381c0dc20000000000000000000000000000000000000000000000000000075b81c0db27ab81c0d627eb81c0d3281b81c0d0285381c0cc288381c0c728ab81c0bf28d381c0c763ab4e3ee07031188a7392381c0c261290e52e07030582a1396b81c0c06027ce64e07027ca6ce070278a74e070278a7ce070274a84e070274a8ae070274a92e070278a98e070278a9ee07027caa4e070280aaae070284ab0e070288ab4e070290ab8e070294abce07029cac0e0702a4ac4e0702acac6e0702b8ac8e0702c4acae0702ccacce0702d8acee0702e4ad0e0702f0ad0e0702fcad2e070308ad2e070318ad2e070324ad2e070330ad2e070340ad2e070350ad2e070360ad0e070370ad0e01b3b986cced1b2bd06c8fc1b1c086c30a1afc45cae07035ceb91776381c0cc3acc71e0e070314ead217a381c0bf3a9499f0e0702e8e9b2c7db81c0b53a3ccdfce0702c4e02e0702b8a08e0702a8a0ce07029ca10e070290a14e070284a16e07027ca18e070274a18e07026ca1ae070264a1ae07025ca1ae070254a1ae07024ca1ae070244a1ae07023ca18e070230a18e070220a16e07020ca14e0701f4a12e0701e0a0ee0702ad5675383381c0aa551d0e08e0702a95473381b81c0a9549c4e02e0702a15070380381c0b3539bcdfce0703359aba519bd1fae070341a0bf501b91f6e0703093e6e37cb81c0c44f9b8df0e0703193e6e37b381c0c84f9b8de8e07032d406f3a3ca9e6e070335426f4a6c89e2e07033d42704a9471dee07034542714ab459dae07034d42724acc45d8e07035542734ae431d4e07035d42754) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨48,64,464,488,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28193 :=
  Segment.checked (readColumns 256 0xa9405cee070368ea10072b81c0db5321d29f0072381c0dd5820129aff71381c0de5b9ed296ff5f1dca92fe629d0a8f00651c4a8902681bca83056a9b4a7b096d1aca712492441be69398492491971381c068472381c067273381c066274b81c065275b81c065276b81c064277b81c064279381c06427a381c06427b381c06427cb81c06527db81c06527eb81c06627fb81c067281381c068282381c069283381c06a284381c06b285381c06d286381c06e287381c071288381c073288b81c076289381c079289381c07c289b81c07f28a381c08228a381c08528a381c08828a381c08b289b81c08e289381c092288b81c095299c9e1ee070260e752086b81c09c39f47214e070280e85379bcb65b1983381c0a45a2cba5d1781381c0a84a44be5f167f381c0ad4a5cc261157db81c0b14a74c663147bb81c0b74a8451e6e0702f4ea51277b81c0c33aa441d6e07032cead0c73381c0d63abc206b3021acbf06b4f31adba06b6e11adb81c0dc2ae381c0d72ae381c0d32ae381c0d02adb81c0cc2adb81c0c92adb81c0c52ad381c0c22acb81c0c02ac381c0bd2abb81c0ba2ab381c0b82aab81c0b62aa381c0b32a9381c0b12a8b81c0af2a7b81c0ad2a7381c0ac2a6381c0aa2a5381c0a82a4381c0a72a3381c0a52a1b81c0a42a0b81c0a429f381c0a329db81c0a229c381c0a229ab81c0a1299381c0a1297b81c0a0296381c0a0294381c0a0292b81c0a0290b81c0a028eb81c0a128cb81c0a128ab81c0c160a88e22e07030984a3386381c0c361a94e10e07031188a7381b81c0c562aa8dfce07031d8eae37c381c0d56ab41a0cd66b2994b4678b81c0d8274b81c0dc20000000000000000000000000000000000000000000000000000074381c0dc278b81c0d927c381c0d627fb81c0d2282381c0ce285381c0c7287b81c0c6632b0e28e07030d86a638cb81c0c26128ce3ae07030180a0391381c0bf5fa78e4ce0702fd7e9d395381c09c297381c09c299381c09b29b381c09b29d381c09b29eb81c09b2a0b81c09b2a2381c09c2a3b81c09c2a5381c09d2a6b81c09e2a8381c09f2a9381c0a02aab81c0a22abb81c0a42acb81c0a52adb81c0a72aeb81c0a92af381c0ab2b0381c0ad2b0b81c0b02b1b81c0b22b2381c0b52b2b81c0b72b3381c0ba2b3381c0bd2b3b81c0c02b3b81c0c32b4381c0c72b4381c0ca2b4381c0ce2b4381c0d22b4381c0d62b3b81c0db2b3b846ceea1b33d46cafc1b24086c70672381c0d93b0c29d2e070338ec10c77381c0c63af4d66b0c79381c0c04ae4d2690d7b381c0ba4ad4ce670d7db81c0b54ac4ce670e80381c0b04aacc6631f8fc5a2d128943a0ee0702b1ea7198cc2a14fc7e381c0a85a8d369b49a4d0a85349a46230fc7e381c0a48a745e2ee070284e97309848a45158ab81c09d5a3cb65b1389b81c09a4a14a6531188b81c09749cc8a450c86381c094490381c09228eb81c08f28db81c08c28d381c08a28cb81c08728c381c08428b381c08228ab81c07f28a381c07c289381c079288381c076287381c075286381c073284b81c072283b81c070282b81c06f281b81c06e280381c06d27f381c06c27e381c06c27cb81c0a6531acdeee0702994c6b37ab81c0a6531acde6e0702954a6a378381c0c361a954a6a477381c0c361a994c6b476381c0cd5f9acdd4e0703497c6c374b81c0d65f1b0dcee0703617c6d3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨48,64,488,512,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 28270 :=
  Segment.checked (readColumns 256 0xae47a3cff7fbbddee0703596b9289443a1cf474b81c0d95adbd1cae07036ceb2f371b81c0dd3ac3c46aef055228aaaed59a10aa6ed5d1fcaa2ee601eca9f1f8fbc18a9f4f9e129920903d58e9f4f9d929322913ed929f4f9d128d2391c05c4e07037992725a1492490771b81c0dd651c567b2592c39c8e07036d966f59bc9a4d1673381c0d9681b95cee07029d4e6d374381c06d275381c06c275b81c06c276b81c06c277b81c06c279381c06c27a381c06d27b381c06d27c381c06e27d381c06f27e381c07027f381c071280381c072281381c074282381c077282b81c079283381c07c283b81c07f284381c082284b81c084284b81c087285381c08a285381c08d285381c090284b81c093284b81c096284381c099283381c09c282b81c0a0281b81c0a3280b81c0a729a4a9fce0702ace7b247db81c0af3a1481f0e0702cce8d1d7ab81c0b83a5469e4e0702f8e9b1777381c0c43a7c4dd6e070330ea30f73381c0d63a9c286ab041ab3f86aef51abbac6b0e31acb81c0dd2acb81c0d92ad381c0d52ad381c0d12ad381c0cd2ad381c0ca2acb81c0c72acb81c0c32acb81c0c02ac381c0bd2abb81c0ba2abb81c0b72ab381c0b52aab81c0b22aa381c0b02a9381c0ae2a8b81c0ab2a7b81c0a92a7381c0a82a6381c0a62a5381c0a42a4381c0a32a2b81c0a12a1b81c0a02a0381c09f29eb81c09e29db81c09e29c381c09d29ab81c09c299381c09c297381c09b295b81c09b293b81c09a292381c09a290381c09b28e381c09b28c381c09b289b81c0be5f270e1ee0702fd7e9d385381c0bf5fa78e0ae07030180a037fb81c0c160a88df2e070349a4c361a991e6e070355a0aa375381c0dc642f178af45f2d040001a8ce16cb345b2d1100000000000000000000000000000000000000000000073b81c0dc278381c0d927b381c0d727e381c0d4281381c0d1283b81c0ce286381c0c9288b81c0c328b381c0ca652d0e34e07031d8ead38fb81c0c562aa4e46e07030d86a6393b81c0a4295b81c0a3297b81c0a2299b81c0a129bb81c0a129d381c0a029f381c0a02a0b81c0a02a2b81c0a12a4381c0a12a5b81c0a22a6b81c0a32a8381c0a42a9b81c0a52aab81c0a72abb81c0a82acb81c0aa2adb81c0ac2aeb81c0ad2af381c0af2b0381c0b22b0b81c0b42b1381c0b62b2381c0b92b2b81c0bb2b3381c0be2b3381c0c12b3b81c0c42b4381c0c72b4381c0ca2b4b81c0ce2b4b81c0d12b4b81c0d62b4b81c0da2b4b806d0e81b43d06d0fc1b3c046cd0572381c0d93b2c21d2e070338ec70977381c0c53b14d66b0979b81c0bf4b04d269097c381c0b94af4ce67087fb81c0b34ae47a3d0e873fdfee0702b96b74ba5cf2791d8ec361afe7f381c0aa7ac47238fe7f381c0a64ab46e36e070284ea91a8d381c09e3a946632e070268e9f178bb81c0963a5c562ae07024ce8d1389b81c0903a0c4220e070234e74e070228a66e07021ca5ae070210a52e070204a4ce0701f8a48e0701f0a44e0701e4a40e0701d8a3ce0701cca36e0701c0a32e0701bca2ce0701b4a26e0701aca22e0701a8a1ce0701a4a18e07019ca14e070198a0ee070194a0ae070190a04e070190a00e07018c9fae0701889f6e0701889f0e0701889ece0702854262379b81c0a150988de2e0702854262377381c0c160a854262476381c0c160a8944634) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨48,64,464,512,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27917 :=
  Segment.checked (readColumns 256 0xaf401d0e070364ebb0073381c0da3ae3fdc8e07037136864ad3f9c6e0703754c7e4acbf55c782ac3f16a742ab3f174712aa3f57e6e2a93fd886c2a7c05929a4d1a8e992994c1994994c9a12932a9542d94994c99d28b2b95c45c4e07037994655a04b2591872381c0dc659916712072b81c0da6618d1cee070371b8da6d35da063574381c0d96cb45a2c160a854262675381c061275b81c061276b81c061277b81c061278b81c061279b81c06227ab81c06227bb81c06327cb81c06427db81c06527eb81c06627fb81c067280b81c069282381c06a283381c06d283b81c070284381c074284b81c077285381c07a285b81c07e286381c081286381c084286381c087286381c08a286381c08e285b81c091285b81c094285381c097284381c09b283381c09f282381c0a2281381c0a6280381c0aa2a0ca1fae0702bce8f237d381c0b43a5c7dece0702e8e9d1a79381c0c03a8c59dae070320ea71173b81c0d33aac2c6af041ac3f86b2f61ad3b86b4e71adb846b6e070374ab8e070364ab8e070354ab8e070344ab8e070338ab8e070328ab8e07031cab6e070310ab6e070304ab4e0702f8ab2e0702f0ab0e0702e4aaee0702dcaaae0702d4aa8e0702ccaa4e0702c4aa2e0702bca9ee0702b8a9ae0702b0a96e0702a8a92e0702a4a8ce0702a0a86e07029ca82e070298a7ce070298a76e070294a70e070294a6ae070290a62e070290a5ce070290a54e070290a4ee070290a46e070290a3ee070294a36e070294a2ce07030d86a6389381c0c4622a0e1ae0703158aaa384b81c0c763ab4e08e07032592b137f381c0cc662dcdf2e07034c9e4e0703609d4e070370800000000000000000000000000000000000000000000000000001d2e07036c9e2e07035c9f0e0703549fce07034ca08e070344a12e070338a1ce07032ca26e07031ca30e070308a3ae0702e8a42e07032592b2393381c0c763ab4e54e0702a8a5ce0702a0a64e07029ca6ce070294a74e070294a7ce070290a84e070290a8ae070290a92e070290a98e070290a9ee070294aa4e070298aa8e07029caaee0702a0ab2e0702a8ab6e0702acabae0702b4abee0702bcac2e0702c4ac4e0702ccac8e0702d4acae0702dcacce0702e4acee0702f0ad0e0702f8ad2e070304ad4e070310ad6e07031cad6e070328ad8e070334ad8e070344ad8e070354ad8e070368ad6e070378ad6e41b53b06d4f51b4bf06d1031b3c21cae07035cecb0c76381c0cb3b243de0e07030cec5117ab81c0bc3b04e673127cb81c0b64af4de6f117f381c0b14ae4da6d1082381c0ac4accea751c8e4361afe7f381c0a86abce6731b8dc3218fd7eb81c0a46aa46a34fd7eb81c0a04a946632e070270e9f178bb81c0993a645a2ce070258e93148a381c0923a24ae571289381c08f49ecc6632592c3a1ce070231644e070228a3ee07021ca3ae07020ca38e070200a36e0701f4a32e0701e8a30e0701d8a2ce0701cca2ae0701c0a24e0701b0a1ee0701a8a1ae0701a4a16e07019ca10e070198a0ce070194a08e07018ca02e0701889fee0701889fae070285426137d381c0a050180df0e070281406037b381c0a05017cde8e070281405f379381c0c060281405f477b81c0c060281405f477381c0cb60180dd8e0703417c60375381c0d45f180dd0e0703597e613) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨48,64,464,512,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 28045 :=
  Segment.checked (readColumns 256 0xb2405d2e070364ec70073b81c0da4d9f92c4ff72b81c0dc521dd2c2fe71b81c0dd559cd2c12e973f5646f3af3ed706c2aebed7a692adbf184672acbf58c652abcaa54fe6525d2e634aacb2590365a592c614a94b2590765980e9f2d96c31c4e070379965f5a5cba5d1272381c0dc6597968f2f97c61cae0703699a5d5a0cc2611f73b81c0db6db65b2d669175e6f30984a9d2e070361b0d0682fd7e9e4f1721d4e0701709d8e0701709dce0701709e0e0701709e2e0701749e6e0701749eae0701789eee07017c9f2e0701809f8e0701849fce070188a00e07018ca04e070194a08e070198a0ce0701a4a0ee0701b4a10e0701c0a12e0701d0a14e0701dca16e0701e8a16e0701f8a16e070204a18e070214a16e070220a16e07022ca16e07023ca14e070248a12e070254a10e070264a0ce070274a08e070284a04e070294a00e0702a49fae0702b8a832e7d381c0b33a3c99eee0702e4e992179381c0bf3a7c6ddce070320ea51573b81c0d33aa43c6ad081abc046b0fa1acbcc6b4ec1adb986b6e11ae381c0dc2ae381c0d82ae381c0d52ae381c0d12ae381c0ce2ae381c0ca2ae381c0c72adb81c0c42adb81c0c12ad381c0bf2ac381c0bd2abb81c0ba2ab381c0b82aab81c0b62a9b81c0b42a9381c0b22a8381c0b12a7381c0af2a6381c0ad2a5381c0ac2a3b81c0ab2a2b81c0aa2a1381c0a929fb81c0a929e381c0a829cb81c0a829b381c0a7299b81c0a7297b81c0a7296381c0a7294381c0a7292381c0a7290381c0a828e381c0a828c381c0c562aa8e26e0703198cac387b81c0c763ab8e14e07032592b2382b81c0cc662e0dfee0703389f2e0703509e6e0703609d6e07036c800000000000000000000000000000000000000000000000000001d2e07036c9e4e07035c9f2e0703509fee070348a0ae070344a14e07033ca20e070330a2ae070324a34e070314a3ce070304a46e0702eca50e0702d0a58e0702c0a60e0702b4a68e0702a8a70e0702a4a78e0702a0a80e07029ca88e070298a8ee070298a96e070298a9ce07029caa2e0702a0aa8e0702a0aace0702a4ab2e0702acab6e0702b0abae0702b8abee0702c0ac2e0702c4ac4e0702ccac8e0702d4acce0702dcacee0702e4ad0e0702f0ad2e0702f8ad4e070304ad6e07030cad8e070318adae070324adae070334adae070340adae070350adae070360adae070370adae11b63a06d8f01b5be06d4ff1b4c186d10b72b81c0d73b3441d8e07032cec91478b81c0c23b145deae0702ecec1197cb81c0b63af469fce0702c0eb73b9dc6e04e0702ad2b33a9d46e0ce07029d2ad389c46a16e07028d2a744a24da6d1a88381c09f5a850a85349a4662ce07026d69b3198c8e47168b381c0975a4cba5d2190c6a35148a381c0946a249e36e070244e71358db81c08e38db81c08b28d381c08828d381c08428cb81c08128cb81c07e28c381c07b28bb81c07728b381c07428ab81c070289b81c06d288b81c069287b81c067286b81c065285b81c064284381c062283381c061282381c060281381c05e27fb81c09f4f974dfae07027d3e5d37db81c09e4f170df2e0702793c5b37bb81c09e4f16cde8e0702fd7e9d4e9691e4e0702fd7e9d4e9691e0e070341a0bf5fa753a5a577381c0cb5f168dd8e0703417a5b375b81c0d35e96cdd2e0703557c5b3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨48,64,416,512,32768,81920⟩ := (cutF 57344 (cutB 464 (cutF 45056 b0_ok (cutB 440 b1_ok b2_ok)) (cutF 45056 b3_ok b4_ok)) (cutB 464 (cutF 69632 (cutF 63488 b5_ok b6_ok) (cutF 75776 b7_ok b8_ok)) (cutF 69632 (cutB 488 b9_ok b10_ok) (cutF 75776 b11_ok b12_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
