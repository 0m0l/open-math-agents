import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
def b0 : Box := ⟨176,192,0,48,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 27358 :=
  Segment.checked (readColumns 256 0x25ae07019ca54e070198a4ce070194a44e070190a3ee07018ca36e070188a2ee070184a26e070180a1ee070180a16e07017ca0ee07017ca06e07017c9fee07027d3e5e37db81c09f4f978dece070281405f378b81c0c060281405f475b81c0d06830180a05020100703817ddc4e06c1809ac6116c9885c8e07018c9d2e0701909d8e0701949dee0701989e2e0701a09e6e0701a49e8e0701ac9ece0701b49eee0701bc9eee0701c49f0e0701cc9f0e0701d49eee0701dc9eee0701e89ece0701f09eae0701fc9e6e0702089e2e0702149dee0702209d8e0702309d4e07023c9d2e07024c9d4e0702609d6e070361b0d06830180a0576381c0da6d35daed3476b81c0d4276b81c0d3277381c0d3277381c0d3277381c0d2277381c0d2277381c0d2277381c0d2277381c0d2277381c0d2277381c0d2277381c0d2276b81c0d2276b81c0d2276b81c0d227739dcee07034cddee07034c9dee0703509dee0703509dce0703549dae07035c9d6e0703609d2e0703689c8e07037480000182aa169a885b89d171381c099273381c096275381c094277381c091278b81c09027ab81c08e27c381c08d27db81c08c27f381c08b281381c08a282b81c089284381c089285b81c089287381c089288b81c08928a381c08928bb81c08928d381c08a28eb81c08b290381c08c291381c08e292381c08f293381c091294381c092295381c094296381c096297381c098298381c09a299381c09d299b81c09f29ab81c0a229b381c0a429c381c0a729cb81c0aa29db81c0ae29e381c0b129eb81c0b529f381c0b929fb81c0be2a0381c0c32a0381c0c82a0381c0cf2a0381c0d82a038867ee419f381c0d729eb81c0d029e381c0cb29db81c0c729cb81c0c229c381c0bf29bb81c0bb29ab81c0b829a381c0b5299381c0b3298b81c0b0297b81c0ae296b81c0ac295b81c0aa294b81c0a8293b81c0a6292b81c0a5291b81c0a4290b81c0a228fb81c0a128e381c0a028d381c09f28bb81c09f28ab81c09e289381c09e287381c09e285b81c09e284381c09f282381c0a0280b81c0a127eb81c0a327d381c0a527b381c0a7279381c0aa277381c0ad275381c0b1272b81c0b626faf440000000000001c8e0703709cce0703689cee0703649d0e0703609d0e07035c9d2e07035c9d4e0703589d4e0703589d4e0703589d4e0703589d6e0703589d6e0703589d6e0703589d6e07035c9d6e07035c9d4e070365b2d1375381c0c5275381c0bb275381c0b2276381c0ab278381c0a427a381c09e27c381c09827e381c09327f381c08e27fb81c089280381c087280b81c084281381c081281381c07f281381c07c281381c07a281381c078280b81c076280b81c074280381c07227fb81c07027f381c06e27eb81c06d27db81c06b27cb81c06927bb81c06827ab81c067279b81c065278381c064276b81c063274b81c062272381c06126d1805a05f167a5d2e5f273b81c0dc6897cde0e070361b0d068301809f4f9fcfe5e77b381c0c06027d3e5e47e381c0c06027d3e5e480b81c09f4f978e0ce070281405f385b81c0a05017ce20e070281406038a381c06128c381c06128eb81c062290b81c064292b81c065294b81c066296b81c067298381c06929a381c06a29c381c06c29db81c06d29fb81c06f2a1381c0712a2381c0732a3b81c0752a4b81c0772a6381c07a2a7381c07c2a8381c07f2a8b81c0822a9b81c0852aab81c0892ab381c08c2ac381c08f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨176,192,0,48,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27079 :=
  Segment.checked (readColumns 256 0x25ae070188a54e070180a4ce07017ca44e070178a3ce070174a36e070170a2ee07016ca26e070168a1ee070164a16e070164a0ee070160a06e070271385837fb81c09c4e15cdf6e070271385737b381c0be5f2713857478b81c0cf67af97c9c4e1615d6e07035da658371381a6964b160da4964b1649ac5a171381c05a273b81c05b275381c05d276b81c05e277b81c05f278b81c060279b81c06227a381c06427ab81c06527ab81c06727b381c06927b381c06b27ab81c06d27ab81c06f27a381c072279381c074278b81c077277b81c07a276b81c07d275b81c080275b81c083276381c087276b81c08b277b81c0d76bb359ab95ca455e0e070361b0cf67af97c9c578b81c0d86c351a8cf478b81c0d0278b81c0cf279381c0cf279381c0ce279381c0ce279381c0ce279381c0ce279381c0ce279381c0cd279381c0cd279381c0ce2793b5dae974b81c0ce4793a5d2e070338de6e974b81c0ce37a3a9d4e07033cde8e0703409e8e0703409e6e0703449e4e07034c9e0e0703509dce0703589d6e0703609cae0703708000000019ca616c2805bc9b171b81c098273b81c095275b81c093277b81c091279381c08f27b381c08e27cb81c08d27eb81c08c280381c08b281b81c08b283381c08a284b81c08a286381c08a287b81c08a289381c08b28ab81c08c28c381c08d28d381c08e28e381c08f28f381c091290b81c092291b81c094292381c096293381c098294381c09a295381c09c296381c09f296b81c0a1297b81c0a4298381c0a7299381c0aa299b81c0ad29a381c0b129b381c0b429bb81c0b829c381c0bd29c381c0c229cb81c0c829cb81c0cf29c43218f67b3add6e070361670e319bb9466ce070360a6ae070344a68e070330a64e070320a62e070310a60e070300a5ce0702f4a5ae0702e8a56e0702dca54e0702d0a50e0702c8a4ce0702c0a48e0702b8a44e0702b0a40e0702aca3ce0702a4a38e0702a0a34e07029ca30e070298a2ae070294a26e070290a20e070290a1ae07028ca16e07028ca10e07028ca08e07028ca02e0702949fae0702989f2e07029c9eae0702a89e2e0702b09dae0702bc9d0e0702cc9c6e0702e09b6bf1000000000000000072b81c0db274391c8e070364dd2e07035c9d4e0703589d6e0703549d8e0703509d8e0703509dae07034c9dae07034c9dae07034c9dce07034c9dce07034c9dce07034c9dce070369b4d76bb4d1dae070361b0cf376b81c0d96cb49a4c4476b81c0b8276381c0af275b81c0a7275b81c0a0276b81c09a278381c094279b81c08f27b381c08a27cb81c08527db81c08127e381c07e27eb81c07c27f381c07927f381c07727f381c07527f381c07327f381c07127f381c06f27eb81c06d27eb81c06b27e381c06927d381c06727cb81c06627c381c06427b381c06327a381c062279381c060277b81c05f276381c05e274b81c05d272b81c05c26f9705a85b1661685905a174381c0dc64a49245a478381c0d664a49245a47bb81c0cd65b2190c4622f57aaf57a4d265a87eb81c0bf5fa753a5a481381c0bf5fa753a5a483b81c09e4f16ce18e0702793c5b388b81c09e4f170e2ae0702793c5c38d381c05d28f381c05f291381c060293b81c061295b81c063297b81c064299b81c06629bb81c06829d381c06929f381c06b2a1381c06d2a2b81c06f2a3b81c0712a5381c0742a6b81c0762a7b81c0792a9381c07c2aa381c07f2ab381c0822abb81c0852acb81c0882adb81c08c2aeb81c08f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨176,192,48,96,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27045 :=
  Segment.checked (readColumns 256 0x99b81c063297b81c062296381c060294381c05f292b81c05e290b81c05c28eb81c05b28cb81c05a28ab81c059288b81c059286b81c058284381c057281b81c05727fb81c09b4d958df2e07026d3656379b81c0be5f26d3656476b81c0cf67af97c9b4d9595c4e06d15c9b05716d9605cee0701609d8e0701649e0e0701689e8e07016c9eee0701709f4e0701789f8e07017c9fee070180a02e070188a04e070190a08e070194a0ae07019ca0ce0701a4a0ee0701aca10e0701b4a12e0701c0a12e0701c8a12e0701d0a12e0701dca10e0701e8a10e0701f0a0ee0701fca0ce070208a08e070218a04e07022c9fee0702409f6e0702589f0e0702749eae0702909e4e0702ac9e0e0702cc9e0e0702e89e0e0703049dee07031c9dee0703309dee070361b0d0377b81c0d96cb48ddce07034c9dce07034c9dce07034c9dae0703509d8e0703509d8e0703549d6e0703549d4e0703589d2e07035c9cee0703609cce0703689c6e07037480000000000001b2b41702b05cce07029c9d6e07028c9dee0702809e6e0702789eee07026c9f6e0702689fce070260a04e07025ca0ae070258a12e070258a18e070258a20e070258a26e07025ca2ae070260a30e070264a34e070268a3ae07026ca3ee070270a44e070278a48e07027ca4ce070284a50e07028ca54e070294a58e07029ca5ce0702a4a60e0702b0a64e0702bca66e0702c8a6ae0702d4a6ee0702e0a70e0702f0a74e070300a76e070310a78e070328a7ae070340a7ce070360a7ce219f39067ce07035ca7ce070340a7ce070328a7ce070314a7ce070304a7ae0702f0a7ae0702e0a76e0702d4a74e0702c8a72e0702bca70e0702b0a6ee0702a4a6ae070298a68e070290a64e070288a62e070280a5ee070278a5ae070270a56e070268a54e070264a50e07025ca4ce070258a46e070250a42e07024ca3ee070248a38e070244a32e070244a2ce070244a26e070244a20e070244a1ae070244a14e070244a0ee070248a08e070248a02e07024c9fce0702509f4e0702549eee07025c9e8e0702649e0e07026c9dae0702749d2e0702809cae07028c9c0a716c2b44000001cce0703709d4e0703689dae0703609e0e07035c9e2e0703589e4e0703589e4e0703549e4e0703549e2e0703549dee0703549dae673381c0d5375381c0d5275381c0d5274b81c0d5274b81c0d6274b81c0d6274b81c0d7274381c0d7274381c0d8273b81c0d9273b81c0d9273381c0da272b81c0db272381c0dc271b81c0dd271381c0de66a94daca016ea6c5c4e07025c9cce0702509d0e0702449d4e0702389d8e07022c9dae0702209dce0702189dee07020c9e0e0702049e0e0701fc9e0e0701f49dee0701ec9dee0701e49dce0701dc9d8e0701d49d6e0701d09d2e0701c89cce0701c49c6e0701bc9bc6e16a1b459a6c1651ac5cce070375969b4d9a91dae070361986a379b81c0d26932d96c361a954a6967c381c0c361a954a6947eb81c0c2612914868480b81c0a4521a0e0ce0702914868385381c0a4521a0e1ce0702954a69389381c06928b381c06a28d381c06b28f381c06b291381c06c293381c06d295381c06e297381c070299381c07129b381c07229d381c07329eb81c0742a0b81c0762a2381c0772a3b81c0792a5b81c07b2a6b81c07d2a8381c07f2a9381c0812aab81c0832abb81c0862acb81c0882adb81c08a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨176,192,48,96,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26744 :=
  Segment.checked (readColumns 256 0x99b81c05e298381c05c296381c05b294b81c059292b81c058290b81c05728eb81c05528cb81c05428ab81c053288b81c052286b81c051284b81c051282381c0984c140dfee070261305037d381c0bc5e261304f47a381c0bc5e261304f476b81c0ce672f178984c13d5c4e06b24d264f36a1405b050172b81c051275b81c052277b81c052279381c05327ab81c05427c381c05627db81c05727eb81c05827fb81c05a280381c05b281381c05d281b81c05f282381c061282b81c063282b81c065282b81c067282b81c069282b81c06c282b81c06e282381c071281b81c074281381c076280381c07927f381c07d27e381c08227d381c08727bb81c08d27ab81c09327a381c09a279b81c0a2279b81c0aa27a381c0b227a381c0b927a381c0c0279b81c0c5279b81c0d56ab24de6e070359accc379381c0d76bb34de4e07035daed369b391e2e070361b0d46a33d1e2e0703409e0e0703449dee0703449dce0703489dae07034c9d6e0703549d4e773b95cae0703591d0e472381c0d9372389c4e070374c000000000000001a6b416eab05c6e0702989d0e07028c9d8e0702809e0e0702749e8e07026c9f0e0702689f8e070260a00e07025ca06e07025ca0ee07025ca14e070260a1ae070260a1ee070264a24e070268a2ae07026ca2ee070270a32e070274a38e07027ca3ce070284a40e070288a44e070290a48e070298a4ce0702a4a50e0702aca54e0702b8a58e0702c4a5ae0702d0a5ee0702dca62e0702eca64e0702fca66e070310a68e070324a6ae07033ca6d0b85bd5eaea75381c0d859b38c66f0e87394a6ce070360a6ce070344a6ce07032ca6ce070318a6ae070308a6ae0702f8a68e0702e8a66e0702d8a64e0702cca62e0702c0a60e0702b8a5ce0702aca5ae0702a4a56e070298a54e070290a50e070288a4ce070280a4ae07027ca46e070274a42e070270a3ee070268a3ae070264a36e070260a32e07025ca2ce070258a26e070258a20e070258a1ce070258a16e070258a10e070258a08e07025ca02e07025c9fce0702609f6e0702649f0e07026c9e8e0702709e2e0702789dae0702809d2e07028c9cae0702989c0ab16d2c459cbc10000000074381c0db276381c0d8278381c0d6279381c0d527a381c0d427b381c0d327b381c0d327bb81c0d227b381c0d227ab81c0d2279ba5d2e070348de0e874381c0d2376ba5d2e673381c0d2476381c0d3276381c0d3276381c0d4275b81c0d4275b81c0d5275381c0d6275381c0d6274b81c0d7274381c0d8273b81c0d9272b81c0db5e2a8dc8e070371949d371381c0de69258db29216f23c5c4e07022c9c8e0702249cce0702189d0e0702109d4e0702049d6e0701fc9d6e0701f49d8e0701ec9d8e0701e09d8e0701dc9d8e0701d49d6e0701cc9d4e0701c49d2e0701c09d0e0701b89cce0701b49c8e0701ac9c06a16e9a45ac6816719c590661619945cee0703718265377381c0d860a4d266547a381c0d461194df2e0703398493499f0f86457f381c0d168b0582a251191604e07030582a25119120ee0702894464385b81c0a251190e1ee07028d4665389b81c0a351994e2ee07028d466638db81c067290381c068292381c069294381c06b296381c06c298381c06d29a381c06f29c381c07029e381c0712a0381c0732a2381c0752a3b81c0762a5b81c0782a7381c07a2a8b81c07c2aa381c07e2abb81c0812acb81c0832adb81c0852af381c0872b0381c08a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨176,192,96,144,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26112 :=
  Segment.checked (readColumns 256 0x97381c067295b81c064294b81c062293381c060291b81c05f290381c05d28eb81c05b28d381c05928bb81c058289b81c056287b81c055285b81c054283b81c053280b81c0994c948df8e070265325237ab81c0bd5ea653251477381c0cf67af57a994c9455c4e06d9449b05116e1445d2e0701489dce07014c9e6e07014c9eee0701509f6e0701549fee070158a04e07015ca0ae070160a0ee070168a14e07016ca18e070170a1ce070178a20e070180a24e070188a28e070190a2ae070198a2ce0701a0a30e0701a8a32e0701b0a34e0701bca36e0701c4a38e0701d0a3ae0701d8a3ce0701e4a3ee0701f4a3ce070204a3ae070218a38e070228a32e07023ca2ce07024ca24e070260a1ae070274a0ee070288a04e07029c9fae0702b09f2e0702c09ece0702d49e6e0702e49e2e0702f89e0e0703089dce0703189dce0703289dae0703349d8e0703409d6e0703489d2e0703549d0e07035c9cce0703649c6e07037480000000000000000000001bebb173381c0b4276381c0af278b81c0ac27b381c0ab27d381c0aa27f381c0a9281381c0a9283381c0a9284b81c0a9286381c0a9287b81c0aa289381c0ab28ab81c0ac28c381c0ad28d381c0ae28eb81c0af28fb81c0b1291381c0b3292381c0b5293381c0b7294b81c0ba295b81c0bd296b81c0c0297b81c0c3298381c0c7299381c0cc299b81c0d129a42a14f57aba9d4e07036566ae319b39066ce070360a6ee070348a6ee070330a6ee070320a6ee07030ca70e0702fca70e0702eca6ee0702dca6ee0702cca6ee0702c0a6ee0702b4a6ce0702a4a6ce070298a6ae07028ca68e070280a68e070274a66e07026ca64e070260a62e070258a5ee070250a5ae070248a58e070240a54e07023ca50e070234a4ce070230a48e070228a42e070228a3ce070224a38e070220a32e07021ca2ce07021ca26e07021ca22e070218a1ce070218a16e070218a10e070218a08e07021ca02e07021c9fce0702209f6e0702209eee0702249e8e0702289e0e07022c9dae0702309d2e0702349c8e07023c9bc9016824858e94160a585769a174381c0dc5b27cddee07036568ad56a991e8e07035960ad37c381c0d327db81c0d027fb81c0ce280b81c0cc282381c0ca283381c0c9284381c0c9285381c0c9285b81c0c9286b81c0ca287381c0cb287b81c0cc288381c0ce288381c0d0288b81c0d2288b81c0d4289381c0d6289381c0d9289381c0d9289be5f2ec76399cce371b81c0da689bbdc8e070370e2af771b81c0dd38a3f1c4e070378c00000000000180a4163a7459898167a545a2911692385a48b168a2459c87165a1058e8216220457e7f172b81c0dd5e9f8dd4e0703697c9e4f1f51dce07035d7e7c379381c0d45f9ecdece07033d807937d381c0c7612e572b0582753a7867eb81c0c6632b15878480b81c0ac561dce0ae0702b15877384381c0ac561dce18e0702b15877388381c07728a381c07828c381c07828e381c079290381c079292381c07a294381c07a296381c07b298b81c07c29ab81c07d29cb81c07e29eb81c07f2a0b81c0802a2b81c0812a4381c0832a5b81c0852a6b81c0872a8381c08a2a9b81c08c2aab81c08e2abb81c0902) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨176,192,96,120,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 28579 :=
  Segment.checked (readColumns 256 0x99381c05f297b81c05d296b81c05b295381c059293b81c057292381c055290381c05328eb81c05228cb81c05028ab81c04f288b81c04e286381c04d283b81c0964b130e04e0702592c4b37e381c0964b12cdece0702ed76954a9291dce0703399cbb5da552a4a571381ae4a26a9285b24a173b81c04a276b81c04b279381c04c27b381c04c27d381c04d27eb81c04e280b81c04f282381c050283381c052284b81c053285b81c054286b81c056287b81c058288b81c059289b81c05b28a381c05d28ab81c06028b381c06228bb81c06428c381c06628c381c06928cb81c06c28cb81c06e28cb81c07128c381c07528bb81c07928a381c07d288b81c081286b81c085285381c089283381c08e281381c09327fb81c09727e381c09c27d381c0a127c381c0a627b381c0ac27ab81c0b027a381c0b5279b81c0ba279381c0be278b81c0c3278381c0c6277b81c0ca276b81c0cd276381c0d0275381c0d3273b81c0d6272381c0dc200000000000000000006c2d05c0ae173b81c0a9276381c0a6278381c0a327ab81c0a127cb81c0a027eb81c09f280381c09e281b81c09e283b81c09f285381c09f286b81c09f287b81c0a0289381c0a128ab81c0a228bb81c0a428cb81c0a528e381c0a728f381c0a9290381c0ab291381c0ad292b81c0af293b81c0b2294381c0b5295381c0b8296381c0bc297381c0c0297b81c0c4298b81c0ca29942612e070340e670984bd1e8ea75381c0d8599b8c6690d86b98a68e070360a68e070344a68e070330a68e07031ca68e07030ca66e0702f8a66e0702e8a66e0702dca64e0702cca64e0702c0a62e0702b0a62e0702a4a60e070298a5ee07028ca5ce070284a5ae070278a58e070270a56e070268a52e070260a50e070258a4ce070254a48e07024ca44e070244a42e070240a3ee07023ca38e070238a34e070234a2ee070230a2ae070230a24e07022ca1ee07022ca18e07022ca14e07022ca0ee07022ca08e07022ca02e0702309fce0702309f4e0702349eee0702389e8e07023c9e0e0702409dae0702449d2e07024c9cae0702549c09716c2685969d15f284564a810075381c0db278b81c0d827bb81c0d627e381c0d3280381c0d2282381c0d0283b81c0cf285381c0ce286b81c0cd288381c0cc289381c0cc28ab81c0cc28bb81c0cd28cb81c0cd28db81c0ce28eb81c0cf28fb81c0d1290381c0d2291381c0d4291b81c0d5292b81c0d6293381c0d8293b81c0d929441208f2793a5d2e472381c0da694badc8e070370e50f171381c0de3933d4646fb5f290a3b026327499498167a505a69116b2385b48b16e2205bc8517020c5c0811701fc5c4e0701f49c4e0701ec9c0791701dc5be7516e9d05b47216a9c459e701649bc58a6e1601b45cce0703717a6c376b81c0d95d9b0de6e07035578944a1ad1f0e07034578944a1ad1f8e070331786b380381c0c55f2e572b45a2a552944a1a9e0ae07030d86b45a2954a6a584b81c0c361a954a6a486b81c0a5529a8e22e0702954a6a38ab81c0a6531ace32e0702994c6c38eb81c06d290b81c06e292b81c06f294b81c070297381c071299381c07229b381c07429d381c07529f381c0762a1381c0782a2b81c0792a4b81c07a2a6381c07c2a8381c07e2a9381c0802aab81c0822ac381c0852ad381c0872aeb81c0892afb81c08b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨176,192,120,144,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27996 :=
  Segment.checked (readColumns 256 0x25ee070184a5ae07017ca54e070174a50e070168a4ae070160a44e070158a3ee070154a36e07014ca30e070144a28e070140a20e070138a18e070134a10e0702592c4c381b81c0964b12cdfae0702552a4a37b381c0bb5da552a49477b81c0ce672ed76954a9255c4e06c241204836b23d1e4826d1205cee0701249dce0701249e6e0701289eee0701289f6e07012c9fee070130a04e070134a0ce070138a12e07013ca16e070140a1ce070148a20e07014ca26e070154a2ae070158a2ee070160a30e070168a34e070170a36e070178a38e070184a3ce07018ca3ee070194a40e0701a0a40e0701a8a42e0701b4a42e0701c4a42e0701d0a40e0701e0a3ce0701f0a38e070200a34e070210a2ce070220a22e070230a1ae070244a10e070258a08e070268a00e07027c9fae0702909f4e0702a09eee0702b49eae0702c89e6e0702dc9e4e0702ec9e2e0703009dee0703109dce0703209d8e0703309d4e0703449d0e0703549c8e07036c800000000000000000000001b0ba1702cc5d0e0702b89dae0702b09e2e0702a89ece0702a49f4e0702a09fae07029ca02e07029ca08e07029ca0ee0702a0a14e0702a0a1ae0702a4a20e0702a8a26e0702aca2ae0702b4a30e0702bca34e0702c0a3ae0702cca3ee0702d4a42e0702e0a48e0702eca4ce0702f8a50e070308a52e070318a570582b81c0cb39641a0ce070340e5b06833cde6e974b81c0d859739065f0a85398a5ee070364a5ee070348a5ee070334a60e070320a60e070310a60e070300a60e0702f0a60e0702e0a5ee0702d4a5ee0702c4a5ee0702b8a5ce0702aca5ce0702a0a5ae070294a5ae070288a58e07027ca56e070274a54e070268a52e070260a50e070258a4ee07024ca4ce070248a48e070240a44e070238a42e070234a3ce070230a38e07022ca34e070228a2ee070224a2ae070224a24e070220a20e070220a1ae07021ca14e07021ca0ee07021ca08e07021ca02e07021c9fce07021c9f6e0702209f0e0702209e8e0702249e2e0702289dae07022c9d2e0702309cae0702349be8f16b2405929216025057496159a685d4e07036d50a4379b81c0d727cb81c0d427f381c0d1281b81c0ce283b81c0cc285b81c0c9287b81c0c7289381c0c528ab81c0c428c381c0c328db81c0c228f381c0c2290381c0c2291b81c0c3292b81c0c3293b81c0c4295381c0c6296381c0c7297381c0c9297b81c0ca298b81c0cc299381c0cf29a381c0d129ab81c0d429b381c0d629ab81c0d929ab81c0dc29a380664e6197bb0656f3193bf063d081592985769d16026058a931642405968c166a2859c87167a1459c83166a045967f1641f458a7c1611e857c7915c9e05cce0703716c77375b81c0d9599d8de0e070359647637a381c0d459251287547c381c0d0599d4df8e0703356674380381c0c85a1cce08e0703096aad56a954a944a1cda10e0703158ab75baa55272586381c0a9549c8e20e0702a9547338a381c0aa551cce30e0702a9547438e381c075290381c076292381c077294381c078296381c078298b81c07929ab81c07a29cb81c07b29eb81c07c2a0b81c07e2a2b81c07f2a4b81c0802a6381c0822a7b81c0842a9381c0862aab81c0882ac381c08a2ad381c08c2aeb81c08e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨176,192,144,168,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 28716 :=
  Segment.checked (readColumns 256 0x258e0701a4a52e07019ca4ee070194a48e07018ca44e070184a3ee07017ca38e070174a32e07016ca2ce070164a24e070160a1ce070158a14e070154a0ce070150a02e070265325237e381c0994c944dece0702f57a994c9451dce0703399cbc5e2613050571381b64f26c93c5ba4f174b81c04f278381c04f27ab81c04f27d381c05027f381c051281381c051283381c052284b81c053286381c054287b81c056289381c05728ab81c05828c381c05a28d381c05b28e381c05d28f381c05f290381c061291381c063292381c065293381c067293b81c069294b81c06c295381c06e296381c071296b81c074297381c077297381c07b297b81c07e297b81c082297b81c086297b81c08a298381c08e298381c092297b81c096297b81c09a297c1e0ee070278e5f0783b81c0a339741e0ee07029ce590683381c0ab39545e2f0e874160ae0702c164d0c7eb81c0b438fc51eee0702e4de6e0702f49e0e0703089dae07031c9d4e07032c9d0e0703409cce0703549c6e070370800000000000000000000000001bac2172b81c0bb276381c0b7278b81c0b527b381c0b327d381c0b227f381c0b1281381c0b0283381c0b0284b81c0b1286b81c0b1288381c0b2289b81c0b328b381c0b428c381c0b628db81c0b728f381c0b9290381c0bc291b81c0be292b81c0c1293b81c0c4294b81c0c8295b81c0cd296b81c0d229741e0ef379ba5d2e07036565ee3198394662e070364a64e070348a64e070334a66e070324a66e070310a66e070300a68e0702f0a68e0702e0a68e0702d4a68e0702c4a68e0702b8a66e0702aca66e0702a0a66e070290a64e070284a64e07027ca62e070270a60e070264a60e07025ca5ee070250a5ce070248a5ae07023ca56e070234a54e07022ca52e070224a4ee07021ca4ae070218a46e070214a42e070210a3ce07020ca38e070208a32e070204a2ce070200a28e0701fca22e0701fca1ce0701fca16e0701f8a10e0701f8a08e0701f8a02e0701f89fce0701f89f4e0701f89eee0701f89e6e0701f89dee0701fc9d4e0701fc9cae0702009ba80167a045928116420c5d4e07036d94a753a111e4e07035996a8542151f2e070355aaca652d1688757f381c0ca652d16888481b81c0cb65ad56a89483b81c0b55aa28e16e0702d96c8c387b81c0b75ba38e24e0702e1708f38b381c0b95ca44e32e0702e9749438db81c0bb5da58e3ce0702f57a99390b81c09c291b81c09f292b81c0a2294381c0a4295381c0a7296381c0aa297381c0ad297b81c0b0298b81c0b3299381c0b629a381c0b929ab81c0bd29b381c0c129b381c0c529ab81c0c829ab81c0cc29a381c0d0299b81c0d3298b81c0d7297b81c0db296380652e81923c4636ff10000000005828c56a9c15b25c56c93159a445c8e0703756090374381c0db57a38dd8e070365608c377b81c0d659228de6e070351669d4ea49248757b381c0d15a214df4e0703356c8437eb81c0c85bad168b158aa9549d4ea09e02e07032592bd5eac56281582b81c0b058200e10e0702c16080386381c0b058200e20e0702c1608038a381c08028c381c08128e381c081290381c081292381c081294b81c082296b81c082298b81c08229ab81c08329cb81c08429eb81c0842a0b81c0862a2381c0872a3b81c0892a5381c08b2a6b81c08d2a7b81c08e2a9381c0902aab81c0922) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨176,192,168,192,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28269 :=
  Segment.checked (readColumns 256 0x93b81c06d292b81c06b291b81c068290b81c06628f381c06428e381c06228cb81c06028b381c05e289b81c05c288381c05a286b81c059284b81c057282b81c056280381c09b4d954df6e070269345337ab81c0bd5ea653252477381c0cf67af57a994c9495c4e06d9449b0944a1409b850174b81c050277b81c05027ab81c05027d381c05027f381c050281381c051283381c051285381c052287381c053288b81c05428a381c05528bb81c05728cb81c05828e381c05a28f381c05b290b81c05d291b81c05f292b81c061293b81c063294b81c065295b81c067296b81c069297381c06c298381c06e298b81c071299381c074299b81c07829a381c07b29ab81c07e29b381c08229b381c08629bb81c08a29bb81c08e29c381c09229c381c09629cb81c09a29cc3218e070278e730c86381c0a339cc3218e07029ce710c86381c0ab39bc2e16e0702c0e6d0b85b81c0b539a42a1504823fdfef57ab81c0b9698c15eae0702f8e5d249246e370978381c0c3595472390e76381c0c8493455d2e070338e411a73381c0d4371b81c0db200000000000000000000000000000007031c5cee0703089dae0702f89e6e0702f09eee0702ec9f8e0702e8a00e0702e8a08e0702e8a0ee0702eca16e0702f0a1ce0702f4a22e0702f8a28e070300a2ee070308a34e070310a3ae07031ca3ee070328a44e070338a490281381c0d3392c0a04f178ba1d0e07036964ee3194394652e070364a54e070350a56e07033ca58e070328a58e070318a5ae070308a5ce0702f8a5ce0702eca5ce0702dca5ee0702d0a5ee0702c4a5ee0702b4a5ee0702a8a5ee07029ca5ce070290a5ce070284a5ce070278a5ae070270a5ae070264a58e070258a56e070250a54e070244a52e07023ca50e070234a4ee07022ca4ae070224a48e07021ca44e070218a40e070210a3ce07020ca38e070204a34e070200a2ee0701fca2ae0701f8a24e0701f4a1ee0701f4a18e0701f0a12e0701f0a0ce0701eca06e0701ec9fee0701ec9f8e0701ec9f0e0701ec9e8e0701ec9e0e0701ec9d8e0701ec9cee0701ec9c07b1689ec5967c1651f45d6e07036d9aa6531f91e6e0703519c7f37d381c0c8642c16080480381c0c964ac56281482b81c0c964ac56281485381c0b25920ce1ce0702c96484389381c0b359a14e2ce0702d1688738cb81c0b55aa24e38e0702d96c8b38fb81c0b75ba34e44e07023ca4ae070248a50e070250a56e07025ca5ae070264a5ee070270a64e070278a68e070284a6ce07028ca6ee070298a72e0702a4a76e0702b0a78e0702bca7ae0702cca7ce0702dca7ce0702e8a7ce0702f8a7ce070304a7ae070314a7ae070320a78e07032ca76e07033ca72e070348a6ee070358a6ae070368a64e070378a5ee5195bb464af818c4284000000001c6e0703749cce07036c9d0e0703649d6e07035c9dae0703589e0e0703549e6e07034c9ece0703449f2e0703389f8e0703289fee0703194296381b81c0c15224ce0ee0702e15492385b81c0b95ca44e1ee0702e17090389b81c08f28bb81c08e28db81c08d290381c08d292381c08c294b81c08c297381c08c299381c08c29bb81c08c29db81c08d29fb81c08e2a1381c0902a2b81c0912a4381c0922a5b81c0942a7381c0952a8381c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨176,192,144,168,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27538 :=
  Segment.checked (readColumns 256 0x256e070190a52e070188a4ee07017ca48e070174a44e07016ca3ee070164a38e07015ca32e070154a2ce07014ca26e070144a1ee070140a16e070138a0ce07025d2e4d381381c0964b130df8e0702592c4b37b381c0bb5da552a4a477381c0ce672ed76954a9255c4e06c1249ac8f479209b448174381c048277381c048279b81c04827c381c04927e381c04a280381c04a282381c04b283b81c04c285381c04d286b81c04e288381c050289b81c05128ab81c05228bb81c05428d381c05628e381c05828eb81c05a28fb81c05c290b81c05e291381c060292381c062292b81c065293381c067293b81c06a294381c06d294381c071294381c074294381c078293b81c07c293b81c080292b81c084292381c088290b81c08c28eb81c09028b381c095287381c099283b81c09e281381c0a327f381c0a727d381c0ac27bb81c0b127ab81c0b6279381c0ba278381c0bf277381c0c4276b81c0c9275381c0ce274381c0d4272381c0db20000000000000000000000000006a3105c0bb173381c0b7276381c0b4278b81c0b327ab81c0b127cb81c0b127eb81c0b0280b81c0b0282381c0b1283b81c0b1285381c0b2286b81c0b3288381c0b5289b81c0b728ab81c0b928c381c0bb28db81c0bd28eb81c0c0290381c0c4291381c0c7291c0602e070330e4b0281381c0d139340e06f178ba1d0e07036564ee4194398652e070368a52e07034ca54e070338a54e070328a54e070314a56e070304a56e0702f8a56e0702e8a56e0702dca56e0702cca56e0702c0a56e0702b4a56e0702a8a54e07029ca54e070290a52e070284a52e07027ca50e070270a4ee070264a4ee07025ca4ce070254a4ae07024ca46e070240a44e07023ca42e070234a3ee07022ca3ae070228a36e070224a32e070220a2ee07021ca28e070218a24e070214a1ee070214a18e070210a14e070210a0ee070210a08e070210a02e0702109fae0702109f4e0702109eee0702109e6e0702149e0e0702149d8e0702189d0e07021c9c6e07021c9b888167a2458a8a15fa2c5768d175b81c0db5c240de8e07035d6c9237db81c0d35ba994c95480381c0cf5caa55298482b81c0ca5daa954a2512793c99685381c0c45ea6ce1ce0702f97c9c389381c0bf5fa74e2ce070301809f38d381c0c160a84e3ae07030984b359a91240e07031188b65b29d246e0702aca4ce0702b8a52e0702c0a56e0702c8a5ce0702cca60e0702d4a66e0702d8a6ae0702e0a6ee0702e8a70e0702f0a74e0702f8a78e070300a7ae07030ca7ce070318a7ce070324a7ce070330a7ce07033ca7ce070348a7ae070354a76e070364a74e070374a70e219aba0664f0196be064f0310000005527856097158a4c56490158a345608b155a285cae0703714e89375381c0d952224ddae07035d4488378b81c0d550a1cde8e07034d428637c381c0d051a51288447db81c0ce5220cdfce07032d4a81381381c0c753200e0ae07030d4e7f384b81c0bd542793c93499f961ae0702d158954a9f9222e0702c160984c1fd228e0702c1607f38c381c0b058200e3ae0702c56281390b81c081292b81c082295381c082297381c082299b81c08329bb81c08429e381c0842a0381c0852a2381c0862a4381c0882a5b81c08a2a7381c08b2a8b81c08d2aa381c08f2abb81c0912acb81c0932) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨176,192,168,192,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27066 :=
  Segment.checked (readColumns 256 0x93381c068292b81c065291b81c063290b81c06028f381c05e28e381c05c28cb81c05a28bb81c05828a381c056288381c054286b81c052284b81c051282b81c0984c13ce00e07025d2e4e37db81c0bc5e25d2e4d47ab81c0bb5da592c4c477381c0ce672ed76964b12d5c4e06b9289aa8f479249b249173b81c049277381c049279b81c04927c381c04927e381c049280381c04a282381c04a284381c04b286381c04c287b81c04d289381c04e28ab81c04f28bb81c05128d381c05228e381c05428f381c056290381c058291381c05a292381c05c293381c05e293b81c060294b81c063295381c065296381c068296b81c06b297381c06e297381c071297381c075297b81c078297b81c07c297b81c080297b81c084297b81c088297b81c08c297b81c091297c6e370783b81c09549746a350783b81c09a496466330683381c09e494c763b178bc52291286381c0a3691c6e06e0702a0dfae0702b09f2e0702c49eae0702d89e4e0702ec9dee0703049dae0703189d6e0703309d0e0703489c8e070368800000000000000000000000000000001b8c5172381c0c0275381c0bd277b81c0bb27a381c0ba27c381c0ba27e381c0ba27fb81c0ba281b81c0bb283381c0bc284b81c0bd286381c0bf287b81c0c1289381c0c328ab81c0c628c3f1f8e070328e34fd7eb81c0ce38dbf5fae070348e3afe7f3bddee773b81c0d958f39063ee7190381c0db290b81c0d5291381c0d0291b81c0cc291b81c0c8292381c0c4292381c0c0292b81c0bd292b81c0b9293381c0b6293381c0b3293381c0af293381c0ac293381c0a9293381c0a7292b81c0a4292b81c0a1292b81c09e292381c09c292381c099291b81c097291381c095290b81c092290381c09028fb81c08e28eb81c08d28e381c08b28d381c08a28c381c08828b381c08728a381c086289381c085288381c084287381c083285b81c082284381c082282b81c081281381c08127fb81c08127e381c08127cb81c08127ab81c081279381c081277381c082275381c082272b81c08226fa0c5a6831642105848515fa185d8e07036d7a8737ab81c0d65f291488947e381c0d160a994c8a481381c0cb61aa1509a4d23160ee07033198c2612dd6e8d586381c0cc662dd6e8e488b81c0b85c23ce2ae0702e1709038cb81c0b95ca44e3ae0702e97493390b81c0ba5d250e48e0702ed7696393b81c0bc5e260e54e0702f97c9b396b81c09e298381c0a0299b81c0a229ab81c0a529c381c0a729d381c0a929e381c0ab29f381c0ae2a0381c0b02a1381c0b22a2381c0b52a2b81c0b92a3381c0bc2a3381c0bf2a3381c0c22a3381c0c52a3381c0c82a2b81c0cb2a2b81c0cf2a2381c0d22a1381c0d52a0b81c0d929fb81c0dd29eb88674e919bbc0666f819640c63f1510000000072381c0dc274381c0d9275b81c0d7276b81c0d5278381c0d3279381c0d227ab81c0d027c381c0ce27db81c0cc27f381c0ca280b81c0c7282381c0c4284381c0c1285b81c0bc287b81c0b7289b81c0b128bb81c0a728db81c09b290381c095292b81c092295381c090297b81c09029a381c08f29cb81c08f29f381c08f2a1381c0902a3381c0922a4b81c0932a6381c0942a7b81c0952a9381c0972aab81c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨176,192,0,192,32768,57344⟩ := (cutB 96 (cutB 48 (cutF 45056 b0_ok b1_ok) (cutF 45056 b2_ok b3_ok)) (cutB 144 (cutF 45056 b4_ok (cutB 120 b5_ok b6_ok)) (cutF 45056 (cutB 168 b7_ok b8_ok) (cutB 168 b9_ok b10_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
