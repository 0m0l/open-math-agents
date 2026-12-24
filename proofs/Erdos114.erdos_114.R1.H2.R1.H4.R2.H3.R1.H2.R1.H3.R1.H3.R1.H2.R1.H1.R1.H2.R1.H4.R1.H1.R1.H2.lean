import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
def b0 : Box := ⟨112,128,64,96,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 27714 :=
  Segment.checked (readColumns 256 0x8c381c05b28a381c05a288381c05a286381c059284381c058282381c05827fb81c05827d381c05827ab81c09c4e160de0e0702f97c9c4e1611d0e07033d9ebe5f271385856d1605b459172381c05a275381c05b277b81c05c279381c05d27ab81c05e27c381c06027d381c06127e381c06327f381c06427fb81c066280b81c068280b81c06a281381c06d281381c06f281381c071281381c074281381c076280b81c079280381c07c27f381c07f27e381c08327d381c08627c381c08a27ab81c08e279b81c094278b81c09c277b81c0a6277b81c0b4277b81c0c0277b81c0c9277b81c0ce277b81c0d96cb44ddee0703449dee0703449dee0703449dee0703489dce0703489dce0703489dce0703489dae0703489dae07034c9d8e07034c9dae673381c0d4376b81c0d5276381c0d5276381c0d6275b81c0d8274b81c0d9273381c0db20000000068a885b89c171381c098273381c094275381c092277381c08f279381c08e27ab81c08c27cb81c08b27e381c08a27fb81c089281381c088283381c088284b81c087286381c087287b81c087289381c08728ab81c08828c381c08828db81c08a28f381c08b290381c08c291381c08e292381c08f293381c091294381c093295381c095296381c097297381c099298381c09c299381c09e299b81c0a129ab81c0a429b381c0a729c381c0aa29cb81c0ad29db81c0b129e381c0b529eb81c0ba29f43e1ee0702f8e7f0f87b81c0c439fc3e1ee070328e7f0f87bddeee070345280e370374a7ee619fb9467ce070358a7ae070340a78e07032ca76e07031ca74e07030ca72e0702fca70e0702f0a6ee0702e0a6ae0702d4a68e0702cca66e0702c0a64e0702b4a60e0702aca5ce0702a4a5ae07029ca56e070298a52e070290a4ee07028ca4ae070284a46e070280a42e07027ca3ee070278a3ae070274a34e070274a30e070270a2ae070270a24e070270a1ee070274a16e070274a10e070278a0ae07027ca04e0702809fee0702889f6e0702909f0e0702989e8e0702a09e2e0702ac9dae0702bc9d2e0702d09c8e0702e49bcc21000000000073381c0dc274381c0db274b81c0da274b81c0d9274b81c0d8274391c8e070360dd0e0703609d0e0703609d0e0703609d0e0703609d0e0703609d0e0703609cee0703649cee0703649cee0703689cce0703689cce07036c9cae0703009c8e0702d49cee0702b49d4e07029c9dee0702849e6e07026c9ece0702589eee0702489f2e0702389f4e0702309f6e0702249f6e07021c9f8e0702109f8e0702089f8e0702009f8e0701f89f6e0701f09f6e0701e89f4e0701e09f2e0701d89f0e0701d09eee0701cc9eae0701c49e8e0701c09e4e0701b89e0e0701b49dae0701ac9d4e0701a89cee0701a49c4e0701a09b2671671985926616425d2e65275381c0db64a5d2e65479381c0d564994df0e070345a2c26128d466557f381c0c26128d4665481b81c0c26128d4665484381c0a351994e18e07028d4665388b81c0a351998e2ae070291486738d381c06828f381c069291381c06a293381c06c295381c06d297381c06f299381c07029ab81c07229cb81c07329eb81c0752a0381c0762a1b81c0782a3381c07a2a4b81c07b2a6381c07d2a7b81c07f2a8b81c0812a9b81c0842aab81c0862abb81c0892acb81c08c2adb81c08f2ae381c0922af381c0952afb81c0982b0b81c09b2b1381c09e2b1b81c0a12b2381c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨112,128,96,128,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27369 :=
  Segment.checked (readColumns 256 0x8db81c05828bb81c057289b81c056287b81c055285b81c055283381c054280b81c05427e381c05327bb81c09a4d14cde2e0702f57a9a4d14d1d2e07033d9ebd5ea69345356d94c5b454172b81c054276381c055278381c05627ab81c05727c381c05827db81c05927f381c05a280b81c05c281b81c05d282b81c05f283b81c061284b81c063285381c065285b81c067286381c069286b81c06b286b81c06e287381c070287381c073286b81c075286b81c078286381c07b285b81c07e285381c081284381c086282b81c08b281381c09027f381c09627db81c09c27c381c0a227ab81c0a9279b81c0b0278b81c0b6278381c0bc278381c0c2277b81c0c7277b81c0cb277b81c0ce277381c0d0277381c0d96cb48ddae07034c9dae0703509d8e0703509d6e0703549d4e0703589d2e07035c9d0e0703609cee0703649cae07036c8000000000001a0b516e2a45c6e07028c9cee07027c9d8e07026c9e0e0702609e6e0702589eee0702509f6e07024c9fce070248a04e070244a0ae070240a10e070240a18e070240a1ee070240a24e070240a2ae070244a30e070248a34e070250a38e070254a3ee070258a42e070260a46e070264a4ae07026ca50e070274a54e07027ca58e070288a5ce070290a5ee07029ca62e0702a4a66e0702b0a6ae0702c0a6ce0702cca6ee0702dca72e0702eca750d86b81c0c039dc361ae070314e790e87381c0cb39e43a1cf77bb81c0d249eb8dc0de29eb9867ae519eb81c0d729e381c0d029e381c0cb29e381c0c629db81c0c229db81c0be29d381c0ba29d381c0b729cb81c0b329c381c0b029bb81c0ae29b381c0ab29a381c0a8299b81c0a6299381c0a4298381c0a2297381c0a0296b81c09e295b81c09d294b81c09b293b81c09a292b81c098291b81c097290b81c09628fb81c09528e381c09528cb81c09528bb81c09428a381c094288b81c094287381c095285b81c095284381c096282b81c097281381c09827f381c09927db81c09a27c381c09c27ab81c09e278b81c0a0277381c0a2275381c0a5273381c0a92702b85b0b7100000713805d0e0703709dae0703689e0e0703649e6e0703609eae07035c9eee07035c9f0e07035c9f2e07035c9f2e07035c9f0e07035c9eee07035c9eae0703609e0e0703609cee0703649cce0703649cce0703689cae0703689cae07036c9c8e0703709c6e0703749c4e0703788019eaf16c2985bca0171381c09d272b81c099273b81c096274b81c093275b81c091276381c08e276b81c08b277381c089277381c087277b81c085277b81c082277381c080277381c07e276b81c07d276381c07b275b81c079274b81c077273b81c076272b81c075271381c07326e1c85a2711651c058a6f1619b85d2e07036d88994c9b91e0e07035d88994c9b51ece070349886d37db81c0d26932d96c361a994c6c680381c0c361a994c6c482381c0a6531b0e12e0702994c6c386b81c0a6531b0e22e07029d4e6d38b381c06e28d381c06f28f381c070291381c071293381c072295381c073297381c074299381c07629b381c07729cb81c07829eb81c07a2a0381c07b2a2381c07c2a3b81c07e2a5381c07f2a6b81c0812a8381c0832a9381c0852aab81c0872abb81c0892acb81c08b2ae381c08d2af381c08f2b0381c0922b0b81c0952b1b81c0982b2381c09b2b3381c09e2b3b81c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨112,128,64,96,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27101 :=
  Segment.checked (readColumns 256 0x8bb81c052289b81c051288381c050286381c04f284381c04f282381c04e27fb81c0974b938df6e07025d2e4d37ab81c0974b934de0e0702f178974b9351d0e07035daece672f178974b9359b04e16ba4d264e271381c04f274b81c050276b81c051278b81c05227a381c05327b381c05427cb81c05527db81c05727e381c05827eb81c05a27f381c05c27fb81c05e27fb81c06027fb81c06227fb81c06527f381c06727eb81c06a27e381c06d27db81c06f27cb81c07227c381c07627b381c07927ab81c07d27a381c081279b81c086279b81c08e27a381c09727a381c0a427ab81c0b327ab81c0be27ab81c0c427ab81c0d46a31cdeae070355aac937ab81c0d66b345a2cb47ab81c0d66b345a2cb47ab81c0cc27a381c0cc27a381c0cc279b81c0cd279bb9dce974b81c0cd479ba5d2e070338de6e974b81c0ce379ba5d2e07033cde6e0703409e4e0703449e2e07034c9dee0703549d8e07035c9d2e070368800000000018aa7169a785b6991702545cae0702489d2e07023c9dae0702349e2e07022c9e8e0702289f0e0702249f6e0702209fee07021ca04e07021ca0ae07021ca10e07021ca16e07021ca1ce07021ca22e070220a28e070224a2ce07022ca30e070230a36e070238a3ae07023ca3ee070244a42e07024ca46e070254a4ae07025ca4ce070268a50e070270a54e07027ca56e070288a5ae070294a5ee0702a0a60e0702aca62e0702bca64e0702cca670984b81c0b839a42a14e0702f4e6b0a85381c0c239ac2a14f57ab81c0c949ac2a14f57ab81c0d149ab95c0dd29ac3e1eea29a3a4666e070364a62e07034ca60e070338a5ee070328a5ce070318a5ae070308a58e0702fca56e0702f0a54e0702e4a50e0702dca4ee0702d0a4ce0702c8a48e0702c0a46e0702bca42e0702b4a3ee0702aca3ae0702a8a36e0702a4a32e0702a0a2ee07029ca2ae070298a24e070298a20e070294a1ae070294a16e070294a0ee070298a08e070298a02e07029c9fce0702a49f4e0702a89eee0702b09e6e0702b89dee0702c49d6e0702d49cce0702e49c0bf169b3040000000000001c4e0703789d0e0703689d6e0703609dae07035c9dce0703589dce0703549dce773b81c0d5376399cce070354dd6e0703549d6e0703549d6e0703549d6e0703549d6e0703549d4e0703589d4e0703589d2e07035c9d2e0703609d0e07036db6d66b32d96b6573b81c0ac273381c0a5272b81c09f274381c09a275b81c095277381c090278b81c08b279b81c08727a381c08427ab81c08227ab81c07f27b381c07d27b381c07b27b381c07927b381c07727b381c07527b381c07327ab81c07227a381c070279b81c06e279381c06d278b81c06b277b81c06a276b81c069275b81c068274b81c067273381c066271b81c06526f9905ae6316698858c6216018457861175b81c0da5d184de6e070359728d469851f2e070349728e471891fee070331748e47189208e070319748e471e0f062584b81c0c160ac964a25118d61ce07030582a25118d226e070289446438bb81c0a251190e38e07028d4666390381c0a45219ce4ae0702954a69394b81c06a296b81c06c298b81c06e29ab81c07029cb81c07229eb81c0742a0b81c0762a2381c0782a4381c07a2a5b81c07b2a7381c07d2a9381c07f2aab81c0812abb81c0832acb81c0862ae381c0882af381c08b2b0381c08e2b1381c0902b2381c0932b2b81c0962b3b81c0992b4b81c09c2b5381c09f2b6381c0a22b6b81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨112,128,96,128,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26659 :=
  Segment.checked (readColumns 256 0x8d381c04f28bb81c04e289b81c04d287b81c04c285b81c04b283381c04a281381c04a27eb81c0954a924deee0702552a49378b81c0bb5da552a49474b81c0ce672ed76954a9255b04916c2452249271b81c04a275381c04a277b81c04b279b81c04c27bb81c04d27d381c04e27eb81c04f27fb81c051280b81c052281b81c054282b81c056283381c057283b81c059284381c05b284b81c05e284b81c060284b81c062284b81c065284381c067283b81c06a283381c06d282b81c070281b81c073281381c076280381c07b27f381c08027e381c08527d381c08b27c381c09227bb81c09927b381c0a027b381c0a827b381c0af27b381c0b527b381c0bb27ab81c0bf27ab81c0c327a381c0c627a381c0c8279b81c0d56ab28de4e070359accc379381c0d76bb38de2e070361b0cf377b81c0d86c351a8d0477381c0d2276b81c0d3276399cce070354dd4e572b81c0d7373b8dc6e070368c0000000000000188b516a2a05b8a1171381c09d273b81c099275b81c096277b81c094279b81c09327bb81c09127d381c09027f381c08f280b81c08f282b81c08f284381c08f285b81c090286b81c091288381c092289381c09328ab81c09428bb81c09628d381c09728e381c09928f381c09b290381c09d291381c09f292381c0a2293381c0a4294381c0a7294b81c0aa295b81c0ae296b81c0b1297381c0b5297c1e0ee0702e4e610884381c0be398c2210e07030ce650984bd1e8e0703292650984bd1e8e070345264e670374a650e873a8a64e9198b81c0d9298b81c0d3298b81c0ce298381c0c9298381c0c5298381c0c1297b81c0be297381c0bb296b81c0b7296381c0b5295b81c0b2295381c0b0294b81c0ad294381c0ab293381c0a9292b81c0a7291b81c0a6290b81c0a4290381c0a328f381c0a228e381c0a028d381c09f28c381c09e28b381c09e289b81c09d288381c09d287381c09d285b81c09d284381c09e282b81c09e281381c09f27fb81c0a027e381c0a127c381c0a227ab81c0a4278b81c0a6277381c0a9275381c0ac273381c0b02702d45b6bc100000000071381c0de275381c0da277b81c0d8279b81c0d727b381c0d627c381c0d527db81c0d427eb81c0d427f381c0d427fb81c0d4280381c0d4280381c0d4280381c0d527f381c0d527d3b5dae673381c0d6474b81c0d6274381c0d7273b81c0d8273381c0d9272b81c0db272381c0dc271b81c0dd262ab459ea216b26c5b49616f2485c08f171381c08c272381c08a272b81c088273381c085273b81c083274381c081274381c07f274381c07d274381c07b274381c07a273b81c078273b81c076273381c075272b81c073271b81c0722701c45be7016d9b85aa6d1671b058c6c1609ac5786a15b9a85d4e070369686a378b81c0d7591a8deee07034d648e471a91f8e07033d648e471a9202e07032d648e471a920ce070319648e471f0f86a585381c0bf599ace1ee07030d86a6531ad226e0702994c6b38c381c0a6531b0e38e07029d4e6d390381c0a7539b8e48e0702a15070394b81c072296b81c073298b81c07529ab81c07729cb81c07929eb81c07a2a0b81c07c2a2b81c07d2a4b81c07f2a6381c0802a8381c0812a9b81c0832ab381c0852acb81c0872adb81c0892af381c08b2b0381c08d2b1b81c08f2b2b81c0912b3b81c0932b4b81c0962b5b81c0992b6381c09c2b7381c09f2b7b81c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨112,128,64,96,65536,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26408 :=
  Segment.checked (readColumns 256 0x8b381c049289381c048287b81c047285b81c046283b81c045281b81c09249110dfee070249244437d381c0924910cdeae0702e572924910d1e0e0703359ab95ca492443574381c0da6a10cda88c4610c9a84416f9105cee0701149d8e0701189dee07011c9e4e0701209eae0701249eee0701289f2e07012c9f4e0701349f6e07013c9f8e0701409f8e0701489f8e0701509f8e07015c9f6e0701649f4e07016c9f4e0701789f2e0701849f0e07018c9eee0701989ece0701a89eae0701b49eae0701c49ece0701d09eee0701e89f0e0702009f2e0702209f2e07024c9f4e0702889f4e0702c09f4e0702e09f4e07033d9ebd37d381c0d068300df4e070349a4c337d381c0d269310df4f67b3cde6ed76b81c0d369b3198c577d3cde6ed76b81c0d369b359ac667d3cde6ed76b81c0c747d3b5dae070320df4ed76b81c0d46a3399ccb65b219f4ed76b81c0c937d3b5dae070328df2ec76381c0cb37cb81c0cd27bb81c0ce27ab81c0d0279b81c0d2278381c0d4275b81c0d820000000000005daac5969f16a2645b6941702445cae0702389d2e0702309dae07022c9e2e0702249e8e0702209f0e07021c9f6e07021c9fee07021ca04e070218a0ae07021ca10e07021ca14e070220a1ae070224a1ee07022ca24e070230a28e070238a2ce07023ca30e070244a34e07024ca38e070254a3ce07025ca3ee070268a42e070274a46e070280a48e07028ca4ce070298a50e0702a4a52e0702b4a550582b81c0b2395c160ae0702d8e570582b81c0bb395c160ae070304e570582bc9e4e0703212572190c62310582bc9e4e070341a54e970374a550c863b8a50ee193b81c0dd293381c0d6292381c0d1291b81c0cd291381c0ca290b81c0c6290381c0c428fb81c0c128eb81c0be28e381c0bc28db81c0ba28cb81c0b828c381c0b628b381c0b528a381c0b4289381c0b3288381c0b2287381c0b1285b81c0b0284b81c0b0283381c0b0282381c0b0280b81c0b027f381c0b027db81c0b127bb81c0b3279b81c0b5277b81c0b7275381c0ba272b81c0be26f31040000000000000000001c6e0703789d4e0703649dce07035c9e0e0703549e4e0703509e6e07034c9e6e974b81c0d2379ba5d2e070348de2e874381c0d2377badd6e773b81c0d2477381c0d2277381c0d2276b81c0d3276b81c0d3276381c0d4276381c0d76bb4da6ce672ed5d6e070369b4d46a31d8ead575381c0d96cb49a4c361a955d2e0702789cee0702609cae07024c9cce0702389d2e0702289d6e0702149dce0702049dee0701f89e0e0701ec9e2e0701e09e2e0701d89e4e0701d09e4e0701c89e4e0701c09e2e0701bc9e2e0701b49e0e0701ac9dee0701a89dce0701a09dae07019c9d8e0701989d4e0701909d0e07018c9cce0701889c8e0701849c4e0701809bc6016d17c5a85e1661785885d15f1745705d1599745d8e0703655c5e37a381c0d555978df6e070345525f380381c0ce54180e0ce0703294e8442181216e0703154e8442185220e0703054e8542989228e0702ed4e6338cb81c0b45428140974ba190c6468f381c0c26128d4665491381c0a45219ce4ee0702914886431a1256e0702954a88441a925ee07029d4e6d39a381c0a8541c0e70e0702a9547339e381c0762a0381c0792a2381c07c2a4381c07e2a6381c0802a8381c0812a9b81c0832abb81c0842ad381c0862aeb81c0882afb81c08a2b1381c08d2b2381c08f2b3b81c0922b4b81c0942b5b81c0972b6b81c0992b7b81c09c2b8b81c09f2b9381c0a12ba381c0a42bb381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨112,128,96,128,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 28325 :=
  Segment.checked (readColumns 256 0x8e381c04528c381c04428a381c043288381c042286381c041283b81c040281b81c09048100dfce070241203f37c381c0b85c241203f479381c0b85c241203f475381c0d66b33198b85c241203f66b8fc5ac3f171381c03f274b81c040277381c041279b81c04227b381c04227cb81c04327e381c04527fb81c046280b81c047281b81c049282381c04b282b81c04c283381c04e283b81c050283b81c052283b81c054283b81c057283b81c059283381c05c283381c05e282b81c061282381c064281b81c067280b81c06a280381c06e280381c07227fb81c07727f381c07c27f381c08127f381c08727fb81c08e27fb81c09427fb81c09b27f381c0a227f381c0a927f381c0af27eb81c0b327e381c0b727db81c0bb27d381c0cf67af8df4f67b3cde6ed76b81c0d168b059f2f2793b1d8e070349a4c357c3c9e4ec76381c0d369b155eeeb75b81c0d46a31d1eceb75b81c0d56ab291e8ea75381c0d66b3311e4e974b81c0d86c33d1e0e874381c0d96cb491d6e572b81c0d73000000000000005faac596a116a26c5b4971702505cae0702489d2e0702409dae0702389e2e0702349eae0702309f2e07022c9f8e07022ca00e07022ca06e07022ca0ce070230a12e070234a16e070238a1ce07023ca20e070244a26e070248a2ae070250a2ee070258a32e070260a36e070268a3ae070270a3ee07027ca42e070284a46e070290a4ae07029ca4ee0702aca50e0702bca54e0702cca570582b81c0b739641a0ce0702f0e590683381c0c239641a0cf379b81c0c8496c8e47198cc1a0cf379b81c0d0696c2a14e770374e5b0c863b0a5aeb196381c0db296381c0d5296381c0d0295b81c0cb295b81c0c7295381c0c3295381c0c0294b81c0bd294381c0ba293b81c0b7293381c0b5292381c0b2291b81c0b0291381c0ae290381c0ac28fb81c0aa28eb81c0a928db81c0a728cb81c0a628c381c0a528b381c0a428a381c0a3289381c0a2287b81c0a1286b81c0a0285381c0a0283b81c0a1282381c0a1280b81c0a127f381c0a227db81c0a327c381c0a427a381c0a5278b81c0a7276b81c0a9274b81c0ac272381c0af26facc5b2b8166b0c40000000001c6e0703789dce0703609e8e0703549f0e07034c9f8e070348a00e070344a06e070340a0ce070340a10e070340a14e070340a18e070340a1ce070340a1ee070344a22e070344a22f87c3b1d8e070349224f97cbb1d8e07034d224f97cbb1d8e974b99cce070351a26f775381c0d6389bf9d2e07035ce250573b81c0d9373381c0da60298dc8e070371929d36825c5aa9216ca345b88916f2145c0831702045c4e0701fc9c8e0701f09c8e0701e89cae0701e09cae0701d89cce0701d49cce0701cc9cae0701c49cae0701bc9c8e0701b89c6e0701b09c4e0701ac9c06a16f9a05ba6716d1985ae6516999059c631641885846215e18456e61176b81c0d859184deae0703515e6137db81c0d056988e02e0703315a62383381c0c8572211062485b81c0c357a251262488381c0bc58a29146348ab81c0c160ac964a25120d06733998de34e07030582a25120d06733998da3ee0702894464391b81c0a251190e50e07028d4665396381c0a351998e62e070291486839b381c06929d381c06b29f381c06d2a1b81c06f2a3b81c0712a5b81c0732a7b81c0752a9381c0772ab381c0792ad381c07b2aeb81c07d2b0381c07f2b1b81c0822b2b81c0842b4381c0862b5381c0892b6b81c08b2b7b81c08d2b8b81c0902b9b81c0932bab81c0962bbb81c09a2bc381c09d2bd381c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨112,128,96,128,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 28270 :=
  Segment.checked (readColumns 256 0x8db81c04128c381c03f28a381c03e288381c03d286381c03c283b81c08e470f0e06e0702391c3b37f381c08d468e8df0e0702dd6e8d468e91e4e07033198b75ba351a3a575381c0d66b33198b75ba351a3a66a8e85aa3a1700e85d2e0700ec9dce0700f09e4e0700f09eae0700f49f2e0700f89f6e0700fc9fce070104a00e070108a02e070110a06e070114a08e07011ca0ae070124a0ae07012ca0ae070134a0ae07013ca0ae070144a0ae070150a08e070158a06e070164a04e070170a04e07017ca02e070188a00e070194a00e0701a49fee0701b49fee0701c8a00e0701dca00e0701f0a02e070208a02e070220a02e07023ca02e070258a02e070274a00e070290a00e0702a89fee0702bc9fce0702cc9fcfa7d3d9ecef77b81c0b757ebe5f2f57abb9dce0703359aba67e3d5eaee77381c0cf67af55f8f57abb9dce070341a0bf57dbb5dae070345a2c247d3b5dae070349a4c447cbb1d8e070351a8c747bbadd6e070355aaca47aba9d4e07035daecd4793a5d2e070361b0d0476b99cce07036db6d640000000000000005e2a8592a01692685b09616f24c5c6e0702449d0e07023c9d8e0702349e0e0702309e8e07022c9eee07022c9f6e07022c9fce07022ca02e070230a08e070230a0ee070234a12e070238a18e070240a1ce070244a22e07024ca26e070254a2ae07025ca2ee070264a32e07026ca36e070278a3ae070280a3ee07028ca42e070298a46e0702a8a48e0702b8a4b0281381c0b239340e06e0702d8e4f0381b81c0bb393c0e06e070304e4f0381bc5e2e07031d24f0381bc5e2e07033d24f08843a5c0dd393c2e16ef293bb464ee070378a4ce070358a4ce070344a4ae070334a4ae070324a48e070314a48e070308a46e0702fca44e0702f0a42e0702e8a40e0702dca3ce0702d4a3ae0702cca38e0702c4a34e0702bca30e0702b8a2ee0702b0a2ae0702aca26e0702a8a22e0702a4a1ee0702a0a1ae07029ca16e070298a10e070298a0ce070298a06e070298a00e0702989fae07029c9f2e0702a09ece0702a49e6e0702a89dee0702b09d6e0702b89cee0702c09c4e0702d09b8b9169b0040000000000001c8e0703789dee0703609eae0703549f4e07034c9fce070344a04e070340a0ae07033ca10e07033ca16e070338a1ce070338a20e07033ca24e07033ca2ae07033ca2ee070340a30fc7e3b9dce070345234fd7ebb9dce773b81c0d258dbf5faee7739dcee07034d63af075b81c0d538f3ddd2e070358e40fb74381c0d85f295242ff73381c0da63a712450172381c0dc66a552470371381c0de69241249056b22ca49076d21ca39136e20c9bc8016f9f85c07c1701e45c4e0701dc9c6e0701d49c6e0701d09c6e0701c89c6e0701c09c6e0701b89c6e0701b49c4e0701ac9c06a1701a05be6716e9985b66516c9905ac6316998859c611649805886015f17c5705f15997c5dce07035d5c5f37b381c0d35517cdf8e07033d4e60381381c0cb52980e0ee0703214861386b81c0c452a0d0661489381c0bf53211086248b381c0ba542150a6248db81c0b25521d0e753a98d640e07030582a25119124ae0702894464394b81c0a351994e5ce07028d4666399b81c0a45219ce6ee0702954a6939e381c0a6531ace80e07029d4e6d3a2b81c0702a4b81c0722a6b81c0752a8b81c0772aab81c0792acb81c07b2aeb81c07d2b0381c07f2b1b81c0812b3381c0842b4b81c0862b5b81c0882b7381c08a2b8b81c08c2b9b81c08f2bab81c0912bbb81c0942bcb81c0972bdb81c09b2be381c09e2bf381c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨112,128,64,96,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 28105 :=
  Segment.checked (readColumns 256 0x22ee0700fca26e0700f8a20e0700f4a18e0700f0a10e0702391c3b382381c08d468e8e00e0702351a3a37db81c08d468e4dece0702dd6e8d468e51e0e07033198b75ba351a39574b81c0da690e4da4391698e45ba3a173381c03a275b81c03b277b81c03c279381c03d27a381c03e27b381c03f27c381c04027cb81c04227d381c04427db81c04527db81c04727db81c04927db81c04b27d381c04d27cb81c05027cb81c05227c381c05427c381c05727c381c05a27c381c05d27cb81c06027db81c06327eb81c06627f381c06b280381c070280b81c075280b81c07b281381c083281381c08c281381c097281381c0c26128ce04e0703198cac381be9f4f178b81c0c964ac5608fb7dbc9e4e07032d96b55823c9e4e07033198b8482bc9e4e0703359aba482bc9e4e0703399cbc4833cde6e07033d9ebd4833cde6e070341a0bf4833cde6e070341a0c0482bc9e4e070345a2c24823c9e4e070349a4cb65b11606e07034da6cc66315202e070351a8ce673211fce070355aad0683291f6e07035daed2693351ece070361b0d46a3411e0e070358800000000000172a1162a6059a9316a23c5b28c16fa285c6e0702209cee0702189d6e0702149dee0702109e6e07020c9ece07020c9f4e07020c9fae07020ca00e07020ca06e070210a0ce070214a12e070218a16e07021ca1ae070220a20e070228a24e070230a28e070238a2ce070240a30e070248a34e070250a36e07025ca3ae070268a3ee070274a42e070280a44e07028ca48e07029ca4ae0702aca4d0381b81c0af39340e06e0702d0e4f0381b81c0b9393c0e06e0702fce4d0381bc5e2e07031924d148a40e06f178ba1d0e07033da4b08843adc0dd392bc4646ef191384640e070360a3ee070350a3ce07033ca3ae070330a36e070324a34e070318a32e070310a2ee070304a2ce0702fca28e0702f4a26e0702f0a22e0702e8a1ee0702e4a1ae0702e0a16e0702dca10e0702d8a0ce0702d8a06e0702d4a02e0702d49fce0702d49f6e0702d89f0e0702d89e8e0702dc9e0e0702e09d8e0702ec9cce0702f89c0c31000000000000000000000072381c0de277381c0d7279b81c0d427bb81c0d227d381c0d127eb81c0d027f3bddee07033cdfeef77b81c0ce37fbbddee070338dfcef77b81c0ce37dbb5dae070338deaef77ba9d4e07035daed2693359e4ef77bb5dae974b81c0d66b345a2cc778381c0d66b33198b7478381c0d369b158aaa477b81c0d96cb45a2c160a895dce070361b0cf67af97c9b576381c0d76bb399cbb5da595d6e0702449d2e0702309cee07021c9cce07020c9d0e0701fc9d4e0701ec9d8e0701e09dce0701d09dee0701c89dee0701c09dee0701b49e0e0701ac9e0e0701a49dee0701a09dee0701989dce0701909dce07018c9dae0701849d8e0701809d4e0701789d2e0701749cee0701709cae07016c9c6e0701689c05916f1605b65716b95c5a45616615858a5515f954572551599545dee07035d5c5537c381c0d255158dfee0703394e56383381c0ca5295ce16e0703194858388b81c0c1521fcfe5948b381c0bc529fcfe5948db81c0b653a05025a490381c0bf5fabd5ea753a793c7d3e96de4ae070301809f4f975254e07027d3e5e397b81c0a05017ce68e070281406039cb81c0a150988e7ae07028944643a1381c0a351998e8ce0702954a693a5b81c06c2a7b81c06f2a9b81c0722abb81c0752ad381c0782af381c07a2b0b81c07d2b2381c07f2b3b81c0822b5381c0852b6381c0882b7b81c08b2b8b81c08e2b9b81c0912bab81c0942bc381c0972bcb81c0992bdb81c09c2beb81c0a02bf381c0a32c0381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨112,128,64,96,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27899 :=
  Segment.checked (readColumns 256 0x8b381c03a289b81c039287b81c038285b81c08c460dce10e07022d1636382381c08b458d4e00e07022d163537db81c0b55aa29143447b381c0cb65ad56a8a450d15e0e070359accb65ad56a8a450d19d2e070369a034368a0d06342690d05b835172b81c035275381c036277381c037278b81c03827a381c03927b381c03a27bb81c03b27cb81c03d27cb81c03e27d381c04027d381c04227d381c04427cb81c04627cb81c04827c381c04a27c381c04d27bb81c04f27bb81c05227c381c05527cb81c05727db81c05a27eb81c05e27fb81c061280381c065281381c06a281381c070281b81c076282381c07d282381c085282381c08f282c0200fb7dbc9e4e0702f57a9a6833f1f8f379b81c0c26129160efd7ebcde6e0703198cab5843d1e8e07032190b04843d1e8e07032994b3484bd1e8e07032d96b54853d5eae07033198b84853d5eae0703359ab94853d5eae0703399cbb4853d5eae07033d9ebd484bd1e8e070341a0bf4843d1e8e070345a2c1483381c0d26930ce08e07034da6c5380b81c0d46a320dfae070359accb37c381c0d86c33cde2e070354800000000000016ca1161a605969316923c5b08c16ea245c4e07021c9cce0702189d4e0702149dce0702109e4e07020c9eae07020c9f2e07020c9f8e07020c9fee07020ca04e070210a08e070214a0ee070218a12e070220a18e070224a1ce07022ca20e070234a24e07023ca28e070244a2ce07024ca30e070258a32e070264a36e070270a3ae07027ca3ee070288a40e070298a42e0702a8a450180b81c0ae39140602e0702cce450180b81c0b939140602e0702fce4300803c1e0e070315243108840200f0783b1d8e874381c0ce79041e0eee70374e3ef418ebc8638e618d381c0db28cb81c0d628bb81c0d228b381c0ce28ab81c0cc289b81c0c9289381c0c7288b81c0c4287b81c0c3286b81c0c1286381c0bf285381c0be283b81c0bd282b81c0bd281b81c0bc280381c0bc27eb81c0bc27d381c0bc27bb81c0bc27a381c0bd278381c0be276381c0c0273b81c0c227031840000000000000000000000001c8e0703749dee07035c9eae070369b4d76bb55aad357cb81c0d127eb81c0d86c351a8cf47fb81c0d76bb4da6ce480bc1e0e07035daed269335606f178b81c0cd3823c9e4e070359acd168b31608f279381c0d66b345a2cb581bc5e2e070359acd168b2d600f078381c0d46a3211ecf0783add6e07035daed2693359ab97793bddeed76ba5d2e07034da6c6632adde0e070345a2c26128d1e0e070361b0cf67af97c9c577381c0d76bb399cbb5da595dae070359accc662e17090575b81c08b275381c087273b81c083273381c07e273b81c07b274b81c077275b81c073276b81c070276b81c06d277381c06b277381c069277381c067277381c065276b81c064276b81c062276381c060275b81c05f275381c05d274b81c05c274381c05b273381c05a272381c058271381c05727015c5ba5616d1545ae5416995059c5316414c5845315e14856c5215814c5e0e070359545337cb81c0d153150e00e0703354455383b81c0c94f954e18e0703153a56389381c0c14e15ce2ee0702f5365838e381c0b84e1ecf65a491381c0b34e9f0f85b493b81c0ad4f1f4fa5c496381c0c0602c1609f4f979662e070281405f39ab81c0a050180e74e070285426239fb81c0a251190e88e07029148673a4381c0a5529a8e9ae07029d4e6e3a8b81c0732aab81c0762acb81c07a2aeb81c07d2b0b81c07f2b2381c0812b3b81c0832b5381c0862b6b81c0882b8381c08b2b9381c08e2bab81c0902bbb81c0932bcb81c0962bdb81c0982beb81c09b2bfb81c09e2c0b81c0a12c1b81c0a42c2381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨112,128,96,128,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28111 :=
  Segment.checked (readColumns 256 0x8db81c03c28bb81c03b289b81c03a287b81c039285b81c038283b81c08c460dce04e07022d163637eb81c08b458d8df0e0702d96c8b458d51e4e07032d96b65b22d1635575381c0d96a0d4da885428d49a83516f8d85d0e0700d89dae0700dc9e2e0700dc9eae0700e09f0e0700e49f6e0700e89fae0700f09fee0700f4a00e0700f8a04e070100a06e070108a06e070110a06e070118a08e070120a06e070128a06e070130a06e07013ca04e070144a02e070150a02e07015ca00e070168a00e070174a00e070180a00e070190a00e0701a0a02e0701b4a04e0701c8a04e0701dca06e0701f4a06e07020ca06e070228a06e070244a06e070260a04e07027ca04e070294a02e0702a8a02fc7e3e1f0f078381c0af5803e1f0f078381c0b24803e1f0f078381c0cb65ad95fef77bbbddee0703359ab957fbbddee0703399cbc47f3bddee070341a0bf47ebb9dce070345a2c147dbb5dae070349a4c447cbb1d8e070351a8c747bbadd6e070359accb479ba5d2e070361b0cf47739dcee070369b4d4400000000000000005daa45909e1682645ae9516ea485c4e0702409cce0702389d6e0702309dee07022c9e6e07022c9ece0702289f4e07022c9fae07022ca00e070230a06e070234a0ae070238a10e07023ca14e070240a1ae070248a1ee070250a22e070258a26e070260a2ae070268a2ee070270a32e07027ca36e070288a3ae070294a3ee0702a4a40e0702b4a430080381c0b139140602e0702d4e470180b81c0bb391c0602e070300e450180bc1e0e07031d2451188c0602f0783a1d0e07033da450783bb1c0dd3913c8642f0190b84640e070364a40e07034ca3ee07033ca3ee07032ca3ce070320a3ce070310a3ae070308a38e0702fca34e0702f0a32e0702e8a30e0702e0a2ee0702d8a2ae0702d4a26e0702cca24e0702c8a20e0702c0a1ce0702bca18e0702b8a14e0702b4a10e0702b4a0ae0702b0a06e0702b0a02e0702b09fce0702b09f6e0702b09eee0702b49e8e0702b89e0e0702c09d8e0702c49d0e0702d09c8e0702d89bcba16ab0440000000000000001c8e0703789e0e07035c9ece0703509f8e070348a00e070340a08e07033ca10e070338a16e070338a1ce070334a22e070334a28e070338a2ee070338a34e070338a38e07033ca3cff7fbbddee07034124100803c1e0e874381c0d159140602f0783a1d0e07034d64902813c5e2ec763a1d0e070351a4cf275381c0d65e28d250f774381c0d762a69254fa73b81c0da65a51258fc72381c0dc67a3925afe71381c0de6a22925cff6ba14a5f016d204a59066e1f8a4b106f1ec9be791701dc5c0751701cc5c0711701bc5c06d1701b05c06a1701a45be6716f1985ba6516d98c5b46216c1845aa6016918059c5f16517858a5e1601745765d15a97055e5d177b81c0d754974deee0703494a5e37eb81c0ce50978e06e0703293e5f384b81c0c74e97ce1ce07030d3660389b81c0bf4d984e30e0702ed387f3f989238e0702dd3c814098d242e0702c53e81409c8e463593381c0a85126d369349a0d06743a191e56e07028d4665397b81c0a351998e68e070291486739cb81c0a5529a4e7ce0702994c6b3a1381c0a8541bce8ee0702a552723a5b81c0752a8381c0782aa381c07b2ac381c07d2ae381c07f2b0381c0802b1b81c0822b3381c0842b4b81c0872b6381c0882b7b81c08a2b9381c08c2ba381c08e2bbb81c0902bcb81c0932bdb81c0962beb81c0992bfb81c09c2c0381c09f2c1381c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨112,128,96,128,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27907 :=
  Segment.checked (readColumns 256 0x234e0700e0a2ce0700dca26e0700d8a1ee0700d0a16e0702291433383b81c08a450cce04e070225123237eb81c089448c4df0e0702d56a89448c51e4e07032d96b55aa251231575381c0da69205023046920502302698c05bc31173b81c031276381c032278381c03227a381c03327bb81c03427d381c03527e381c03627f381c03827fb81c039280381c03b280b81c03d281381c03f281381c041281381c043281381c045280b81c047280b81c04a280381c04c280381c04f27fb81c05227fb81c05527fb81c058280381c05b280381c05f281381c063281b81c068282381c06d282381c072282b81c078282b81c07e282b81c085282b81c08c282b81c093282381c09a282381c0a02823fdfefb7dbc9e4e070299606fa7d3c5e2e0702a9206fa7d3c5e2e0702b9206fa7d3c5e2e07032592b25813c5e2e07032d96b54813c5e2e07033198b8480bc1e0e0703399cbb4803c1e0e07033d9ebe47f3bddee070345a2c147e3b9dce07034da6c547cbb1d8e070351a8c847aba9d4e07035daecd477b9dcee070369b4d34000000000000000005da9858e9d167a5c5ac9416e2445c08f173381c08d275381c08c277381c08b279381c08a27ab81c08a27cb81c08b27e381c08b27fb81c08c280b81c08d282381c08e283b81c08f284b81c091285b81c093286b81c095288381c097289381c09928a381c09b28b381c09e28c381c0a128d381c0a428db81c0a828eb81c0ac28f3fdfee0702c0e3cff7fb81c0b538f3fdfee0702e8e3cff7fb81c0c038ebf9fcef77b81c0c648ec361afe7f3bddeeb75b9dcee07033de390582bbdc0dd38e3d4636f318d39c634e07036ca32e070358a32e070344a30e070338a30e070328a2ee07031ca2ce070310a2ae070308a28e070300a26e0702f8a22e0702f0a20e0702e8a1ce0702e4a18e0702dca16e0702d8a12e0702d4a0ee0702d0a08e0702d0a04e0702cca00e0702cc9fae0702c89f6e0702c89f0e0702c89eae0702cc9e2e0702d09dae0702d89d0e0702e09c6e0702ec9babf16a31840000000000000000001c8e0703749e2e07035c9f0e07034c9fae070344a04e07033ca0ce070338a14e070334a1ce070334a24e070330a2ae070330a30e070334a36e070334a3ce070334a42e070338a4902813c5e2e874381c0cf59340e06f178ba1d0e07034165304823c9e4e974b81c0d2595c160af2793a5d2e07034d76a2696bbdd6e0703558699497bcdd2e07035d9293498bd9cee0703659a8d499be1c8e070371a28849a3e9c4e070379aa8449b3f1b08029bbf5b67c29ac05b878299421ba76296441bc7426f9c85c0701701b85c06c1701a85c06916f99c5be6616f1905ba6316d9885b46116c1805ac5f16a1785a25d1671705965c16316c5825b15e16856e5a1589685565a177b81c0d75296cdf0e070349405c37f381c0cd4e170e08e070329325d385381c0c64b178e1ee07030d285f38a381c0bf49180e32e0702ed226238f381c0b74918ce44e0702cd267c3e19124ee0702b9287d3e995258e0702a52a7e3f1c8e466598b81c0a14b245228b459fcfe6869b381c0a552a1d0e6949db81c0a653225126b4a0381c0a753a29146d4a2381c0a9549c8e92e0702b158773a7381c07c2a9381c0802ab381c0822ad381c0832afb81c0842b1381c0852b3381c0872b4b81c0882b6381c08a2b7b81c08c2b9381c08d2bab81c08f2bc381c0912bd381c0922beb81c0952bfb81c0972c0b81c09a2c1b81c09d2c2b81c0a02c3381c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨112,128,64,128,32768,98304⟩ := (cutF 65536 (cutF 49152 (cutB 96 b0_ok b1_ok) (cutB 96 b2_ok b3_ok)) (cutF 81920 (cutB 96 b4_ok (cutF 73728 b5_ok b6_ok)) (cutB 96 (cutF 90112 b7_ok b8_ok) (cutF 90112 b9_ok b10_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
