import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
def b0 : Box := ⟨96,112,352,392,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26419 :=
  Segment.checked (readColumns 256 0x1d4e0703555a93375381c0d35b22cdd6e0703497a86375b81c0d16228d4681476381c0cf65a954a7e475b81c0d46a31d8ead569e95d4e07034da6c6632b15878574b81c0d369b198cab559d55cce070369aa7336b9c05aea3519b89b66d172b81c06b274b81c06a276381c069278381c068279b81c06727b381c06627cb81c06627e381c06527fb81c065281381c065282b81c065284381c065285b81c066287381c066288b81c06728a381c06728bb81c06828d381c06928eb81c06a290381c06b291b81c06d293381c06e294b81c070296381c072297b81c074298b81c076299b81c07929ab81c07b29c381c07e29d381c08129e381c08429f381c0872a0b81c08a2a1b81c08d2a3381c0902a4381c0932a5381c0972a6b81c09b2a7c5e2ee070278ea3188c381c0a23a946632e07029cea91a8d381c0ab3aac6a34e0702c0ead1b8dbf5fae0702d52ad1b8dbf5fae0702ed2af399cc6e36fd7eb81c0c15abc9e4ef777b81c0c84abc9e4ef874381c0d04abca250fa71b81c0da4abbec6aef81ab3c06aae11aa381c0db2a9b81c0d62a9381c0d32a8b81c0cf2a8381c0cc2a7b81c0c92a6b81c0c72a6381c0c42a5b81c0c22a4b81c0c02a4381c0be2a3381c0bc2a2381c0ba2a1b81c0b92a0b81c0b729fb81c0b629eb81c0b529db81c0b429cb81c0b329bb81c0b229ab81c0b1299b81c0b0298381c0b0296b81c0b0295381c0b0293b81c0b0292381c0b1290b81c0b128eb81c0b228d381c0b328bb81c0b4289b81c0b5288381c0b7286b81c0b8284b81c0ba283381c0bc281381c0be27fb81c0c027db81c0c327c381c0d46a31cde8e07035daecd378b81c0d5276b81c0da274b81c0dc273381c0de271b81c0de200000000000000000000000007035c5d4e0703309dee0703149e4e0703009eae0702f09eee0702e09f0e0702d49f2e0702c89f4e0702bc9f6e0702b09f6e0702a89f6e07029c9f4e0702949f4e07028c9f2e0702849f0e07027c9eee0702749eae07026c9e8e0702649e4e0702609e0e0702589dae0702509d6e0702489cee0702449c6e07023c9b48d166a2c590891652a55288275381c0db66aa95487479381c0d368218df2e07032592b259211200e07032592b25920d20ae0702c56282385381c0b158a04e20e0702c5628138a381c0b158a04e32e0702c5628138eb81c081291381c082293381c083295381c083297381c084298b81c08529ab81c08629cb81c08729e381c08829fb81c0892a1381c08b2a2381c08d2a3b81c08e2a4b81c0902a6381c0922a7381c0942a8381c0972a8b81c0992a9b81c09c2aa381c09f2aab81c0a22ab381c0a52abb81c0a82ac381c0ab2acb81c0ae2acb81c0b12acb81c0b42ad381c0b82ad381c0bb2ad381c0be2ad381c0c22ad381c0c52acb81c0c82acb81c0cc2ac381c0d02abb81c0d42ab381c0d82aab81c0dd2aa3986a6f31a8be469efe1a6c05c6e070368e95269340dcce07035128f0575381c0cf3a241ddae07032ce830a77b81c0c839f439e4e070314e75127a381c0c339a461eae070304e53237bb81c0c037c381c0bf27c381c0be27cb81c0bd27cb81c0bd27c381c0bd27c381c0be27bb81c0be27bb81c0c027b381c0c127ab81c0c327a381c0c527a381c0c8279b81c0ca279b81c0cc279b81c0cd279b81c0cd279381c0cd279381c0ce279381c0ce278b81c0cf278b81c0cf278381c0d0278381c0d1277b81c0d1277381c0d2277381c0d3276b81c0d4276b81c0d4276381c0d5275b81c0d6275b81c0d72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨96,112,392,432,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26209 :=
  Segment.checked (readColumns 256 0x1d2e07035c9d0e0703609cee0703649cce0703689cae0703689c8e07036c9c8e07037152a0371b81c0dd5c24cdc4e070379828c363a2059a8416a2005b87d171b81c07b273381c079274381c077275b81c075277381c074278381c073279b81c07227ab81c07127c381c07127db81c07027eb81c070280381c070281b81c070283381c070284381c070285b81c071287381c071288b81c07228a381c07328bb81c07428d381c07528f381c076290b81c078292381c07a293b81c07d294b81c07f296381c082297381c084298b81c087299b81c08929b381c08c29cb81c08f29e381c09229fb81c0952a1381c0982a2381c09b2a3c4e26e07027ce95158ab81c0a23a645a2ce070298e9d178bb81c0aa3a7c5e2ee0702b8ea3188c381c0b23a946632fc7e381c0b74a9c6632fc7e381c0bc4aacde6f1a8d3f5fae0703096ad2793be1dee0703212af28943e5d0e0703412af28943e5c6e0703692b0fa1acbdc6b2ee1acb806b0e070364aaee070350aaee070340aace070334aaae070324aa8e070318aa6e07030caa4e070300aa2e0702f8a9ee0702eca9ce0702e4a9ae0702d8a96e0702d0a94e0702c8a90e0702c0a8ee0702bca8ae0702b4a86e0702aca82e0702a8a7ee0702a0a7ae07029ca76e070298a72e070294a6ce070290a66e07028ca60e07028ca5ae07028ca54e07028ca4ee07028ca48e07028ca42e07028ca3ce07028ca34e070290a2ee070290a28e070294a20e070298a1ae07029ca12e0702a0a0ce0702a4a04e0702ac9fce07031d8ead37d381c0c8642bcdeee07032592b2379381c0cb65ad8ddce07035daece672ed1d4e070369a4c3372381c0de20000000000000000000000000000000000006eb385c4e0703189cae0703049cce0702f09cee0702e49d0e0702d89cee0702cc9cee0702c09cce0702b89cae0702ac9c6e0702a09c0a516c2885949f162a705849a16125c5d2e0703718cae572551e2e07035d949337bb81c0cd66ae5729147eb81c0cc662dd6e8e481381c0cb65ad96c8c483b81c0b65b22ce18e0702d56a8a388b81c0b55aa24e2ae0702d1688838d381c0b45a220e3ce070220a44e070224a4ce070224a54e070224a5ce070228a64e070228a6ae07022ca72e070230a78e070230a80e070234a86e070238a8ce07023ca92e070240a98e070248a9ce07024caa2e070254aa6e07025caaae070264aaee070270ab0e070278ab2e070284ab4e070290ab6e07029cab8e0702a8abae0702b4abce0702c0abee0702ccabee0702d8abee0702e8ac0e0702f4ac0e070304ac0e070310ac0e070320abee070330abee070340abee070350abce070364abae01aebb86b8f61ad3e46b32994be5c6e0703652af28943e9d0e0703492aafb76b81c0cc3aa4f67b2793c4623068340200fd7ebede6e07031e6a5198cc2a150381bf1f8e07030daa1188c42a14fc7e381c0bf5a6c5a2cfb7db81c0bc4a5c562ae0702e4e91148a381c0b63a2c4a24e0702d0e831088381c0b239ec964b0e87381c0b049bc2e16e0702b8e610884381c0ad392b81c0ab28bb81c0aa289381c0a9287b81c0a9286b81c0a8285381c0a8284381c0a7283381c0a7282381c0a8281381c0a827fb81c0a827eb81c0a927d381c0af27bb81c0b627ab81c0bd279b81c0c3278b81c0c8277b81c0cc277381c0cf277381c0d1276b81c0d2276381c0d3276381c0d4275b81c0d4275381c0d5275381c0d62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨96,112,352,392,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27606 :=
  Segment.checked (readColumns 256 0x77381c0cf5a1e4ddae07033d7475376b81c0cf5fa653272476b81c0cf61a65326f476b81c0cf642c9649b4d9b55d8e07034198b45a26d366a575b81c0d267b0d86b65b2713868674b81c0d668b2d96c4622dd6e9c4e199dcee07036da66436a9885ac9b4d9809b45f172381c05e274381c05c276381c05b277b81c05b279381c05a27b381c05927cb81c05927e381c05927fb81c059281381c059282381c059283b81c059285381c05a286b81c05a288381c05b289b81c05c28b381c05d28cb81c05e28e381c05f28fb81c061291381c062292b81c064294b81c065296381c067297b81c06a299381c06c29a381c06f29b381c07229c381c07429db81c07729eb81c07a29fb81c07e2a1381c0812a2381c0842a3b81c0882a4b81c08b2a645a2ce07023ce9d178bb81c0933a7c5e2ee07025cea3188c381c09b3a946632e07027cea945a2cde6f1a8d381c0a45aacde6f1a8d3f5fae0702a56ad389c46e36fd7eb81c0af5ab4e2711b8dbf5fae0702d56af1b8dbf5faee77381c0bb5abcaa54fe78381c0c34ac401d6e070330eb10072381c0d83ac3f86b0f91abbc46aee71ab3806aae07036caa8e07035caa6e070350aa4e070344aa2e070338aa0e07032ca9ee070324a9ce07031ca98e070314a96e07030ca94e070304a90e0702fca8ee0702f8a8ae0702f0a86e0702eca82e0702e8a80e0702e4a7ce0702e0a78e0702dca74e0702d8a6ee0702d4a6ae0702d4a64e0702d4a5ee0702d4a58e0702d4a50e0702d8a4ae0702d8a44e0702dca3ee0702e0a36e0702e4a30e0702e8a2ae0702f0a22e0702f4a1ce0702fca14e070300a0ee070308a06e070310a00e07031c9f8e0703309f0e0703489e8e07035c9e0e0703689d8e0703709d0e0703709cae0703749c6e0703788000000000000000000000000001bed1173381c0c8275381c0c2276b81c0bd277b81c0b9278b81c0b5279381c0b2279b81c0af279b81c0ac279b81c0aa279b81c0a7279381c0a5279381c0a3278b81c0a1278381c09f277381c09d276381c09b275b81c099274381c098272b81c096271381c09426ea4c5a691165a3c58a8e161a345d8e07036988a8542311ece07035192aa5522d1fae07032d96b55aa81408a582381c0cb65ad56a9f4fa25614e07032994b45a2793c9349a21a1ee0702d1688738ab81c0b45a21ce34e0702cd668638fb81c0b359a18e46e0702cd6686394381c0b359a18e58e07021ca60e070220a68e070220a70e070224a78e070228a7ee07022ca86e070230a8ce070234a90e07023ca96e070240a9ae070248aa0e070250aa4e070254aa8e070260aace070268ab0e070274ab2e070280ab6e070288ab8e070294abae0702a0abce0702acabee0702b8abee0702c4ac0e0702d0ac0e0702dcac2e0702ecac2e0702f8ac2e070304ac2e070314ac2e070320ac0e070330ac0e07033cabee07034cabee07035cabce070370abae11ae3a86b4f31acbe86af011aac15cae070360ea50974b81c0d03a7c31dae07032ce992d96c3de0e07031d2932d96c45e4e07030d28b2c96451eae070301283187bb81c0bd39ece271349a4b2591c7d381c0bb69b489f6e0702e4dfae0702e09fce0702dc9fee0702d8a00e0702d4a00e0702d0a02e0702d0a02e0702d4a02e0702d4a02e0702d8a02e0702dca02e0702e4a02e0702eca00e0702f0a00e0702f8a00e070341a0bf380381c0d068300dfee0703049fce0703049fae0703089f8e07030c9f6e0703109f4e0703149f4e07031c9f2e0703209f0e0703249eee07032c9ece0703309eae070338a6d217a381c0cf39f461e4e070340e871179381c0d23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨96,112,352,392,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26902 :=
  Segment.checked (readColumns 256 0x1dee0703396271377381c0ce5b1b8ddce07033d7693499ad1dae0703417e68376b81c0d161994dd8e07034d8ebb5dab95c954a98d9d6e0703559461374b81c0d86697cdcee07036da05d369a5d2e5b26a1685b258171b81c057274381c056275b81c055277b81c054279381c05427ab81c05327c381c05327db81c05327f381c053280381c053281b81c053283381c054284b81c054285b81c055287381c056288b81c05728a381c05828bb81c05928cb81c05a28e381c05c28fb81c05d291381c05f292b81c061294381c063295b81c065296b81c068297b81c06b298b81c06e299b81c07129b381c07429c381c07729db81c07a29f381c07d2a0b81c0812a244a24e070210e8d1389b81c0883a445228e070230e95158ab81c0903a645a2ce070250e9d40a04ca65178bb81c0985a7c5e2ee070274ea3349a46230fc7e381c0a25a94d66b198cbf1f8e07029d6a7369b46632fc7e381c0ad5aa4ae57027eb81c0b34aacba5d077ab81c0ba4aac25e0e070308ead0875b81c0cb3ab419cae07035cead021ab3f46acf71aabb86aae61aa3806a6e070370aa4e070364aa4e070358aa2e07034caa0e070340a9ce070338a9ae07032ca98e070324a96e07031ca92e070318a90e070310a8ee070308a8ae070304a86e070300a84e0702fca80e0702f8a7ce0702f4a78e0702f0a74e0702eca70e0702e8a6ae0702e8a66e0702e8a60e0702e8a5ae0702e8a54e0702eca4ee0702eca46e0702f0a40e0702f4a3ae0702f4a34e0702fca2ce070300a26e070304a20e07030ca18e070310a12e070318a0ae07031ca02e07032c9fce0703409f4e0703549ece0703609e4e07036c9dae0703709d2e0703709cce0703709c6e07037880000000000000000000000000000001bcc9171b81c0c3273381c0be273b81c0ba274b81c0b6274b81c0b3275381c0b1275381c0ae275381c0ac274b81c0aa274381c0a8273b81c0a6273381c0a4272381c0a2271381c0a026fa7c5b49d169a6c5949a161a6057c9615d2585dae070369729537bb81c0d55da50dfce07033d86ab55a4d20ae0703359ab95ca994c92585b81c0cc662e170a4522693490688b81c0b85c23ce2ee0702dd6e8d38e381c0b65b230e42e0702d96c8b393381c0b65b22ce54e0702d96c8b397381c0b65b22ce66e070230a6ee070234a76e070234a7ce070238a84e07023ca8ae070240a92e070244a96e070248a9ce070250aa2e070254aa6e07025caaae070264ab0e07026cab2e070274ab6e070280abae07028cabce070298abee0702a0ac0e0702acac2e0702b8ac4e0702c4ac6e0702d0ac6e0702dcac8e0702e8ac8e0702f8ac8e070304ac8e070310ac8e070320ac8e07032cac6e07033cac6e07034cac4e07035cac2e07036cac2e01afb986bcef1aebdc6b6fe1acc146af0b72b81c0d73aa441d4e07033cea31577381c0ca3a6c65e2e070318e931d79b81c0c23a2489ece0702fce7b297c381c0bc37d381c0ba27e381c0b827f381c0b627fb81c0b5280381c0b4280b81c0b3281381c0b2281b81c0b2282381c0b2282381c0b3282381c0b3282381c0b4282381c0b6282381c0b7282381c0b8282381c0ba282381c0ce672ece06e0703399cbc381381c0bd281381c0be280b81c0bf280381c0c027fb81c0c127f381c0c227eb81c0c427e381c0c527d381c0c727cb81c0c827c381c0ca29acb9eee07032ce83217b381c0cd3a3c69e8e070338e971479b81c0d03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨96,112,392,432,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27378 :=
  Segment.checked (readColumns 256 0x77381c0d2276b81c0d3275b81c0d4275381c0d64d258dd0e07035d5288373b81c0d858a08dcce070369707d372381c0db5f1e8dc6e07037586763642793c732669c45aa6e16d9b05c4e0701a89cae0701a49d0e07019c9d6e0701989dae0701949dee0701909e4e0701909e8e07018c9eee07018c9f4e07018c9f8e07018c9fee07018ca04e07018ca08e07018ca0ee070190a14e070190a1ae070194a20e070198a26e07019ca2ce0701a0a32e0701a8a38e0701aca40e0701b4a46e0701bca4ce0701c8a52e0701d0a56e0701dca5ce0701e8a60e0701f4a66e070200a6ce07020ca72e070218a7ae070224a80e070230a871188b81c08f3a2c4a24e07024ce91148a381c0973a54562ae070268e97158ab81c09e3a6c5a2ce070288e9f41a0cce67178bb81c0a75a846230fc7e381c0ac4a94d66b198cbf1f8e0702c56a7369b46632fc7e381c0b65aac6a34fd7ebedf6f97cbd5eaee77381c0bc8ab4aa54ff78381c0c34abc05d6e070330eb10072381c0d83acbf46b4f81ad3c06b4e51ad381c0de2acb81c0d92acb81c0d52ac381c0d12abb81c0ce2ab381c0ca2aab81c0c72aab81c0c52aa381c0c22a9381c0c02a8b81c0bd2a8381c0bb2a7b81c0b92a6b81c0b72a6381c0b52a5381c0b32a4b81c0b22a3b81c0b02a2b81c0ae2a1b81c0ad2a0b81c0ac29fb81c0ab29eb81c0a929d381c0a929bb81c0a829ab81c0a8299381c0a8297b81c0a8296381c0a8294381c0a8292b81c0a8291381c0a828fb81c0a928db81c0a928c381c0aa28a381c0ab288b81c0ac286b81c0ad284b81c0ae282b81c0b0280b81c0c964ac8dfae07032d96b537cb81c0cc662e0deae07033d9ebd378381c0d469318dd6e0703689cae07037880000000000000000000000000000000000000001aec516d2fc5b8bb16e2dc5b8b416dac45b0ae16a2ac59aa8163294582a215ea80572a0175b81c0db5c278de8e07035978ac562711f6e07034588af57a954a9a580b81c0ce672f178aa552854297683b81c0ce672ed7695486381c0b95ca48e22e0702e1709038b381c0b85c23ce36e0702dd6e8e390381c0b75ba34e48e0702dd6e8d394b81c08d296b81c08d298b81c08e29ab81c08e29cb81c08e29e381c08f2a0381c08f2a1b81c0902a3b81c0912a5381c0922a6b81c0932a8381c0942a9381c0952aab81c0972abb81c0992acb81c09a2adb81c09c2aeb81c09f2af381c0a12b0381c0a42b0b81c0a72b1381c0aa2b1b81c0ad2b2381c0b02b2b81c0b32b2b81c0b62b3381c0b92b3381c0bd2b3381c0c02b3381c0c42b3381c0c72b3381c0cb2b3381c0cf2b3381c0d32b2b81c0d72b2b81c0dd2b23906c6ef1b1bdc6c2fc1b03fdcae07035cebd2f97c01d4e0703392b92e97401dce0703212b52d96c05e6e07030d2b12c96405f2e0702f92ad1b8dc321904823f5fae0702e9aa91a8d42e16fd7eb81c0b75a9466330a853f1f8e0702cd69f178bbedf6e0702c129b168b381c0ae3a54562ae0702ace8d1389b81c0a93a1c4622e07029ce7d269343e1ee070295273229143218e07028d25b198cc1a0ce07028922ce070280a24e07027ca20e070278a1ce070274a18e07026ca16e070268a12e070260a0ee070258a0ae07024ca06e07023ca02e07023c9fce0702e1709037eb81c0b95ca44df6e0702c9409437cb81c0bb27c381c0c027bb81c0c427b381c0c727ab81c0c927a381c0ca279b81c0cc278b81c0cd278381c0cf277b81c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨96,112,392,432,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26467 :=
  Segment.checked (readColumns 256 0x78381c0d0277381c0d2276b81c0d34b234dd6e0703554682374b81c0d6559f0dd0e07035d6277373381c0d95b9d0dcae07036d7a974b9c11c6e07037584984c1b518c6b1659a05a86616d1905c063172381c061273b81c060275381c05f276381c05e277b81c05d278b81c05d279b81c05d27b381c05c27c381c05c27db81c05c27eb81c05d280381c05d281381c05d282b81c05e283b81c05f285381c060286381c061287b81c062289381c06328ab81c06528bb81c06628d381c06828eb81c06a290381c06d290b81c070291b81c073292b81c076294381c079295381c07c297381c07f299381c08229b381c08529d4361ae070224e7d0f87b81c08c3a0c4220e070240e871188b81c0943a2c4a24e070260e8f1389b81c09c3a4c5228e070280e9730984562afa7d381c0a55a6cc663168b3edf6e0702a969f3399c5e2f0984c0a04fb7db81c0af7a8cb259077d381c0b54a94b65b097ab81c0bb4aa429e0e070308eab0975b81c0cb3abc19cae07035ceb1021ac3f46b2f51acbb06b2e31ac381c0de2ac381c0d92abb81c0d62ab381c0d22ab381c0cf2aab81c0cc2aa381c0c92a9b81c0c72a9381c0c42a8b81c0c22a8381c0c02a7b81c0bd2a6b81c0bb2a6381c0ba2a5b81c0b82a4b81c0b62a3b81c0b52a3381c0b32a2381c0b22a1381c0b02a0381c0af29f381c0ae29db81c0ae29c381c0ad29b381c0ad299b81c0ad298381c0ac296b81c0ac295381c0ad293381c0ad291b81c0ad290381c0ae28eb81c0ae28cb81c0af28b381c0af289381c0b0287381c0b1285b81c0b2283b81c0ca652d0e06e07033198b737fb81c0cd66ae8df4e070341a0bf37b381c0d46a3399cc7478b81c0d7276381c0db273381c0de20000000000000000000000000000000000000000000000000000076381c0da27ab81c0d627e381c0d2281b81c0cd59ab8e12e070345a2c964b158ac160a89a1ce0702fd7e9d389b81c0bd5ea64e30e0702ed769638eb81c0bb5da54e44e0702e97493393b81c0b95ca48e56e0702e57292397b81c09229a381c09229c381c09229db81c09329fb81c0932a1b81c0932a3381c0942a5381c0952a6b81c0952a8381c0962a9b81c0972ab381c0992ac381c09a2ad381c09c2aeb81c09e2af381c0a02b0381c0a22b1381c0a52b1b81c0a72b2381c0aa2b2b81c0ad2b3381c0b02b3b81c0b32b4381c0b62b4381c0b92b4b81c0bc2b4b81c0c02b4b81c0c32b4b81c0c72b4b81c0ca2b4b81c0ce2b4b81c0d22b4381c0d62b4381c0db2b3b806cee91b33cc6cafa1b1c006c50573381c0d73b0421d4e070334ebd0a77381c0c73ae4ce670b79381c0c24accca650b7bb81c0bd4abcca650d7db81c0b94aa439fee0702d4ea541a0cc2610f81b81c0b25a7c460ee0702bce992f97c86431a8d45a2d1385381c0ac7a4cbe5f2291472391686b81c0aa6a2c6e1ee07029ce812088381c0a539cca220e07028ce20e070284a20e070280a1ee07027ca1ce070274a1ae070270a18e07026ca16e070268a14e070260a12e070258a10e070250a0ce070240a08e070230a06e0702d96c8b380b81c0b65b230dfee0702dd6ea2512351fce0702c9328e37e381c0b927db81c0be27d381c0c127cb81c0c427bb81c0c627b381c0c827ab81c0c927a381c0cb279381c0cd278b81c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨96,112,432,472,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26389 :=
  Segment.checked (readColumns 256 0x99c35dce070354e630f75381c0d7397441d0e070364e571273b81c0da39245dcce07036cdcae0703709c8e0703709c6e0703749c4e070378800001769d16325459e9016ba305bc88171b81c086272b81c084274381c082275381c081276b81c080277b81c07f279381c07e27ab81c07e27bb81c07e27d381c07d27eb81c07d27fb81c07e281381c07e282b81c07f284381c07f285b81c080287381c081289381c08428a381c08628bb81c08828cb81c08b28db81c08d28f381c090290b81c092292381c094294381c097296b81c099298b81c09c29ab81c09f29cc3218e070288e7b0e87381c0a43a044220e0702a0e851188b81c0ab3a2c4a24e0702b8e8f1389b81c0b23a4c52290783be9f4e0702d9697158ac1e0efa7d381c0ba5a645a2d088440602fb7db81c0bf6a74e6732592bf1e6e07031169f2592bf1dae0703292a326933f1d0e0703452a52793bf1c6e07036d2a6fc1aa3e06aaf11aab846aae07036caaae070358aaae070344aaae070334aaae070324aa8e070318aa8e070308aa6e0702fcaa6e0702f0aa4e0702e4aa2e0702d8aa0e0702cca9ee0702c4a9ce0702b8a98e0702b0a96e0702a8a92e0702a0a90e070298a8ce070290a88e070288a86e070284a82e07027ca7ce070274a78e070270a72e07026ca6ee07026ca68e070268a62e070264a5ce070264a56e070260a50e070260a4ae070260a42e070260a3ce070260a36e070260a2ee070260a28e070260a20e070260a18e070264a10e070264a08e070268a00e0702f97c9b37e381c0be5f270deee0702fd7e9e379381c0d06830180a0476b81c0d168b0984a3473381c0dc6ca98daabf5fad168a9368ab45a8b11702d45cae0702e89cee0702f89d0e0703089d0e07031c9cee07032c9cae07034480000000000000000000000000000000000000000001cee0703749dce0703649e8e07035572ae37cb81c0d061a94dfce070341a0c864301809f581b81c0be5f270e0ee0702f57a99386381c0bc5e25ce20e0702ed769538ab81c0ba5d250e32e0702e9749338eb81c092290b81c092292b81c092294b81c092296b81c092298b81c09229a381c09229c381c09329e381c09329fb81c0942a1381c0942a2b81c0952a4b81c0962a5b81c0972a7381c0992a8381c09b2a9381c09d2aa381c09f2ab381c0a12ac381c0a32ad381c0a52adb81c0a72aeb81c0aa2af381c0ac2afb81c0af2b0381c0b12b0b81c0b42b1381c0b72b1b81c0ba2b1b81c0be2b2381c0c22b2381c0c52b2381c0c92b2381c0cd2b2381c0d22b2381c0d72b1b81c0dd2b1bac6c4f41b0bd86c12a953d5c8e0703652bef575381c0d03af47e3eff7fbddeeef77b81c0c96ae47a3cff7fb81c0c44adc763afe7f381c0bf4acc7238e0702eceb11c8e381c0b73ab46e36e0702ccea7198cb81c0b03a8c6230e0702b4e9ce0702a8a96e07029ca90e070290a8ae070288a82e070280a7ce070278a74e07026ca6ce070268a64e070260a5ce070258a54e070250a4ce070248a46e070240a40e070238a38e07022ca30e070224a28e070220a20e070220a1ae070220a12e07021ca0ce07021ca06e07021ca00e07021c9fae07021c9f6e07021c9f0e0702d1688837ab81c0b55aa24de4e0702d56a89378381c0c45da28ddae0703356a8c3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨96,112,432,472,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 28048 :=
  Segment.checked (readColumns 256 0xa4c21e6e070348e912894425dee07034d28f0a76b81c0d53a3429d6e07035ce890a74b81c0d83a142dd0e070364e7f0c73381c0da39e435cae070370e750e71b81c0dd39bc3c6670f54254a5b1559a30976861612085907e1671ec5a87916c9d85be74171381c073272b81c072273b81c071275381c070276381c06f277381c06f278b81c06f279b81c06e27b381c06f27cb81c06f27db81c06f27f381c070280381c070281b81c071283381c072284b81c073286381c074287b81c077288b81c079289b81c07c28ab81c07f28bb81c08128cb81c08428e381c08728fb81c08a291b81c08d295381c090298472390884381c09349ac2a14e070258e730c86381c09939e43a1ce070270e7f0f87b81c09f3a0c4220e07028ce871188b81c0a73a2c4a24f97cb81c0ab4a3c4e26f97cb81c0af4a4cba5d148a41e0efa7d381c0b46a649a4d017d381c0b94a74a251037a381c0be4a7caa550577b81c0c54a8c15d4e070334ea70372381c0d83aa3fc6aafa1ab3c86ace71ab3806aee070368aaee070358aaee070348aaee070338aaee070328aace07031caace07030caace070300aaae0702f4aaae0702e8aa6e0702e0aa4e0702d4aa2e0702ccaa0e0702c4a9ee0702b8a9ae0702b0a98e0702aca94e0702a4a90e07029ca8ce070294a8ae070290a84e070288a80e070284a7ae070280a76e07027ca70e07027ca6ae070278a64e070278a5ee070274a58e070274a52e070274a4ae070270a44e070270a3ce070270a36e070274a2ee070274a26e070274a1ee070278a16e070278a0ee070301809f381b81c0c060280dfce07030582a237cb81c0c261290de8e070349a4c46229d1dce07034da6c562aa91cee070375aaae367b0582b2266ad05a0b916c2f85bec41703245c0cd16f3504000000000000000000000000000000000000000000001d4e07036c9e4e0703609f0e0703549fce070344a06e070330a10e0703158ac2612fd7eb85c2a9a1ae07030984a4389381c0c06027ce2ce0702f97c9c38db81c0bd5ea68e3ee0702f57a99392381c0bc5e260e50e07025ca58e07025ca60e07025ca68e070258a70e070258a78e070258a7ee07025ca86e07025ca8ce07025ca92e070260a98e070264a9ee070268aa4e07026caaae070270aaee070278ab2e070280ab6e070288abae070290abee070298ac0e0702a0ac4e0702a8ac6e0702b4acae0702bcacce0702c4acee0702d0ad0e0702dcad2e0702e8ad2e0702f4ad4e070304ad4e070314ad4e070320ad4e070330ad4e070340ad4e070354ad4e070368ad4e11b4bb06d2f51b43e86cefb72b81c0d63b2cbe5efa75b81c0cd4b24ba5cf979381c0c64b1d0a852190c0200f078381c0c06b0d0281209040200e0702e96c140a0482410080381c0b65af47e3eff7fb81c0b14ae47a3ce0702b8eb51d8eb81c0aa3ac47238e07029cead1b8db81c0a33a9c6632e070280ea3188c381c09d3a7381c09b2a5b81c0982a3b81c0952a1b81c09329fb81c09029db81c08e29b381c08c298b81c089296381c087294381c084292381c08128fb81c07e28d381c07b28ab81c07a289381c079287381c078285b81c077284381c077282b81c076281381c07627fb81c07527eb81c0ab559d4df4e0702ad567537c381c0ab559d4deae0703198cab559d51e6e0703198cab559d91e2e07032174763) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨96,112,432,472,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27682 :=
  Segment.checked (readColumns 256 0x2a30c7a381c0d03a8431e0e070348e9f0c77381c0d43a7431d8e070354e9b0c75381c0d73a5c31d2e070360e950c73b81c0da3a4431cae07036ce8d0c71b81c0dd3a242d4e892a1425648229fc2d727d29e4397e7929bc498a76298c6196742681c45aa6f16d1b45be6c171381c06b272381c06a273b81c069274b81c068275b81c068277381c068278381c068279381c06827ab81c06827bb81c06827cb81c06927e381c06a27f381c06a280b81c06b281b81c06c282b81c06e284381c06f285381c072286381c075286b81c077287381c07a287b81c07d288381c080288b81c083289381c086289381c089289b81c08c289b81c08f289381c093289381c096297c7622e070264e691887b81c09d39c45616e070284e771383b81c0a539f4ce67289444a06e0702a56852a95449fee0702b528b2b95c49f6e0702c92912d96c49eee0702dd2951279b81c0bd3a6c41dee070310e9f0d75b81c0cc3a8c25cae070360ea5041aa3f86a8f71aabb86aae61ab3806ace07036caace070358aace070348aace07033caace07032caace070320aaae070314aaae070308aa8e0702fcaa6e0702f0aa4e0702e8aa2e0702dcaa0e0702d4a9ee0702cca9ce0702c4a98e0702bca96e0702b4a92e0702aca8ee0702a8a8ae0702a0a86e07029ca82e070298a7ce070294a78e070290a72e07028ca6ce07028ca66e070288a60e070288a5ae070284a54e070284a4ee070284a46e070284a40e070284a38e070284a30e070284a2ae070288a22e070288a1ae07028ca10e07030984a4382381c0c361a94dfee07031188a737d381c0c562aa8deae070351a8c763ab51dee070355aac964ac51cee070375a0b830000000000000000000000000000000000000000000000000000075b81c0da279b81c0d727cb81c0d427fb81c0d2282b81c0ce285381c0ca287b81c0c528a381c0c964af97cb248cb81c0c4622a0e3ae07030984a4391381c0c060280e4ce0702fd7e9e395b81c0bf5fa74e5ee070270a66e070270a6ee07026ca76e07026ca7ee07026ca84e07026ca8ce07026ca92e07026ca9ae07026caa0e070270aa6e070274aace070278ab0e070280ab4e070284ab8e07028cabce070294ac0e07029cac4e0702a4ac6e0702acacae0702b4acce0702c0ad0e0702c8ad2e0702d4ad4e0702dcad6e0702e8ad8e0702f4ad8e070300ad8e070310adae070320adae07032cadae07033cadae070350adae070360ad8e070378ad8e51b5bc06d6f81b53f46d30173381c0d63b3c09d6e070330ecd349a409e0e0703152c93299405ece0702fd2c742a1486430080381c0b95b0d0281209040200e0702d56bf3f9fc7e3eff7fb81c0b05aec7a3cff7fb81c0ac4adc763ae0702a4eb31c8e381c0a53abc6e36e070288ea91a8d381c09f3a8c6230e070270e9d178bb81c0993a5c562ae070258e8f1389b81c0933a144622e070244e790e87381c08e39ab81c08c296b81c089293b81c087291b81c08428fb81c08128eb81c07e28cb81c07b28b381c078289381c076287b81c075286381c074285381c073283b81c072282381c071281381c07027fb81c0a8541c0dfae0702a1506f37db81c0a8541bcdf0e0702a1506f37b381c0c46229d4e6e47a381c0c05d1bcde4e0703216a6f3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨96,112,472,512,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26689 :=
  Segment.checked (readColumns 256 0xa5b81c0c52a5b81c0c82a54562ae07032ce95158ab81c0ce3a4c5228fa7d381c0d14a445228fa7d381c0d44a346e3706833edf6f176381c0d76a2bc9cce070364e86f271b81c0dc3a0bc467ef119ebb8674ec19c3b0668ef1983cc658f8192bfc62d1010071381c0de271b81c0dd272381c0dc272b81c0db272b81c0da59284dcce070365709b373b81c0d85fa5cdd0e07035daece672ed7695574b81c093275381c092275b81c091277381c091278381c090279b81c09027ab81c09127c381c09427d381c09627e381c09827eb81c09a27fb81c09c280b81c09e281381c0a0281b81c0a1282381c0a3282b81c0a5282b81c0a7283381c0a9283381c0ab282b81c0ad29446208e0702bce5f1281b81c0b2399c3a00e0702d4e6f0b7eb81c0b839d425f2e0702ece79077b381c0be39fc19e4e070308e830577381c0c73a2492490475381c0cc4a3492490373b81c0d24a4409c6e07036ce95001a63f069af51a6b9c69ce070378a9ce070364a9ee070350a9ee070340a9ee070330a9ee070324a9ee070314a9ee070308a9ee0702fca9ee0702eca9ce0702e0a9ce0702d4a9ae0702c8a9ae0702bca98e0702b0a96e0702a8a94e07029ca92e070290a90e070288a8ee07027ca8ae070274a88e07026ca84e070264a7ee070260a7ae07025ca76e070258a70e070254a6ae070250a66e07024ca60e070248a5ae070244a54e070240a4ce070240a46e07023ca40e07023ca38e070238a30e070238a2ae070238a22e070238a1ae070238a12e070238a08e07023c9fee0702e1708f37db81c0b85c240deae0702e57291377b81c0cd66ae57292473b81c0dc6e369b4d76bb359aba5d251db09616aa605c0bd5ea689cee0702749d6e07027c9dce0702889e2e0702909e6e07029c9eae0702a49ece0702b09f0e0702bc9f0e0702c49f2e0702d09f2e0702e09f2e0702ec9f0e0702fc9eee07030c9eae0703249e2e07033c9d6e0703648000000000000000000000000000000001cae0703749d4e07036c9dee0703649e6e07035c9f0e0703509f8e070344a00e070334a0ae070318a12e07032190bc5e2c121ae0703158aaa388b81c0c361a98e2ce07030984a338d381c0a228f381c0a0291381c09f293381c09e295381c09e297381c09d298b81c09d29ab81c09c29cb81c09c29e381c09d2a0381c09d2a1b81c09d2a3381c09e2a4b81c0a02a6381c0a12a7381c0a32a8381c0a42a9381c0a62aa381c0a82ab381c0aa2abb81c0ac2acb81c0ae2adb81c0b02ae381c0b22aeb81c0b42afb81c0b72b0381c0b92b0b81c0bc2b1381c0bf2b1b81c0c22b1b81c0c62b2381c0c92b2b81c0cd2b2b81c0d12b3381c0d62b3381c0dc2b33a46ccf31b2cb258f42b2cb258f372381c0d84b24ae56f375b81c0cf4b1c864300803e1f0f078381c0c86b1486430080381c0c24b0c82410080381c0bc4afc7e3ee0702e0ebd1f8fb81c0b33ae47a3ce0702bceb51d8eb81c0ab3ac381c0a82ab381c0a42a9b81c0a12a8b81c09e2a7381c09b2a6381c0982a4b81c0952a3381c0932a1b81c0902a0381c08e29eb81c08b29db81c08929c381c08729ab81c084299381c082297b81c07f295b81c07d293b81c07c292381c07b290381c07928e381c07828cb81c07828b381c077289b81c076287b81c075286381c075284b81c075283381c074281b81c074280b81c07427f381c0742) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨96,112,472,512,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26049 :=
  Segment.checked (readColumns 256 0x2b11c8e381c0c73ac47238e070324eb11c8e3f9fce0703312af1b8dbf5fae07033d2af1b8dbf5faf57abb9dce070345aad2894446230582be9dae070351aaafa74b81c0d73aa3e1cae070364ea6f771b81c0dc3a93d86a2f51a7bc069ced1a63b0694ed1a3bb868af11a13d067cfa19d405549929ac21c4e0703796291496c49c6e0703756a8d472381c0dc5ba24dcae0703697287373b81c0d95da14dd0e07035d7a83374b81c0d660a08dd4e070365b2d264a051d6e070351a8c8642c16080576381c080276b81c080277b81c081278381c081278b81c082279b81c08327a381c08427b381c08727bb81c08a27cb81c08e27d381c09027db81c09327e381c09627e381c09827eb81c09a27eb81c09d27f381c09f27f381c0a127eb81c0a427eb81c0a627e381c0a827db81c0ab27d381c0ae27c381c0b127bb81c0b427ab81c0b8279b81c0bc278381c0c0277381c0c5298ca1d6e070328e771d74381c0d13a0459c8e070368e87101a342468f031a4be8694ee1a5b94696e070378a98e070368a9ae070358a9ae070348a9ce07033ca9ce07032ca9ce070320a9ce070314a9ce070304a9ce0702f8a9ae0702eca9ae0702e0a98e0702d4a98e0702cca96e0702c0a94e0702b4a92e0702aca90e0702a0a8ee070298a8ae070290a86e07028ca82e070284a7ee070280a7ae07027ca74e070278a6ee070274a6ae070270a64e07026ca5ee070268a58e070268a52e070264a4ce070264a44e070260a3ee070260a36e070260a2ee07025ca26e07025ca1ee070260a16e070260a0ce0702f17898380b81c0bd5ea64df8e0702f97c9b37b381c0cf67af97c9c478381c0d068301809f474381c0dc6ba84da4bb5da9099ea616a2a45c4e0702b09cce0702bc9d2e0702c89d8e0702d49dae0702e09dce0702e89dee0702f49dee0703009dee0703109dce0703209d8e0703389d0e070354800000000000000000000000000000000000001cee0703709d8e0703649e2e0703609ece0703589f6e070354a00e07034ca08e070344a12e070338a1ce07032ca24e07031ca2ee07030ca36e0702f4a40e0702d8a48e0702c0a50e0702b0a5ae0702a8a62e0702a0a6ae070298a72e070294a78e070294a80e070290a88e070290a8ee070290a94e070290a9ae070294aa0e07029caa6e0702a0aaae0702a8aaee0702acab2e0702b4ab6e0702b8ab8e0702c0abce0702c8abee0702d0ac2e0702d8ac4e0702e0ac6e0702e8ac8e0702f4acae0702fcacce070308acee070314ad0e070320ad2e070330ad2e07033cad4e07034cad4e07035cad4e070370ad4e51b53c86d4fa1b4bf86d10072381c0d73b3cd2690174b81c0ce4b34ce670177b81c0c64b24ca65017ab81c0c04b1d0a852190c4221088440200e0702edec32090442210080381c0b65b048241108840200e0702c56bd1f8fb81c0ad3ae47a3ce0702a4eb51d8eb81c0a53ac47238e070288eab1a8d381c09e3a946632e07026ce9ce070260a96e070254a8ee070248a86e07023ca7ce070234a74e070228a6ce07021ca64e070214a5ee070208a58e0701fca54e0701f4a4ee0701e8a46e0701dca40e0701d4a3ae0701d0a34e0701c8a2ee0701c4a28e0701c0a22e0701b8a1ce0701b4a18e0701b0a12e0701aca0ce0701a8a08e0701a8a02e0701a49fee0701a49f8e07029148683) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨96,112,352,512,32768,65536⟩ := (cutB 432 (cutF 49152 (cutB 392 b0_ok b1_ok) (cutB 392 (cutF 57344 b2_ok b3_ok) (cutF 57344 b4_ok b5_ok))) (cutB 472 (cutF 49152 b6_ok (cutF 57344 b7_ok b8_ok)) (cutF 49152 b9_ok b10_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
