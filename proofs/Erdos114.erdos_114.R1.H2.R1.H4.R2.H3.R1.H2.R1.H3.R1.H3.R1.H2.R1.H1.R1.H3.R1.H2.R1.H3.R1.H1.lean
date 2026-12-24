import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
def b0 : Box := ⟨144,160,256,280,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26827 :=
  Segment.checked (readColumns 256 0x216e0701e4a16e0701d8a14e0701cca12e0701c0a0ee0701b4a0ce0701a8a08e0701a0a04e0701949fee07018c9f8e070285426137cb81c0a05017cdeae07027d3e5e378381c0bf5fa793c5c475381c0d0682fd7e9e4f16d5b05a16ba61305826f9605d2e07015c9dce07015c9e6e0701589eee0701589f6e0701589fee070158a06e070158a0ee070158a14e07015ca1ae07015ca22e070160a28e070164a2ee070168a34e07016ca3ae070170a3ee070174a44e07017ca4ae070180a4ee070188a54e07018ca58e070194a5ce07019ca62e0701a4a66e0701b0a68e0701b8a6ce0701c4a6ee0701d0a70e0701dca72e0701e8a76e0701f8a78e070204a7ae070214a7ee070224a80e070234a82e070244a86e070254a891289381c0993a344e26e070278e8f1389b81c0a23a3c4e26e07029ce91148a381c0ab3a445228e0702c0e91148a41e0efa7d381c0b55a3c4e2706833e5f2e0702ed68f027a381c0c03a3411dce070318e8d2592c15d4e07033528b0773381c0d43a241dc0de2a1c18683021a03f867cf619e3a4674e119c381c0dd29b381c0db29a381c0d9299381c0d7298381c0d6297381c0d4296381c0d3295381c0d2294381c0d2293381c0d1292381c0d1291381c0d1290381c0d128eb81c0d228db81c0d228c381c0d328ab81c0d4289381c0d6287b81c0d7286381c0d9283b81c0db281381c0de27e38c5e4ed1000000000000006fb685c6e07035c9cae0703589cae0703589cae07035c9c6e0703689c0de100007ab81c0dc27db81c0d727fb81c0d4281b81c0d1283381c0cd284381c0ca285b81c0c7286b81c0c4287b81c0c1288381c0be288b81c0bb289b81c0b828a381c0b528ab81c0b228ab81c0b028b381c0ad28b381c0aa28bb81c0a728bb81c0a528bb81c0a228bb81c0a028bb81c09d28b381c09b28b381c09928ab81c09728a381c095289381c094288b81c092288381c090287381c08f286b81c08e285b81c08c284b81c08b283b81c08a282b81c089281b81c088280381c08727f381c08627db81c08527c381c08427ab81c083278b81c082276b81c081274b81c080272381c08026b9fc5947e1639f4592a3519f49d8e07036996a4521f51eae070349987d37e381c0c8642bd5e7d481381c0c8642bd5e7d484381c0af579f4e1ae0702bd5e7d389381c0af579f8e2ce0702c1607f38db81c0b058200e3ee0702c56281391381c083293381c084295381c086296b81c088298381c089299b81c08b29b381c08d29cb81c08f29e381c09129f381c0932a0b81c0952a1b81c0972a3381c0992a4381c09b2a4b81c09e2a5b81c0a12a6381c0a52a6b81c0a82a7381c0ab2a7381c0ae2a7b81c0b12a7b81c0b42a7b81c0b72a7b81c0ba2a7b81c0be2a7b81c0c12a7381c0c42a7381c0c72a6b81c0ca2a6381c0ce2a5381c0d12a4b81c0d52a3b81c0d82a2b81c0dc2a1b88680ed19ebe86730319a42c657171071b81c0dc272b81c0d9273381c0d8274381c0d7274b81c0d6275381c0d5275b81c0d5275b81c0d5276381c0d4276b81c0d3277381c0d3277381c0d2277b81c0d1277b81c0d0278381c0d0278381c0cf278b81c0cf279381c0ce279b81c0ce27a381c0ce27bb81c0cd27cb81c0cc27eb81c0ca280381c0c8282b81c0c6285381c0c3287b81c0c128ab81c0bf28f381c0bc293381c0ba297381c0b929ab81c0b729d381c0b629fb81c0b52a1b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨144,160,280,304,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26944 :=
  Segment.checked (readColumns 256 0x80b81c086280b81c081281381c07d280b81c079280b81c075280381c07227fb81c06f27eb81c06d27db81c0a5529a8df2e070291486837b381c0a351994de6e07030582a2511911dce07030582a1509891d2e070361b0d46a341a0c060281406076b97c5ac9a4d1749ba5c174381c05c276b81c05b278b81c05a27ab81c05a27cb81c05a27eb81c059280b81c059282381c059284381c05a285b81c05a287381c05b288b81c05b28a381c05c28bb81c05d28d381c05e28eb81c05f290381c060291381c062292b81c063294381c065295381c067296b81c068297b81c06a298b81c06d299b81c06f29ab81c07129bb81c07429c381c07729d381c07a29e381c07d29f381c08029fb81c0842a0b81c0872a1381c08b2a2381c08f2a3381c0932a3b81c0972a4c5228e070270e95158ab81c0a03a5c562ae070294e99168b381c0aa3a645a2ce0702b8e99168b42210fb7db81c0b45a645a2d08843edf6e0702e5698fe7c381c0bf3a64e6732693401e0e0703156992693405d4e0703312972693409cce07034d2970370378a95021a4bfc68ef91a33b4688e11a1b81c0dc2a0b81c0d929fb81c0d629f381c0d429e381c0d229db81c0d029cb81c0ce29bb81c0cc29ab81c0cb29a381c0ca299381c0c9298381c0c8297381c0c7296381c0c6295381c0c6294381c0c6293381c0c6292381c0c6291381c0c628fb81c0c628eb81c0c728d381c0c828bb81c0c9289b81c0cb288381c0cc286b81c0ce284b81c0d0283381c0d3281381c0d527f381c0d827d381c0db27b381c0de2783884000000000000000000001d8e0703649e4e0703549eee0703449f4e0703349fae070328a00e07031ca04e070310a08e070304a0ce0702f8a10e0702eca14e0702e0a16e0702d4a18e0702c8a1ae0702bca1ce0702b0a1ce0702a4a1ee07029ca1ee070290a1ee070284a1ee07027ca1ce070274a1ce07026ca1ae070268a18e070260a16e070258a14e070250a10e07024ca0ee070244a0ae070240a08e07023ca04e070234a00e0702309fce07022c9f6e0702289f2e0702249ece0702209e6e07021c9e0e0702189d8e0702149d0e07020c9c6e0702089aa81164a0058c7f16428d467e276381c0da65291487e47ab81c0d3661f4df8e07031d8eae572552a89449f1a06e07031d8eae571f1212e0702b95c7c387381c0ae571f0e26e0702b95c7c38c381c0af579f4e38e0702bd5e7e390381c0b0581fce48e070200a50e070208a56e07020ca5ee070214a64e070218a6ae070220a70e070228a76e07022ca7ce070234a82e07023ca88e070244a8ce07024ca90e070254a96e07025ca9ae070268a9ce070274a9ee070280aa2e07028caa4e070298aa4e0702a4aa6e0702b0aa8e0702bcaa8e0702c8aa8e0702d4aaae0702e0aaae0702ecaa8e0702f8aa8e070308aa8e070314aa6e070320aa4e070330aa2e07033caa0e07034ca9ee07035ca9ae07036ca96e01a4ba868ef71a23fc6830519ec3066f1471b81c0db396c7dcae07035cdcee0703509d0e0703489d2e0703449d4e0703409d6e07033c9d8e07033c9dae07033c9dae0703409dce0703409dee0703449dee0703449e0e0703449e0e0703409e2e0703409e2e07033c9e2e07033c9e4e0703389e4e0703389e4e0703389e4e0703389e4e0703389e4e0703389e6e0703389eae0703389eee0703349f2e0703309f8e0703289fee070324a08e07031ca12e070314a28e07030ca550582b81c0c139a381c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨144,160,304,352,32768,43008⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27396 :=
  Segment.checked (readColumns 256 0x77381c0cf277381c0d0277381c0d0277381c0cf55a50ddee070339688c378381c0cc5da854287478381c0c8622914883478381c0c8642c1607f478381c0c763ab95c7c477b81c0c763ab55a79477381c0c6632ad5676476b81c0d369b158aaa551d15d4e07034da6c562aa55271573381c0db6a9bcdac6d16b285426b26e1a85cae0701a49d4e07019c9dae0701989e2e0701949e8e0701949eee0701909f6e0701909fce07018ca02e07018ca08e07018ca0ee07018ca16e07018ca1ce070190a22e070190a28e070194a2ee070198a34e070198a3ce07019ca42e0701a0a48e0701a8a4ee0701aca54e0701b0a5ce0701b8a62e0701c0a68e0701c8a6ce0701d0a70e0701dca74e0701e8a78e0701f0a7ce0701fca82e070208a86e070214a8ae070220a8ee07022ca92e070238a96e070244a9ae070254a9ee070264aa1188c381c09c3a946632e070284ea7198cb81c0a63a9c6632e0702a8ea91a8d381c0b03aa46a34fd7eb81c0b54aa46a34fd7eb81c0bb4aa46a34fd7eb81c0c14aa4de6f1a8d3f5faee77381c0c86aa48e46f374381c0d14aa49248f571381c0dd4aa3d86a6f21a93986a2e070374aa0e070360a9ee070350a9ae070344a98e070338a96e07032ca92e070320a90e070318a8ee070310a8ae070308a86e070300a84e0702f8a80e0702f4a7ce0702eca78e0702e8a74e0702e4a70e0702e0a6ce0702dca68e0702dca64e0702d8a60e0702d4a5ce0702d4a56e0702d4a50e0702d0a48e0702d4a42e0702d8a3ce0702dca34e0702e0a2ee0702e4a26e0702eca1ee0702f0a18e0702f8a10e070300a0ae07030ca02e0703189fce0703209f4e0703309eee07033c9e6e07034c9dee0703589d8e0703689cee07037880000000000000000000000001d0e0703409dee0703289e6e0703149eee0703009f4e0702f09fae0702e09fee0702d0a00e0702c0a02e0702b0a04e0702a4a04e07029ca06e070290a06e070288a06e07027ca04e070274a04e07026ca02e070260a00e0702589fee0702509fce0702489fae0702449f6e07023c9f2e0702349eee07022c9eae0702289e6e0702209e0e07021c9dae0702149d4e0702109cae0702089bc811689fc5987e1672994c7e276b81c0d968a9d4e7d47ab81c0d46a31d8eae572552a7c67e381c0c763ab95c954aa21107b681381c0c763ab95c7b484381c0ad569e8e1ae0702b55a7a389381c0ad569e8e2ee0702b55a7a38e381c0ae571ece40e0701eca4ae0701f0a52e0701f4a5ae0701f8a62e0701fca68e070200a6ee070208a74e07020ca7ae070214a80e07021ca86e070220a8ae070228a90e070230a94e070238a98e070240a9ee07024caa0e070258aa4e070260aa6e07026caa8e07027caaae070288aace070294aaee0702a0ab0e0702acab0e0702b8ab2e0702c4ab2e0702d4ab2e0702e0ab4e0702ecab2e0702f8ab2e070308ab2e070314ab2e070320ab0e070330aaee07033caace07034caaae07035caa8e070370aa6e31a93b86a0f51a73e46972391bedc8e07036529322913f1d0e07034d28cfe75b81c0cf3a1c05dce070330e810478381c0ca39ec1de4e070320e730b7a381c0c739a445eae070318e5b187b381c0c537b381c0c527b381c0c527b381c0c527b381c0c627b381c0c627b381c0c727b381c0c927b381c0ca27bb81c0ca27bb81c0cb27bb81c0cb27bb81c0ca27bb81c0ca27bb81c0ca27bb81c0c927bb81c0c927b381c0ca27b381c0ca27ab81c0cb27ab81c0cc27a381c0cc27a381c0cd279b81c0ce279b81c0cf279381c0d0278b81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨144,160,304,352,43008,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26658 :=
  Segment.checked (readColumns 256 0x79381c0cb278b81c0cc278381c0cd278381c0cd52a24de0e0703355a83378b81c0cd599f8de2e07033572aa55269347a578b81c0cd5f2b1589a4d1d95e0e07033584af57a6d3673578381c0ce632f178b158a6d3670677381c0d064af97cb359a71386e676b81c0d4663198cc0602d1689c4e1addd4e0703619c69373b81c0dc6819cda49c4e1949a66416c9885c8e0701849d0e0701809d8e07017c9e0e0701789e6e0701749ece0701749f2e0701709fae070170a00e070170a06e070170a0ce070170a12e070170a18e070174a1ee070174a24e070178a2ae07017ca30e070180a36e070184a3ce070188a42e07018ca48e070194a4ee070198a54e0701a0a5ae0701a8a60e0701b4a64e0701bca68e0701c8a6ce0701d0a72e0701dca76e0701e8a7ae0701f4a7ee070200a82e07020ca88e07021ca8ce070228a90e070238a95158ab81c0913a645a2ce070254e9d178bb81c0993a7c5e2ee070278e9f178bb81c0a33a846230e0702a0ea1188c3f1f8e0702b52a3349a46230fc7e381c0b35a8cd269188c3f1f8e0702e56a3349a46230fc7e3e1f0f57abb9dce0702fe2a326933f1dce07031d2a328943fdd0e07033d2a2ff71381c0dd3a8bf46a0f81a7bbc69ce51a6b81c0de2a6381c0da2a5b81c0d62a5381c0d32a4b81c0d12a3b81c0ce2a3381c0cc2a2b81c0ca2a1b81c0c82a1381c0c62a0381c0c529fb81c0c329eb81c0c229db81c0c129cb81c0c029c381c0bf29b381c0be29a381c0bd299381c0bd297b81c0bc296b81c0bc295b81c0bc294381c0bc292b81c0bc290b81c0bd28f381c0be28db81c0bf28bb81c0c028a381c0c2288381c0c3286b81c0c5285381c0c7283381c0c9281b81c0cc27fb81c0ce27e381c0d127c381c0d327ab81c0d6278b81c0d9276b81c0dc274b8040000000000000000000000000001cae0703349d6e0703189dee0703049e4e0702f09e8e0702e09ece0702d09eee0702c49f0e0702b89f2e0702ac9f4e0702a49f4e0702989f4e0702909f4e0702849f2e07027c9f2e0702749f0e07026c9eee0702649ece07025c9eae0702589e6e0702509e2e0702489dee0702449dae07023c9d4e0702389cee0702309c6e07022c9bc8a169a2059487162a1858885177381c0da63a994c8447bb81c0d365a9d4e8347f381c0c964ac9649b4da0d608e07032592b158a09214e07032592b158a05220e0702c5628138ab81c0b058200e34e0702c1608038fb81c0b058200e48e0702c16080394381c081296381c082298b81c08329ab81c08429c381c08529db81c08629f381c0882a0b81c0892a2381c08b2a3b81c08d2a5381c08e2a6381c0902a7b81c0922a8b81c0942a9b81c0972aab81c0992ab381c09c2ac381c09f2acb81c0a22ad381c0a52adb81c0a82ae381c0ac2aeb81c0af2aeb81c0b22af381c0b52af381c0b82af381c0bb2af381c0be2af381c0c22af381c0c52af381c0c82aeb81c0cc2aeb81c0cf2ae381c0d32adb81c0d72ad381c0db2acb846aeea1ab3cc6a8fa1a940069f0572b81c0d83a64aa550874381c0d24a4caa550b75b81c0ce4a2ca6530e76b81c0cb4a0c49e0e070324e7b1779381c0c739bc75e6e070314deae0703109ece07030c9eee07030c9f0e07030c9f0e07030c9f2e07030c9f4e07030c9f4e0703109f6e0703109f6e0703149f8e0703149f8e07034da6c537e381c0c627e381c0c527e381c0c527e381c0c427e381c0c427e381c0c427e381c0c427db81c0c527d381c0c627d381c0c727cb81c0c727c381c0c927c381c0ca27bb81c0cb27b381c0cc27ab81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨144,160,256,280,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27955 :=
  Segment.checked (readColumns 256 0x218e0701a0a18e070194a16e070188a14e070180a12e070174a0ee07016ca0ce070164a06e0702713857380b81c09b4d954dfce070269345337d381c0994c944dece0702f178984c1411e2e0703399cbc5e25d2e73399399d6e07035daed369b399cbc5e25d2e4d76b1305aa904812c9ba4a173b81c04a276b81c049279381c04927b381c04927d381c04927f381c049281381c049283381c04a284b81c04a286b81c04b288381c04b289b81c04c28b381c04d28cb81c04e28e381c05028fb81c051291381c052292381c054293b81c056294b81c058296381c059297381c05c298381c05e299381c06029a381c06329ab81c06629b381c06929bb81c06c29c381c06f29d381c07329db81c07629e381c07a29eb81c07e29fb81c0822a0381c0862a144622e07022ce871188b81c08f3a1c4622e070250e871188b81c0993a1c4622e070274e871188b81c0a33a1cda6d2a954462304823e1f0e0702a1e87269342602e0702b52872894435f4e0702cd2872a95445eae0702e52871378b81c0c03a1c49dae07031ce871074b81c0cf3a1c35c4e070370e85091a1410680fe19fbe067af119e3ac674e719cb9066ee119b380668e070378a64e070374a60e070370a5ce07036ca5ae07036ca56e070368a50e070368a4ce070368a48e070368a44e07036ca3ee07036ca3ae070370a34e070374a2ee070378a28e0188b88618e5183ba4602ee10000000000000006fb505c4e0703489c8e0703489c8e07034c9c8e0703549c6e0703609c0dd10000077b81c0dd27a381c0d827c381c0d527e381c0d127f381c0ce280b81c0cb281b81c0c8282b81c0c5283b81c0c2284381c0bf284b81c0bc285381c0b9286381c0b6286381c0b3286b81c0b0287381c0ad287381c0ab287b81c0a8287b81c0a5287b81c0a3287b81c0a0287b81c09e287381c09c286b81c09a286381c098285b81c096285381c095284b81c093283b81c091283381c090282381c08f281b81c08d280b81c08c27fb81c08b27e381c08a27d381c08927bb81c08827ab81c087279381c087277b81c086275b81c085274381c085271b81c08426e20c5a283163a08586821602085e0e070365808237d381c0d361a8d4683480b81c0ca642994c83484381c0c964ac9649b4da1161ce07032592b25926d368458a381c0b359a14e32e0702cd668538f381c0b359a18e44e0702cd6686393b81c0b45a21ce56e0702d16888397381c0b55aa28e64e07022ca6ce070234a72e07023ca78e070244a7ee070248a84e070250a8ae070258a90e070260a94e070268a9ae07026ca9ee070274aa2e070280aa6e070288aaae070294aace0702a0aaee0702acab0e0702b8ab2e0702c4ab2e0702d0ab4e0702e0ab4e0702ecab4e0702f8ab4e070304ab4e070310ab4e07031cab2e070328ab2e070338ab0e070344aaee070354aace070364aa8e070374aa6e11a8b9c69eee1a63d8694fe1a3c146870c19ec5c6612772b81c0d8374b81c0d4275b81c0d1277381c0cf278381c0ce278b81c0cd279b81c0cc27a381c0d66b32cdece070355aaca37bb81c0d56ab3d9ec947c381c0c827cb81c0c727d381c0c627db81c0c427e381c0c327f3bddee070308dfeef77b81c0c1380b81c0bf281381c0bf282381c0be283381c0be284381c0be285b81c0bd287381c0bd289b81c0bc28db81c0bb293381c0ba299381c0b929d381c0b82a0381c0b72a2b81c0b62a5381c0b52a7381c0b42a8b81c0b42aab81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨144,160,280,304,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 28174 :=
  Segment.checked (readColumns 256 0x206e0702a15070381b81c0a7539b4e06e0702954a6a381b81c0a45219ce06e0702894464381381c0a150984e00e070281405f37fb81c09e4f170dfae0702753a5a37db81c0be5f271385847c381c0be5f271385747a381c0be5f26d3655478381c0cf67af57a9a4d14d5d4e070365a85236a1445a84f16d93c5cce0701389d8e0701349e0e0701349e8e0701309f0e0701309f8e070130a00e070130a06e070130a0ee070134a14e070134a1ae070138a20e070138a28e07013ca2ee070140a32e070144a38e07014ca3ee070150a44e070154a48e07015ca4ee070164a52e07016ca58e070174a5ce07017ca62e070184a66e07018ca68e070198a6ce0701a4a70e0701b0a72e0701bca76e0701c8a7ae0701d4a7ce0701e4a80e0701f4a82e070204a86e070214a8b1289381c0893a344e26e070234e8f1389b81c0923a445228e07025ce91148a381c09c3a445228e070284e933b9dcba5d148a3e9f4e070299a932e97452290783be9f4e0702b1a932793c19fce0702c52932994c25eee0702e12930d79381c0be3a5435dae070318e950c74b81c0cf3a5425c4e070370e93051a4c00690fa1a3bc868aea1a2394686e01a1381c0de2a0381c0db29fb81c0d929f381c0d729e381c0d529db81c0d429cb81c0d229bb81c0d129b381c0d029a381c0cf299381c0cf298381c0ce297b81c0ce296b81c0cd295381c0cd294381c0cd293381c0ce292381c0ce290b81c0cf28f381c0cf28db81c0d128c381c0d228ab81c0d3288b81c0d5287381c0d7285b81c0d9283b81c0db281b81c0dd27fb805f6e217b39840000000001c4e0703789c4e070378800000000001cce0703709d8e0703549e0e0703449e8e0703349eee0703249f2e0703189f6e07030c9fae0702fc9fee0702f0a02e0702e4a04e0702d8a06e0702cca08e0702c0a0ae0702b4a0ce0702a8a0ce0702a0a0ce070294a0ce07028ca0ce070284a0ae07027ca0ae070274a08e07026ca06e070264a04e07025ca02e070258a00e0702509fee0702489fae0702449f6e0702409f2e07023c9eee0702389eae0702349e4e0702309e0e07022c9dae0702289d4e0702249cce0702209c4e07021c9b686167a1458e8516121057e83178381c0d95fa0cdf4e07034d86a351a0d204e07032992c763b158ac160ae170a65320e212e07032592b25926d3683587b81c0c964ac5629a4d20962ae0702c9648338d381c0b25920ce3ee0702c96483392381c0b259210e50e0702cd6685396381c0b359a18e60e0702d1688739a381c08829bb81c08a29db81c08b29f381c08d2a0b81c08f2a2381c0902a3b81c0922a5381c0942a6b81c0952a7b81c0972a9381c0992aa381c09b2ab381c09e2ac381c0a02acb81c0a32ad381c0a62adb81c0a92ae381c0ac2aeb81c0af2af381c0b22af381c0b52afb81c0b82afb81c0bb2afb81c0bf2afb81c0c22afb81c0c52afb81c0c82af381c0cc2aeb81c0cf2aeb81c0d32ae381c0d72adb81c0db2acb806b0e51ab3b46a8f51a93f46a1031a6c2c6931273381c0d83a2469d2e070348e7b2376381c0cf377381c0cc278381c0ca279381c0c827a381c0c727ab81c0c627bb81c0c627c381c0c527cb81c0c527d381c0c427db81c0c427e381c0d269310dfae070349a4c337f381c0c327fb81c0c2280381c0c1280381c0c0280381c0bf280b81c0bf280b81c0bf280b81c0be281381c0be281b81c0bf282381c0c0283381c0c0283b81c0c1284b81c0c1286381c0c0289381c0c029dc361ae0702fce851188b81c0be3a3c4e26e0702f8e99168b381c0bd3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨144,152,256,304,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26578 :=
  Segment.checked (readColumns 256 0x83381c0a351994e0ce0702854262382b81c0a05017ce0ae0702793c5c382381c09d4e964e06e0702713857381381c09b4d954e00e070269345337f381c0994c944df8e0702f178984c13d1f2e0702f178974b9351eae0702ed76964b1311e2e0703399cbb5da592c4b575b81c0d86a23d1e4946a2391c4826d11c5cae0701189d4e0701189dee0701149e6e0701149eee0701149f6e0701109fce070110a04e070114a0ae070114a10e070114a18e070118a1ee070118a24e07011ca2ae070120a30e070124a34e07012ca3ae070130a40e070134a44e07013ca4ae070144a4ee07014ca54e070154a58e07015ca5ce070164a60e07016ca64e070178a68e070184a6ae070190a6ce07019ca6ee0701aca70e0701b8a72e0701c8a74e0701d8a78e0701e8a7b0e87381c07e39f43e1ee07020ce7d0f87b81c08739f43e1ee070230e7b0e87381c09139ecde6f3198c964b0e87381c09669e4c2612592c66331389c3a1ce07026de772994c620ee0702812751f80b81c0a639d48dfae0702ace77237cb81c0b139dc89eae0702e0e791f79381c0be39ec71dce070314e7d1775381c0ce39fc41c6e070370e7f0919f41067afe19e3e0674f319cbbc670ec19b3a466ae719a398664e419838c65ee2196b88656e1194b8464ee1192b84646e1190b8863ce218e38c632e518b398626e81883a8616ec1833c05faf610000000000000000071381c0de271b81c0dd272381c0db271b81c0db271381c0dd2000000000072381c0dd275381c0d6277381c0d2278b81c0ce279b81c0cb27ab81c0c827bb81c0c527cb81c0c227d381c0bf27db81c0bc27e381c0b927eb81c0b627f381c0b327fb81c0b027fb81c0ad280381c0ab280381c0a827fb81c0a627fb81c0a427fb81c0a227f381c0a027eb81c09e27eb81c09d27e381c09b27db81c09927d381c09827c381c09627bb81c09527ab81c09427a381c093279381c092278381c091276b81c090275b81c08f274381c08e273381c08d271381c08d26fa305b28b167a2c58c8a1602285dce070365788937cb81c0d45ca24e04e07033d728a384b81c0c85fa954a8a487b81c0cb65ad96ca150a2d62ae0702d96ca150a31234e0702d96ca150a5d2e8c58fb81c0b65b28542974ba31648e0702d96ca150a5d2e924923d1e8c794381c0b75ba34e5ae0702dd6e8d398b81c0b75ba38e68e0702dd6e8e39c381c0b85c240e78e070244a7ee07024ca84e070250a8ae070258a90e070260a96e070264a9ce07026caa0e070274aa6e07027caaae070284aaee07028cab2e070298ab4e0702a4ab8e0702b0abae0702c0abce0702ccabce0702d8abee0702e4abee0702f0ac0e0702fcac0e070308ac0e070314ac0e070320abee07032cabee070338abce070348abae070354ab8e070364ab6e070374ab2e11ac3986aceb1aa3c86a2f91a7400697071a3c406811d72b81c0d8375381c0d3276b81c0d0277b81c0cd279381c0cb27a381c0ca27b381c0c827bb81c0c727cb81c0d369b18df4e07034da6c637e381c0d369b14dfae0703109fce070345a2ca653091fee070304a00e070300a02e0702fca04e0702f4a06e0702f0a08e0702eca08e0702e8a0ae0702e8a0cf379b81c0b9383bcde6e0702e4e10e0702e4a14e0702e4a18e0702e8a1ae0702eca1ee0702eca24e0702eca2ce0702f0a7b2592c3a1ce0702f128b1289381c0bb3a5c562ae0702ecea1188c381c0bb3aa46a34e0702eceb11c8e381c0ba3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨152,160,256,304,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26621 :=
  Segment.checked (readColumns 256 0x82381c0a5529a8e08e0702914867382381c0a25118ce08e0702814060382381c09f4f978e06e0702793c5b381381c09c4e160e02e07026d365637fb81c09a4d150dfae0702f57a994c9491f6e0702f178984c1411f0e0702f178984c13d1e8e0703399cbc5e25d2e4d577b81c0ce672ed76964b1315d2e070369a68f479291a64916e1205cae07011c9d4e07011c9dee0701189e6e0701189eee0701149f4e0701149fce070114a02e070114a0ae070118a10e070118a16e07011ca1ce07011ca22e070120a28e070124a2ee070128a34e07012ca3ae070134a3ee070138a44e070140a4ae070144a4ee07014ca52e070154a58e07015ca5ce070168a60e070170a64e07017ca66e070184a6ae070190a6ce07019ca6ee0701aca70e0701bca74e0701c8a76e0701d8a78e0701eca7b0e87381c07f39f43e1ee07020ce7d0f87b81c08839f43e1ee070234e7d0f87b81c09139ec3a1ce070258e7b3198c964b0e87381c09c59e4a6531683b81c0a149e47602e070298e79217e381c0ac39e485f0e0702c8e79207ab81c0b839ec75e2e0702fce7d1a77381c0c739fc55d2e070340e7f0e19fc1c67d0119ebec678f519dbc0672ec19c3a866ee719ab94668e4199b88662e1197b8065ce0196380654e019438064ce0192380644e018fb8063ae018d384630e218ab90624e6186ba0612ea1823b85f8f31000000000000000071381c0de271b81c0de271b81c0dd271b81c0dc200000000000072381c0da274b81c0d4276b81c0d0278381c0cc279381c0c927a381c0c527b381c0c227bb81c0bf27cb81c0bc27d381c0b927db81c0b627e381c0b327e381c0b127eb81c0ae27eb81c0ab27eb81c0a927eb81c0a727eb81c0a427eb81c0a227e381c0a027e381c09f27db81c09d27d381c09b27cb81c09927c381c09827bb81c09627ab81c09527a381c094279381c093278381c092277381c091276381c090275381c08f273b81c08e272381c08d2702305ba8c16b22c5988b16222857e89178b81c0d85d224df6e07034d7089381b81c0ce5c224e14e07031d7ea452225222e07032d96b55aa81408a58b381c0b65b285428b48e381c0b65b28542964b22d642e0702d96ca150a592c8b592b81c0b65b28542964b245228e4722de54e0702d96c8c397381c0b65b230e64e0702dd6e8d39b381c0b75ba34e72e0702e1708f39eb81c0902a0381c0922a1b81c0932a3b81c0952a5381c0972a6381c0982a7b81c09a2a9381c09c2aa381c09e2ab381c0a02acb81c0a22ad381c0a52ae381c0a82aeb81c0ac2af381c0af2afb81c0b22b0381c0b52b0b81c0b82b0b81c0bb2b0b81c0be2b0b81c0c12b1381c0c42b0b81c0c72b0b81c0ca2b0b81c0cd2b0381c0d02afb81c0d42af381c0d72aeb81c0db2ae3806b4e41ac3a46acf01aa3dc6a4fe1a7c146970e1a2c69cce07035ce772975381c0d2376b81c0cf278381c0cc279381c0cb27a381c0c927b381c0c827c381c0c727cb81c0c627db81c0d369b14df8e070349a4c437eb81c0d26930cdfee070345a2ca65309200e070304a02e070300a04e0702fca04e0702f4a06e0702f0a08e0702eca0ae0702e8a0ae0702e8a0cfc7e3cde6e0702e520ef379b81c0b9383bcde6e0702e4e12e0702e4a14e0702e8a16e0702eca18e0702eca1ce0702f0a20e0702f0a26e0702f0a83289444220e0702f1291148a381c0bc3a6c5a2ce0702f0ea5198cb81c0bc3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨144,160,304,328,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28165 :=
  Segment.checked (readColumns 256 0x1f4e0702f94a7d37db81c0bc571e0df6e0703158ab85c2a9547357db81c0c4622a1507047db81c0c361a994c6c47db81c0c361a954a6947d381c0c26128d466647cb81c0c160a89446447c381c0c160a85426147b381c0c060281405f47a381c0c06027d3e5d478b81c0d0682fd7e9e4f16d5dce070351a0cd66b2592c2612cd66954a9661d2e07036da25836925128562691545b254172381c053275381c052277381c051279381c05127b381c05027cb81c05027eb81c050280381c050282381c050283b81c050285381c051286b81c051288381c052289b81c05328b381c05428cb81c05528e381c05628f381c058290b81c059292381c05b293381c05c294b81c05e295b81c060297381c062298381c065299381c06729a381c06a29b381c06d29bb81c07029cb81c07329db81c07629eb81c07929fb81c07d2a1381c0802a2381c0842a344e26e070220e91148a381c08c3a4c5228e070244e95158ab81c0953a5c562ae070268e97158ab81c09f3a64fa7d3198c5a2ce0702956993198c5a2cfb7db81c0aa5a6cc663168b422110180bedf6e0702c1e9b2994c15f0e0702d929d2b95c21e4e0702f529d0a77381c0c53a7425d2e070338e9d0771381c0dc3a740c69cfe1a6bdc698ee1a5b98694e01a4b81c0dd2a4381c0da2a3b81c0d72a3381c0d42a2b81c0d22a1b81c0d02a1381c0ce2a0b81c0cc29fb81c0cb29f381c0c929e381c0c829db81c0c729cb81c0c629bb81c0c529ab81c0c429a381c0c3299381c0c3298381c0c2297381c0c2295b81c0c2294b81c0c2293381c0c3291b81c0c3290381c0c428eb81c0c528d381c0c628bb81c0c728a381c0c8288b81c0ca287381c0cb285b81c0cd283b81c0cf282381c0d1280b81c0d327f381c0d527d381c0d727bb81c0d9279b81c0db277b81c0de275380401c4e0703789c4e0703788000000000000000001bada173b81c0cf275b81c0ca277b81c0c5279381c0c127a381c0bd27b381c0ba27c381c0b627d381c0b327db81c0b027db81c0ad27e381c0aa27e381c0a827e381c0a627e381c0a327e381c0a127db81c09f27db81c09d27d381c09b27cb81c09a27c381c09827b381c09727ab81c095279b81c094278b81c093277b81c091276b81c090275381c08f273b81c08e272381c08d26fa305b08b166a2858a8916022057c87177b81c0d95ea1cdf2e07035180a351a19202e0703358ca653219210e07032994b359a713885587381c0ca652cd669c4e215628e0702c9649b4da41208458cb81c0b259210e3ee0702c96484392381c0b25920ce50e0702c96484396b81c0b259210e62e0702cd668539ab81c08629cb81c08829e381c0892a0381c08b2a1b81c08c2a3381c08e2a4b81c08f2a6381c0912a7b81c0922a8b81c0942aa381c0962ab381c0982ac381c09a2ad381c09d2adb81c09f2aeb81c0a22af381c0a52afb81c0a82b0381c0ab2b0b81c0ae2b1381c0b12b1381c0b42b1b81c0b72b1b81c0ba2b1b81c0bd2b1b81c0c12b1b81c0c42b1b81c0c72b1b81c0cb2b1381c0ce2b1381c0d22b0b81c0d62b0381c0db2afb806bce61ae3bc6b6f81acbf86af051aa429cce07035cea31074b81c0d13a7451d8e070330e951977b81c0c93a2c7de2e070318e7d2679b81c0c337ab81c0c227b381c0c027c381c0bf27cb81c0be27db81c0be27e381c0bd27eb81c0bd27f381c0bd27fb81c0be27fb81c0be280381c0be280b81c0bf280b81c0bf280b81c0d0682fce02e070341a0c8642fd202e0702fca02e0702fca02e0702fca02e0702fca02e0702fca00e070300a00e0703049fee0703089fee07030c9fee0703109fee0703149fee070318a00e070318a792480b81c0c63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨144,160,328,352,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27830 :=
  Segment.checked (readColumns 256 0x7b381c0c827ab81c0c927a381c0ca4d214de8e070329447d37a381c0cb549e0de6e07032d5c74379b81c0cc599c0de6e070335706d379381c0ce5e1a8de2e0703418068378381c0d261994ddce0703558e63375b81c0d865184dcee070371985f367a592c5d26816c5ae5a171381c059273b81c058275b81c057277b81c056279b81c05527b381c05527cb81c05527eb81c054280381c054281b81c054283381c055284b81c055286381c056287b81c056288b81c05728a381c05828bb81c05928d381c05a28e381c05c28fb81c05d291381c05f292b81c060293b81c062295381c064296381c067297381c069298381c06c299381c06f29a381c07229b381c07529c381c07829db81c07b29eb81c07e29fb81c0822a1381c0852a244a24e070224e8d1389b81c08d3a445228e070244e95158ab81c0963a5c562ae070268e99168b381c09f3a74ca65178bb81c0a44a7cce67178bbedf6e0702a569f3399c5e2efb7db81c0af5a84a653027d381c0b64a84aa550579b81c0bd4a8c21dce070310ea30774b81c0ce3a8c15c4e070370ea3021a8bf06a2f51a83ac69ee31a7381c0de2a7381c0da2a6b81c0d72a6381c0d42a5b81c0d12a5381c0ce2a4b81c0cc2a3b81c0ca2a3381c0c82a2b81c0c62a2381c0c42a1381c0c22a0b81c0c129fb81c0bf29f381c0be29e381c0bd29d381c0bc29c381c0bb29bb81c0ba29ab81c0b9299381c0b9298381c0b8296b81c0b8295b81c0b8294381c0b9292b81c0b9291381c0ba28fb81c0ba28e381c0bb28cb81c0bc28b381c0bd289b81c0be288381c0bf286b81c0c1285381c0c2283381c0c4281b81c0c6280381c0c827e381c0ca27cb81c0cb27ab81c0d86c33cde4e0703589dce0703689d4e0703749cce0703789c4e010000000000000000000000000703285cce07030c9d2e0702f89d6e0702e89dae0702dc9dce0702d09e0e0702c49e0e0702b89e2e0702ac9e2e0702a49e2e0702989e2e0702909e0e0702889dee0702809dce07027c9dae0702749d8e07026c9d4e0702689d0e0702649cce07025c9c6e0702589c09416da4c5a692164a405848f15ea385768d177b81c0d95ca30df0e07035178a452231200e07033982a65322d20ee07032d96c66330180b55aa81408a786b81c0cb65ad56a9f4fa512889689b81c0b45a220e30e0702d1688738f381c0b359a18e44e0702cd6686393b81c0b359a18e58e0702cd6686398381c0b359a18e68e07021ca70e070220a78e070224a80e070228a88e07022ca8ee070230a94e070234a9ae07023caa0e070240aa4e070248aaae070250aaee070258ab4e070260ab6e070268abae070270abee07027cac0e070288ac2e070294ac6e0702a0ac8e0702acac8e0702b8acae0702c4acce0702d0acce0702dcacee0702e8acee0702f4acee070304acee070310acee070320acee07032cacee07033cacce07034cacae07035cacae070370ac8e21b1bac6c2f41b03ec6bd011ae415cce070358eb50975381c0cf3abc31dae070328eab3198c39e0e0703192a53198c45e6e07030929d3198c51ece0702fd2973198c5df0e0702f128f3c9e4c6631c7d381c0ba5a1485f8e0702e0e77287eb81c0b737fb81c0b6280381c0b5280b81c0b4280b81c0b3281381c0b3281381c0b4281381c0b4281b81c0b4281381c0b6281381c0b7281381c0b9281381c0ba281381c0bc281381c0bd280b81c0be280b81c0bf280381c0c027fb81c0c027f381c0c127f381c0c227eb81c0c327e381c0c527db81c0c627d381c0c727cb81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨144,152,304,352,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26771 :=
  Segment.checked (readColumns 256 0x7d381c0c24a9f8df2e07030d3a7737c381c0c3521c4df0e070311526d37bb81c0c557a351a6a47bb81c0c55a285428d469995ece07031970a351a391c6357ab81c0c85e2c562a65323d1e6167ab81c0c9602d168a85423d1e5e679b81c0cc61970de4e07033d8c5a378381c0d364960ddae07035d9691489591d0e07036d9a91489511a05316b9445c050173381c04f275381c04e277381c04d278b81c04d27ab81c04c27c381c04c27db81c04c27f381c04c280b81c04c282381c04c283b81c04d285381c04d286b81c04e287b81c04f289381c05028ab81c05128bb81c05228d381c05328eb81c05528fb81c056291381c058292b81c05a293b81c05c295381c05e296381c061297381c064298381c066298b81c069299b81c06c29ab81c07029bb81c07329d381c07629e381c07a29fc3e1ee0701f4e831088381c0813a1c4622e070214e891289381c0893a2c4a24e070234e8d1389b81c0923a3cb65b1389b81c0974a44ba5d148a381c09d4a44ba5d148a41e0efa7d381c0a26a4cb2591080b81c0a84a5451f8e0702b8e95157bb81c0b53a5c51e6e0702f0e971177b81c0c43a6435d4e070334e990871b81c0db3a6408696fb1a5bcc694ec1a4b98692e21a438068ee070374a8ce070368a8ae070360a88e070358a86e070350a84e070348a80e070344a7ee07033ca7ce070338a78e070334a76e070330a72e07032ca6ee070328a6ce070324a68e070324a64e070320a60e070320a5ce070320a58e07031ca52e07031ca4ce070320a46e070320a40e070324a3ce070324a36e070328a2ee07032ca28e070330a22e070334a1ce070338a16e070340a10e070344a08e07034ca02e0703509fce0703589f4e0703609eee0703689e6e0703709dee0703789d2e0171381c0dd271b81c0dd271b81c0dd271b81c0dd271381c0de20000000000000000000000000006db2c5c0c4171b81c0bf272b81c0bb273381c0b7274381c0b4274b81c0b1274b81c0ae274b81c0ac274b81c0a9274b81c0a7274b81c0a5274381c0a3273b81c0a2273381c0a0272b81c09e271b81c09d2702705be9a16e2645b098168a5c59296160a5057694177381c0d95aa50df0e0703516494380381c0d058a4ce0ee07032d6a92387381c0cd66b0d86b95ca954a9168a381c0b85c291489048d381c0b75ba8d46994ca3963ee0702dd6ea251261308d592381c0b65b230e52e0702d96c8b397381c0b55aa28e66e0702d56a8a39bb81c0b55aa28e76e0702d56a8a39fb81c08b2a1381c08d2a3381c08e2a4b81c08f2a6381c0912a7b81c0922a9381c0942aa381c0962abb81c0972acb81c0992ae381c09b2af381c09e2afb81c0a12b0b81c0a32b1381c0a62b2381c0a92b2b81c0ac2b3381c0af2b3b81c0b22b3b81c0b52b4381c0b82b4381c0bb2b4b81c0be2b4b81c0c12b4b81c0c42b4b81c0c82b4381c0cb2b4381c0ce2b3b81c0d22b3b81c0d62b3381c0da2b2b81c0de2b1b8c6c4e91b03c46bef91aec046b50973381c0d73abc45d4e070340ea71777381c0cb3a7c75e0e07031ce952479b81c0c43a1cb5eae070308deee0703009f2e0702f89f6e0702f49fae0702f09fce0702eca00e0702e8a02e0702e8a04e0702e8a06e0702e8a08e0702e8a08e0702e8a0ae0702e8a0ce0702e8a0ce0703359aba383381c0cd66ae8e0ce0703359aba383b81c0ba283b81c0ba283b81c0b9283b81c0b9283381c0ba282b81c0bb282b81c0bc282381c0bd281b81c0be281381c0bf281381c0c1280b81c0c2280381c0c327fb81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨152,160,304,352,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 26632 :=
  Segment.checked (readColumns 256 0x7db81c0c227d381c0c327cb81c0c44c1ecdf0e0703153e7537bb81c0c6529c0dece07031d566c37b381c0c8581a4deae070325686637ab81c0cb5c18cde8e0703357860379381c0cf60178de2e070345865c377b81c0d463168dd8e0703619258373b81c0db65a4522564679505b0531701485cce0701409d4e0701409dce07013c9e2e0701389e8e0701389eee0701349f4e0701349fce070134a00e070134a06e070134a0ce070138a12e070138a18e07013ca1ce070140a22e070144a28e070148a2ee07014ca32e070150a38e070158a3ee07015ca42e070164a48e07016ca4ee070174a52e07017ca56e070188a5ae070190a5ee07019ca60e0701a8a64e0701b4a68e0701c4a6ee0701d0a72e0701dca78e0701eca7d0f87b81c07e3a044220e070208e851188b81c0863a1c4622e070228e891289381c08f3a34e6732c9644e26e07024d68f2d96c4e26e0702612912e9745228e0702752912e97452290783be9f4e07028da932c9644200e0702a5293147db81c0af3a5451ece0702d8e971379381c0bd3a5c41dce070314e970c74b81c0cf3a6418697001a5be4694f11a53a8692e51a4384690e070378a8ee070370a8ce070364a8ae07035ca88e070354a86e07034ca82e070344a80e070340a7ee070338a7ae070334a78e070330a74e07032ca72e070328a6ee070324a6ae070320a68e07031ca64e07031ca60e070318a5ce070318a58e070318a52e070318a4ce070318a46e070318a40e07031ca3ae07031ca36e070320a30e070324a28e070328a22e07032ca1ce070330a16e070334a10e07033ca0ae070340a04e0703489fce0703509f6e0703549f0e07035c9e8e0703649e0e0703709d8e0703789cee0703789c4e0703749c6e0703749c6e070374800000000000000000000000000001aecb16eb0c5c0be171b81c0ba272381c0b6272b81c0b3273381c0b0273b81c0ad273b81c0ab273b81c0a9273381c0a7273381c0a5272b81c0a3272381c0a1271b81c0a02702785be9d16ea6c5b29a16aa6459c98162a5857e9515c2545e0e070361649537d381c0d457a54e02e07033d5e95384381c0ca59250e1ee0703359ac361b0580be5f2e572a65324a22ae0702e572a552a45236e0702e170a452269348f590381c0b75ba8944984c24d268d692b81c0b65b230e54e0702d96c8b397b81c0b55aa28e66e0702d56a8a39c381c0b55aa28e78e0702d56a8a3a0381c08b2a2381c08c2a3b81c08d2a5381c08f2a6b81c0902a8381c0922a9b81c0932ab381c0952ac381c0972adb81c0992aeb81c09b2afb81c09d2b0b81c0a02b1381c0a32b2381c0a62b2b81c0a82b3381c0ab2b3b81c0ae2b4381c0b12b4b81c0b42b4b81c0b72b5381c0ba2b5381c0bd2b5381c0c12b5381c0c42b5381c0c72b5381c0ca2b4b81c0ce2b4b81c0d12b4381c0d52b3b81c0d92b3381c0dd2b2b886c8e81b13c46c2f91afc046b90973b81c0d53acc41d6e07033cead1577381c0ca3a9c6de2e070318e9d217a381c0c33a4c9dece070304e81307c381c0bf37d381c0bd27e381c0bc27eb81c0bb27fb81c0ba280381c0b9280b81c0b9281381c0b9281b81c0b9282381c0b9282b81c0b9282b81c0b9283381c0b9283381c0b9283b81c0cd66ae8e0ee0703359aba383b81c0ba283b81c0ba283b81c0b9283b81c0b9283381c0ba282b81c0bb282b81c0bc282381c0bd281b81c0be281381c0bf280b81c0c0280381c0c227fb81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨144,160,256,352,32768,73728⟩ := (cutF 53248 (cutB 304 (cutB 280 b0_ok b1_ok) (cutF 43008 b2_ok b3_ok)) (cutB 304 (cutF 63488 (cutB 280 b4_ok b5_ok) (cutA 152 b6_ok b7_ok)) (cutF 63488 (cutB 328 b8_ok b9_ok) (cutA 152 b10_ok b11_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
