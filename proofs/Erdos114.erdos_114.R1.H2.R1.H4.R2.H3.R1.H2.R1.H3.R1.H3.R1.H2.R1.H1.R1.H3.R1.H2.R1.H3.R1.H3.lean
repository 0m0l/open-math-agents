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
def b0 : Box := ⟨144,160,352,392,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26258 :=
  Segment.checked (readColumns 256 0x1dce07034c9dae07034c9d8e0703509d6e0703549d4e0703549d4e0703589d2e07035c9d0e0703609cee0703609cce0703649cae0703689cae07036d6492372381c0dc5da2cdc6e0703798286363a954a822659f85a47c16e1e45c6e0701dc9cee0701d49d4e0701cc9dae0701c89dee0701c09e4e0701bc9eae0701b89f0e0701b89f6e0701b49fae0701b4a00e0701b4a06e0701b4a0ce0701b4a12e0701b4a18e0701b8a1ce0701b8a22e0701bca28e0701c0a2ee0701c0a34e0701c8a3ce0701cca42e0701d0a48e0701d8a4ee0701e0a54e0701e8a58e0701f4a5ce0701fca60e070208a66e070214a6ae07021ca70e070228a74e070234a7ae070240a80e07024ca84e07025ca8ae070268a8f1389b81c09d3a54562ae070284e99168b381c0a53a6c5a2ce0702a4e9f178bb81c0ad3a846230e0702c8ea3188c3f1f8e0702dd2a5198cbf1f8e0702f12a7198cbf1f8ee77381c0c25aa49a4cf877381c0c94aac9a4cf873b81c0d14aac9e4ef970378eaafa1aabd86aaec1aa381c0de2a9b81c0d92a9381c0d42a8b81c0d02a8381c0cd2a7b81c0ca2a7381c0c72a6b81c0c42a6381c0c12a5b81c0bf2a4b81c0bc2a4381c0ba2a3b81c0b82a2b81c0b62a2381c0b42a1381c0b22a0b81c0b129fb81c0af29eb81c0ae29db81c0ac29cb81c0ab29bb81c0aa29ab81c0a9299b81c0a8298381c0a8296b81c0a7295381c0a7293b81c0a7292381c0a7290b81c0a828f381c0a828db81c0a828c381c0a928ab81c0aa288b81c0ab287381c0ac285b81c0ad284381c0ae282381c0b0280b81c0b127f381c0b327d381c0b427bb81c0cc662dcde6e0703359ab9377b81c0cf67af4dd6e070345a2c2373b81c0da6bb24dc4e01000000000000000000000000000000006f3305c6e0703109cee0702f89d2e0702e89d4e0702d89d6e0702cc9d8e0702c09d8e0702b49d6e0702ac9d6e0702a09d4e0702989d2e0702909cee0702889cae0702809c6e0702749c09b16b2605949616224c58291160a405d6e07036d8aaa552391e4e07035990aa5526d368c57cb81c0d66b32d96b55aa295fee07032994b45a221208e07032994b45a21d212e0702cd6686387381c0b359a14e26e0702c9648438c381c0b259210e38e0702c96484390b81c084292b81c084294b81c085296b81c085298b81c08629ab81c08729cb81c08829e381c0882a0381c0892a1b81c08a2a3381c08b2a4b81c08d2a6381c08e2a7b81c0902a8b81c0912a9b81c0932aab81c0962abb81c0992ac381c09b2ad381c09e2adb81c0a12ae381c0a42aeb81c0a72af381c0aa2afb81c0ad2afb81c0b02b0381c0b32b0381c0b72b0b81c0ba2b0b81c0bd2b0b81c0c12b0b81c0c42b0b81c0c82b0b81c0cc2b0381c0d02b0381c0d42afb81c0d92af3806baee1ae3d46b72994bdcab328943ddc8e0703612aef874b81c0d13ab4fa7d2793be5dce0703316a9269343e1f04823f9fcf97ab81c0c87a9466330a853f1f8e07031169f178bc2612fb7db81c0c15a6c5a2cfb7db81c0be4a54562afa7d381c0bb4a3c4e26e0702e4e871188b81c0b739fc3e1ee0702d8e750d86b81c0b439a42a14e0702cce510482381c0b2388b81c0b1286b81c0b1285b81c0b1284b81c0b1283b81c0b1282b81c0b2281381c0b3280381c0b527f381c0b727e381c0ba27d381c0bd27bb81c0c027ab81c0c4279b81c0c8279381c0cb278b81c0cd278381c0cf278381c0cf277b81c0d0277b81c0d1277381c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨144,160,392,412,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27998 :=
  Segment.checked (readColumns 256 0x1f4e07032c9eae0703389e2e0703449dce07034c9d8e0703549d4e0703589d2e07035c9d0e0703609d0e0703649cee0703689cce0703689cae07036c9c6e0703709c4e07037896c94160a3459488168a105b4811701fc5cae0701f09d0e0701e89d6e0701e09dce0701dc9e2e0701d49e8e0701d09ece0701d09f2e0701cc9f8e0701c89fce0701c8a02e0701c8a08e0701c8a0ee0701c8a14e0701cca1ae0701cca1ee0701d0a24e0701d0a2ae0701d4a30e0701d8a36e0701dca3ee0701e4a44e0701eca48e0701f4a4ce0701fca52e070208a56e070210a5ce07021ca60e070224a66e070230a6ce07023ca72e070248a78e070254a7ee070260a851188b81c09b3a244a24e07027ce8f1389b81c0a23a4c5228e070298e97158ab81c0aa3a645a2ce0702b8e9d178bb81c0b33a7c5e2efb7db81c0b84a846230fc7e381c0bd4a8c6230fc7e3b9dce07030d6a52592be1dae0703292a726933e5cee0703492a92793be9c0de3aa3e86a8f61aa3b06a8e070378aa8e070360aa8e07034caa6e07033caa6e07032caa6e070320aa4e070310aa2e070304aa0e0702f8a9ee0702eca9ce0702e4a9ae0702d8a98e0702cca94e0702c4a92e0702bca90e0702b4a8ce0702aca8ae0702a4a86e07029ca84e070294a80e070290a7ce070288a78e070284a74e07027ca6ee070278a6ae070278a64e070274a60e070270a5ae070270a54e070270a4ee07026ca48e07026ca42e07026ca3ce07026ca36e07026ca30e070270a28e070270a22e070270a1ae070274a14e070274a0ce070278a04e07027c9fce0702809f4e07030582a137b381c0c26128cde2e07030d86a5375b81c0d26931188a7472381c0dd6e2a8db0ae16aac45c0cb65ad89cae0702e89cee0702fc9d2e0703109d2e0703209d2e0703349cee07034c800000000000000000000000000001b0cd16f3105c0c01702f05c0b81702d45c0b316fac05b6ad16a2a858ea616028c57c9f15e27057899175381c0db5f2ad5697479381c0d761ab1589447c381c0d163a48dfce07033198c2612e1708f582381c0cc662dd6e8d484b81c0b65b22ce1ce0702d56a8a389381c0b45a220e2ee0702d1688838db81c0b45a21ce40e0702d16887392381c088294381c088296381c088298381c08929a381c08929c381c08a29db81c08a29fb81c08b2a1381c08c2a2b81c08d2a4381c08e2a5b81c08f2a7381c0912a8b81c0922a9b81c0942aab81c0962abb81c0982acb81c09a2adb81c09d2ae381c09f2af381c0a12afb81c0a42b0381c0a72b0b81c0aa2b1381c0ad2b1b81c0b02b2381c0b32b2b81c0b62b2b81c0ba2b2b81c0bd2b3381c0c12b3381c0c52b3381c0c92b3381c0cd2b3381c0d12b2b81c0d62b2b81c0dd2b2bac6c8f31b1cae56f32b14aa54f372b81c0d74b0caa54f376381c0cf4afc7e3eff7fbbddee0703216bd1f8fbfdfee07030d2b91e8f3fdfee0702fd2b51d8eb81c0ba3acc7238e0702dcead1b8db81c0b33aa46a34e0702c0ea2e0702b4a9ce0702a8a96e0702a0a90e070298a8ae07028ca82e070284a7ce07027ca74e070278a6ce070270a62e070268a5ae070264a52e070260a48e070258a42e070254a3ae070250a32e07024ca2ae070244a22e070248a1ae070248a14e07024ca0ce070250a06e070258a00e0702609fae0702f97c9c37d381c0b327bb81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨144,160,412,432,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28193 :=
  Segment.checked (readColumns 256 0x272e070304a730c86381c0c439c43218e07031ce6f0b85c160b00803d5eae070329a6d0d7bb81c0cd39ac8a450f78b81c0d049a441dae070348e651175381c0d5397c49d0e07035ce571473b81c0d9392c61cce070368dcae0703709c8e0703749c4e07037880016e9c161a4c5988e16b2245bc86171b81c083273381c081274b81c07f276381c07d277b81c07c278b81c07b27a381c07a27b381c07927cb81c07927e381c07927fb81c078280b81c079282381c079283b81c079285381c07a286b81c07a288381c07b289b81c07c28b381c07d28cb81c07f28e381c08128f381c083290381c086291b81c088293381c08a294381c08d296381c08f297b81c092299381c09529b381c09829cb81c09b29e43a1ce070278e7f0f87b81c0a13a144622e070290e891289381c0a83a344e26e0702b0e91148a381c0b03a54562afa7d381c0b44a5c562afa7d381c0b94a6cfe7f3198c5a2cfb7db81c0be6a74e67324923e9e6e07031169f24923e9d8e0703292a12592bedcee0703492a2fc70378aa4fb1a93dc6a4ed1a93806a4e070364aa4e070350aa4e070340aa4e070330aa2e070320aa2e070314aa2e070304aa0e0702f8aa0e0702eca9ee0702e0a9ce0702d4a9ae0702c8a98e0702c0a96e0702b4a92e0702aca90e0702a4a8ee07029ca8ae070294a86e07028ca84e070284a80e070280a7ce070278a78e070270a74e07026ca6ee070268a6ae070268a64e070264a60e070260a5ae07025ca54e07025ca4ee07025ca48e070258a42e070258a3ce070258a34e070258a2ee070258a26e070258a20e070258a18e07025ca10e07025ca08e070260a00e0702609f8e0702649eee0702f57a9a379381c0be5f270dd8e070341a0bf5fa791cae070371b8d86c341a0c0602819b2a216ba945c8e0702a09d0e0702ac9d6e0702b89dce0702c89dee0702d49e2e0702e49e4e0702f09e4e0703009e4e0703109e2e0703249dce07033c9d4e0703608000000000000000000000000000000000000001d2e0703709e2e0703616cae572951eee0703517c9f37e381c0ce61a68e04e0703399cc562aed7696583b81c0ba5d24ce16e0702e57291388381c0b85c23ce2ae0702dd6e8e38cb81c0b75ba34e3ae0702dd6e8d391381c08c293381c08c295381c08c297381c08d299381c08d29ab81c08d29cb81c08e29eb81c08e2a0381c08f2a1b81c0902a3b81c0902a5381c0912a6b81c0932a7b81c0942a9381c0962aa381c0982ab381c09a2ac381c09c2ad381c09e2adb81c0a02aeb81c0a22afb81c0a52b0381c0a72b0b81c0aa2b1b81c0ac2b2381c0af2b2b81c0b22b2b81c0b52b3381c0b92b3b81c0bc2b3b81c0c02b3b81c0c42b4381c0c82b4381c0cc2b4381c0d12b3b81c0d62b3b81c0dc2b3ba86ccf21b34b258f22b2cae56f172b81c0d64b24aa550d86bfdfef87c3d1e8f177381c0ce8b1486430080381c0c74b0c82410080381c0c24b0482410080381c0bd4af47e3ee0702e4eb91e8f381c0b53ad4763ae0702c4eb11c8e381c0ad3ab381c0aa2a9b81c0a72a8b81c0a42a7381c0a22a5b81c09f2a4381c09d2a2b81c09a2a0b81c09829f381c09629db81c09429bb81c09229a381c091298381c08f296b81c08d295381c08b293381c08a291381c08828f381c08728d381c08728b381c087289381c086287b81c086286381c086284381c086282b81c086281381c0862) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨144,160,352,392,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27315 :=
  Segment.checked (readColumns 256 0x7bb81c0ca27ab81c0cb27a381c0cc279381c0ce278b81c0cf277b81c0d0277381c0d1276381c0d3275b81c0d450a2cdd2e0703555683374381c0d7589f8dcee0703616e7a373381c0da5e2653276472381c0dc60a6934734631c05966e1699ac5b4691701a05cae0701989d2e0701949d8e0701909dee07018c9e2e0701889e8e0701849eee0701849f4e0701849f8e0701809fee070180a04e070184a0ae070184a0ee070184a14e070188a1ae070188a20e07018ca26e070190a2ce070194a32e07019ca38e0701a0a3ee0701a4a46e0701aca4ce0701b8a52e0701c0a56e0701cca5ae0701d4a5ee0701e0a64e0701eca68e0701f8a6ee070204a74e070210a78e07021ca7ee07022ca851188b81c08e3a244a24e070248e8d1389b81c0963a445228e070268e95158ab81c09e3a5c562ae070288e99168b381c0a73a74ca65178bbedf6e0702b169f3399c5e2efb7db81c0b15a8cd269188c3f1f8e0702dd6a526933edece0702f52a72994bfddee0703112a90174b81c0ce3aabfdc4e070370eaafc1aabdc6aaee1aa3906a8e070374aa6e070364aa4e070354aa4e070344aa2e070338aa0e07032ca9ee070320a9ce070318a9ae07030ca98e070304a96e0702fca92e0702f4a90e0702eca8ce0702e4a8ae0702dca86e0702d8a84e0702d0a80e0702cca7ce0702c8a78e0702c0a74e0702bca70e0702b8a6ce0702b4a66e0702b4a60e0702b4a5ae0702b4a54e0702b4a4ee0702b4a48e0702b4a42e0702b4a3ce0702b8a36e0702bca30e0702bca28e0702c0a22e0702c4a1ce0702c8a14e0702cca0ee0702d4a08e0702d8a00e0702dc9f8e0702e49f2e0703399cbb37ab81c0cf67af8de2e070345a2c2376b81c0d46a320dd0e07036c9c6e01000000000000000000000000000000000006b31c5b8bf16fae85c0b6171381c0b2271381c0af271381c0ac271381c0aa27029c5bea516ea8c5b4a116aa7c59c9c163a685849815ea5c57296177381c0d95c254dece07035576a8542511fae07034182aa55249208e07033198c2612e170a452241a12e07033198b75ba8d46994ca39a1ee0702dd6e8d38a381c0b65b22ce32e0702d56a8a38f381c0b55aa24e46e0702d56a89393b81c0b45a220e58e070224a60e070224a68e070228a70e070228a78e07022ca80e07022ca86e070230a8ee070234a94e070238a9ae07023caa0e070240aa6e070244aace07024cab0e070250ab6e070258ab8e070264abce07026cac0e070278ac2e070284ac4e07028cac6e070298ac8e0702a4acae0702b0acce0702bcacee0702ccad0e0702d8ad0e0702e4ad0e0702f0ad2e070300ad2e07030cad2e07031cad2e07032cad0e070338ad0e07034cad0e07035cacee070370acce41b2bbc6c8f61b1bec6c2fd73381c0d63b04be5efe75381c0ce4af4ba5cfe77b81c0c84ae4b65aff7a381c0c44ad50e872c964562b0984c0e06fe7db81c0c08abc6e370c8641208fd7eb81c0bc6aac6a350b85bf5fae0702e56a7198cc2a14fc7e381c0b65a846230fc7e381c0b44a745e2ee0702c8e95158ab81c0b03a3c4e26e0702b8e872a9544622e0702b527d269343e1ee0702ad26f2190c5a2d0b85b81c0aa589b81c0a9288381c0a9287b81c0a8286b81c0a8285b81c0a8284b81c0a9284381c0aa283381c0ab282b81c0ad281b81c0af280b81c0b227fb81c0b727f381c0bb27eb81c0be27e381c0c127db81c0c327d381c0c427cb81c0c527c381c0c627bb81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨144,160,352,392,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26180 :=
  Segment.checked (readColumns 256 0x7cb81c0c827c381c0c927b381c0ca27a381c0cb279b81c0cd278b81c0ce277b81c0d0277381c0d14b224dd8e07034d447f375b81c0d4549e8dd2e0703595e92491d51d0e0703616a72373b81c0da5ca51286e472b81c0dc5f1acd86691651985a26416c1885be61172381c05f274381c05e275b81c05d277381c05c278381c05c279b81c05b27b381c05b27c381c05a27db81c05a27f381c05a280381c05b281b81c05b282b81c05c284381c05c285b81c05d286b81c05e288381c05f289b81c06028ab81c06228c381c06328db81c06528f381c067290b81c069291b81c06c292b81c06e293b81c071294b81c074295b81c077296b81c07a298381c07d299b81c08129bb81c08429d4361ae070220e7b0e87381c08b39fc3e1ee07023ce831088381c0933a1c4622e07025ce8b3e9f4e2712b95c4a24e07026da8d1389b81c0a03a44ba5d148a3e9f4e0702916952f97c562afa7d381c0aa5a64c663168b422110180bedf6e0702bde9b2a9541df2e0702d529f0a7a381c0bc3a8429dee07030cea30875381c0cd3a9415c4e070370ea7011a9bf06a6f41a93ac6a4e31a8b81c0de2a8b81c0da2a8381c0d62a7b81c0d32a7381c0d02a7381c0cd2a6b81c0cb2a6381c0c82a5b81c0c62a5381c0c42a4381c0c22a3b81c0c02a3381c0be2a2381c0bc2a1b81c0bb2a0b81c0b92a0381c0b829f381c0b729e381c0b529d381c0b429c381c0b329b381c0b3299b81c0b2298381c0b2297381c0b2295b81c0b2294381c0b2292b81c0b2291381c0b228fb81c0b328e381c0b428cb81c0b428ab81c0b5289381c0b6287b81c0b7285b81c0b8284381c0b9282b81c0ba280b81c0bc27f381c0bd27d381c0d0682fcdece070349a4c3379381c0d46a31cddce0703589d2e0703709c6e01000000000000000000000000000000000000000065b185a0be1692e85a2b71682d059cb2164ac0584af15dab456aac158aa4401dee0703649eee0703549fee070344a0ae07033160a954a89216e0703157aac56291489b588b81c0bc5e25ce2ce0702e9749438db81c0b95ca48e40e0702e17090392b81c0b85c23ce54e0702dd6e8e397381c0b75ba38e66e070238a6ee070238a76e07023ca7ee07023ca86e070240a8ee070240a94e070244a9ae070248aa2e070248aa8e07024caaee070254ab2e070258ab8e07025cabce070264ac0e070270ac4e070278ac6e070284acae070290acce070298acee0702a4ad0e0702b0ad2e0702bcad4e0702c8ad6e0702d4ad6e0702e0ad8e0702f0ad8e0702fcad8e070308ad8e070318ad8e070328ad8e070334ad8e070344ad6e070354ad6e070368ad4e01b4ba06d0f21b3be86ccff1b240dcce070354ec50575b81c0cd3b04ce670777b81c0c84af4ce670879b81c0c34ae4ca65097bb81c0bf4acc2df6e0702eceaf44a24ca650d7fb81c0b85aa43e04e0702d4ea31183381c0b33a74c663229146e371484381c0b16a5c6216e0702bce8f3198c9a4d2190c7218e0702b5a8532994aa55269348a1ae0702ada752b86b81c0aa386b81c0a9286b81c0a8286b81c0a7286b81c0a7286381c0a7285b81c0a7285381c0a8284b81c0a9284381c0aa283b81c0ac283381c0ae282381c0b0281b81c0b4280b81c0b8280381c0bb27fb81c0bd27f381c0bf27eb81c0c127e381c0c227db81c0c427d381c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨144,160,392,432,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27425 :=
  Segment.checked (readColumns 256 0x9fc5e00e070320e7f1a7db81c0ca39f46deee070330e7b1c7ab81c0ce39e475e6e070340e751e78b81c0d139b481dee07034ce632477381c0d4376381c0d5275381c0d6274b81c0d8273b81c0d9272b81c0db271b81c0dd251a545688915da105847f1649f05a07916b9d85b8741701c85cae0701c49cee0701bc9d4e0701b89d8e0701b49dee0701b09e2e0701b09e6e0701b09ece0701ac9f0e0701ac9f6e0701ac9fce0701b0a00e0701b0a06e0701b4a0ce0701b4a10e0701b8a16e0701bca1ee0701c0a24e0701c8a2ae0701d4a30e0701dca34e0701e8a38e0701f0a3ce0701fca42e070208a46e070210a4ee07021ca56e070228a5ee070234a670984b81c09039bc2e16e070250e750d86b81c09739e43a1ce070268e7d0f87b81c09e3a0c4220e070288e851188b81c0a63a244a24f97cb81c0aa4a34e6732c9644e26f97cb81c0af6a44ba5d148a3e9f4e0702d169524923fdf4e0702e52992793c09e6e0702fd29b2894411dce07031929f0474b81c0ce3a8409c4e070370ea2fe1a93e06a4f01a93946a6e070378aa6e070364aa6e070354aa6e070344aa6e070334aa4e070328aa4e070318aa4e07030caa2e070300aa0e0702f8a9ee0702eca9ce0702e4a9ae0702d8a96e0702d0a94e0702c8a92e0702c0a8ee0702b8a8ce0702b0a88e0702aca84e0702a4a82e07029ca7ee070298a78e070294a74e070290a6ee07028ca6ae070288a64e070288a5ee070288a58e070284a52e070284a4ce070284a46e070284a40e070284a38e070284a32e070284a2ae070288a24e070288a1ce07028ca16e07028ca0ee070290a06e0702949fee0702989f6e07031188a737b381c0c562aa4de2e0703198cab376381c0d46a31d8eae472381c0de6d2c8daac6632d89a4b916b2fc5c0c5171b81c0ca272381c0cf271b81c0d52000000000000000000000000000000000000000000000076381c0da27a381c0d627d381c0d3280381c0cf283381c0ca59ab0e16e07030582a1388381c0be5f270e2ae0702f57a9938d381c0bb5da58e3ce0702e97494391b81c0ba5d24ce4ee0702e57292396381c092298381c09229a381c09229c381c09229e381c0922a0381c0922a1b81c0932a3b81c0932a5381c0942a6b81c0942a8b81c0952a9b81c0962ab381c0982acb81c0992adb81c09b2aeb81c09d2afb81c09f2b0b81c0a12b1381c0a32b2381c0a52b3381c0a82b3b81c0aa2b4381c0ad2b4b81c0af2b5381c0b32b5b81c0b62b6381c0b92b6381c0bd2b6b81c0c02b6b81c0c42b6b81c0c82b6b81c0cc2b6b81c0d02b6b81c0d42b6b81c0d92b63806d8ed1b5bd06d4f81b4cc260f873381c0d54b44c260f876381c0cc4b348e470180be1f0f078381c0c66b2d0e87229140602e0703016c72190c0200e0702ed2c3209040200e0702dd2c12090381c0b33af47e3ee0702c0eb91e8f381c0ac3ad4763ae0702a4eaf1b8db81c0a73aac6a34e070290ea5198cb81c0a13a7b81c09f2a5b81c09d2a4381c09b2a2381c0982a0381c09629e381c09429bb81c092298b81c090295b81c08e293381c08b290b81c08928db81c08628b381c083289381c082287381c082285b81c081284381c081282b81c081281381c0b058200dfee0702c1608037eb81c0b058200df4e0702d95e803) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨144,160,392,432,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26954 :=
  Segment.checked (readColumns 256 0xa2c7a02e070318e8b1f7e381c0c83a2c7df2e070328e8b1f7bb81c0cc3a247deae070338e872079b81c0cf3a0c85e2e070344e7d2277b81c0d239dc91dae070350e6f2775b81c0d5398cb1d4e07035cdd0e0703609cce0703689c8e0703713c8d35620c56e7d15e9e4588751651c85a07016b9b85b86c1701a85c8e0701a49cee0701a09d2e07019c9d6e0701989dce0701949e0e0701949e4e0701949e8e0701949eee0701949f2e0701949f6e0701989fce070198a00e07019ca06e0701a0a0ae0701a4a10e0701a8a14e0701aca1ae0701b4a1ee0701c0a22e0701c8a24e0701d4a26e0701e0a2ae0701e8a2ce0701f4a2ee070200a30e07020ca32e07021ca34e070228a38e070234a511f8fc5a2d0482381c09059746a350783b81c0944994763b0984b81c09849ac2a14e07026ce710c86381c09f39d4361ae07028ce7b3198c964b0d82b81c0a85a049e4f0e7fb81c0ad4a14a2510f7db81c0b24a2cae57117b381c0b74a3c45e4e0702f4e950f77381c0c53a6431d4e070334e9b0871381c0dc3a7c0c69efd1a83d86a0ec1a8b906a2e070378aa2e070368aa2e070358aa2e070348aa2e070338aa2e07032caa0e070320aa0e070314a9ee070308a9ce070300a9ae0702f4a98e0702eca96e0702e4a94e0702dca90e0702d4a8ee0702cca8ae0702c4a88e0702c0a84e0702b8a82e0702b0a7ee0702aca78e0702a8a74e0702a4a6ee0702a0a6ae07029ca64e07029ca5ee07029ca5ae070298a54e070298a4ee070298a46e070298a40e070298a3ae070298a34e070298a2ce07029ca26e07029ca1ee07029ca18e0702a0a10e0702a4a08e0702a4a00e0703158aaa37db81c0c6632b0deee07031d8eae379381c0c964ac4dd8e070355aaca652d11cae070379aeb936832190bf2663104000000000000000000000000000000000000000000000000001dae0703649eae0703589f8e07034ca04e070340a0ee070334a1ae070324a24e07030ca2ee0703198cb95cab1238e07030984a3390b81c0bf5fa78e4ce0702f97c9b395381c0bd5ea64e5ee0702f17898399b81c09729bb81c09729db81c09729fb81c0962a1b81c0962a3b81c0972a5381c0972a7381c0972a8b81c0982aa381c0982abb81c0992ad381c09b2ae381c09c2af381c09e2b0b81c0a02b1381c0a22b2381c0a42b3381c0a62b4381c0a82b4b81c0aa2b5b81c0ad2b6381c0af2b6b81c0b22b7381c0b52b7381c0b92b7b81c0bc2b8381c0bf2b8381c0c32b8381c0c62b8381c0ca2b8381c0ce2b8381c0d32b8381c0d72b8381c0dd2b7b946def01b73dc6dafc1b63f9cce070350ed5349a3fdd8e07032d2d3349a3fde2e0703152cf32993f9f0e0702fd2cb229140602e0702e92c943a1c8a450180b81c0b65b1546a341a0c86430080381c0b26b0482410080381c0af4af47e3ee0702aceb71d8eb81c0a83acc7238e070294ead1b8db81c0a33a9c6632e070280ea1188c381c09e3a645a2ce070270e91148a381c0993a244a24e07025ce7f0f87b81c09539c381c093298381c091294381c08f291381c08c28f381c08a28db81c08728bb81c08328a381c080288381c07f286b81c07f285381c07e284381c0af579f4e0ae0702bd5e7d381b81c0ae571f0e00e0702b95c7b37f381c0ae571ecdf8e0702e94a7b3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨144,160,432,472,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26643 :=
  Segment.checked (readColumns 256 0x288e0702e8a88e0702f4a86e070300a871188b81c0c33a1c4622e070318e851188b81c0c93a144622f87c381c0cc4a0c7e3efe7b381c0cf4a0482411088405dee07034967f0175b81c0d439ec05d0e07035ce770172b81c0d939cc09c8e07036ce6d0271381c0dd39a40c6630119740065303191c24400000017e9f1632605c0de65a509c4e070375a291371b81c0de6f36db6d66b33198b75ba39dc8e0702349cee07022c9d2e0702289d8e0702249dee0702249e4e0702249e8e0702249eee0702249f4e0702249fae0702289fee070234a04e07023ca06e070244a0ae07024ca0ee070258a12e070260a14e070268a18e070270a1ae070278a1ee070280a22e070288a2ee070294a4d148a40e06e07029d259198cc1a0ce0702a92631c8e44a250884381c0ad59a42a14e0702c0e6f0b85b81c0b339d4361af67b381c0b649e43a1d088440a05007fbf1f8f77bb81c0ba89f409f0e0702f8e810279b81c0c23a1cca652291405dce07031d68b2391c05d4e07033528d2391c05cce07034d2910170378a92ff1a53e8696f21a5b8c698e070370a98e07035ca98e07034ca98e07033ca9ae07032ca9ae070320a9ae070310a98e070304a98e0702f4a98e0702e8a96e0702dca96e0702d0a94e0702c4a94e0702b8a92e0702b0a90e0702a4a8ee070298a8ce070290a88e070288a86e070280a82e070278a7ee070270a7ae07026ca76e070268a72e070260a6ce07025ca68e070258a62e070258a5ce070254a56e070250a50e070250a4ae07024ca44e07024ca3ee070248a38e070248a30e070248a2ae070248a22e070248a1ae070248a12e070248a0ae070248a02e07024c9fae07024c9f0e0702e97494379b81c0bb5da54ddae0703399cbb5da591cae070371b8d76bb399cbc5e2619b49a16c2705cae07027c9d4e0702849dae0702909e0e07029c9e6e0702a49e8e0702b09ece0702bc9eee0702c89f0e0702d49f2e0702e09f2e0702f09f0e0703009eee0703149eae0703289e6e0703409dae070364800000000000000000000000000000000001cee0703709d8e0703689e2e0703609ece0703549f4e0703489fee07033ca06e070328a10e07030176ad386381c0c361a94e22e07030582a138ab81c0bf5fa78e32e0702f97c9c38f381c09b291381c09a293381c099295381c098297381c098299381c09829b381c09829d381c09829eb81c0982a0b81c0982a2381c0992a4381c0992a5b81c09b2a6b81c09c2a8381c09e2a9381c0a02aa381c0a12ab381c0a32ac381c0a52ad381c0a72adb81c0a92aeb81c0ab2af381c0ad2b0381c0b02b0b81c0b22b1381c0b52b1b81c0b72b2381c0ba2b2b81c0bd2b3381c0c12b3b81c0c42b4381c0c82b4381c0cc2b4381c0d02b4381c0d52b4381c0db2b43a86d0f21b3cb258f22b33c5cae070358ecb229140602f87c3d1e8f078381c0ce7b248a450180b81c0c74b1c86430080381c0c14b1486430080381c0bc4b0c8240e0702e0ebf1f8fb81c0b43aec7a3ce0702c0eb71d8eb81c0ac3acb81c0a92ab381c0a62aa381c0a32a8b81c0a02a7b81c09d2a6381c09b2a4b81c0982a3b81c0962a2381c0932a0b81c09129f381c08f29db81c08d29c381c08b29ab81c089299381c086297381c084295381c082292b81c081290b81c08028f381c07f28d381c07f28b381c07e289b81c07d288381c07d286381c07d284b81c07c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨144,160,432,472,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28073 :=
  Segment.checked (readColumns 256 0xa9381c0b92a9c6632e0702f0ea7198cb81c0bf3a9c6632e070308ea7198cb81c0c53a9c6632fc7e381c0c84a946632fc7e381c0ca4a94a2511389bfdeee0703356a30278b81c0d03a8409dae070348e9f0275381c0d53a6c05d0e07035ce990173381c0d93a5c05c8e070370e93001a43f068cf91a23e8682fb19f3f46770019bc0c6670858250a5b0e5d234a45186122099084165a0859c7f171381c0dd691f8dc8e070371b07c372b81c0da6d351a8c763ab95c7b673381c07a274381c079275381c079276381c079277b81c079278b81c07927a381c07927b381c07a27cb81c07a27db81c07c27f381c07e280381c081280b81c083281b81c086282381c089283381c08b283b81c08e284381c090284381c093284b81c096284b81c098284b81c09b284b81c09e284381c0a1283b81c0a42954560ae0702a0e5d1281381c0ab3994b65b2994c8643107fb81c0af69acae57229143df8e0702cd6732391c39f0e0702dd2792592c39e8e0702f12810e78b81c0c13a1435dae070320e8b0a74b81c0cf3a3c19c4e070370e93011a53ec696f31a63a469ae11a6b81c0dc2a7381c0d82a7381c0d42a7381c0d02a7381c0cc2a7b81c0c92a7b81c0c52a7381c0c22a7381c0bf2a7381c0bc2a6b81c0b92a6b81c0b62a6381c0b32a6381c0b02a5b81c0ae2a5381c0ab2a4b81c0a92a3b81c0a72a3381c0a52a2381c0a32a1381c0a12a0381c0a029f381c09e29e381c09d29cb81c09c29bb81c09b29a381c09b298b81c09a297381c099295b81c099294381c098292b81c098291381c09728f381c09728db81c09728bb81c097289b81c097288381c097286381c097283b81c097281b81c09827f381c09827cb81c0bd5ea64de8e0702f57a9a377381c0cf67af97c9c472b81c0dc6e361b0d0682fd7e9e66ca805aea2172381c0a5274b81c0a7276381c0aa277b81c0ad278b81c0b0279b81c0b327a381c0b627ab81c0b927ab81c0bd27ab81c0c127ab81c0c527a381c0ca279381c0d0276b81c0d72000000000000000000000000000000000000075b81c0da278b81c0d727b381c0d527db81c0d3280381c0d1282b81c0ce285381c0cb287b81c0c7289b81c0c228c381c0b928eb81c0c562aa8e42e07030d86a5392b81c0c160a88e54e070280a5ce07027ca64e070278a6ce070274a74e070270a7ce070270a84e070270a8ae070270a92e070270a98e070270a9ee070274aa4e070278aaae07027caaee070284ab4e070288ab8e070290abce070298abee0702a0ac2e0702a8ac6e0702acac8e0702b8acce0702c0acee0702c8ad2e0702d4ad4e0702dcad6e0702e8ad8e0702f4adae070300adce07030cadce07031cadee070328adee070338ae0e07034cae0e070360ae0e01b7bac6def31b73d86db3198bd5cce0703512db30983d1dce07032d2d72592c0a04f178b81c0c45b54964b0281381c0be4b4c92490281381c0b84b4492490281381c0b34b348e46e0702bcecb2291381c0ab3b1c8642e07029cec32090381c0a43afb81c0a02aeb81c09d2ad381c09a2ac381c0972aab81c0942a9381c0912a8381c08e2a6b81c08b2a5381c0892a3381c0862a1b81c0842a0381c08129e381c07e29cb81c07c29a381c079297b81c077295381c075292b81c074290381c07328e381c07228c381c07128ab81c070288b81c06f287381c06f285b81c06e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨144,160,432,472,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27883 :=
  Segment.checked (readColumns 256 0x2af1b8db81c0b93ac47238e0702f0eb11c8e381c0bf3ac47238e070308eb31c8e3f9fce0703152b31c8e3f9fce07031d2b12d96c0df8e0703292b12f97c6a351088419eae070335aaf0678b81c0cf3abc19dae070348ead0575b81c0d43aacb65b0574b81c0d64aa4b2590473381c0d94a9c11c8e07036cea5011a83f469ef91a6be4696fa1a4bec68cfc54240a88ff59220a83015d20ca7b04601fca7508631f0a6b0d659e4a5d15671dc9a076171381c0dd6a1d0dc8e07036db473373381c072273b81c072274b81c072275381c071276381c072277b81c072278b81c072279b81c07327ab81c07427c381c07427d381c07627e381c07927f381c07b27fb81c07e280381c081280b81c084281381c086281b81c089282381c08c282381c08f282381c092282381c095282381c098281b81c09b281b81c09e280b81c0a2280381c0a527f381c0a927e381c0ad27d381c0b127bb81c0b527a381c0ba29bc7de2e070300e791977381c0c63a0451d4e070338e870e71381c0dc3a342068f011a4be8692f11a53a0696e21a6381c0dd2a6381c0d92a6b81c0d52a6b81c0d12a6b81c0ce2a6b81c0ca2a6b81c0c72a6b81c0c42a6b81c0c12a6b81c0be2a6381c0bb2a6381c0b82a5b81c0b52a5381c0b32a5381c0b02a4381c0ae2a3b81c0ac2a3381c0aa2a2381c0a82a1381c0a62a0381c0a529f381c0a329e381c0a229cb81c0a129bb81c0a029a381c09f299381c09f297b81c09e296381c09d294b81c09d293381c09d291381c09c28fb81c09c28e381c09c28c381c09c28a381c09c288381c09c286381c09c284381c09c282381c09c27fb81c0bf5fa74df4e0702fd7e9e37ab81c0c060280ddce070345a2c160a851cae070375b6a436bafd7ea626aaa05c0ab173b81c0ae275381c0b1276b81c0b4277b81c0b8278381c0bb278b81c0be279381c0c2279381c0c5278b81c0ca277b81c0cf276381c0d7200000000000000000000000000000000000000075b81c0d9279381c0d627c381c0d427eb81c0d2281381c0d0283b81c0cf286381c0cc288b81c0ca28b381c0c728db81c0c3290381c0be292381c0b8294b81c0b1296b81c0ab298b81c0a729b381c0a529d381c0a329f381c0a12a1381c0a12a2b81c0a02a4b81c0a02a6b81c09f2a8381c0a02a9b81c0a02ab381c0a12acb81c0a22adb81c0a42aeb81c0a52afb81c0a72b0b81c0a92b1b81c0aa2b2b81c0ac2b3381c0ae2b4381c0b02b4b81c0b32b5b81c0b52b6381c0b72b6b81c0ba2b7381c0bd2b7b81c0c02b8381c0c32b8b81c0c62b9381c0c92b9381c0cd2b9b81c0d12b9b81c0d62b9b81c0db2b938c6e4ee1b93d86e2fa1b83f1cee07034cedf359abedd8e0703292dd349a3e9eae07030d2db269340e06e0702f52d72592c0a04e0702dd2d52592c0a04e0702c92d12492381c0ae3b3c8e46e0702a8ecb2291381c0a63b1c8642e070288ec32090381c09f3afc7e3ee070270eb91e8f381c0983acb81c0952abb81c0922aa381c08f2a8b81c08d2a6b81c08a2a5381c0872a3381c0842a1381c08229f381c07f29db81c07c29bb81c079298b81c076296381c073293381c072291381c07128f381c06f28d381c06e28b381c06d289b81c06c288381c06b286b81c06a285381c0692) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨144,160,472,512,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26528 :=
  Segment.checked (readColumns 256 0xa8b81c0ac2a9381c0b02a9381c0b32a9b81c0b72a9b81c0ba2a9b81c0bd2a9b81c0c12a9b81c0c42a9c6632e07031cea5198cb81c0cb3a946632fc7e381c0ce4a8c6230fc7e3b9dce0703496a11f8fc1e0efb7dbd5eaf2793bdd4e07035a29eef72381c0da3a6bbc698ef1a5bac692e31a3b81c0de2a2b81c0dc2a1b81c0dc2a0b81c0db29f381c0dc29e381c0dd29cb81c0de29b388664ea196bcc64efc71380a3b0971b81c0de372381c0dd272381c0dc272b81c0db273381c0da273b81c0d9274381c0d8274b81c0d7275381c0d6275381c0d5275b81c0d4276381c0da6d34da6c6476b81c0b2276b81c0b0277381c0b0277381c0af278381c0af278b81c0af279381c0af27a381c0af27ab81c0b027b381c0b027b381c0b127bb81c0b227bb81c0b427bb81c0b527b381c0b727b381c0b927ab81c0bb279b81c0bd279381c0c0278381c0c3276b81c0c7294c82411775b81c0cb49844dd0e07033ce690f72b81c0d539c42dc0de29dc1867b0019fbe8680ee1a0b84684e070370a86e07035ca88e07034ca88e070340a8ae070330a8ae070324a8ce070314a8ce070308a8ce0702fca8ce0702f0a8ce0702e0a8ce0702d4a8ce0702c8a8ae0702bca8ae0702b4a88e0702a8a86e07029ca84e070290a82e070288a80e07027ca7ee070274a7ce07026ca78e070264a74e07025ca70e070254a6ce07024ca68e070248a62e070244a5ee070240a58e07023ca52e070238a4ce070234a46e070230a3ee070230a38e07022ca30e07022ca2ae070228a22e070228a1ae070228a12e070224a08e070224a00e0702289f4e0702289eae0702d56a8a377381c0cb65ad96c8b472b81c0db6db59accb65ad96c8c66da345b48f173b81c091276b81c092278b81c09427ab81c09627c381c09827db81c09a27eb81c09c27fb81c09e280b81c0a0281b81c0a2282b81c0a5283381c0a7283b81c0aa283b81c0ac284381c0af284381c0b2284381c0b6283b81c0b9283b81c0bd283381c0c0282381c0c5281381c0c927fb81c0cf27db81c0d5279b81c0dd20000000000000000000000000072b81c0dc273b81c0da275381c0d9276b81c0d8278b81c0d827ab81c0d727cb81c0d527eb81c0d3281381c0d1283381c0ce285b81c0ca287b81c0c5289b81c0bf28c381c0b728e381c0b1290b81c0ac292b81c0aa294b81c0a7297381c0a6299381c0a529b381c0a429d381c0a329eb81c0a32a0b81c0a32a2381c0a42a3b81c0a52a5381c0a72a6381c0a82a7381c0a92a8381c0ab2a9381c0ac2aa381c0ad2ab381c0af2ac381c0b12acb81c0b32adb81c0b42aeb81c0b72af381c0b92afb81c0bb2b0381c0be2b1381c0c02b1b81c0c32b2381c0c62b2381c0ca2b2b81c0cd2b3381c0d12b3381c0d62b3b81c0dc2b3ba86cef21b3bc46cef072b81c0d63b3c8e470180bc1e0e0703356cf45a2c8e470180b81c0c65b348e470180b81c0c04b2c8a44e0702e8ec92291381c0b53b1c8642e0702c4ec32090381c0ad3afb81c0a92aeb81c0a52adb81c0a12acb81c09e2abb81c09b2aab81c0982a9b81c0952a8381c0922a7381c08f2a6381c08c2a4b81c08a2a3b81c0872a2381c0852a0b81c08229fb81c08029e381c07e29cb81c07b29b381c079299381c078297b81c076295b81c075294381c074292381c073290b81c07228f381c07128d381c07028bb81c06f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨144,160,472,512,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 26226 :=
  Segment.checked (readColumns 256 0xad381c0af2adb81c0b22ae381c0b52ae381c0b82aec7a3ce0702ecebb1e8f381c0be3af47e3ee070308ebd1f8fb81c0c53af47e3eff7fb81c0c84af47e3eff7fb81c0cb4aeca6530f87c0a04f67ab81c0ce6aebe5d8e070348eb8f873b81c0d63adbddc8e070368eb728943d8ab4f41acbb86b0e81ab3886aae01a9b81c0de2a8b81c0dd2a7b81c0dd2a7381c0de2a5b80692e21a339c686ee1a03d5c4e070378e78fc72381c0dd39bc0dcae07036ce630c73381c0da393c61d0e070360dd2e07035c9d4e0703594e99375b81c0d455a54dd8e07034d5e93376b81c0d25a248ddee070361b0d46a3417691578381c0d66b33198b85c2415e2e07035daecd66ae57292579381c096279381c09a279b81c09e279b81c0a027a381c0a227a381c0a427ab81c0a527ab81c0a727b381c0a827b381c0a927b381c0ab27b381c0ac27b381c0ae27b381c0b027ab81c0b227ab81c0b427a381c0b7279b81c0ba279381c0bd278381c0c0277381c0c4276381c0c8275381c0cd273b81c0d3271381c0dd20974586650e19ac14670f919d3b4678e419eb8067ee07036ca80e07035ca82e07034ca84e07033ca86e070330a86e070324a88e070314a88e070308a88e0702fca88e0702f0a88e0702e4a88e0702d8a86e0702d0a86e0702c4a84e0702b8a82e0702aca80e0702a4a7ee070298a7ce070290a78e070288a76e070280a72e07027ca6ee070274a6ae070270a64e070268a60e070264a5ae070264a54e070260a4ee07025ca48e070258a42e070258a3ae070254a34e070250a2ce070250a24e070250a1ce07024ca14e07024ca0ce07024ca02e0702e9749337e381c0ba5d250dece0702e97494377b81c0ce672ed7695473381c0dc6e35daece672f1789766c2e1709826b2685cae0702709d4e0702789dee0702849e4e07028c9eae0702949f0e07029c9f4e0702a49f8e0702ac9fae0702b49fee0702c0a00e0702cca00e0702d4a02e0702e0a02e0702f0a00e0702fca00e07030c9fee07031c9fae0703309f4e0703449ece0703609d8e3100000000000000000000000000000073b81c0db275381c0d8277381c0d7278b81c0d627ab81c0d527cb81c0d427f381c0d3281381c0d3283b81c0d2286381c0d0288b81c0ce28b381c0cc28d381c0c928fb81c0c6292381c0c2294b81c0be296b81c0ba298b81c0b629b381c0b229d381c0af29f381c0ad2a1381c0ac2a3381c0ab2a4b81c0aa2a6b81c0ab2a8381c0ac2a9381c0ad2aa381c0ae2ab381c0af2ac381c0b02ad381c0b22ae381c0b32af381c0b52afb81c0b62b0b81c0b82b1381c0ba2b2381c0bc2b2b81c0be2b3381c0c02b3b81c0c32b4381c0c62b4b81c0c82b5381c0cc2b5b81c0cf2b5b81c0d32b6381c0d72b6381c0dc2b6b906daf11b6be06dafb1b64d268fc72b81c0d54b64d268fc75b81c0cc4b5cce66fc79381c0c54b54964b02813c5e2e0702fd6d3249240a04e0702e52d1249240a04e0702d12cf2391b81c0af3b2c8a44e0702acec72190b81c0a73b0c8240e07028cebf1f8fb81c0a03aeb81c09c2ad381c0992abb81c0962aa381c0922a8b81c08f2a7b81c08c2a6381c08a2a4381c0872a2b81c0842a1381c08129fb81c07f29e381c07c29cb81c07929b381c077299381c074297381c072295b81c071293b81c06f292381c06e290b81c06c28f381c06b28db81c06928bb81c06828a381c0672) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨144,160,352,512,32768,65536⟩ := (cutB 432 (cutF 49152 (cutB 392 b0_ok (cutB 412 b1_ok b2_ok)) (cutB 392 (cutF 57344 b3_ok b4_ok) (cutF 57344 b5_ok b6_ok))) (cutB 472 (cutF 49152 b7_ok (cutF 57344 b8_ok b9_ok)) (cutF 49152 b10_ok b11_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
