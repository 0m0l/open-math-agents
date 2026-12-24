import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
def b0 : Box := ⟨16,32,352,392,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26927 :=
  Segment.checked (readColumns 256 0x74b81c060271381c0d86c341a0c060281405f66f1785c6e0701749d4e0701709dee0701709e8e07016c9f0e07016c9f8e07016c9fee07016ca06e07016ca0ce07016ca14e07016ca1ae070170a20e070170a28e070174a2ee070178a34e07017ca3ae070180a40e070184a46e070188a4ce070190a52e070194a58e07019ca5ce0701a0a62e0701a8a68e0701b0a6ce0701b8a72e0701c0a76e0701cca7ae0701d8a7ee0701e0a82e0701eca86e0701f8a8ae070204a8ee070210a90e070220a94e070230a98e070240a9ae070250a9ee070260aa0e070270aa5198cb81c0a03a9c6632e070294ea91a8d381c0a93aac6a34e0702b8eab1a8d381c0b33aac6a34fd7eb81c0b84aac6a34fd7eb81c0be4aac6a34fd7ebd5eaee77381c0c46aabe9dae070328eab28943edcee0703452ab28943f1c6e07036d2aafc1aa3e46a6f21a9b946a4e070374aa2e070364aa0e070358a9ce07034ca9ae070344a98e070338a94e070330a92e070328a8ee070324a8ae07031ca86e070318a84e070314a80e070310a7ae07030ca76e070308a72e070308a6ee070304a6ae070304a64e070304a60e070304a5ae070304a56e070308a4ee070308a46e07030ca40e070314a38e070318a30e070320a26e07032ca1ee070334a16e070340a0ce07034ca02e0703589f8e0703649ece0703749dae67338dc6e13703785c4e0703789c6e0703749c6e0703749c8e0703709c8e0703709c8e0703709c8e0703709c8e0703709c8e0703709c6e0703749c4e070378800000000000001e8e0703649f4e07034c9fee07033ca06e070328a0ce070318a12e07030ca16e0702fca1ae0702eca1ee0702e0a22e0702d0a24e0702c4a24e0702b8a26e0702aca26e0702a0a24e070298a24e07028ca22e070284a20e07027ca1ee070274a1ce07026ca1ae070268a18e070260a14e070258a12e070254a0ee07024ca0ae070248a06e070240a02e07023c9fee0702349f8e0702309f2e07022c9ece0702289e6e0702209dee07021c9d4e0702189cae0702109ac831682085a6aa552049d6e070365ac8137a381c0c8642c1608047db81c0c8642c1607f480b81c0b0581fce0ee0702c1607f386381c0b0581fce22e0702c1607f38ab81c08028cb81c08228eb81c083290b81c084292381c086294381c087295b81c088297381c08a298381c08c299b81c08d29b381c08f29c381c09129d381c09329eb81c09529fb81c0972a0b81c0992a1b81c09b2a2381c09e2a3381c0a12a3b81c0a42a4381c0a72a4b81c0aa2a5381c0ad2a5381c0b02a5b81c0b32a5b81c0b62a5b81c0b92a5b81c0bc2a5b81c0c02a5b81c0c32a5381c0c62a4b81c0c92a4381c0cd2a3b81c0d02a3381c0d42a2381c0d82a1381c0dc2a038067ce919dbd867101199c2065d111071b81c0db273381c0d7274381c0d4274b81c0d2275b81c0d0276381c0cf276b81c0cf277381c0ce277381c0cf277b81c0cf278381c0cf278381c0d86c340de0e070361b0d0378b81c0d0278b81c0d0278b81c0cf278b81c0cf278b81c0cf279381c0cf279381c0ce279381c0ce279381c0ce278b81c0ce278b81c0ce278b81c0cf278b81c0cf2793a5d2e070340de8e0703409f0e070344a00e070344a470180b81c0d0397381c0ce29a381c0cd29cb81c0cb29eb81c0ca2a0b81c0c82a2b81c0c72a4381c0c62a5b81c0c62a7381c0c62a8381c0c62a9b81c0c62aab81c0c72abb81c0c92acb81c0ca2adb81c0cc2aeb81c0cf2af381c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨16,32,392,432,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26588 :=
  Segment.checked (readColumns 256 0x1cee07029d4e6d370375bad96cb49a4c361a994c6b66f1a85c4e0701a09d0e07019c9d8e0701989e0e0701949e6e0701949ece0701909f4e0701909fae07018ca00e07018ca06e07018ca0ce07018ca12e070190a18e070190a1ee070194a24e070194a2ae070198a30e07019ca36e0701a0a3ce0701a4a42e0701a8a48e0701aca4ee0701b4a54e0701b8a5ae0701c0a60e0701c8a66e0701d0a6ce0701dca70e0701e4a74e0701f0a78e0701fca7ee070208a82e070210a86e07021ca8ce070228a90e070234a96e070244a9ae070250a9ee07025caa2e07026caa91a8d381c09f3ab46e36e07028ceaf1b8db81c0a73acc7238e0702aceb31c8e381c0b13ad4763afe7f381c0b64ad4763afe7f381c0bc4adcf2791d8ebf9fce0703096b72994bdde0e0703212b72994be1d0e0703412b72a953e5c6e07036d2b6fa1adbdc6b4ee1ad3806b2e070368ab0e070358ab0e070348aaee07033caace070330aaae070324aa8e070318aa4e070310aa2e070304a9ee0702fca9ce0702f4a98e0702f0a94e0702e8a90e0702e4a8ee0702dca8ae0702d8a86e0702d4a82e0702d0a7ce0702cca78e0702c8a74e0702c4a70e0702c0a6ae0702c0a62e0702c0a5ce0702c0a56e0702c0a4ee0702c4a48e0702c8a40e0702cca3ae0702d0a32e0702d4a2ae0702dca24e0702e0a1ce0702eca14e0702f8a0ce070308a04e07031c9fce0703389f4e07034c9ece07035c9e4e0703649dce07036c9d4e07036c9cce0703709c8e0703709c6e0703749c4e070378800000000000000000000001d4e07035c9e6e0703349f0e07031c9f6e0703089fae0702f89fee0702e8a00e0702dca02e0702d0a02e0702c4a04e0702b8a04e0702b0a04e0702a4a02e07029ca02e070294a00e07028c9fee0702849fce07027c9f8e0702749f6e07026c9f2e0702649eee07025c9eae0702589e4e0702509dee0702489d8e0702409d0e07023c9c4e0702349a68b1672285a2ad56a209d4e070369a887379b81c0ca652cd668647cb81c0ca652cd6685480381c0b259210e0ae0702c96483385381c0b25920ce1ee0702c9648338a381c0b25920ce30e07020ca38e070210a42e070210a4ae070214a50e070218a58e07021ca60e070220a66e070220a6ce070228a72e07022ca76e070234a7ce07023ca80e070240a84e070248a8ae070250a8ee070258a92e070260a94e07026ca98e070274a9ae070280a9ce07028ca9ee070298aa0e0702a4aa2e0702b0aa4e0702bcaa6e0702c8aa6e0702d4aa6e0702e0aa6e0702ecaa6e0702fcaa6e070308aa6e070314aa4e070324aa4e070330aa2e070340aa0e070350a9ee070360a9ce070370a9ae21a5bc0692f91a3bfc68b051a0c29c6e070368e7d0e73381c0d439cc964b1174b81c0cf49a492491575b81c0cc496471dae070324ddee0703189e2e0703109e4e0703089e6e0703049e8e0703009e8e0702fc9e8e0702fc9e8e0702fc9e8e0702fc9e8e0703009e6e0703049e6e07030c9e4e0703149e4e07031c9e4e0703249e4e0703309e4e07035daecd379381c0d76bb4da6ce479381c0cf278b81c0cf278b81c0cf278381c0cf278381c0d0277b81c0d1277b81c0d1277381c0d2277381c0d3276b81c0d3276381c0d4276381c0d5275b81c0d6275b81c0d729742ddae070360e68ff79381c0d739cc3218e070358e7d0f87b81c0d53a0b81c0d42a2381c0d32a3b81c0d32a5381c0d32a6b81c0d32a7b81c0d52a8b81c0d72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨16,32,352,392,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28248 :=
  Segment.checked (readColumns 256 0x74b81c054271381c0d86c33d9ebd5ea69345366f1445c6e0701449d4e0701409dee0701409e6e07013c9f0e07013c9f6e07013c9fee07013ca06e07013ca0ce070140a14e070140a1ae070140a20e070144a28e070148a2ee07014ca34e070150a3ae070154a40e070158a48e070160a4ee070164a54e07016ca5ae070170a60e070178a66e070180a6ce070188a70e070190a76e07019ca7ae0701a4a7ee0701b0a84e0701bca88e0701c8a8ce0701d4a90e0701e0a94e0701eca98e0701fca9ce07020ca9ee07021caa2e07022caa7198cb81c0903aa46a34e070250eab1a8d381c0993ab46e36e070278eaf1b8db81c0a23abc6e36e07029ceb13a9d47238fe7f381c0ad5ac4ea751c8e3f9fce0702c96b13a9d47238fe7f381c0b85ac4ae56fe7b381c0be4ac4b2590177b81c0c54ac40dd4e070334eb10272381c0d93ac3fc6b0fa1abbcc6acea1ab38c6aae070378aa8e07036caa6e070360aa2e070354aa0e07034ca9ee070344a9ce07033ca98e070334a94e070330a92e070328a8ee070324a8ae070320a86e07031ca82e07031ca7ee070318a7ae070318a76e070318a72e070314a6ee070318a6ae070318a64e070318a5ee07031ca56e070320a50e070324a48e070328a40e070330a38e070338a30e070340a28e070348a20e070354a16e07035ca0ce070368a02e0703789f4e0171381c0dd271b81c0dc272381c0db272b81c0db273381c0da273381c0da273381c0da273381c0da273381c0da273381c0da272b81c0db271b81c0dd2000000000000000076b81c0de27ab81c0d627db81c0d027fb81c0cb281381c0c7282381c0c3283b81c0bf284381c0bb285381c0b8285b81c0b4286381c0b1286381c0ae286381c0ab286381c0a9285b81c0a7285b81c0a5285381c0a3284b81c0a0284381c09f283b81c09d283381c09b282381c099281b81c098280b81c09627fb81c09527eb81c09327db81c09227c381c09027b381c08f279b81c08e277b81c08d276381c08b273b81c08a2702245a688166a1c59caa552189dae070369a4ac562191ece070355aaca652cd669c4e2159fce07032994b359a1520ae07032592b259211216e0702c96484388381c0b259210e2ae0702c9648438d381c0b359a14e3ce0702cd6686391381c087293381c089294b81c08a296b81c08b298381c08d299b81c08e29b381c09029cb81c09129e381c09329f381c0952a0381c0972a1b81c0992a2b81c09b2a3b81c09d2a4b81c09f2a5b81c0a22a6381c0a52a6b81c0a82a7381c0ab2a7b81c0ae2a8381c0b12a8381c0b42a8b81c0b72a8b81c0ba2a8b81c0bd2a8b81c0c02a8b81c0c32a8b81c0c72a8381c0ca2a7b81c0cd2a7381c0d12a6b81c0d52a6381c0d82a5b81c0dc2a4b8468ee71a2bb8686f61a03f867b0519cc306611a172b81c0d8274b81c0d2276381c0ce277b81c0cb278b81c0c9279b81c0c727a381c0c627b381c0c527bb81c0c427c381c0c427cb81c0c427d381c0c427db81c0d369b14df6e07034da6c537e381c0d369b3198c547e381c0c527e381c0c527e381c0c427e381c0c427eb81c0c327eb81c0c327eb81c0c327eb81c0c327eb81c0c327f3d9ecef77b81c0c347fbbddee070310e02f078381c0c53944820ee070318e6b0a85381c0c839dc361ae070324e811088381c0ca3a2381c0ca2a4381c0ca2a5b81c0c92a7b81c0c92a9381c0c82aab81c0c72abb81c0c72ad381c0c62ae381c0c62af381c0c62b0b81c0c72b1b81c0c82b2b81c0c92b3381c0ca2b4381c0cd2b5381c0cf2b5b81c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨16,32,352,392,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27854 :=
  Segment.checked (readColumns 256 0x1d2e07025d2e4e370371b8d76bb399cbc5e25d2e4d66f1305c6e07012c9d4e0701289dee0701289e6e0701289eee0701249f6e0701249fee070128a04e070128a0ce070128a12e07012ca18e07012ca1ee070130a26e070134a2ce070138a32e07013ca38e070140a3ee070144a44e07014ca4ae070150a50e070158a54e070160a5ae070168a60e070170a66e070178a6ce070180a70e07018ca76e070194a7ae0701a0a7ee0701aca82e0701b8a86e0701c4a8ce0701d4a90e0701e0a94e0701f0a98e070200a9ce070210aa1188c381c0893a8c6230e070234ea7198cb81c0923aa46a34e070258ea91a8d381c09b3aac6a34e070280ead389c46e36fd7eb81c0a55ab4e2711b8dbf5fae0702ad6af399cc6e36fd7eb81c0b15abcbe5f077d381c0b74abcc2610a7a381c0bd4ac431dee070310eb10b75b81c0cd3ac421cae070360eb1041ac3f86aef81ab3c46ace91aab906a8e01a9b81c0dd2a9381c0da2a8b81c0d82a8381c0d52a7b81c0d42a6b81c0d22a6381c0d02a5381c0cf2a4381c0ce2a3b81c0cd2a2b81c0cc2a1b81c0cb2a0b81c0ca29fb81c0ca29eb81c0ca29db81c0ca29cb81c0ca29bb81c0ca29a381c0ca298b81c0cb297381c0cb295381c0cd293b81c0ce291b81c0cf28fb81c0d128e381c0d328c381c0d428a381c0d6287b81c0d9285b81c0db283381c0de2803805eee771381c0dd372381c0dc272b81c0db272b81c0da273381c0d9273b81c0d9273b81c0d9273b81c0d9273b81c0d9273b81c0da272b81c0db271b81c0dd2000000000000000000075b81c0dd279b81c0d427c381c0ce27db81c0c927f381c0c4280b81c0c0281381c0bc282381c0b8282381c0b5282b81c0b3282b81c0b0282b81c0ae282381c0ac282381c0a9281b81c0a7281381c0a5281381c0a3280381c0a227fb81c0a027f381c09e27e381c09d27db81c09b27cb81c09a27bb81c09827a381c097279381c096277b81c094276381c093274381c092271b81c09126da4059e8e164a345908c176b81c0da662b1588c47bb81c0d66b345a2cb65ad96ca150a2ddfee07032d96b65b285428b583381c0cb65ad56aa0502552a8a686381c0b55aa28e24e0702d56a8938bb81c0b55aa24e38e0702d56a8a390381c0b65b22ce48e070230a50e070234a58e070238a5ee070240a64e070244a6ae070248a70e070250a76e070254a7ce07025ca82e070264a86e07026ca8ae070274a8ee07027ca92e070284a96e07028ca9ae070298a9ee0702a4aa0e0702acaa2e0702b8aa2e0702c4aa4e0702d0aa6e0702dcaa6e0702ecaa6e0702f8aa6e070304aa6e070310aa6e07031caa6e07032caa4e070338aa2e070348aa0e070354a9ee070364a9ce070374a98e21a539c690ed1a33d4686fd1a04106790c19bc5041cce0703609d4e0703449dae0703349e0e0703249e4e07031c9eae0703149ece07030c9f0e0703089f4e0703049f6e0703049f8e0703009fae0703049fae070345a2c137f381c0d168b04dfee070345a2c137fb81c0d168b2592c147fb81c0d168b2592c562b05600e070304a00e070300a00e070300a00e070300a00e0702fca00e0702fca02f87c3c1e0e0702fd204f178b81c0c03823c9e4e070304e0cf379b81c0c239a46a1ae07030ce7b0e87381c0c53a144622e070318e8f1389b81c0c73a5c562ae070320e9f178bb81c0c93a9381c0c92aab81c0c92ac381c0c82adb81c0c82af381c0c72b0381c0c72b1b81c0c72b2b81c0c72b3b81c0c82b4b81c0c82b5b81c0c92b6381c0cb2b7381c0cd2b8381c0cf2b8b81c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨16,32,392,432,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27902 :=
  Segment.checked (readColumns 256 0x73381c0c060281405f470379bcdc6e361b0d068301809f4f975dba5c171381c05b274381c05a276381c059277b81c058279b81c05827b381c05727cb81c05727eb81c057280381c057281b81c057283381c057284b81c058286381c058287b81c059289381c05928ab81c05a28c381c05b28db81c05c28f381c05e291381c05f292b81c060294381c062295b81c064297b81c065299381c06729ab81c06a29c381c06d29d381c06f29eb81c07229fb81c0752a1381c0782a2381c07b2a3b81c07e2a4b81c0812a6381c0852a7381c0882a8b81c08c2a9c6632e07023ceab1a8d381c0933abc6e36e07025ceb11c8e381c09b3ad4763ae070280eb71d8eb81c0a53ae4f67b1e8f3fdfee0702a96b93d9ec7a3cff7fb81c0b05aecf67b1e8f3fdfee0702d96bb1e8f3fdfeef77b81c0bc5af4b65afc78381c0c44af4ba5cff75381c0cc4af3fdc8e070360ebcfd1af3e06bcf01aeb986bae01ae381c0da2adb81c0d62adb81c0d32ad381c0d02acb81c0cd2ac381c0ca2abb81c0c82aab81c0c62aa381c0c42a9381c0c22a8b81c0c02a7b81c0be2a7381c0bd2a6381c0bb2a5381c0ba2a4381c0b92a3381c0b82a2381c0b72a1381c0b62a0381c0b629f381c0b529db81c0b429c381c0b429a381c0b5298b81c0b5297381c0b6295381c0b6293b81c0b7291b81c0b8290381c0ba28e381c0bb28c381c0bd28a381c0bf288b81c0c3286381c0c7284381c0cc282381c0d1280381c0d527e381c0d727bb81c0d9279b81c0d9277b81c0d9275b81c0d9274381c0da27338dc6e07036cdc6e070374800000000000000000000000001d6e0703449e0e0703289e8e0703149ece0703009f0e0702f09f2e0702e49f4e0702d89f6e0702cc9f6e0702c09f6e0702b49f6e0702ac9f4e0702a09f2e0702989f2e0702909eee0702889ece0702809eae0702789e6e0702709e2e0702689dce0702649d6e07025c9d0e0702549c8e0702509ba92168a405968f165a385d8e070369a0af57a351eae070359accb65ad96ca150a319fae07032d96b65b22d206e07032d96b55aa29212e0702d56a89387381c0b45a220e26e0702d1688838c381c0b45a220e3ae0702d16888390b81c088293381c089295381c08a297381c08a298b81c08b29ab81c08c29cb81c08d29e381c08e29f381c08f2a0b81c0912a2381c0922a3381c0942a4381c0962a5381c0982a6381c09a2a7381c09c2a8381c09f2a9381c0a12a9b81c0a42aa381c0a72aab81c0aa2ab381c0ad2abb81c0b02abb81c0b32ac381c0b62ac381c0b92acb81c0bc2acb81c0bf2acb81c0c22acb81c0c62ac381c0c92ac381c0cd2abb81c0d02abb81c0d42ab381c0d82aab81c0dc2aa3846a4e81a8bc469ef91a6c00697071a4435cae07035ce891375381c0d039fc65dae070328e732078381c0c6379381c0c327a381c0bf27b381c0bd27c381c0bb27d381c0b927db81c0b727e381c0b627eb81c0b527eb81c0b527eb81c0b527f381c0b527f381c0b527f381c0b627f381c0b827f381c0b927f381c0bb27f381c0bd27f381c0d0682fcdfce070345a2c137eb81c0d168b2994c247eb81c0c327e381c0c427db81c0c427d381c0c527cb81c0c627c381c0c827c381c0c927bb81c0ca27b381c0cc27ab81c0cd29bc69e8e07033ce7d1179b81c0d03a1c25e6e974b81c0d14a3c01ece07034ce95158abe9f4e07035129b168b3edf6e0703512a1188c381c0d43a9c6632e070350eaae07034cab0e07034cab4e07034cab91e8f381c0d43af47e3ee070354ec12090381c0d73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨16,32,392,432,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27520 :=
  Segment.checked (readColumns 256 0x1cce0702f97c9c4e1611bcdc6e369b4d66b3359abc5e269345676e9545c4e0701509cee07014c9d6e0701489dee0701489e4e0701449ece0701449f2e0701449f8e0701449fee070144a04e070144a0ae070148a10e070148a16e07014ca1ae07014ca20e070150a26e070154a2ce070158a32e07015ca38e070164a3ee070168a44e070170a4ae070174a50e07017ca56e070184a5ee07018ca64e070198a68e0701a4a6ee0701aca72e0701b8a78e0701c4a7ce0701d4a82e0701e0a88e0701eca8ee0701f8a94e070208a9ae070214a9f178bb81c0893a946632e070234ea91a8d381c0913ab46e36e070254eaf1b8db81c0993acd26933a9d47238e0702796b53b9dc763afe7f381c0a35adcf2791d8ebf9fce0702a16b93d9ec7a3cff7fb81c0ae5ae47a3cff7fb81c0b44aecc261047b381c0bb4aec1de0e07030cebd0775b81c0cb3af415cae070360ebd011af3f06bcf51af3b06bae41ae3806b8e07036cab6e07035cab4e070350ab2e070344ab2e070338aaee070330aace070328aaae070320aa8e070318aa4e070310aa2e070308a9ee070304a9ae070300a98e0702f8a94e0702f4a90e0702f0a8ce0702eca88e0702e8a84e0702e8a80e0702e4a7ae0702e4a74e0702e4a6ee0702e4a68e0702e4a60e0702e8a5ae0702e8a54e0702eca4ce0702f0a46e0702f4a3ee0702fca36e070300a2ee07030ca26e07031ca1ee07032ca16e070340a0ee07034ca06e0703589fce0703609f4e0703609eae0703609e2e0703609dae0703649d4e0703649cee371b81c0da371b81c0dd20000000000000000000000000000072381c0d3275381c0cb276b81c0c6277b81c0c1278b81c0bd279381c0ba279b81c0b7279b81c0b4279b81c0b1279b81c0af279381c0ac279381c0aa278b81c0a8277b81c0a6277381c0a4276381c0a2274b81c0a1273b81c09f271b81c09d26f26c5aa9a165a6058c961622545dae07036d90ae572511ece07034d9cb158a4d1fce0703359ab95ca994c92582381c0cc662e170a4522693490685381c0b85c23ce20e0702dd6e8e38ab81c0b75ba34e34e0702dd6e8d38fb81c0b75ba34e46e0702dd6e8d394381c08d296381c08e298381c08e29a381c08f29bb81c09029db81c09129f381c0922a0b81c0932a1b81c0952a3381c0962a4381c0982a5b81c09a2a6b81c09c2a7b81c09e2a8b81c0a02a9b81c0a22aa381c0a52aab81c0a82ab381c0ab2abb81c0ad2ac381c0b02acb81c0b32ad381c0b62ad381c0b92adb81c0bc2adb81c0c02adb81c0c32adb81c0c62ad381c0c92ad381c0cd2ad381c0d12acb81c0d42ac381c0d82abb81c0dc2ab3846aae71a9bbc6a4f71a83f869d051a5c3468f1573381c0d73a1471d6e07033ce772677381c0c9378b81c0c527a381c0c127b381c0be27c381c0bb27d381c0b927e381c0b627eb81c0b527f381c0b327fb81c0b3280381c0b2280381c0b2280b81c0b2280b81c0b2280b81c0b3280b81c0b4280b81c0b5280b81c0b7280b81c0b9280b81c0ce672ece02e07033d9ebd380b81c0cf67af8e00e070341a0c8642fd1fee0703009fce0703049fae0703089f8e07030c9f6e0703149f4e0703189f2e0703209f0e070324a77227bb81c0cb3a1465ece070330e8f117ab81c0ce3a5c29eceb75b81c0d04a7c09f0e070344ea5198cbf1f8e07034d2ab1a8d3f5fae07034d2b11c8e3f9fce0703512b51d8eb81c0d43aec7a3ce07034cebf1f8fb81c0d33b0c8240e070350ec72190b81c0d43b2c8a44e070354ecf2391b81c0d73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨16,32,432,472,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26354 :=
  Segment.checked (readColumns 256 0x71381c0dd6ba04db67e16e1ec5c079172381c077273b81c076274b81c074276381c073277b81c072278b81c07127a381c07027bb81c06f27cb81c06f27e381c06e27fb81c06e281381c06e282381c06e283b81c06f285381c06f286b81c070288381c070289b81c07128b381c07228cb81c07328e381c07428fb81c075291b81c076293381c078295381c07a296381c07d297b81c07f298b81c08229a381c08529b381c08729cb81c08a29e381c08d29fb81c08f2a1381c0922a2b81c0952a3b81c0982a5381c09c2a6b81c09f2a7c5e2ee070288ea5198cb81c0a63aa46a34e0702a8eab1a8d381c0ae3abc6e36e0702c8eb11c8e3f9fce0702dd2b31c8e3f9fce0702f12b51d8ebf9fce0703092b6f778381c0c83ae4a652f774381c0d04aecaa54f871b81c0db4af3e46bcf61af3b06bce070378abae070360abae070350ab8e070340ab8e070330ab6e070320ab4e070314ab2e070308ab0e0702fcaaee0702f4aace0702e8aa8e0702e0aa6e0702d8aa2e0702d0a9ee0702c8a9ce0702c0a98e0702b8a94e0702b0a90e0702aca8ce0702a4a88e0702a0a84e070298a80e070294a7ae070290a74e07028ca6ee07028ca68e07028ca62e070288a5ce070288a54e07028ca4ee07028ca46e07028ca40e07028ca38e070290a32e070294a2ae070298a22e07029ca1ce0702a4a14e0703198cab383381c0c763ab4e04e07032190b037f381c0ca652d0df4e0703359aba37b381c0d0279381c0d6276b81c0d9274b81c0dc272381c0de2000000000000000000000000000000000073381c0cd275381c0c6276b81c0c1277b81c0bd278381c0b9278381c0b6278381c0b3278381c0b0277b81c0ae277381c0ab276b81c0a9275b81c0a6274b81c0a4273b81c0a1271b81c09e26da7059c9916525c59ab158a549d2e070371a293378b81c0d76bb49a4cd66ae5729167bb81c0cc662e1708f47eb81c0cc662dd6e8d481381c0b65b230e0ee0702d96c8b386381c0b55aa28e22e0702d56a8a38ab81c08a28cb81c08a28eb81c08a290b81c08a292b81c08b294b81c08b296b81c08c298381c08c299b81c08d29bb81c08e29d381c08e29eb81c08f2a0381c0912a1b81c0922a2b81c0932a4381c0942a5381c0962a6381c0982a7381c09a2a8381c09c2a8b81c09f2a9b81c0a22aa381c0a42aab81c0a72ab381c0aa2abb81c0ad2ac381c0b02acb81c0b32acb81c0b62acb81c0ba2ad381c0bd2ad381c0c02ad381c0c42ad381c0c72acb81c0cb2acb81c0cf2ac381c0d32ac381c0d72abb81c0dc2ab3946aaf31aa3e86a6fe1a8ca250ff71b81c0d94a7c9e4f0073b81c0d24a6c9e4f0175b81c0cc4a5409dee07031ce91037a381c0c33a3415f0e0702fce8724924562b0d86c2613067eb81c0bc7a048e47158ac3a1d0781381c0b969ec3a1d088440a04f77bb81c0b769cc8a45178bc3219068340602f67b381c0b489a48e471b8dc4e12e0702c96571e84381c0b0384381c0af283b81c0ad283381c0ac283381c0ab282b81c0aa281b81c0a9281381c0a8280b81c0a827fb81c0a727f381c0a727e381c0a727d381c0a627c381c0a627b381c0a5279b81c0aa278b81c0b5278381c0c0277381c0c8277381c0ce276b81c0d96cb44dd8e07034c9d8e07034c9d6e0703509d4e0703549d4e0703589d2e07035c9d0e0703609cee0703649cee0703689cce0703689cae07036ca471072381c0dc396c11c8e070374e66fb71b81c0de39c3d1c4e070378e78ee71381c0de3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨16,32,432,472,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 27839 :=
  Segment.checked (readColumns 256 0x1c4e070379ac6e36d1b05b86a1701a05c8e07019c9cee0701989d2e0701909d8e07018c9dce07018c9e2e0701889e6e0701849ece0701849f2e0701849f6e0701849fce070184a02e070184a08e070184a0ee070188a12e070188a18e07018ca1ee070190a24e070194a2ae070198a30e07019ca38e0701a0a3ee0701a4a46e0701aca4ee0701b4a56e0701bca5ce0701c8a62e0701d4a66e0701dca6ce0701e8a72e0701f4a78e070200a7ee07020ca86e070218a8ce070224a92e070234a96e070240a9d178bb81c0933a846230e07025cea7198cb81c09b3aa46a34e07027cead1b8db81c0a33ac526933a9d47238e07029d6b31c8e3f9fce0702b12b73c9e4763afe7f381c0b15ae4f67b1e8f3fdfee0702d96bb1e8f3fdfeef77b81c0bd5af4b65afc78b81c0c44afcba5cfe75381c0cc4b03f9c8e070360ec2fc1b0bdc6c2ee1b0b8c6c2e070370ac0e070360ac0e07034cabee070340abee070330abce070324abae070318ab8e07030cab6e070304ab4e0702f8ab2e0702f0aaee0702e8aace0702e0aa8e0702d8aa6e0702d0aa2e0702c8a9ee0702c0a9ce0702bca98e0702b4a94e0702b0a90e0702aca8ae0702a8a86e0702a0a80e0702a0a7ae07029ca74e07029ca6ee07029ca68e07029ca60e07029ca5ae07029ca52e0702a0a4ce0702a0a44e0702a4a3ee0702a8a36e0702aca2ee0702b0a26e0702b8a1ee07032190b0385b81c0ca652d0e0ee07033198b8381b81c0d0682fcdfce0703389f4e07034c9eae0703589e0e0703649d6e07036c9cce07037480000000000000000000000000000000000001c0cc172381c0c5273381c0c0274381c0bc274381c0b8274381c0b5274381c0b2273b81c0af273381c0ac272381c0aa27029c5b8a4169a885969f16327458a9c175b81c0db64ac9649a47a381c0d467ad168a6532615f6e0703399cbb5daa552a050259a02e0703359aba5d25120ce0702e57292385b81c0b95ca44e20e0702e1709038ab81c0b85c23ce34e0702dd6e8e38f381c08e291381c08f293b81c08f295b81c08f297381c08f299381c09029b381c09029cb81c09129eb81c0922a0381c0922a1b81c0932a3381c0952a4381c0962a5b81c0972a7381c0982a8381c09a2a9381c09c2aa381c09e2aab81c0a02abb81c0a32ac381c0a52acb81c0a82ad381c0ab2adb81c0ae2ae381c0b12aeb81c0b42af381c0b72af381c0ba2af381c0bd2afb81c0c12afb81c0c42afb81c0c72afb81c0cb2af381c0cf2af381c0d32aeb81c0d72aeb81c0db2ae3846b6ea1ad3d06b2fb1ac4046ad0572b81c0d73aa421d4e070338ea32d96c25dce07031d29f2c96429e4e0703092992b95c2dece0702f52952a9542df4e0702e528f389c4a6530c7eb81c0b65a24f67b369b4a6530e80b81c0b26a0c4208e0702bce7b1383b81c0ad39cc6210e0702a8e652084b81c0a8384b81c0a6284b81c0a4284b81c0a2284381c0a0283b81c09f283b81c09d283381c09c282b81c09a282381c098281381c096280b81c093280381c09027f381c08d27e381c08927db81c08827cb81c08827c381c0b45a220deee0702d1688837b381c0bc59220deae07034da6c5552251e8e070355aac9532291e6e07032d448c379381c0cd4fa3cde0e0703393693377b81c0d0277381c0d1276b81c0d3276381c0d4299469d6e070358e751074b81c0d739fc25d0e070364e870373b81c0da3a3bf5cce07036ce94f872381c0dc3a6bcdc6e070374ea0ee71b81c0de3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨16,32,432,472,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27350 :=
  Segment.checked (readColumns 256 0x71381c0de6a998db26416d9885be61172381c05f273381c05e274b81c05d275b81c05c277381c05c278381c05b279b81c05b27ab81c05b27c381c05a27d381c05a27eb81c05b280381c05b281381c05b282b81c05c283b81c05c285381c05d286b81c05e287b81c05f289381c06028ab81c06228c381c06328db81c06528f381c066291381c068292b81c06b294381c06e295381c071296b81c074298381c077299b81c07a29bb81c07d29db81c08029fb81c0832a1381c0862a344e26e070228e93148a381c08d3a645a2ce070244e9d178bb81c0953a8c6230e070260ea74ba5d1289369b46632e070271aab46a34de6f1a8d381c0a15ab4e2711b8dbf5fae0702956b13a9d47238fe7f381c0aa5ad4ee771d8ebf9fce0702bd6b71d8ec361b0582c0602fe7f381c0b57aecc663057b381c0bb4af41de0e070308ebf0675b81c0cb3b0411cae070360ec3001b0bec6c2f31b0ba46c2e11b0b81c0dc2b0381c0d82b0381c0d42afb81c0d02afb81c0cd2af381c0ca2aeb81c0c82ae381c0c52adb81c0c22ad381c0c02ac381c0be2abb81c0bc2ab381c0ba2aa381c0b82a9b81c0b62a8b81c0b52a7b81c0b32a6b81c0b22a5b81c0b02a4b81c0af2a3b81c0ae2a2b81c0ad2a1381c0ac29fb81c0ac29e381c0ab29cb81c0ab29b381c0ab299b81c0ab297b81c0ac296381c0ac294381c0ac292b81c0ad290b81c0ae28eb81c0b028cb81c0b128ab81c0ca652cce22e07033198b7386b81c0ce672ece12e070310a08e070330a00e0703449f6e0703509ece07035c9e2e0703649d8e0703689cce070374800000000000000000000000000000000000000001b0cb16e3145bac016eaf45b8ba16d2dc5acb51672c858caf160aac57aa915d2a05d8e07036d76a637a381c0d6622d168a347e381c0d06833198c86430180b0582a150a0881381c0d0682fd7e9d484381c0bd5ea68e1ae0702f17897389381c0bb5da58e2ee0702e9749438e381c0ba5d250e40e0702e97493392b81c093294b81c093296b81c093298b81c09429ab81c09429c381c09429e381c09529fb81c0962a1381c0962a2b81c0972a4381c0982a5b81c09a2a7381c09b2a8381c09c2a9381c09e2aa381c09f2ab381c0a22ac381c0a42acb81c0a72ad381c0a92ae381c0ac2aeb81c0af2af381c0b22af381c0b42afb81c0b72b0381c0bb2b0381c0be2b0381c0c12b0381c0c42b0381c0c82b0381c0cb2b0381c0cf2b0381c0d32afb81c0d72afb81c0db2af3806bae71ae3bc6b6f81ad3fc6b1061ab42dcce070358ea91075b81c0cd3a8c4ddee070318e9d1679381c0c13a5c65ece0702f0e8f3198c6df2e0702e12873098475f8e0702d127d2f97c85fce0702c526f2580b81c0ad381b81c0ab282381c0a8282b81c0a6283381c0a4283381c0a2283b81c0a0283b81c09e283381c09c283381c09a283381c099282b81c097282381c095281b81c092281381c08f281381c08b280381c08727fb81c08327f381c08227e381c0b158a04df6e0702c5628137d381c0b058200df2e07032190bc5e2c1608057c381c0d168b05548047b381c0d369b194c8047ab81c0c952204de8e0703294482379b81c0cc50a0cde2e0703394084378381c0d04fa18ddee0703453c8939dcce672c96475dae07034d388c6a0c55d8e070354e8d0e75381c0d63a5425d2e070360e9b0374381c0d93a83f9cce070368ea6f972b81c0dc3ab3d1c8e070374eb0ef71b81c0de3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨16,32,472,512,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26372 :=
  Segment.checked (readColumns 256 0x5b2885849816424c598ad56a3899c8b171381c0de68a20dc6e07032994b359a191cae0702109d0e0702089d4e0702049dae0701fc9dee0701f89e4e0701f89e8e0701f49eee0701f49f4e0701f49f8e0701f49fee0701f4a04e0701f4a0ae0701f4a10e0701f8a16e0701fca1ce0701fca22e070200a28e070208a30e070210a36e070218a3ae070224a40e07022ca46e070238a4ce070240a52e070248a5ae070254a62e07025ca6ae070268a72e070270a7ae07027ca82e070288a891289381c0a43a3c4e26e07029ce95158ab81c0ab3a645a2ce0702b8e9d178bb81c0b23a846230e0702d8ea5198cbf1f8e0702e92a7198cbf1f8e0702fd2ab379bc6a34fd7ebe5f2f57abb9dce0703122ad28943e9dae0703292af28943e9d0e0703452b32994be9c6e07036d2b4fa1ad3dc6b6ee1adb806b8e070364ab8e070350ab8e070340ab8e070330ab8e070320ab8e070310ab6e070304ab6e0702f4ab4e0702e8ab2e0702dcab0e0702d4aace0702c8aaae0702c0aa8e0702b4aa4e0702acaa2e0702a4a9ee07029ca9ae070294a96e07028ca92e070284a8ee070280a8ae070278a86e070270a80e07026ca7ae070268a76e070268a70e070264a68e070260a62e070260a5ce070260a56e07025ca4ee07025ca48e07025ca40e07025ca3ae07025ca32e070260a2ae070260a22e070264a1ae070268a12e0702f97c9b382b81c0be5f270e00e0702fd7e9e37e381c0c060280deee070345a2c26128d1e4e070349a4c46229d1dae0703659eab373381c0de64ac8c000000000000000000000000000000000000000000000000000176b2174381c0dd632acddee07036196a537a381c0d168b359ac964b0582a167d381c0d0682fd7e9d47fb81c0bd5ea68e06e0702f17898384381c0bb5da58e18e0702ed7695388381c0ba5d250e28e070250a32e07024ca38e07024ca40e07024ca48e07024ca50e07024ca58e07024ca5ee07024ca66e070250a6ce070250a72e070254a78e070254a7ee070258a84e07025ca8ae070260a90e070268a94e07026ca98e070274a9ce07027caa0e070284aa4e07028caa8e070294aaae07029caaee0702a4ab0e0702acab4e0702b8ab6e0702c4ab8e0702ccabae0702dcabae0702e8abce0702f4abce070304abce070310abce070320abce070330abce070340abce070350abce070364abae01aebc06b8f71adbe86b52994be5c8e0703652b12994be9d2e0703412af28943e9dee0703252ab1a8d3f5faf57abb9dce070311aa91a8d3f5fae0702fd2a5198cbf1f8e0702ed2a1188c381c0b73a745e2ee0702cce99168b381c0b03a54562ae0702b0e8f1389b81c0aa3a1c4622e07029ce80e070290a76e070288a6ee07027ca64e070274a5ae07026ca50e070264a48e07025ca40e070254a3ae07024ca34e070244a2ee070238a2ae070230a24e070228a1ce07021ca16e070218a10e070218a0ae070214a04e0702149fee0702149f8e0702109f4e0702109eee0702149e8e0702149e4e0702149dee0702cd6686376b81c0b45a21cdd4e07032994b45a2211d0e070339888a373381c0d65fa30dcae0703697a8e372b81c0db5da44dc8e0703717095371b81c0dc5aa68dc4e0703755aa3371381c0de20) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨16,32,472,512,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 28233 :=
  Segment.checked (readColumns 256 0x9cc1d668c29ac2d7686297c4584822641f859aa4521ec99e791681dc5c4e070379a275371b81c0de6f371a873472381c0a9549c8dcce0701c49d0e0701c09d4e0701bc9dae0701b89dee0701b49e4e0701b49e8e0701b49eee0701b49f2e0701b49f8e0701b49fee0701b8a02e0701b8a08e0701bca0ee0701c0a14e0701c4a1ae0701c8a20e0701cca26e0701d4a2ee0701dca34e0701e8a38e0701f4a3ee0701fca44e070208a4ae070214a54e070220a5ee070228a68e070234a72e070240a7d0f87b81c0933a0c4220e070258e8b1289381c0993a3c4e26e070270e95158ab81c0a03a645a2ce07028ce9d178bb81c0a73a846230fc7e381c0ab4a946632fc7e381c0af4aa4de6f1a8d3f5fae0702d16ad389c46e36fd7eb81c0b95abcae56ff7ab81c0bf4accb65b0177b81c0c54ad409d4e070334eb90072381c0d83aebf46bcf81af3c06bee51afb81c0dd2afb81c0d82b0381c0d42b0381c0d02b0381c0cc2afb81c0c82afb81c0c52afb81c0c12af381c0be2aeb81c0bb2ae381c0b92adb81c0b62ad381c0b42ac381c0b12abb81c0af2aab81c0ad2aa381c0ab2a9381c0a92a8381c0a72a7b81c0a52a6b81c0a42a5b81c0a22a4381c0a12a3381c0a02a1b81c09f2a0381c09e29eb81c09d29d381c09d29bb81c09c299b81c09c298381c09c296b81c09c294b81c09c292b81c09c291381c09c28f381c09d28d381c09d28b381c09e289381c0c06027ce1ae07030180a0384b81c0c160a88e08e07030d86a537fb81c0c4622a0df4e07034da6c6632b11eae07034d98b3377b81c0d9273b81c0dd20000000000000000000000000000000000000000000000000000075381c0db278b81c0d827c381c0d2632b8dfae070349a4c4622a1206e07030984a3384381c0c060280e18e0702fd7e9d388b81c0be5f26ce2ae0702f57a9a38d381c0bd5ea64e3ce070260a44e070260a4ce070260a54e07025ca5ce07025ca64e07025ca6ae07025ca72e070260a78e070260a7ee070264a84e070268a8ae070268a90e07026ca96e070270a9ae070278aa0e07027caa4e070284aa8e07028caace070294aaee070298ab2e0702a4ab6e0702acab8e0702b4abce0702bcabee0702c8ac0e0702d0ac2e0702dcac4e0702e8ac4e0702f8ac4e070304ac6e070310ac6e070320ac6e070330ac6e070340ac6e070350ac6e070360ac4e070378ac4e51b0bc06c2f81b03f46bd0072b81c0d63aecbe5f0175b81c0cc4adcb65b0078381c0c54ad4b258ff7b381c0bf4ac4ea751c8e3f9fce0702e96ad389c46e36fd7eb81c0b55aa46a34fd7eb81c0b04a946632e0702b0ea1188c381c0a93a745e2ee070294e99168b381c0a23a4c5228e07027ce8d1389b81c09c3a144622e070264e7d0f87b81c09739cc3218e070250e66e070244a58e07023ca4ae070230a40e070224a3ae07021ca34e070210a2ee070204a2ae0701f8a24e0701f0a1ce0701e4a16e0701e0a10e0701dca0ae0701d8a06e0701d4a00e0701d09fae0701d09f6e0701cc9f0e0701cc9ece0701cc9e6e0701cc9e2e0702a95473377b81c0aa551ccddae0702a95474375b81c0c6632ad5675474b81c0d0629d8dd0e07036db6d5611dd1cee07035d8078373381c0d9601e8dcae070369807c372381c0dc5f9f8dc6e0703757c81395469c4e07037978844) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨16,32,472,512,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 28222 :=
  Segment.checked (readColumns 256 0xa3c09747d2a241180792a0c198c7629ec29987329c4419e71298469a06f2681b45c4e070379a26c371b81c0de6f36da86a472381c0c361a954a69473381c068274381c068275381c067276381c066277b81c066278b81c066279b81c06627b381c06627c381c06727db81c06727eb81c068280381c068281381c069282381c06a283b81c06b284b81c06d286381c06e287b81c070288b81c072289b81c07528ab81c07828b381c07b28c381c07e28cb81c08128db81c08428eb81c08728fb81c08a293b81c08d29b482410b85b81c09049e4964b0e87381c0934a044220e07025ce871188b81c09a3a344e26e070274e93148a381c0a13a64fa7d3198c5a2cfb7db81c0a56a74ca65178bbedf6e0702a56a3349a462310a853f1f8e0702b5aa72d96c21fee0702c92ab2f97c29f2e0702dd2af3198c2de8e0702f52b10b77b81c0c43ad429d6e070330eb70672b81c0d83aec086bcfc1af3d06beeb1afb886c0e070374ac0e070360ac0e070350ac0e070340ac0e070330ac0e070324ac0e070314abee070308abce0702fcabae0702f4ab8e0702e8ab6e0702e0ab4e0702d4ab0e0702ccaaee0702c4aaae0702bcaa8e0702b4aa4e0702acaa0e0702a8a9ce0702a0a98e070298a94e070294a8ee070290a8ae07028ca84e070288a7ee070288a78e070284a72e070284a6ce070280a64e070280a5ee070280a56e070280a50e070280a48e070284a40e070284a38e070288a30e07030984a3389b81c0c261290e1ee07030d86a6385381c0c562aa4e0ce07031d8ead380b81c0c964ac8df8e07033d8cbd37b381c0d5278381c0d9274381c0dc20000000000000000000000000000000000000000000000000000075381c0db279381c0d827cb81c0d427fb81c0cf282381c0c8642c0e12e0703158aaa387381c0c361a94e26e07030582a238c381c0c060280e38e0702fd7e9e390381c0bf5fa74e48e070274a52e070270a58e070270a60e070270a68e07026ca70e070270a76e070270a7ce070270a84e070274a8ae070274a90e070278a96e07027ca9ae070280aa0e070284aa4e07028caa8e070294aace070298ab0e0702a0ab4e0702a8ab6e0702b0abae0702b8abce0702c4ac0e0702ccac2e0702d4ac4e0702e0ac6e0702ecac6e0702f8ac8e070304ac8e070314ac8e070320ac8e070330ac8e07033cac8e07034cac8e070360ac8e070370ac6e21b1bac6c4f51b0bf06c1021afc19cce070354ebb0975b81c0cb3adc2de0e070310eb53299429e8e0702f92b13198c29f2e0702e12ab2f97c25fee0702cd2a7369b466330a853f1f8e0702bdaa342a14d269188c42a14fc7e381c0ab7a7d06833399c5e2efb7db81c0a76a645a2ce07028ce95158ab81c0a03a344e26e070274e871188b81c09a39f49a4d0f87b81c09749bcb2592190c2e16e070251640e070244a36e070238a32e070230a30e070224a2ce070218a2ae07020ca26e070200a24e0701f4a20e0701e8a1ce0701dca18e0701d0a12e0701cca0ee0701c4a08e0701c0a04e0701bc9fee0701b89fae0701b89f6e0701b49f0e0701b49ece0701b09e8e0702994c6c379381c0a6531b0de0e0702994c6c377381c0c361a994c6c476381c0c46229d4e6d475b81c0cf619b4dd2e070369b4d4601b91d0e070359806f373b81c0d8601c0dcce070369807239748dc8e07036d807349cc55c6e070375807549fc35c4e0703797e774) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨16,32,352,512,32768,65536⟩ := (cutB 432 (cutF 49152 (cutB 392 b0_ok b1_ok) (cutB 392 (cutF 57344 b2_ok b3_ok) (cutF 57344 b4_ok b5_ok))) (cutB 472 (cutF 49152 b6_ok (cutF 57344 b7_ok b8_ok)) (cutF 49152 b9_ok (cutF 57344 b10_ok b11_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
