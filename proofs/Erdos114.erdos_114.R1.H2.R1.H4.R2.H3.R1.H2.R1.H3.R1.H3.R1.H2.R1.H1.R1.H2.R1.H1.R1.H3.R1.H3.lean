import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
def b0 : Box := ⟨64,80,352,384,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13712 :=
  Segment.checked (readColumns 128 0x1fae07031ca00e07030ca06e0702fca0ae0702eca0ee0702e0a12e0702d0a14e0702c4a16e0702b4a16e0702a8a16e0702a0a16e070294a16e07028ca16e070280a14e070278a12e070270a12e070268a10e070260a0ce070258a0ae070254a06e07024ca04e070244a00e07023c9fce0702389f8e0702309f2e07022c9eee0702249e8e0702209e0e0702189dae0702149d0e0702109c4e0702089a681167a005a4a9549fc9dae07035dacd46a345a2cb65b0180aa551fa1ece07032190af579f91fae07032190af579f5206e0702bd5e7d384381c0ae571f0e1ce0702b95c7c389b81c0ae571f0e2ee0702bd5e7d38e381c07d290381c07e292381c07f294381c080296381c081297b81c082299381c08429ab81c08529c381c08729db81c08829f381c08a2a0381c08c2a1b81c08e2a2b81c0902a3b81c0922a4b81c0942a5b81c0962a6b81c0992a7381c09c2a8381c09e2a8b81c0a12a9381c0a42a9b81c0a72aa381c0aa2aa381c0ae2aab81c0b12aab81c0b42aab81c0b72aab81c0ba2aab81c0be2aab81c0c12aab81c0c42aa381c0c82aa381c0cb2a9b81c0cf2a9381c0d22a8b81c0d62a8381c0db2a7b8069aeb1a5bd4692fb1a3c006890472381c0d93a0c92490773b81c0d349ec8e470a75381c0cf49cc8e470d76381c0cb49a445dce070324e5d1878381c0c6378b81c0c5279b81c0c3279b81c0c227a381c0c227a381c0c227a381c0c227a381c0c227a381c0c327a381c0c527a381c0c627ab81c0c827ab81c0ca27ab81c0cb27ab81c0cc27ab81c0cc27ab81c0cc27a381c0cc27a381c0cc27a381c0cc27a381c0cc279b81c0cd279b81c0cd279381c0ce279381c0cf278b81c0d0278b81c0d1279b81c0d127b381c0d2296c21fee070344e690a85381c0d039cc3218e070338e7b0e87381c0cd3a0b81c0cc2a2381c0cb2a4381c0ca2a5381c0ca2a6b81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 14755 :=
  Segment.checked (readColumns 128 0x7ab81c070279b81c06e278b81c0a6531b0ddee0702954a6a376381c0a4521a0dcee07030984a3519991ba6516e1905c6e0701889d2e0701849dce0701849e4e0701809ece07017c9f2e07017c9fae07017ca00e07017ca08e070178a0ee07017ca14e07017ca1ce07017ca22e070180a28e070180a2ee070184a34e070188a3ae07018ca42e070190a48e070194a4ee070198a54e0701a0a5ae0701a4a60e0701aca66e0701b4a6ae0701bca70e0701c4a74e0701cca78e0701d8a7ce0701e4a82e0701eca86e0701f8a8ae070204a8ee070210a92e07021ca96e070228a9ae070238a9ee070244aa2e070254aa6e070264aa91a8d381c09d3aac6a34e070288ead1b8db81c0a63abc6e36e0702aceb11c8e381c0b03ac47238fe7f381c0b64ac47238fe7f381c0bc4accea751c8e3f9fce0703096b31c8e3f9fcf67b3bddee070325ab32793bd5d0e0703452b32793bd9c4e0703752b2f71ac3cc6aee81abb81c0dd2ab381c0d82aab81c0d42aa381c0d12a9b81c0ce2a8b81c0cb2a8381c0c82a7381c0c62a6b81c0c42a5b81c0c12a5381c0c02a4381c0be2a3381c0bc2a2381c0bb2a1b81c0b92a0b81c0b829fb81c0b729eb81c0b629db81c0b529c381c0b529b381c0b429a381c0b4298b81c0b3297381c0b3295b81c0b3294381c0b4292381c0b5290b81c0b628f381c0b728d381c0b828bb81c0ba289b81c0bc287b81c0be286381c0c0284381c0c2282381c0c5280b81c0c827eb81c0cc27cb81c0d227ab81c0d7278381c0db275b81c0dd273381c0dd271b81c0dd271b81c0dd271b81c0dd271381c0dd20000000000000000075381c0da279b81c0d127c381c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨64,80,352,384,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13066 :=
  Segment.checked (readColumns 128 0x1cee07035c9dee07033c9e8e0703249eee0703109f4e0703009fae0702f09fce0702e09fee0702d4a00e0702c8a02e0702bca02e0702b0a02e0702a8a02e0702a0a00e070294a00e07028c9fee0702849fce07027c9fae0702789f8e0702709f6e0702689f2e0702649eee07025c9eae0702589e6e0702509e0e07024c9dce0702489d4e0702409cee07023c9c4e0702349ae8c16622c590891642205dce07036598aa552211eee070355aad06832994b45a2793c8777f381c0ca652cd6686482b81c0ca652cd6685485b81c0b259210e20e0702c9648438ab81c0b259210e34e0702c9648438fb81c0b259210e46e070214a50e070214a58e070218a60e07021ca66e070224a6ce070228a72e07022ca78e070234a7ee070238a84e070240a8ae070248a8ee07024ca92e070254a98e07025ca9ce070264aa0e070270aa2e070278aa6e070284aa8e070290aaae07029caace0702a8aaee0702b4ab0e0702c0ab2e0702ccab2e0702d8ab2e0702e4ab2e0702f0ab2e0702fcab2e07030cab2e070318ab2e070324ab0e070334aaee070340aace070350aaae070360aa8e070374aa6e21a8ba86a0f41a73f0699031a442868b1072b81c0d73a045dd2e070344e751e75b81c0cd376b81c0ca277b81c0c7278b81c0c4279b81c0c227a381c0c127ab81c0c027b381c0bf27bb81c0bf27c381c0be27cb81c0bf27cb81c0bf27d381c0c027d381c0c127d381c0c227d381c0c427db81c0c527db81c0d369b18df6e0703189f6e0703189f4e0703189f4e0703189f4e0703189f4e0703189f2e07031c9f0e0703209f0e0703249eee0703289eef178badd6e07032d1eee0703309eee070334a631f7cb81c0ce39d449fae070338e8110883e1f0e07033928b1289381c0ce3a4c5228e070334e99168b381c0cc3a7c5e2ee070330ea5198cb81c0cb3aab81c0cb2abb81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 14655 :=
  Segment.checked (readColumns 128 0x7a381c0a351998de6e0702894464378b81c0a150988ddee0702814060376381c0c06027d3e5e473b81c0d068301809f4f9755b65b16d1685c4e0701649d2e0701609dae07015c9e2e07015c9eae0701589f0e0701589f8e0701589fee070158a04e070158a0ce070158a12e070158a18e07015ca1ee07015ca24e070160a2ae070164a30e070168a36e07016ca3ce070170a42e070178a48e07017ca4ce070184a52e070188a58e070190a5ee070198a64e0701a0a68e0701aca6ce0701b4a70e0701c0a74e0701cca78e0701d8a7ee0701e4a82e0701f0a86e0701fca8ce070208a90e070218a94e070224a9ae070234a9f178bb81c0913a8c6230e070254ea5198cb81c09a3a9c6632e070278ea91a8d381c0a33aad1a8d379bc6a34e0702a16ab1a8d3f5fae0702b92ad389c46e36fd7eb81c0b35ab4e2711b8dbf5fae0702e56af2a953f9e8e0703012af2c96405dae07031d2af0274381c0d03abc05c4e070374eaeff1abbe86acf21aab9c6aae01aa381c0db2a9b81c0d82a9381c0d42a8b81c0d12a8381c0cf2a7381c0cc2a6b81c0ca2a6381c0c82a5381c0c62a4b81c0c52a3b81c0c32a2b81c0c22a2381c0c02a1381c0bf2a0381c0be29f381c0bd29e381c0bd29d381c0bc29c381c0bb29b381c0bb299b81c0bb298b81c0bb296b81c0bb295381c0bc293b81c0bc292381c0bd290b81c0be28eb81c0bf28d381c0c128b381c0c2289b81c0c4288381c0c6286381c0c8284381c0ca282b81c0cd280b81c0d127eb81c0d627c381c0d927a381c0dc277b81c0dc274b81c0dc272381c0dc272381c0dc272381c0dc271b81c0dd271381c0de20000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨64,80,384,416,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13290 :=
  Segment.checked (readColumns 128 0x71b81c0d6276b81c0cc279381c0c527b381c0c027c381c0bc27d381c0b827e381c0b427eb81c0b127eb81c0ae27f381c0ab27f381c0a927f381c0a627eb81c0a427eb81c0a127e381c09f27db81c09d27d381c09b27c381c09927b381c09727ab81c095279381c093278381c091276b81c090275381c08e273381c08c26fa285a289166a1c5a0ab55a189d8e070365a68537a381c0c964ac9648447db81c0c964ac96483480b81c0c964ac56282483b81c0b158a04e18e0702c56281388b81c0b058200e2ae0702c1608038d381c08128f381c081291381c082293381c082295381c083297381c084299381c08529ab81c08629c381c08729e381c08829fb81c0892a1381c08a2a2381c08b2a3b81c08d2a4b81c08f2a5b81c0912a7381c0932a7b81c0952a8b81c0982a9b81c09b2aa381c09d2aab81c0a02ab381c0a32abb81c0a62ac381c0a92acb81c0ac2ad381c0af2ad381c0b32ad381c0b62adb81c0b92adb81c0bc2adb81c0c02adb81c0c32ad381c0c72ad381c0ca2ad381c0ce2acb81c0d22ac381c0d72ac381c0dc2abb8c6aaf01aa3dc6a6fa1a8c9a4cfb72381c0d74a7c964afc74b81c0d14a63f5dae07032ce94fe78b81c0c73a43fdece07030ce8b229144623088441209007db81c0c07a14462304823e1f0e0702f567f0f87c0e06f77bb81c0bb59e43a1d02813ddeee0702e5671229145e2f0c8640602f67b381c0b7799c8643188c4420ce0702d56571a82b81c0b4382381c0b3281b81c0b2281381c0b2280b81c0b227fb81c0b227f381c0b227e381c0b327db81c0b527cb81c0b727c381c0b927b381c0bd27ab81c0c127a381c0c527a381c0c8279b81c0cb279381c0cd279381c0ce278b81c0ce278b81c0cf278381c0d0277b81c0d1277b81c0d2277381c0d2276b81c0d3276381c0d4276381c0d5275b81c0d6296441d4e07035ce670775b81c0d839c3fddae07035ce78f678b81c0d63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 15103 :=
  Segment.checked (readColumns 128 0x1d4e07032190b0582011d6e07032190af579f51d4e07031d8ead569e91d4e0703198cac561dd1d0e0703198cab559d51cae07034da6c562aa9547356d9c05b66f171381c06d273b81c06c275b81c06a277381c069278b81c06827ab81c06727c381c06727db81c06627f381c066280b81c066282381c066283b81c066285381c066286b81c066288b81c06728a381c06728bb81c06828d381c06928eb81c06a290381c06b291b81c06c293381c06d295381c06f296b81c070298381c072299b81c07429ab81c07729c381c07929d381c07c29e381c07e29fb81c0812a0b81c0842a1b81c0872a3381c08a2a4381c08d2a5381c0902a6381c0942a7b81c0972a8b81c09b2a9c6632e070278eab1a8d381c0a23ab46e36e07029ceaf1b8db81c0ab3acc7238e0702c0eb51d8ebf9fce0702d52b73c9e4763afe7f381c0ba5adc763afe7f381c0c14ae47a3cff7fbddeeef77b81c0c86ae49e4ef374381c0d04ae4a250f571381c0dd4ae3d86b8f21adb986b6e070370ab4e07035cab2e070348ab2e070338aaee07032caace070320aaae070314aa8e070308aa6e0702fcaa2e0702f4aa0e0702eca9ce0702e4a9ae0702dca96e0702d4a92e0702cca90e0702c4a8ce0702c0a88e0702b8a84e0702b4a80e0702b0a7ce0702aca78e0702a8a72e0702a4a6ee0702a0a68e07029ca62e07029ca5ae07029ca54e0702a0a4ee0702a0a48e0702a0a40e0702a4a3ae0702a8a34e0702aca2ce0702b0a26e0702b4a1ee0702b8a18e0702c0a10e0702c8a08e0702d0a02e07033198b737eb81c0cd66ae8df2e070341a0bf37b381c0d46a31cde4e0703549dce0703649d4e0703709cce0703749c4e010000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨64,80,384,416,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 12277 :=
  Segment.checked (readColumns 128 0x72b81c0cc275381c0c5276b81c0c0277b81c0bc278b81c0b9279381c0b5279381c0b3279b81c0b0279b81c0ad279381c0ab279381c0a9278b81c0a6278381c0a4277b81c0a3276b81c0a1275b81c09f274b81c09d273381c09b271b81c09926ea5c5a295164a4c58a921622445dae07036990ac5623d1ece07034d9aae572391fae07033198b75ba35206e07032d96b65b22d212e0702d56a8a387381c0b55aa24e26e0702d1688838c381c0b45a220e3ae0702d16888390b81c0b45a220e4ce070220a54e070224a5ce070224a64e070228a6ce07022ca72e070230a7ae070234a80e070234a86e07023ca8ce070240a92e070244a96e07024ca9ce070254aa0e070258aa4e070260aa8e07026caaae070274aaee070280ab0e07028cab4e070294ab6e0702a0ab8e0702acab8e0702b8abae0702c4abce0702d0abce0702e0abce0702ecabee0702f8abee070304abee070314abce070320abce070330abce070340abae070350ab8e070360ab6e070370ab4e31acbb46b0f71abbf86ab031a941dcae07035cea10b74b81c0cf3a6cb65b0d76381c0ca4a54b2590f77b81c0c64a3cb2591279381c0c24a1cb259157ab81c0be49fcd66b2b95c61eee0702f16751d7cb81c0b9399495f6e0702dcdfae0702d49fce0702cc9fee0702c89fee0702c49fee0702c09fee0702c09fee0702bc9fce0702c09fce0702c09fae0702c49fae0702c89f8e0702d09f6e0702dc9f6e0702e49f6e0702f09f4e0702fc9f2e0703089f2e0703149f0e07031c9eee0703209ece0703249eae0703289eae07032c9e8e0703309e6e0703349e4e0703389e2e0703409e0e0703449dee070348a6d1a77381c0d339ec45dae070350e850a76b81c0d63a3411dae070358e92fe77381c0d63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 15032 :=
  Segment.checked (readColumns 128 0x1d4e0703419073375381c0d369b158aa9549c55d4e070349a4c46229d4e6e574b81c0d26930d86a6531b15d0e070349a4c361a954a69572b81c0db6bb51a8d06832592bb5da7d3e6786c1985b2641701885cce0701849d4e0701809dae07017c9e2e0701789e8e0701789eee0701749f4e0701749fae070174a00e070174a04e070174a0ae070174a10e070174a16e070178a1ce070178a22e07017ca28e070180a2ee070184a32e070188a38e07018ca3ee070194a44e070198a4ae0701a0a50e0701a4a56e0701aca5ce0701b8a60e0701c0a66e0701cca6ae0701d8a6ee0701e4a74e0701f0a78e0701fca7ee070208a84e070214a88e070220a8ee070230a94e07023ca99168b381c0933a745e2ee07025cea1188c381c09b3a946632e07027cea91a8d381c0a33aac6a34e0702a0ead1b8dbf5fae0702b52af1b8dbf5fae0702c92b33a9d47238fe7f381c0b85accaa54fc7ab81c0bf4ad4b258fe77381c0c64ad401d0e07033ceb70071381c0dd3adbf46b4f91ad3c06b4e41acb81c0dd2acb81c0d92ac381c0d52abb81c0d12ab381c0ce2aab81c0cb2aa381c0c82a9b81c0c62a9381c0c32a8381c0c12a7b81c0bf2a7381c0bd2a6381c0bb2a5b81c0ba2a4b81c0b82a3b81c0b72a2b81c0b52a2381c0b42a1381c0b32a0381c0b229f381c0b129db81c0b029cb81c0af29b381c0af299b81c0af298381c0af296b81c0af295381c0af293b81c0b0291b81c0b1290381c0b128eb81c0b228cb81c0b328b381c0b4289381c0b6287b81c0b7285b81c0b9283b81c0bc282381c0d0682fce00e070349a4c437e381c0ce27c381c0d427a381c0d8277b81c0da275b81c0dc273b81c0dd271b81c0de20000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨64,80,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 12313 :=
  Segment.checked (readColumns 128 0x72b81c0d0275b81c0c9277381c0c4278381c0c0279381c0bd279b81c0b927a381c0b627ab81c0b427ab81c0b127ab81c0af27a381c0ad27a381c0ab279b81c0a9279381c0a7278b81c0a6278381c0a4277b81c0a3276b81c0a1275b81c0a0274381c09f273381c09d271b81c09c26f26c5aa9a164a605849715f25457894177b81c0da5ea4cdf0e07035184aa55249200e07032d92ad56a7d3e91583b81c0cc662e170a4522693490686b81c0b85c23ce26e0702dd6e8d38c381c0b65b230e3ae0702d96c8c391381c0b65b230e4ee0702d96c8c395b81c0b65b230e5ee070234a66e070238a6ee07023ca74e070240a7ae070244a80e07024ca86e070250a8ce070254a92e07025ca96e070264a9ce070268aa0e070270aa4e070278aa8e070284aace07028caaee070298ab2e0702a4ab4e0702b0ab6e0702bcab8e0702c8ab8e0702d4abae0702e0abae0702ecabae0702f8abae070304abae070310abae070320abae07032cab8e07033cab8e070348ab6e070358ab4e070368ab2e070378aaee41ab3ac6a8f41a93f46a1041a6c2c695131a2c71cce070358e7b2675381c0d0376b81c0cb278381c0c8279381c0c527a381c0c227b381c0c027bb81c0be27cb81c0bd27d381c0bc27db81c0bb27eb81c0ba27f381c0ba27f381c0bb27fb81c0bb27fb81c0bc27fb81c0bd280381c0be280381c0be280381c0d0682fce00e070341a0c0380381c0d06832190c0480381c0c1280381c0c127fb81c0c127fb81c0c127f381c0c227eb81c0c327eb81c0c427e381c0c527db81c0c627db81c0c827e381c0c92a0485fae070328e8d177f381c0cb3a5c3604e070330e9f178bbedf6e0703312a7198cbf1f8e0703312ad1b8db81c0cc3acc7238e070330eb91e8f381c0cc3afc7e3ee070330ec32090381c0cc3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 14513 :=
  Segment.checked (readColumns 128 0x79b81c09e4f170de4e0702753a5a378b81c09c4e160ddce0702f97c9c4e15d1d6e0702f97c9b4d9551cee070361b0cf67af57a9a4d14d9b25216c9445c050174381c04f276381c04e278381c04e27a381c04d27c381c04d27db81c04d27f381c04d280b81c04d282381c04e283b81c04e285381c04f286b81c04f288381c050289381c05128ab81c05228c381c05428d381c05528eb81c056290381c058291381c05a292b81c05b293b81c05d295381c05f296381c062297381c064298381c067299381c06a299b81c06d29ab81c07029bb81c07329cb81c07729e381c07a29fb81c07e2a1381c0812a2b81c0852a445228e070224e95158ab81c08d3a645a2ce070244e9b168b381c0963a745e2ee07026ce9f178bb81c0a03a84d269188c42a14fc7e381c0a66a8cb65b0a81b81c0ab4a94be5f0d7e381c0b14a9cc6630f7b381c0b74aa441e4e0702f8ea91077381c0c63aa439d2e07033ceab0b71381c0dc3aac1c6ab021aa3ec6a8f31a9ba86a6e41a93806a2e070370aa0e070364a9ee070358a9ce070350a9ae070348a96e070340a94e070338a92e070330a8ee070328a8ce070324a88e070320a86e070318a82e070314a7ee070310a7ce070310a78e07030ca74e070308a70e070308a6ae070308a66e070308a60e070308a5ae070308a54e07030ca4ee070310a48e070310a40e070314a3ae070318a34e070320a2ee070324a26e07032ca20e070330a18e070338a12e070340a0ae070350a02e0703609f8e0703689f0e0703709e6e0703709dae07036c9cce371b81c0db372b81c0db272b81c0db272381c0dc271381c0de20000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨64,80,384,416,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 11306 :=
  Segment.checked (readColumns 128 0x6eb245c0c4171b81c0c0272381c0bc272381c0b9272381c0b7272381c0b4271b81c0b2271381c0b02702bc5bcad16d2b05a6ab1642a457ea715d29456ca315a2885dce07036966a037bb81c0d55cab1589e47fb81c0cf60ab95c9b482b81c0ce673158abc5e2a954a150a61e16e0702ed7696388b81c0ba5d250e2ce0702e5729238db81c0b85c240e40e0702e17090392b81c0b85c23ce52e0702e1708f397381c090299381c09029b381c09029cb81c09129eb81c0922a0b81c0922a2381c0932a3b81c0942a5381c0952a6b81c0962a7b81c0982a9381c09a2aa381c09c2ab381c09e2ac381c0a02ad381c0a32adb81c0a52ae381c0a82af381c0ab2afb81c0ad2b0381c0b02b0381c0b32b0b81c0b62b1381c0b92b1381c0bc2b1381c0c02b1381c0c32b1381c0c62b1381c0ca2b1381c0cd2b0b81c0d12b0b81c0d52b0381c0d92afb81c0de2af3906baec1ae3d86b4fe1acc146ad0b1aa445cce070358ea11775381c0ce3a6c71dce070324e912178381c0c43a1c9de6e070300deae0702f49eee0702e89f2e0702dc9f6e0702d49fae0702cc9fce0702c49fee0702bca00e0702b8a02e0702b4a02e0702b4a02e0702b4a02e0702b4a02e0702b4a02e0702b8a02e0702bca02e0702c4a00e0702cca00e0702d4a00e0702dc9fee0702e89fce0702f09fce0702fc9fae070345a2c137e381c0c327db81c0c427d381c0c527cb81c0c727c381c0c827bb81c0c927b381c0cb27ab81c0cc279b81c0ce29fc8de4e07033ce8d1a78b81c0d13a5c51e0e070348e9f0e77b81c0d33a9421dee070350eab0377381c0d53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 14815 :=
  Segment.checked (readColumns 128 0x1d6e0703498468375b81c0d263a592c65475381c0d365ac562974b98d5d2e0703559cc160acd66984c1859d0e070361a2ca6530d86b55aa61305f772b81c0dc69974dac5b16b9685bc58172b81c057274b81c056276b81c055278381c055279b81c05427b381c05427c381c05427db81c05427f381c054280b81c054281b81c054283381c055284b81c055285b81c056287381c057288381c058289b81c05928ab81c05a28c381c05c28d381c05d28eb81c05f28fb81c061291381c063292381c065293b81c068294381c06a295381c06d296381c070296b81c073298381c076299381c07a29ab81c07d29cb81c08029eb81c0842a0c4220e070220e891289381c08b3a3c4e26e07023ce93148a381c0933a5c562ae07025ce9b168b381c09c3a7d06833399c5e2ee0702816a3349a462310a853f1f8e070295aa7369b466330a8541a0d0381bf1f8e0702aa2a92f97c29fae0702c12ad3198c31eee0702d92af0d79381c0bd3ac435dce070314eb10c74b81c0ce3acc21c4e070370eb3051acc006b2f91ac3bc6b0e61ac3806aee070370aace070360aace070354aaae070348aa8e07033caa6e070334aa4e070328aa2e070320a9ee070318a9ce070310a9ae070308a96e070300a94e0702fca90e0702f4a8ee0702f0a8ae0702eca86e0702e8a82e0702e0a7ee0702e0a7ae0702dca76e0702d8a70e0702d8a6ae0702d8a64e0702d8a5ee0702d8a58e0702d8a52e0702d8a4ce0702dca46e0702e0a40e0702e0a38e0702e4a32e0702e8a2ce0702eca24e0702f4a1ce0702fca14e070345a2c2383381c0c7281381c0ce27f381c0d327d381c0d627b381c0d9278b81c0da276381c0db274381c0dc271b81c0de20000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨64,72,352,384,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 12714 :=
  Segment.checked (readColumns 128 0x1b4d5171b81c0cb273381c0c5274381c0c1275381c0be275b81c0ba275b81c0b7276381c0b5276381c0b2276381c0b0275b81c0ae275b81c0ac275381c0aa274b81c0a9273b81c0a7273381c0a6272381c0a4271381c0a326fa885b6a116a2805949f1612785789d177381c0d95ba70df0e0703556a9c380b81c0d05ba6ce10e07032184ae5726521ce0702f178aa5525d228e0702ed76a954a81409658d381c0ba5d29d4e9e4f25163ee0702e97493392381c0b95ca48e52e0702e57291397381c0b85c240e64e0702e1709039b381c09129d381c09229eb81c0932a0381c0942a2381c0952a3b81c0972a5381c0982a6381c0992a7b81c09b2a8b81c09d2aa381c09f2ab381c0a12ac381c0a32ad381c0a52adb81c0a82aeb81c0ab2af381c0ad2afb81c0b02b0381c0b32b0b81c0b62b1381c0b92b1381c0bc2b1b81c0bf2b1b81c0c22b1b81c0c62b1b81c0c92b1381c0cc2b1381c0d02b0b81c0d32b0381c0d72afb81c0db2af3806bae31adba46b4f01ac3e06ab001a9c206a10f1a5c65cce070358e8b2475b81c0cf377b81c0c9279381c0c527a381c0c127bb81c0be27cb81c0bb27db81c0b927e381c0b827f381c0b627fb81c0b5280b81c0b4281381c0b3281b81c0b3281b81c0b3282381c0b4282b81c0b4282b81c0b5282b81c0b6283381c0b7283381c0cc662dce0ce07033198b8383381c0cd66ae4e0ce0702e8a0ce0702e8a0ce0702e8a0ae0702eca0afb7dbc9e4e0702f120af279381c0bd382bc9e4e0702f8e0ce0702fca832b83381c0c13a548210e070308ea1188c446230a853f1f8e070311aa91a8d3f5fae0703152b11c8e381c0c63ae47a3ce07031cebf1f8fb81c0c73b148642e070320ecb2291381c0c83b449248e070320ed52592b81c0c83b649a4ce070320edd2793b81c0c93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 14921 :=
  Segment.checked (readColumns 128 0x7b381c0984c140deae07025d2e4e379b81c0964b130de2e0702ed76964b12d1dae0702ed76954a9251d2e0703359aba5d251284856d11c5c046173b81c045276381c044278381c04427a381c04327c381c04327db81c04327f381c043280b81c043282381c044283b81c044285381c045286b81c045288381c046289381c04728ab81c04828c381c04928d381c04b28e381c04c28fb81c04e290b81c050291b81c052292b81c054293b81c056294b81c058295b81c05b296381c05e297381c060297b81c064298381c067298b81c06a299b81c06d29ab81c07129c381c07429db81c07829fc9e4f0f87b81c07c4a1caa551188b81c0804a2c4a24e070210e8f1389b81c0893a445228e070234e953c9e4be5f229146e37158ab81c0927a5cca651a87b81c0984a6cd2691c84381c09d4a747a06e070288e9f1f7fb81c0a83a8c79f4e0702b8ea51c7bb81c0b53a9c69e6e0702f0ea71677b81c0c43aa449d4e070334eab0c71b81c0db3aac186aaff1aabe06aaf01aa3a86a8e51a9b886a6e01a9381c0dc2a8b81c0da2a8381c0d72a7b81c0d52a7381c0d32a6b81c0d22a5b81c0d02a5381c0ce2a4b81c0cd2a3b81c0cc2a3381c0cb2a2381c0ca2a1b81c0c92a0b81c0c829fb81c0c729eb81c0c629db81c0c629cb81c0c629b381c0c529a381c0c5298b81c0c6297381c0c6295b81c0c6294381c0c7292b81c0c8291381c0c928fb81c0ca28e381c0cb28c381c0cc28ab81c0ce289381c0cf287381c0d2285381c0d6283381c0d8281381c0da27eb81c0d927cb81c0d8279b81c0d827739dcee070360dd4e572b81c0d9374391c8e070364dcce371b81c0db371b81c0dd20000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨72,80,352,384,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 12453 :=
  Segment.checked (readColumns 128 0x1c0ca171b81c0c5273381c0c0273b81c0bd274381c0ba274b81c0b7274b81c0b4274b81c0b2274b81c0b0274381c0ae273b81c0ac273381c0aa272b81c0a9272381c0a7271381c0a62702945b8a416c2885a0a116328057e9f15ca785e0e070361689e37d381c0d459278e04e07033d689c384b81c0c8602b95c9b487b81c0bc5e2a9549848ab81c0bb5daa552a050259636e0702ed7695390381c0ba5d24ce4ae0702e57292395381c0b95ca44e5ee0702e17090399b81c0b85c240e6ee070244a76e070248a7ce07024ca84e070250a8ae070254a90e070258a96e070260a9ce070264aa0e07026caa6e070270aaae070278aaee070280ab2e070288ab6e070294abae07029cabce0702a8ac0e0702b4ac2e0702c0ac4e0702c8ac6e0702d4ac6e0702e0ac8e0702ecac8e0702fcac8e070308ac8e070314ac8e070320ac8e070330ac8e07033cac6e07034cac4e070358ac2e070368ac0e070378abee31af3a06b8ef1ad3dc6b0ff1ab41c6a70f1a7c61cee070350e952176381c0cd3a0cb5dee070320de4e0703109eae0703009eee0702f49f2e0702e89f6e0702e09fae0702d89fce0702d4a00e0702d0a02e0702cca04e0702c8a06e0702c8a08e0702c8a0ae0702c8a0ae0702cca0ae0702cca0ce0702d0a0ce0702d4a0ce0702d8a0ce07033198b7383381c0cc662e0e0ce0703359ab9383381c0ba283381c0ba282b81c0bb282c0200fb7dbc9e4e0702f1608e0702f4a08f279381c0be3823c9e4e0702fce08e070304a8b2982381c0c23a6c7e0ae070310ea51684381c0c53ab46e36fd7eb81c0c64ad4763afe7f381c0c74aec7a3cff7fb81c0c84b0482410080381c0c84b1c8642e070324ecd2391b81c0c93b4c9248e070324ed72592b81c0c93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 15019 :=
  Segment.checked (readColumns 128 0x7b381c09a4d14cdeae070265325137a381c0984c13cde4e0702f178974b9351e0e0702ed76964b1311d8e0703399cbb5da552a4a573b81c0d76bb399cbb5da552a4966c9205c047174381c046276381c045278381c04527a381c04427bb81c04427db81c04427f381c044280b81c044282381c044283b81c045285381c045286381c046287b81c047289381c04828a381c04928bb81c04a28cb81c04c28db81c04d28f381c04f290381c050291381c052292381c054293381c057294381c059295381c05b295b81c05e296b81c061297381c064297b81c067298381c06b299381c06e299b81c07229b381c07529d381c07929f49a4d0f87b81c07d4a0ca2511088381c0814a244a24e070214e8d1389b81c0893a44ee772e9745228e0702396933b9dcba5d2190c6a35148a381c0937a5cca651a86b81c0984a64d2691c83b81c09e4a747e04e07028ce9f1f7f381c0a93a8479f4e0702bcea31c7b381c0b63a9465e4e0702f4ea71677381c0c53aa445d2e07033cea90b1aa4146a8fe1aa3d86a8ee1aa3a46a6e41a9b846a4e070378aa2e07036caa0e070364a9ee07035ca9ce070354a9ae07034ca98e070344a96e07033ca94e070338a90e070330a8ee07032ca8ae070328a88e070320a84e07031ca80e07031ca7ee070318a7ae070314a76e070314a70e070310a6ce070310a66e070310a60e070310a5ce070310a56e070314a50e070314a4ae070318a44e07031ca3ee070320a38e070324a30e070328a2ae070330a22e070334a1ce07033ca14e07034ca0ce070358a04e0703649fce0703649f2e0703649e8e0703609dee0703609d6e572b81c0d9374391c8e070368dcce371b81c0db371381c0de2000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨64,72,384,416,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 11780 :=
  Segment.checked (readColumns 128 0x1aec616d3045b6bd16dae85b6b816d2d85b0b416aacc5a0b21632c8576b210076b81c0da27bb81c0d527fb81c0d1283381c0cc286b81c0c160ac964aa55289626e0702fd7eaf57a9d4e9e58c381c0be5f26ce3ce0702f17898391b81c0bb5da58e4ee0702e97494396381c0ba5d250e60e0702e9749339ab81c0ba5d24ce72e07024ca7ae070250a80e070250a88e070254a8ee070258a94e07025ca9ae070260aa0e070264aa6e07026caaae070270ab0e070278ab4e070280ab8e070288abae070294abee07029cac2e0702a8ac4e0702b0ac6e0702bcac8e0702c8acae0702d4acce0702e0acce0702ecacee0702f8acee070304acee070310acee070320acee07032cacee070338acce070348acce070358acae070364ac8e070378ac6e21b13a06c2ef1afbe06bb001adc206b31073381c0d63aac5dd6e070334ea51e77b81c0c73a6c95e4e070308e8d2e7ab81c0bd37bb81c0b927d381c0b627e381c0b327f381c0b027fb81c0ae280b81c0ac281381c0aa282381c0a8282381c0a7282b81c0a6283381c0a5283381c0a5283381c0a5283b81c0a5283b81c0a6283b81c0a6283b81c0a8283381c0a9283381c0ab283381c0ae282b81c0b0282b81c0b4282381c0b7281b81c0cd66ae8e04e0703399cbc380b81c0be280381c0bf27fb81c0c127f381c0c227eb81c0c42a34a9f6e070318e9b227d381c0c73a946df2e070324ead157c381c0cb3acc3df0e070334ebb097bb81c0ce3b0411f0e070340ec52190c0200f87c3c1e0e070341acb229140602f078381c0d15) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 15229 :=
  Segment.checked (readColumns 128 0x77b81c0d0682fd7e9d4e9655dce07033d9ebe5f2713857576b81c0cf67af97c9b4d9555d8e07033d9ebd5ea693453575381c0d86c33d9ebd5ea653251673b81c0da6b140db093499389ba4d172b81c04c274b81c04b276b81c04a278381c04a279b81c04927b381c04927cb81c04927e381c04927fb81c049280b81c049282381c04a283381c04a284b81c04b285b81c04c287381c04c288381c04e289381c04f28ab81c05028bb81c05228cb81c05328db81c05528eb81c05728fb81c059290b81c05b291b81c05d292b81c060293381c063293b81c066294381c069294381c06c294b81c070295381c073296381c077297381c07a29ac2a14e0701f8e792592c3a1ce070209281289444220e07021928741a0cfe7f3c9e4da6d2a954763b1188b81c08a9a2cae571e8f44a24e07023d6913c9e4c261249247a3d188b381c0937a5cca651a87381c0984a6cd2691b84381c09d4a847208e070288ea51c7fb81c0a73aa46df6e0702b4eab197bb81c0b43ab45de6e0702eceaf1477b81c0c33ac43dd4e070334eb30a71b81c0db3acc106b2fd1acbd06b2ec1acb986b2e21acb81c0de2ac381c0db2abb81c0d82abb81c0d52ab381c0d32aab81c0d02aa381c0ce2a9b81c0cc2a9381c0ca2a8b81c0c82a8381c0c62a7381c0c42a6b81c0c32a5b81c0c12a5381c0c02a4381c0bf2a3381c0be2a2381c0bc2a1381c0bc2a0381c0bb29f381c0ba29db81c0ba29cb81c0b929b381c0b9299b81c0b9298381c0b9296b81c0ba295381c0ba293b81c0bb292381c0bb290b81c0bc28eb81c0bd28d381c0be28b381c0c0289381c0c3287381c0c7285381c0cc283381c0d1281381c0d427f381c0d627cb81c0d727a381c0d8277b81c0d9275381c0da272381c0dd20000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨72,80,384,416,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 11564 :=
  Segment.checked (readColumns 128 0x1a8c416ab005acbd16aaec5a6b9167ae058cb91000077b81c0d927cb81c0d5280b81c0d0284381c0cb287381c0c4623057ebd5ead96caf57a9de28e07030180b0582a150a452281a32e0702f97c9c38fb81c0bd5ea64e48e0702f17897394381c0bb5da54e5ae0702e97494398b81c0ba5d24ce6ce0702e9749339d381c09429eb81c0942a0b81c0942a2b81c0952a4381c0962a5b81c0972a7b81c0982a8b81c0992aa381c09a2abb81c09c2acb81c09e2adb81c0a02aeb81c0a22afb81c0a42b0381c0a72b1381c0a92b1b81c0ac2b2b81c0af2b3381c0b12b3b81c0b42b3b81c0b72b4381c0ba2b4381c0bd2b4b81c0c12b4b81c0c42b4b81c0c72b4b81c0ca2b4381c0ce2b4381c0d22b4381c0d52b3b81c0d92b3381c0dd2b2b886c8e81b1bbc6c2f81afc006bd081adc41cee070350eb11776381c0cc3aac75e0e070314ea12379b81c0c03a5ca9ece0702f0e87347c381c0b837d381c0b527e381c0b227f381c0af280381c0ad281381c0ab281b81c0a9282381c0a7282b81c0a6283381c0a5283381c0a4283b81c0a3283b81c0a3283b81c0a3283b81c0a3283b81c0a4283b81c0a5283b81c0a7283381c0a9283381c0ab282b81c0ae282b81c0b2282381c0b6281b81c0b9281381c0ce672ece02e07033d9ebd380381c0bf27fb81c0c127f381c0c227e381c0c429ecd1f6e070314e93277d381c0c73a7c81f2e070324ea7197bb81c0cb3abc51ece070330eb70e7ab81c0ce3af425e8e070340ec3047a381c0d13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 15196 :=
  Segment.checked (readColumns 128 0x1dce070335825d377381c0cd63241205a476b81c0cd65abd5e92491615d8e07033d9ebe5f26d3656575b81c0d368b0984b25924d2654674b81c0d86914cdcae070371aa5136b1405bc4e172b81c04d274b81c04c276381c04c278381c04b279b81c04a27b381c04a27c381c04a27db81c04a27f381c04a280381c04a281b81c04b282b81c04b284381c04c285381c04c286b81c04d287b81c04e288b81c05028a381c05128b381c05228c381c05428d381c05628e381c05828f381c05a290381c05c291381c05e291b81c061292381c064292b81c067293381c06a293381c06d293b81c071294381c074294381c078295381c07b298381c07f29ccb65b229143218e07020d67b2592c3a1ce07021d281289448a451c8e44220e07022da873c9e4da6d2a954763b1188b81c0907a34c6631c88b81c0944a4cca651c86381c0994a64d2691d83b81c09e4a747a04e07028cea11d7f381c0a83a9471f4e0702b8ea9197b381c0b53ab459e4e0702f0ead1377381c0c43abc39d2e07033ceb1091ac40c6b0fb1ac3c86b0eb1ac3946b0e11ac381c0dd2abb81c0da2abb81c0d72ab381c0d52aab81c0d22aa381c0d02a9b81c0cd2a9381c0cb2a8b81c0c92a8381c0c72a7b81c0c52a7381c0c42a6381c0c22a5b81c0c02a4b81c0bf2a3b81c0be2a3381c0bd2a2381c0bc2a1381c0bb2a0381c0ba29eb81c0b929db81c0b929c381c0b829ab81c0b8299b81c0b8298381c0b8296b81c0b8295381c0b9293b81c0b9291b81c0ba290381c0bb28eb81c0bc28cb81c0bd28b381c0be289381c0d068300e1ce070349a4c3385381c0c9283381c0ce281381c0d327eb81c0d527cb81c0d727a381c0d8277b81c0d9274b81c0db271381c0de2000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨64,80,352,416,32768,81920⟩ := (cutF 57344 (cutB 384 (cutF 45056 b0_ok b1_ok) (cutF 45056 b2_ok b3_ok)) (cutF 69632 (cutB 384 b4_ok b5_ok) (cutB 384 (cutA 72 b6_ok b7_ok) (cutA 72 b8_ok b9_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
