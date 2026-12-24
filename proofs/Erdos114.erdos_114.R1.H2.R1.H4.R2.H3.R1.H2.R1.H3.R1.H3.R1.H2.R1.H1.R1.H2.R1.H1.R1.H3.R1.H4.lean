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
def b0 : Box := ⟨64,80,416,464,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26627 :=
  Segment.checked (readColumns 256 0x73381c0da272b81c0db272381c0dc271b81c0dd271381c0de25ca6458692165a305a88816da145c4e0702089c8e0701fc9cce0701f49d0e0701ec9d6e0701e89dae0701e09e0e0701dc9e4e0701d89eae0701d49eee0701d49f4e0701d09fae0701d0a00e0701d0a04e0701d0a0ae0701d0a10e0701d0a18e0701d4a1ee0701d8a24e0701d8a2ae0701dca32e0701e0a3ae0701e4a42e0701eca4ae0701f4a50e070200a56e070208a5ae070214a60e07021ca66e070228a6ce070230a72e07023ca76e070248a7ce070250a82e07025ca88e070268a8ee070274a93148a381c0a13a645a2ce070290e9d178bb81c0a73a846230e0702acea3188c381c0af3a9c6632e0702ccea91a8d3f5fae0702e12ad47a3ce2711b8dbf5fae0702f5aaf399cc6e36fd7eb81c0c35ac47238fe7f3d9ecf2793bddee070325eb32793bd5d0e0703452b528943d9c4e0703752b4f71adbc86b6e61adb81c0dc2adb81c0d62adb81c0d12adb81c0cd2ad381c0ca2acb81c0c62ac381c0c32abb81c0c02ab381c0bd2aab81c0ba2aa381c0b82a9381c0b52a8b81c0b32a7b81c0b12a7381c0af2a6381c0ad2a5b81c0ab2a4b81c0a92a3b81c0a82a2b81c0a62a1b81c0a42a0b81c0a329fb81c0a229e381c0a029cb81c0a029b381c09f299b81c09f298381c09e296b81c09e295381c09e293381c09e291b81c09e290381c09f28e381c09f28cb81c09f28ab81c0a0288b81c0a1287381c0a2285381c0a3283381c0a4281381c0c361a98dfee07031188a837db81c0c562aa8deee07031d8ead379381c0c964ac4ddce070359acd168b2d96b6574b81c0db67af8dc6e01000000000000000000000000000000000000006e3385c4e0703189c8e0703009cce0702f09cce0702e09cce0702d09cce0702c49cae0702b49c6e0702a89c0a716da905a0a016527458c9b1642c56299275381c0db662c964a552a5d5e4e07034da0b25928d469c4e2519f0e0703359ab95ca491fae07033198b85c241204e0702dd6e8e383b81c0b75ba34e18e0702d96c8c388381c0b65b22ce28e0702d96c8b38cb81c08a28eb81c08a290b81c08b292b81c08b294b81c08b296b81c08b298381c08c29a381c08c29bb81c08d29db81c08e29f381c08e2a0b81c08f2a2381c0902a3b81c0922a5381c0932a6b81c0942a7b81c0962a8b81c0982a9b81c09a2aab81c09c2abb81c09e2ac381c0a12acb81c0a42ad381c0a72adb81c0aa2ae381c0ad2aeb81c0b02aeb81c0b32af381c0b62af381c0ba2afb81c0bd2afb81c0c12afb81c0c42afb81c0c82afb81c0cc2af381c0d02af381c0d42af381c0d92aeb806b8ee1adbd46b4f71acc9e4ef672b81c0d74abc9a4cf675381c0cf4aabd9e4e070324ea91a8d3f5fae0703152a5198cbf1f8e0703012a1188c3f1f8e0702f529d178bb81c0b93a645a2ce0702d8e93148a381c0b33a3c4e26e0702c4e891289381c0af3a044220e0702b0e7ae0702aca70e0702a4a66e07029ca5ae070298a4ae070290a3ce07028ca30e070288a26e070284a20e07027ca1ae070278a14e070274a0ee07026ca08e070260a00e0702589fae0702589f4e0702609eee0702689eae0702f97c9c379381c0c361ad168a5478381c0c3277381c0ca276b81c0cf276b81c0d1276381c0d2275b81c0d3275381c0d4275381c0d5274b81c0d6274381c0d7273b81c0d8273381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨64,80,416,440,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 28024 :=
  Segment.checked (readColumns 256 0x73b81c0d85aa0cdcce070365767e372b81c0da609e8dc8e07036d8c77372381c0dc659d0dc6e070379a07236a1bc5ac6d16e1ac5c8e0701a49cee0701a09d4e07019c9dae0701989dee0701949e4e0701909eae07018c9f0e07018c9f4e07018c9fae07018ca00e07018ca04e07018ca0ae07018ca10e07018ca16e070190a1ae070194a20e070194a26e070198a2ce07019ca32e0701a4a38e0701a8a3ce0701aca44e0701b4a4ae0701bca50e0701c4a54e0701d0a58e0701d8a5ee0701e4a62e0701eca68e0701f8a6ee070204a74e070210a7ae07021ca80e07022ca86e070238a8d1389b81c0913a4c5228e070254e97158ab81c0993a6c5a2ce070270e9f178bb81c0a13a8c6230e070294ea744a24da6d198cb81c0a95aa46a34fd7eb81c0ae4ab4e2711b8dbf5fae0702cd6af399cc6e36fd7eb81c0b95ac4aa54fd7a381c0bf4accb258ff77381c0c64ad401d0e07033ceb6ff71381c0dd3ae3f46b8f81ae3bc6b8e31ae381c0dc2ae381c0d72adb81c0d32ad381c0cf2ad381c0cc2acb81c0c92ac381c0c62abb81c0c32ab381c0c02aab81c0be2a9b81c0bb2a9381c0b92a8b81c0b72a7b81c0b52a7381c0b32a6381c0b12a5b81c0af2a4b81c0ad2a3b81c0ac2a2b81c0aa2a1b81c0a92a0b81c0a829fb81c0a729e381c0a629cb81c0a629bb81c0a529a381c0a5298b81c0a5297381c0a5295b81c0a5293b81c0a5292381c0a5290b81c0a528eb81c0a628d381c0a628b381c0a7289b81c0a8287b81c0a9285b81c0c6632ace0ee07031d8ead381b81c0c8642bcdfee07032994b337d381c0cc662e0dece070341a0bf378b81c0d7275b81c0db272381c0de20000000000000000000000000000000000006fb245c6e07030c9cae0702f89cce0702ec9cee0702dc9cee0702d09cce0702c89cce0702bc9cae0702b49c6e0702a89c0a816e2985a8a3164a845889e160a705809a176b81c0da61ab95c9847ab81c0d5642bd5e9647e381c0cd66ae974a753a793c94681381c0cd66ae57292484381c0b85c240e1ae0702dd6e8e389381c0b75ba34e2ee0702d96c8c38db81c0b65b230e40e0702d96c8c392381c08c294381c08c296381c08c298381c08d29a381c08d29c381c08e29db81c08f29fb81c08f2a1381c0902a2b81c0912a4381c0922a5b81c0932a6b81c0952a8381c0962a9381c0982aab81c09a2abb81c09b2ac381c09e2ad381c0a02adb81c0a32aeb81c0a52af381c0a82afb81c0ab2b0381c0ae2b0b81c0b12b0b81c0b42b1381c0b72b1381c0bb2b1b81c0be2b1b81c0c12b1b81c0c52b1b81c0c92b1b81c0cc2b1381c0d02b1381c0d42b1381c0d92b0b806c0e81afbd06bcfa1aebfc6b70273381c0d63ad4ba5d0375381c0cd4ac4b65b0377381c0c74ab4b65b0479381c0c24a9c15eee0702f4ea3067e381c0b93a7c5e2f0984c0a04fb7db81c0b66a645a2d08843edf6e0702c9693148a3e9f4e0702bd28d1389b81c0ac3a1caa551d8ec4622e0702a967f2793c3e1ee07029d273229143218e07029525b258ab81c0a3389381c0a1288381c09f287b81c09e286b81c09c286381c09b285b81c09a284b81c098284381c097283381c095282381c093281381c091280381c08f27f381c08f27e381c08f27d381c0b85c240df0e0702e5729137b381c0b95cac160a6532495eae0702fd4094379b81c0c5279381c0c9278b81c0cc278381c0ce277b81c0d0277381c0d1276b81c0d2276381c0d4275b81c0d5296c7dd4e070358e6f1374b81c0d73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨64,80,440,464,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28201 :=
  Segment.checked (readColumns 256 0x9cc3dd0e070364e6d1173b81c0da399c4dcae07036d4697496c5dc8e070371628c471b81c0dd5ca18dc4e07037980813639f459a7a16a9dc5b6751701c85c8e0701c49cee0701bc9d2e0701b89d6e0701b49dce0701b09e0e0701ac9e4e0701a89eae0701a89f0e0701a89f4e0701a49fae0701a49fee0701a8a04e0701a8a08e0701a8a0ee0701aca14e0701b0a18e0701b0a1ee0701b4a24e0701bca2ae0701c0a30e0701c4a36e0701cca3ce0701d4a40e0701e0a44e0701e8a4ae0701f4a4ee0701fca54e070208a5ae070214a62e070220a6ae07022ca72e070238a7ae070244a811088381c0943a244a24e070260e8d1389b81c09b3a4c5228e07027ce97158ab81c0a33a6c5a2ce07029ce9f41a0cce67178bb81c0ab5a846230fc7e381c0b04a94d66b198cbf1f8e0702d56a9379bc6a350b85c120900803f5fae0702ea2ab2a953fde6e0703012af2c96405dae07031d2b10274381c0d03acc01c4e070374eb4fe1ad3e46b6f01adb8c6b6e070370ab6e07035cab6e07034cab6e07033cab6e07032cab4e070320ab2e070314ab2e070308ab0e0702fcaaee0702f0aace0702e4aa8e0702dcaa6e0702d0aa4e0702c8aa0e0702c0a9ee0702b8a9ae0702b0a98e0702a8a94e0702a0a90e07029ca8ce070294a88e070290a84e070288a80e070284a7ae070284a74e070280a6ee07027ca6ae07027ca64e070278a5ce070278a56e070278a50e070278a4ae070278a42e070278a3ce070278a34e070278a2ce07027ca26e070280a1ee070284a14e07030582a2383381c0c26128ce04e07030d86a537eb81c0c4622a0df0e0703198cab379b81c0d46a32190af476b81c0d9682d4dcae070378800000000000000000000000000000000000000000000000000001d8e07036d64ac37a381c0d75f2c964a547d381c0d1632cd66aa55281600e07033d9ec763af97c9c583381c0bd5ea64e16e0702ed7696388381c0ba5d250e2ae0702e9749338cb81c0b95ca48e3ce0702e57291391381c091293381c091295381c091297381c091299381c09129b381c09129cb81c09229eb81c0922a0381c0932a1b81c0942a3381c0942a4b81c0952a6381c0972a7b81c0982a8b81c0992aa381c09b2ab381c09d2ac381c09f2acb81c0a12adb81c0a32aeb81c0a52af381c0a82b0381c0aa2b0b81c0ad2b1381c0b02b1b81c0b32b1b81c0b62b2381c0b92b2381c0bc2b2b81c0c02b2b81c0c32b2b81c0c72b2b81c0cb2b2b81c0cf2b2b81c0d32b2b81c0d82b2381c0dd2b23986c6f21b13e46c2fd1b03fdcce070354ebf2f97bfdd4e0703312bb2e973fde0e0703192b72d96bfdece0703012b53b9dc763b0d86c160afe7f381c0bb7ac526933a9d47238fe7f381c0b76ab46e36fd7eb81c0b34aa46a34e0702bcea3188c381c0ab3a7c5e2ee0702a0e99168b381c0a53a4c5228e070288e8d1389b81c09f3a0c4220e070274e790e87381c09a39b42e16e070260e5ce070258a4ee070250a42e070244a3ae07023ca34e070234a2ee07022ca2ae070224a26e070218a20e070210a1ae070208a14e070204a10e070200a0ae0701fca04e0701fca00e0701f89fae0701f89f6e0701f49f0e0702bd5e7d37b381c0af579f4de8e0702bd5e7d378b81c0c8642bd5e7d477b81c0c75c1f8ddae0703396a7f376381c0d159a00dd6e0703516481375381c0d559208dd0e07035d62843) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨64,80,464,512,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26883 :=
  Segment.checked (readColumns 256 0x278f876381c0d839d3e9cee070368e70fb72b81c0dc39abf1c6e070374e64fd71381c0de3974006510419142440000001c0de171381c0dd5ba7cdc6e0703717a98372381c0db60a50dcae0703698c90372b81c0dc6e35d9e8e473381c08c274381c08a275381c089276b81c088278381c087279381c08727ab81c08627c381c08627db81c08627f381c087281381c087282b81c089284b81c08b285b81c08e287381c090288b81c092289b81c09528b381c09728d381c09928fb81c09b292381c09d295381c09f297b81c0a229a42a14e070290e710c86381c0a639dc361ae0702a4e7d0f87b81c0ab3a0c4220e0702b8e891289381c0b13a344e26e0702d4e91148a3e9f4e0702e1295158abe9f4e0702f12993e9f4c663168b3edf6e070305a9b2291432190180bf1f8f97cbdde8e07031a29f24923e5d8e07032d2a124923e5cee0703492a526933e9c4e0703792a6f91aa3d06aaea1aab81c0de2ab381c0d82ab381c0d42abb81c0cf2abb81c0cc2ab381c0c82ab381c0c42ab381c0c12ab381c0bd2aab81c0ba2aab81c0b72aa381c0b42a9b81c0b12a9b81c0ae2a9381c0ab2a8381c0a82a7b81c0a62a6b81c0a42a6381c0a22a5381c0a02a4381c09e2a3381c09c2a2381c09a2a1381c0992a0381c09829eb81c09729d381c09629bb81c09529a381c094298b81c093297381c093295b81c092294381c092292381c092290b81c09128eb81c09128cb81c09128b381c091289381c092287381c092285381c092282b81c093280b81c0ba5d250dfae0702ed769537c381c0bb5da58de4e0703399cbc5e2611dae07033d9ebd5ea691cae070379b09d36a2e9749f269a885b6a5172381c0a8273b81c0ac274b81c0af275b81c0b3276381c0b6276b81c0ba276b81c0be276381c0c2275b81c0c7274381c0ce26fb6c4000000000000000000000000000000000000001d0e0703709dce0703649e6e0703589eee0703418ab037e381c0c4622a0e00e07030984a4382b81c0c060280e12e0702fd7e9e386b81c0be5f270e22e0702f57a9a38ab81c09928cb81c09828eb81c098290b81c097292b81c097294b81c097296b81c097298b81c09729a381c09729c381c09729db81c09729fb81c0982a1381c0982a2b81c0992a4381c09b2a5b81c09c2a6b81c09e2a7b81c0a02a8b81c0a12a9b81c0a32aab81c0a52abb81c0a72ac381c0a92ad381c0ab2adb81c0ae2aeb81c0b02af381c0b32afb81c0b52b0381c0b82b0b81c0bb2b1381c0be2b1b81c0c12b1b81c0c52b1b81c0c92b2381c0cd2b2381c0d22b1b81c0d72b1b81c0dd2b1bac6c4f31b14aa54f32b0ca652f272b81c0d64b04a250f177381c0cd4afcfe7f1f8fbfdfee0703196bb1e8f3fdfee0703052b91e8f3fdfee0702f12b71d8eb81c0b73acc7238e0702cceaf1b8db81c0af3aac6a34e0702b0ea7198cb81c0a93a8b81c0a52a7381c0a32a6381c0a02a4b81c09d2a3381c09b2a1b81c0982a0381c09629eb81c09329d381c09129b381c08f299b81c08c298381c08a296b81c088295381c085293381c083290b81c08028e381c07f28c381c07f28a381c07e288381c07d286b81c07d284b81c07c283381c07c281b81c07c280381c07c27eb81c07c27d381c07c27bb81c07d27ab81c07e279381c07e277b81c0b0581fcddae0702c56281375381c0c964ac562824) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨64,80,464,512,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26313 :=
  Segment.checked (readColumns 256 0xa53f5d6e070360e90fe74381c0d93a3bf5cce07036ce8afd72381c0dc3a1bf5c6e070374e82fe71381c0de39f3fc678ff19c40466905197c2864d13156a6856ca452248978a552a349c4e0703797ea4522251c6e0703758286372381c0db61a0cdcae0703698a81373381c0d964a00dcee070369b4d46a32190af579f99d0e0701f49d2e0701f09d6e0701f09dae0701ec9dee0701ec9e2e0701ec9e8e0701f09ece0701f09f0e0701f49f6e0701f49fae0701f8a00e070200a04e07020ca08e070218a0ae070224a0ee070230a10e070238a12e070244a14e07024ca16e070258a16e070260a18e07026ca18e070274a18e070280a16e07028ca5b1e85381c0a539a45e10e0702a0e711383381c0ab39e44206e0702bce7d0e7fb81c0b23a0c31f6e0702d8e89359ac9e4f0b7bb81c0ba5a3ca2510a7a381c0be4a4ca6530a78381c0c44a6429d8e070328e9d0974381c0d13a8419c4e070374ea3011a9bf06a6f41aa3a06aae01ab381c0da2ab381c0d62ab381c0d22ab381c0ce2ab381c0ca2ab381c0c72ab381c0c42ab381c0c02aab81c0bd2aab81c0ba2aa381c0b72a9b81c0b42a9b81c0b12a9381c0af2a8381c0ac2a7b81c0aa2a6b81c0a82a6381c0a62a5381c0a52a4381c0a32a3381c0a12a2381c0a02a1381c09e29fb81c09d29e381c09c29cb81c09c29bb81c09b29a381c09a298381c09a296b81c099295381c099293b81c099291b81c09828fb81c09828e381c09828c381c09928a381c099288381c099286381c0bd5ea68e0ee0702f97c9b381b81c0be5f270dfce0702fd7e9e37cb81c0c060280de8e070345a2c26128d1dae070365b2d66b349a4c361a999cae070379a2aa3652b4596b01672d05b2b91702f45c4e0703049c6e0703149c6e0703249c4e070338800000000000000000000000000000000000000000001d2e07036c9dee0703649e8e07035c9f4e0703509fce070340a06e07032ca10e07030ca18e07031d8eae388b81c0c4622a0e2ae07030d86a538cb81c0c26128ce3ce07030582a1391381c0a0293381c09f295381c09e297381c09e299381c09d29ab81c09d29cb81c09d29eb81c09d2a0381c09d2a1b81c09e2a3b81c09e2a5381c09f2a6b81c0a02a7b81c0a22a8b81c0a32a9b81c0a52ab381c0a72abb81c0a82acb81c0aa2adb81c0ac2ae381c0ae2af381c0b02afb81c0b32b0381c0b52b1381c0b82b1b81c0ba2b2381c0bd2b2b81c0c02b2b81c0c32b3381c0c62b3381c0ca2b3b81c0ce2b3b81c0d22b3381c0d72b3381c0dc2b33906caf11b2be06c8fc1b1cc260fd73381c0d54b14be5efd75b81c0cc4b04ba5cfc78b81c0c54afcfe7f1f8fbfdfeef77b81c0bf6aec7a3cff7fb81c0ba4ae47a3cff7fb81c0b64ad4763ae0702c4eb11c8e381c0ad3ab46e36e0702a8ea91a8d381c0a63a946632e07028ce9f178bb81c0a03a6381c09d2a4b81c09a2a2b81c0982a0b81c09529eb81c09229c381c09029a381c08d297b81c08b295b81c088294381c086292381c083290b81c08028eb81c07d28cb81c07a28b381c079289381c078287b81c077286381c076284b81c075283381c074281b81c074280b81c07327f381c07327e381c07327cb81c07327b381c0aa551ccde8e0702a95473378b81c0aa551ccddee0703158aaa551d11dae0703158aaa551d11d6e07033d8a753) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨64,80,416,464,57344,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27239 :=
  Segment.checked (readColumns 256 0x1d4e0703593c8a374381c0d854a08dcce070365607d372b81c0db5b9e4dc8e0703717a75371381c0de611c8d8e6f1669b45aa6a16d9a05c067171b81c065272b81c064273b81c063274b81c062276381c061277381c061278381c060279381c06027ab81c06027bb81c06027d381c06027e381c06027fb81c061280b81c061282381c062283b81c063284b81c064286381c065287b81c066289381c06728ab81c06928c381c06b28e381c06d28f381c070290381c073291b81c076292b81c079294381c07c296381c07f298b81c08229ab81c08529d4361ae070224e7d0f87b81c08c3a0c4220e07023ce891289381c0933a344e26e070258e91148a381c09a3a54562ae070278e99168b381c0a23a74ca65178bbedf6e07029d6a1349a46230fc7e381c0ab5a94d66b198cbf1f8e0702c16a92a95405fae0702d92ad2d96c15eae0702f12af0778381c0c43acc19d4e070334eb50371b81c0dc3adbfc6b8f91ae3c46b8e81aeb806bae07036cab8e07035cab8e07034cab6e070340ab6e070330ab4e070324ab2e07031cab0e070310aaee070304aace0702fcaaae0702f4aa6e0702ecaa4e0702e4aa2e0702dca9ee0702d4a9ce0702cca98e0702c8a94e0702c0a90e0702bca8ce0702b4a88e0702b0a84e0702aca7ee0702a8a78e0702a8a72e0702a4a6ce0702a4a66e0702a4a60e0702a4a5ae0702a4a52e0702a4a4ce0702a4a44e0702a8a3ee0702a8a36e0702aca30e0702aca28e0702b4a20e0702b8a18e07032190b0384381c0c964ac8e06e07032d96b537fb81c0cd66ae8df6e070345a2c137b381c0d3278b81c0d8275b81c0db272381c0de20000000000000000000000000000000000000000000000000000076b81c0d927b381c0d627e381c0d1281381c0cb612a8e10e07030984a3386b81c0bf5fa78e24e0702f97c9b38bb81c0bd5ea64e38e0702f17897390b81c0bb5da58e4ae0702ed7695394b81c095297381c095299381c09529b381c09529cb81c09529eb81c0962a0b81c0962a2381c0962a3b81c0972a5b81c0982a7381c0992a8381c09a2a9b81c09b2ab381c09c2ac381c09e2ad381c0a02ae381c0a22af381c0a42afb81c0a62b0b81c0a92b1381c0ab2b1b81c0ae2b2381c0b12b2b81c0b42b2b81c0b72b3381c0ba2b3381c0be2b3b81c0c12b3b81c0c42b3b81c0c82b3b81c0cb2b3b81c0cf2b3b81c0d32b3381c0d82b3381c0dc2b2b886c8eb1b23d06c6fb1b0c046bf0573b81c0d33af421d8e07032ceb93299425e0e0703112b33198c25eae0702fd2af3098425f2e0702e92ab2f97c25fce0702d92a50882b81c0b23a850a85349a462310a853f1f8e0702bde9b168b42210fb7db81c0ac5a5c562afa7d381c0a94a445228e070298e8b1289381c0a43a0ca2511c8e44220e0702856772492462310d86b81c09f597cb22ce070274e28e07026ca24e070264a22e07025ca20e070254a1ce07024ca1ae070244a18e070238a14e07022ca12e07021ca0ee07020ca0ae0701fca06e0701f8a02e0701f49fee0701f49fae0702b95c7c37db81c0ae571f0df4e0702b95c7c37cb81c0ba571f0deee070305527c37b381c0d369b154e7c47ab81c0c8529f4de6e070329487e379381c0cc519fcde2e0703394681377b81c0d05120cddce0703454085376381c0d34ea24dd6e070355308f3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨64,80,416,464,63488,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27069 :=
  Segment.checked (readColumns 256 0x27b2175381c0d6521f92732474b81c0d7559e12672973b81c0d9591d11cae0703696e71372381c0dc5e9b8dc4e070379846b363a6130682669985a86416d1885c061171b81c05f272b81c05e273b81c05d274b81c05c275b81c05c276b81c05b277b81c05b279381c05b27a381c05b27b381c05b27cb81c05b27db81c05c27eb81c05c280381c05d281381c05e282b81c05e283b81c060285381c061286381c062287b81c063289381c06528a381c06728bb81c06a28cb81c06d28d381c07028e381c07328eb81c07628fb81c079290b81c07c291b81c07f293b81c08329842210e070218e6f2190c2e16e0702292790e87381c08d39fc3e1ee070244e851188b81c0943a244a24e070260e8f3a9d4b65b1389b81c09c5a4cee772e9745228e0702856993198c5a2cfb7db81c0a55a74ca65178bc2612fb7db81c0aa6a8cba5d0c7fb81c0af4a9cc6630f7d381c0b54aac3deae0702ecead0e78381c0c33ac42dd6e070330eb30771b81c0db3ad4086b6fc1adbd46b8ec1ae3906b8e01ae381c0da2ae381c0d62adb81c0d32adb81c0d02ad381c0cd2acb81c0ca2ac381c0c72abb81c0c52ab381c0c22aab81c0c02aa381c0be2a9b81c0bc2a8b81c0ba2a8381c0b82a7381c0b62a6b81c0b52a5b81c0b32a4b81c0b22a3b81c0b12a2b81c0af2a1b81c0ae2a0381c0ad29eb81c0ad29d381c0ad29bb81c0ac29a381c0ac298b81c0ac297381c0ac295b81c0ac293b81c0ad292381c0ad290381c0ad28eb81c0ae28cb81c0ae28ab81c0b0288b81c0b1286b81c0ca652cce12e07032d96b6382b81c0cd66ae8e00e070345a2c137e381c0cf27bb81c0d5279381c0d8276381c0db272b81c0de20000000000000000000000000000000000000000000000000000077381c0d927b381c0d627eb81c0d2281b81c0ce284b81c0c8287b81c0c562aa4e28e07030984a338cb81c0c06027ce3ce0702fd7e9d391381c0be5f26ce4ee0702f57a9a395b81c0bd5ea64e5ee070264a68e070260a70e070260a76e070260a7ee070264a86e070264a8ce070264a94e070268a9ae070268aa0e07026caa6e070270aaae070278ab0e07027cab4e070284ab8e07028cabce070294ac0e07029cac2e0702a4ac6e0702acac8e0702b8acae0702c4acce0702d0acee0702dcacee0702e8ad0e0702f4ad0e070300ad2e07030cad2e07031cad2e070328ad2e070338ad0e070348ad0e070358ad0e070368acee01b3b986ccee1b2bdc6c8fe1b14106c30974381c0d33afc35dae070328eb91078b81c0c43ad449eae0702f8eb1359ac49f2e0702e52ab349a44df8e0702d52a53399c5200e0702c529f40a04ca651582381c0ae5a645e0ee0702ace931985b81c0a83a2c721ae070294e832088381c0a239e49622e070280e22e070278a22e070270a20e070268a20e070260a1ee070258a1ee07024ca1ce070244a1ae07023ca18e070230a16e070220a14e070210a10e0701fca0ce0701eca08e0701e8a04e0701e4a00e0702b55a7937fb81c0ac561e0dfae0702b1587737e381c0ac561dcdf4e0702e1587637cb81c0bf541d8df0e070349a4c3529d91ece070319487637ab81c0c8519dcde6e0703294678379381c0cc519e4de0e070339467a377b81c0d0511ecddae070349447d39d499d8e07035140804) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨64,80,416,464,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26898 :=
  Segment.checked (readColumns 256 0xa4475d6e0703554c744a3479d2e07035d5a704a247dcee070361646d4a0c81cce070369706a49f485c8e0703717a6749dc8dc4e07037584934999166f25639889986016a1785b45c16f96c5c6e0701689cae0701649cee0701609d2e07015c9d6e07015c9dae0701589dee0701589e2e0701589e6e0701589ece0701589f0e07015c9f4e07015c9f8e0701609fee070164a02e070164a06e070168a0ce070170a10e070174a14e070178a1ae070180a1ee070184a22e070190a28e07019ca2ae0701a4a2ce0701b4a2ee0701c0a30e0701cca30e0701d8a32e0701e4a32e0701f4a32e070200a32e070210a32e07021ca30e07022ca67248bb81c08f39cc7a2ae070248e7b389c4d2692c9646e24e070259a83379bcb65b1987381c09b5a2cbe5f1985381c09f4a44c6631a83381c0a34a5c6a02e0702a0e9d1a7eb81c0ae3a8c61f2e0702ccea7167ab81c0ba3aac4de2e070308eaf0f75b81c0cb3ac42dc6e07036ceb3061ad4006b6f91adbc06b8e91ae38c6b8e070378ab8e070368ab6e07035cab6e07034cab4e070340ab2e070334ab0e07032caaee070320aace070318aaae07030caa8e070304aa6e0702fcaa4e0702f4aa0e0702eca9ee0702e8a9ae0702e0a98e0702dca94e0702d4a90e0702d0a8ce0702c8a88e0702c4a82e0702c4a7ce0702c0a76e0702c0a70e0702bca6ae0702bca64e0702bca5ee0702bca58e0702bca52e0702c0a4ae0702c0a44e0702c0a3ce0702c4a34e0702c4a2ce0702cca24e07032994b4387381c0cc662dce14e0703359aba383381c0d068300e02e07032c9f8e0703489f0e0703589e4e0703649d8e07036c9cae070374800000000000000000000000000000000000000000000000000001dee0703649eee0703549fce070348a08e07033ca14e07032ca20e070314a2ae07032592b138d381c0c4622a0e3ee07030984a4392381c0c160a84e52e070301809f396b81c0bf5fa74e62e070274a6ce070270a74e070270a7ce070270a82e070270a8ae070270a90e070270a98e070270a9ee070274aa4e070278aaae07027caaee070280ab4e070288ab8e07028cabce070294ac0e07029cac4e0702a4ac6e0702acacae0702b8acce0702c0acee0702ccad0e0702d8ad2e0702e4ad2e0702f0ad4e0702fcad4e07030cad4e070318ad4e070324ad4e070334ad4e070344ad4e070354ad4e070364ad2e070374ad2e31b43a46cef21b33e86cb011b1c1c6c50d74381c0d33afc49dae070328ebb1578b81c0c33adc65eae0702f4eb11b7cb81c0b83aac75f8e0702d0ea3389c47e00e0702c129d379bc8606e0702b5295369b48e0ce0702a528b2684381c0a63a04ae16e07028ce1ae070284a1ce070278a1ee070270a1ee070268a1ee070260a1ee070258a1ee070250a1ee070248a1ce07023ca1ae070230a1ae070224a18e070214a16e070204a12e0701f0a10e0701e0a0ce0701dca08e0702ad5675381381c0aa551d0e02e0702a9547337fb81c0a9549c8dfce0702a5527237e381c0b7551c4df6e0702f54c7137cb81c0d168b05487047c381c0c5519c0dece07031d467137ab81c0c9519c4de6e07032d4672379381c0cd519c8de0e07033d467339f4addce07034546744a3485dae07034d46764) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨64,80,416,464,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26880 :=
  Segment.checked (readColumns 256 0xa8c6dd8e070351506d4a7c6dd4e0703595a694a746dd0e07036166664a646dcce07036970634a546dc8e07036d7a614a4c6dc6e070375845e4a3c698c5c2a2471985a2a047da85829dc91b45726f9585c6e0701509cae07014c9cee07014c9d0e0701489d4e0701489d8e0701489dce0701449e0e0701449e6e0701489eae0701489eee0701489f2e07014c9f6e0701509fce070150a00e070154a04e070158a08e070160a0ce070164a12e07016ca16e070170a1ae070178a1ee070180a22e07018ca24e070198a26e0701a4a26e0701b4a28e0701c0a28e0701cca2ae0701dca28e0701e8a28e0701f8a28e070204a26e070214a24e070224a20e070234a1ce070240a18e070254a14e070264a0ee070274a852c82381c0a23a3ca202e07029ce97247eb81c0ac3a7481f4e0702c8ea31c7b381c0b93aa461e2e070304eab1476381c0ca3abc3dc6e07036ceb3091acc0c6b4fc1adbd46b6ed1ae39c6b8e21adb81c0de2adb81c0da2ad381c0d72ad381c0d42acb81c0d12ac381c0ce2ac381c0cc2abb81c0c92ab381c0c72aab81c0c52a9b81c0c32a9381c0c12a8b81c0bf2a7b81c0bd2a7381c0bb2a6381c0ba2a5b81c0b82a4b81c0b72a3b81c0b62a2b81c0b52a1381c0b429fb81c0b329e381c0b329d381c0b229bb81c0b229a381c0b2298381c0b2296b81c0b2295381c0b2293381c0b3291b81c0b328fb81c0b328e381c0b428c381c0b628a381c0cc662dce20e0703359aba385b81c0d0682fce0ee070318a04e07033c9fae07034c9f0e0703589e6e0703649dae07036c9cae070374800000000000000000000000000000000000000000000000000001dee0703649f0e0703549fee070348a0ce07033ca18e070330a22e070320a2ee07030ca38e0702eca42e07031d8eae393381c0c4622a0e54e07030984a4397b81c0c160a88e66e070284a70e070280a78e07027ca80e07027ca86e07027ca8ee07027ca94e07027ca9ce07027caa2e07027caa8e070280aaee070284ab2e07028cab8e070290abce070298ac0e0702a0ac4e0702a4ac8e0702acacce0702b4acee0702c0ad0e0702ccad2e0702d8ad4e0702e0ad6e0702ecad6e0702fcad8e070308ad8e070314ad8e070320ad8e070330ad8e07033cad8e07034cad8e07035cad6e070370ad6e01b53986d2ed1b4bd46d0fd1b34106cb0a1b1c41d0e070348ec11677381c0c93af469e4e070308eb71e7b381c0bc3ac489f2e0702dcea9267eb81c0b33a84a600e0702bce972e81b81c0ab3a24ce0ae0702a0e10e070294a14e070288a18e07027ca1ce070270a1ee070268a1ee070260a20e070258a20e070250a20e070248a1ee070240a1ee070234a1ce070228a1ce07021ca1ae07020ca18e0701f8a16e0701e4a12e0701d0a10e0701cca0ce0702a55272382381c0a8541c0e06e0702a1506f380b81c0a7539b8e00e07031188a7539b51fce0702d5506c37eb81c0bb521acdf6e070341a0c0519ad1f2e07030d446b37c381c0c5511acdece070321446b37a381c0ca519acde6e070331466c3a14c1e2e070339486c4a5499dee070341486d4a7c7ddae070349486e4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨64,80,464,488,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28184 :=
  Segment.checked (readColumns 256 0x2af0076381c0d63ab401d2e070360eaaff73b81c0da3aa3f9cae07036cea4fd72381c0dd502392a2fc71381c0de5621129efb5a9fca9cfa5e1e8a98fa611dca92fb641d0a8efd671c4a8900699bca812291411ac6d39e48e470b6d1b0e6d2492449c06a395c7dc6e0701a4dcae0701a49cee0701a09d4e07019c9d8e07019c9dce07019c9e2e07019c9e6e07019c9eae07019c9eee0701a09f4e0701a09f8e0701a49fce0701a8a00e0701aca04e0701b0a08e0701b4a0ce0701bca10e0701c4a14e0701cca16e0701d8a18e0701e4a1ae0701eca1ce0701f8a1ce070204a1ee070210a1ee07021ca1ee070228a1ce070234a1ce070244a1ae070250a16e07025ca14e07026ca0ee070278a6b2482b81c0a239d48204e070298e7f2e97475fee0702ad2872f97c6df6e0702bd28f1a7c381c0b43a5461eae0702e4e9b1678b81c0bf3a7c4ddae070318ea31074b81c0cf3a9c31c4e070370eab071ab4046acfa1abbc06b0e61ac3806b2e07036cab2e07035cab2e07034cab2e07033cab2e070330ab0e070320ab0e070314ab0e070308aaee0702fcaace0702f0aaae0702e8aa8e0702dcaa6e0702d4aa4e0702c8aa2e0702c0a9ee0702b8a9ce0702b0a98e0702a8a94e0702a4a90e07029ca8ce070298a88e070290a84e07028ca7ee070288a78e070288a74e070284a6ee070280a68e070280a62e07027ca5ce07027ca54e07027ca4ee070278a46e070278a40e070278a38e07027ca30e07027ca28e070280a1ee07030180a0385b81c0c160a88e0ce07030984a3380b81c0c361a98df8e0703158aa937b381c0d46a31d8ead477b81c0d966accdcae070378800000000000000000000000000000000000000000000000000001d8e0703689e6e0703609f4e070354a00e070348a0ce070338a16e070324a20e070308a2ae07031d8eae38d381c0c4622a0e3ee07030984a4391b81c0c160a84e4ee07030180a0395b81c09f297b81c09e299b81c09d29bb81c09d29db81c09d29fb81c09d2a1381c09d2a2b81c09d2a4b81c09d2a6381c09e2a7381c09f2a8b81c0a02aa381c0a12ab381c0a32ac381c0a42ad381c0a62ae381c0a82af381c0aa2b0381c0ac2b0b81c0ae2b1b81c0b02b2381c0b32b2b81c0b52b3381c0b82b3b81c0bb2b4381c0be2b4b81c0c02b4b81c0c42b5381c0c72b5381c0cb2b5381c0cf2b5381c0d32b5381c0d72b5381c0dc2b4b886d2ec1b43dc6d0fe1b3c086cb0673381c0d43b2421d6e07032cec5359ac25e0e07030d2c3359ac25e8e0702f52bf349a429f4e0702e12bb3399c2a00e0702cd2b73c9e4763b0d86bf9fce0702b9ab31c8e4361afe7f381c0aa5abc6e36e070298ea91a8d381c0a23a946632e07027ce9f178bb81c09b3a5c562ae070260e8f2d96c4e26e0702552831088381c09239cc3218e07023ce5ce070234a4ee070228a46e07021ca42e070210a3ee070208a3ae0701fca36e0701f0a32e0701e4a2ee0701dca2ae0701d0a24e0701cca20e0701c4a1ae0701c0a16e0701b8a12e0701b4a0ce0701b0a08e0701aca02e0701a89fee0701a49fae0702954a6937d381c0a4521a0df0e070291486837ab81c0a4521a0de6e0702914868378b81c0c2612914868477b81c0d168b0984a4521a15d8e07033d82693) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨64,80,488,512,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 28485 :=
  Segment.checked (readColumns 256 0xb0482410080381c0cf4afc7e3eff7fb81c0d24afc7e3eff7fbbddee0703556bcf474b81c0d73aebcdcae070368eb8f271381c0dd3adbc06b4ef1ac3a93c962abba15a8a2aaba16a842a9ba9787f2a8bb5809e4f1f0e9cf361a7d3e7a3a5be1889e4f1e0e90fe71381c0dd629d92890472381c0dc631d12810b72b81c0da639cd2751273b81c0d9651c92651c74381c0da6d34da6c562aa55271774b81c070275b81c06f276381c06f276b81c06f277b81c06f278b81c070279b81c07027ab81c07127bb81c07227cb81c07327db81c07427eb81c07527fb81c077280381c07a280b81c07c281b81c07f282381c082282381c085282b81c087283381c08a283381c08d283381c090283381c093282b81c096282b81c099282381c09c281b81c09f280b81c0a2280381c0a627f381c0a927db81c0ad27cb81c0b229d4a1ece0702d8e812279b81c0bb3a2c75e0e070304e911976b81c0c73a5c51d2e070340e9d0f71381c0dc3a84286a3031a93f06a6f31aa3a46aae21ab381c0dd2ab381c0d92ab381c0d52ab381c0d12abb81c0cd2ab381c0ca2ab381c0c62ab381c0c32ab381c0c02aab81c0bd2aab81c0ba2aa381c0b72a9b81c0b52a9381c0b22a8b81c0af2a8381c0ad2a7b81c0ab2a6b81c0a92a6381c0a72a5381c0a52a4381c0a32a3381c0a22a1b81c0a12a0b81c0a029f381c09f29e381c09e29cb81c09d29b381c09c299b81c09b298381c09b296b81c09a294b81c09a293381c099291381c09928f381c09928d381c09928b381c099289381c0bd5ea68e1ae0702f57a9a384381c0be5f26ce06e0702fd7e9d37eb81c0c06027cdeee070345a2c160a891e0e070359a6a5373381c0de66aed76a8463aac590ae1662c85aeb51702e45c6e0702f09cae0702f89cce0703049cce0703109cce0703209c8e0703349bed610000000000000000000000000000000000000000075b81c0da279381c0d827c381c0d627f381c0d4281b81c0d2284381c0cf286b81c0cb289381c0c728bb81c0c128db81c0b8290381c0c8642bce48e0703198cab394381c0a8296381c0a6298381c0a529a381c0a429c381c0a329e381c0a229fb81c0a22a1b81c0a22a3381c0a22a4b81c0a22a6381c0a32a7b81c0a42a9381c0a52aa381c0a62ab381c0a82ac381c0a92ad381c0ab2ae381c0ad2af381c0af2afb81c0b12b0b81c0b32b1381c0b52b2381c0b72b2b81c0b92b3381c0bc2b3b81c0bf2b4381c0c22b4b81c0c52b4b81c0c82b5381c0cb2b5381c0ce2b5b81c0d22b5b81c0d62b5b81c0db2b5b846d6eb1b53d86d4fd1b4c046d10573b81c0d43b3c19d6e070328ecb369b41de0e0703092c9359ac19ece0702f12c5349a419f8e0702d92c340a0482411088422110080381c0b17afcfe7f1f8fc3e1eff7fb81c0ac6aec7a3cff7fb81c0a84adc763ae070290eb31c8e381c0a03abc6e36e070270ea91a8d381c0983a946632e070250e9d178bb81c0913a54562ae070238e8ae07022ca80e070220a76e070214a6ce070208a64e0701fca5ce0701f0a56e0701e4a50e0701dca4ce0701d0a46e0701c4a40e0701bca3ae0701b4a34e0701aca2ee0701a8a2ae0701a0a24e07019ca20e070194a1ae070190a14e07018ca10e070188a0ae070188a06e070184a00e0701809fce0701809f6e0701809f0e070281406037b381c0a050180de6e07028140603) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨64,80,464,512,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 26071 :=
  Segment.checked (readColumns 256 0xb0c15d8e070358ec30475381c0d73b0409d0e070364ebf0173381c0db3af401c8e070370ebafe71381c0de3ae3f540842adbe9547d2acbe560782abbe96c752ab3e978712a9bf1826f2a8ca250ff62a65326d4a74a6530463265326b4a5caa5509631a8e8f2b95c3dc6e0703758c685a14b2591672381c0db6319d6772c96479cce0703698e67573b81c0d864998dd2e070365b2d168b0984a3519959d4e070365b2d168b0984a3519959d8e0701949dae0701949dee0701949e0e0701989e4e0701989e8e07019c9eae0701a09eee0701a49f2e0701a89f4e0701b09f8e0701b49fce0701c09fee0701cca02e0701dca02e0701eca04e0701f8a06e070208a08e070214a08e070220a08e070230a08e07023ca08e070248a08e070254a06e070260a04e07026ca02e070278a00e0702889fee0702949fae0702a49f8e0702b09f4e0702c49eee0702d49eae0702e89e4e070300a6d3377381c0c63a1495d4e070338e8f1c71b81c0dc3a5c5069b0d1a7c186a0fe1a93d46a6ed1aa3986a8e11aab81c0dc2aab81c0d82ab381c0d52ab381c0d12ab381c0ce2ab381c0cb2ab381c0c72aab81c0c42aab81c0c12aa381c0be2aa381c0bc2a9b81c0b92a8b81c0b72a8381c0b52a7b81c0b32a6b81c0b12a6381c0b02a5381c0ae2a4381c0ac2a2b81c0ab2a1b81c0aa2a0381c0a929f381c0a829db81c0a829c381c0a729ab81c0a6299381c0a6297b81c0a6295b81c0a5294381c0a5292381c0a5290b81c0a528eb81c0a528cb81c0a628a381c0c46229ce20e07031188a8385b81c0c562aa8e0ce07031d8ead380b81c0c964ac4df8e07033198b737b381c0d5277b81c0da272b81c0de20000000000000000000000000000000000000000000000000000075b81c0da279381c0d727c381c0d527f381c0d3281b81c0d2284b81c0d0287381c0ce289b81c0cb28c381c0c828eb81c0c5290b81c0c0293381c0bb295381c0b6297b81c0b1299b81c0ae29bb81c0ac29db81c0aa29fb81c0a92a1381c0a82a3381c0a82a4b81c0a82a6b81c0a82a8381c0a92a9b81c0a92ab381c0aa2ac381c0ac2ad381c0ad2ae381c0af2af381c0b12b0381c0b22b1381c0b42b1b81c0b62b2b81c0b82b3381c0ba2b3b81c0bc2b4381c0bf2b4b81c0c12b5381c0c42b5b81c0c72b6381c0ca2b6381c0cd2b6b81c0d02b6b81c0d42b6b81c0d82b6381c0dd2b63886d6ea1b5bd06d4fd1b4c106d1091b3c39cee07034cecb1376381c0ca3b1c59e0e07030cec3197a381c0bc3afc69f0e0702dceb93b9dc6df6e0702c92b33b9dc75fee0702b92ad3a9d47a06e0702a92a72083b81c0a63a848e16e070288e9b2587381c09e3a4ca622e07026ce85308a381c09838ab81c09528b381c09228b381c08f28bb81c08d28bb81c08a28bb81c08728b381c08428b381c08128ab81c07d28a381c07a289b81c076289381c073288381c06f287381c06d286381c06b285381c06a284381c068283381c067282381c065281381c06427fb81c0a25118cdfae070285426237db81c0a150984df2e070281406037bb81c0a05017cdeae07030180a05017d1e4e07030180a05017d1e0e07030d805f377381c0cb5d97cdd8e070341765f3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨64,80,416,512,32768,81920⟩ := (cutF 57344 (cutB 464 (cutF 45056 b0_ok (cutB 440 b1_ok b2_ok)) (cutF 45056 b3_ok b4_ok)) (cutB 464 (cutF 69632 (cutF 63488 b5_ok b6_ok) (cutF 75776 b7_ok b8_ok)) (cutF 69632 (cutB 488 b9_ok b10_ok) b11_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
