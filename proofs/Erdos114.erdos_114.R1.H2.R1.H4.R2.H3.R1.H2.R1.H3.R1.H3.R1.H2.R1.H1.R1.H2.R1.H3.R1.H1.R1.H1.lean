import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
def b0 : Box := ⟨96,112,0,32,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26377 :=
  Segment.checked (readColumns 256 0x82b81c068281381c06827fb81c06827db81c06827c381c06827a381c0a5529a4de0e0702954a69376381c0c361a954a6a474381c0d96cb49a4c361a994c6b66c1b05ae6d16c9b85c6e0701c09cce0701c49d0e0701cc9d2e0701d49d4e0701dc9d4e0701e49d4e0701f09d2e0701f89cee0702049cce0702149c6e0702209c8e0702309c8e07036d8e92372b81c0da5d264dcce0703649cee0703649d0e0703609d2e07035c9d2e07035c9d4e0703589d6e0703549d6e0703549d8e0703509dae0703509e2e07034c9eee07034c9fae070348a04e070348a0ae070344a0ee070340a12e070340a14e07033ca14e070338a14e070334a14e070330a14e070330a12e070330a10e070330a0ee070330a0ae070334a06e070338a02e07033c9fce0703409f8e0703489f0e0703509eae0703589e0e0703609d6e0703694a91372381c0de56a2cd648615c20c57a811631fc5ac7e1701f45cae0701f09d4e0701ec9dae0701e89e2e0701e49eae0701e49f0e0701e09f6e0701e09fee0701e0a04e0701e0a0ae0701e0a10e0701e0a16e0701e0a1ce0701e4a22e0701e4a28e0701e8a2ee0701e8a32e0701eca38e0701f0a3ee0701f4a42e0701f8a46e070200a4ae070208a4ee07020ca52e070214a56e07021ca5ae070224a5ce070230a5ee070238a60e070244a62e070250a64e07025ca66e070268a68e070274a6ae070284a6ae070290a6ce0702a0a6ce0702b0a6ee0702c0a6ee0702d0a6ee0702e4a6f0b85b81c0be39bc2e16e07030ce6d0b85b81c0c939ac2a14f57ab81c0d049a42a14f57aba9d4e070361666e8198bac6610884381c0dd397381c0d7296381c0d2295381c0ce294381c0cb293381c0c8292b81c0c5291b81c0c3290b81c0c128fb81c0bf28eb81c0bd28db81c0bc28cb81c0bb28bb81c0ba28a381c0b9288b81c0b9287381c0b9285b81c0b9284381c0ba282b81c0ba280b81c0bc27eb81c0bd27c381c0bf279b81c0c2277381c0c6272b81c0ce2000000000000000000000000071b81c0dd272381c0da272b81c0d8273381c0d5273b81c0d1274381c0cd274b81c0c9275b81c0c4276b81c0c0278381c0bc27a381c0b727c381c0b327f381c0ae282381c0aa285381c0a6287381c0a2288b81c09d289b81c09928ab81c09528b381c09128bb81c08d28c381c08a28c381c08628c381c08228c381c07f28bb81c07c28b381c07928ab81c077289b81c075289381c073288b81c071287b81c06f287381c06d286381c06c285381c06a284b81c069283381c067282381c066281381c064280381c06327eb81c06227d381c06127bb81c06027a381c060278381c05f276381c05e274381c05e271381c05d2691745945d1649705cee07037594944a1751e0e07035994944a1751f0e070341a0c864301809f4f9f8fc5d77f381c0c06027d3e5e482381c0c060281405f484b81c0a05017ce1ce0702814060389b81c0a150988e2ee070289446438db81c06628f381c068291381c06a292b81c06c294b81c06f296381c071297b81c074299381c07729a381c07929bb81c07c29d381c07e29e381c08129fb81c0832a0b81c0852a2381c0882a3381c08a2a4b81c08d2a5381c0902a6381c0932a6b81c0962a7b81c0992a8381c09c2a8b81c09f2a9b81c0a22aa381c0a52aab81c0a82aab81c0ab2ab381c0ae2abb81c0b12abb81c0b42ac381c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨96,112,32,64,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26727 :=
  Segment.checked (readColumns 256 0x85b81c061284381c060282381c060280381c06027e381c06027c381c06027a381c0a050180ddee07030180a0501811d4e070345a2c160a85426156d1845b26216e18c5cce0701909d4e0701989dae07019c9dee0701a49e2e0701a89e4e0701b09e6e0701b89e8e0701c09e8e0701c89e8e0701d49e6e0701dc9e4e0701e89e2e0701f49e0e0702009dce0702109d8e0702209d4e0702309d2e0702449d2e0702f17898375381c0d058298dd6e0703549d6e0703509d8e0703509d8e07034c9dae07034c9dae07034c9dae0703489dce0703489dce0703489dce0703489dce0703489dce0703489e0e0703489e4e0703489e8e0703489ece0703489eee0703489f0e0703489f2e0703489f2e07034c9f2e07034c9f0e0703509eee0703509eae0703549e6e0703589e0e07035c9dae0703649d2e07036c9c8e070378801549915a24c57e8f168a305bc89171b81c087273b81c085275b81c084277b81c083279381c08127b381c08027cb81c08027e381c07f280381c07f281b81c07e283381c07e284b81c07e286381c07e287b81c07e289381c07f28ab81c07f28c381c08028db81c08128eb81c082290381c083291381c084292381c086293381c088294381c08a295381c08c296381c08e296b81c090297b81c092298b81c095299381c09729a381c09a29ab81c09d29b381c0a029c381c0a329cb81c0a629cb81c0aa29d381c0af29d381c0b329db81c0b829dc361ae0702f0e770d86b81c0c239dc361ae070320e750d86bd9ece07033d2750d86bd9eceb75b81c0d859cb9c670ea19b381c0dc29ab81c0d5299b81c0d0299381c0cc298b81c0c8297b81c0c5297381c0c2296381c0bf295b81c0bc294b81c0ba294381c0b8293381c0b6292381c0b4291b81c0b3290b81c0b128f381c0b028e381c0af28d381c0ae28bb81c0ae28ab81c0ae289381c0ad287b81c0ad286b81c0ae285381c0ae283381c0af281b81c0b027fb81c0b227db81c0b427bb81c0b7279381c0ba276b81c0be274381c0c42703384000000000000000001c6e0703749c8e0703709cae07036c9cce0703689cee0703689cee0703649cee0703649cee0703589d0e0703489d0e0703349d0e07031c9d2e0703089d6e0702f09dae0702dc9e2e0702c89eae0702b49f2e0702a09fce070290a04e07027ca0ae07026ca10e070258a14e070248a16e070238a18e070228a18e07021ca18e07020ca16e070204a16e0701f8a14e0701f0a12e0701e8a12e0701e0a10e0701d8a0ee0701d0a0ce0701c8a08e0701c0a06e0701bca02e0701b49fee0701b09fce0701a89f6e0701a49f2e0701a09eee07019c9e8e0701949e2e0701909dce0701909d4e07018c9cce0701889c061168184592601639805cee07037590944a1811e0e07035d90944a1811eee070341906137eb81c0c160a854261481381c0c160a854261484381c0a150988e1ae0702854262388b81c0a25118ce2ce07028d466538d381c06628fb81c068291b81c069293b81c06b295b81c06d297381c06f298b81c07129ab81c07329bb81c07629d381c07829eb81c07a2a0381c07c2a1b81c07f2a2b81c0812a4381c0832a5381c0852a6b81c0882a7381c08a2a8381c08d2a9381c0902aa381c0932aab81c0962abb81c0992ac381c09c2acb81c09f2adb81c0a22ae381c0a52aeb81c0a82af381c0ab2af381c0ae2afb81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨96,112,0,32,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28429 :=
  Segment.checked (readColumns 256 0x83381c059281381c05827fb81c05827e381c09c4e160df0e070271385837ab81c09c4e160de2e0702fd7e9d4e9651dae070341a0bf5fa753a59574381c0d96ab49a4ce673198cb75ba61305a86a96c5aa5c16c9745c4e0701789cae07017c9cee0701849d2e0701889d2e0701909d4e0701949d2e07019c9d0e0701a89cee0701b09cae0701b89cae0701c49cce0701d09d0e070369b4d369b198cac561dd9d2e070359947a375b81c0d4609f8dd8e07034d7282377381c0d258a1cddee0703414e8f396c79e2e07033ce5f1a79381c0ce398c59e8e070334e65117b3c1e0eb75b81c0cc599c19feef77b81c0cb499c2612f47a381c0ca497381c0c8295381c0c8293b81c0c7292381c0c7291381c0c6290381c0c628fb81c0c628eb81c0c528e381c0c528db81c0c528cb81c0c528c381c0c528b381c0c528a381c0c6289381c0c6288381c0c7287381c0c8285b81c0c9284381c0ca282381c0cc280b81c0ce27e381c0d027bb81c0d3278b81c0d6273b81c0dc5322cd5e8515ba0457c7f1631f459e7b16b9e85bc79171b81c078273b81c077275b81c076277381c075279381c07527ab81c07427cb81c07427e381c07427fb81c074281381c074282b81c074284381c074285b81c075287381c075288b81c07628a381c07728b381c07828cb81c07928db81c07a28f381c07b290381c07d291381c07f291b81c081292b81c083293b81c085294381c087295381c08a295b81c08c296381c08f296b81c093297381c096297381c099297b81c09d298381c0a0298381c0a4298b81c0a8298b81c0ad298b81c0b1298c2210e0702d8e630884381c0bb39842210e070304e6108843d1e8e07031d25d0783bcde6e07033925b06833cde6e974b99cce472381c0d779642e16eb2953b4652e2193b81c0d9292b81c0d4291b81c0d1290b81c0cd28fb81c0cb28eb81c0c828db81c0c628cb81c0c428bb81c0c328ab81c0c1289381c0c0288381c0c0286b81c0bf285381c0bf283b81c0bf282381c0bf280381c0c027e381c0c127bb81c0c3279381c0c5276381c0c9272381c0cf2000000000000000000000000000072b81c0d9274381c0d5274b81c0d1275b81c0cd276381c0c9276b81c0c4276b81c0c0277381c0bb277b81c0b6278381c0b1279381c0ad27ab81c0a827c381c0a427e381c09f280381c09b282b81c097284b81c093286b81c08f287b81c08b288b81c087289381c083289b81c07f28a381c07c28a381c079289b81c075289381c073288b81c070288381c06e287b81c06c287381c06a286b81c068285b81c066285381c064284381c063283b81c061282b81c060281b81c05e280b81c05d27f381c05c27e381c05b27cb81c05a27b381c059279b81c058278381c057276381c057274381c056271b81c05626e1545a25516495458855175381c0db61154de8e070355868c461551f8e070339888d46959206e07033d9ebe5f2713857585381c0be5f271387a3d15d61ee0702f97c9c4e1e8f45858ab81c09d4e964e32e0702753a5a38f381c09e4f170e44e07027d3e5d393381c0a05017ce54e0702854261397381c063299381c06629ab81c06829c381c06b29e381c06e29fb81c0702a1381c0732a2b81c0762a4381c0792a5381c07c2a6b81c07f2a8381c0822a9b81c0852aab81c0882abb81c08c2acb81c0902adb81c0932ae381c0972af381c09a2afb81c09e2b0b81c0a12b1381c0a42b1b81c0a72b2381c0aa2b2b81c0ae2b3381c0b12b3b81c0b42b3b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨96,112,0,32,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 28499 :=
  Segment.checked (readColumns 256 0x82b81c052281381c05227fb81c0994c944df6e070265325137c381c0994c944de8e0702f57a994c9451e2e0702f57a994c9451dae07033d9ebd5ea653252574381c0da68948da4531691505ae551701585c8e07015c9cee0701609d0e0701649d2e07016c9d2e0701709d0e0701789cee0701809cce0701889cae0701949cae07019ca552873b81c069399c81d2e070365b2d26930d86a6531b1e6f1d75381c0da6d35daed3679bda731b76381c0d3621cd2771a77381c0d15e1d927b1978381c0d05a9e927d1779381c0ce571fd27d1579b81c0cd52a1527f137ab81c0cc39fc3deef47a3c5e2eb75b81c0ca69fc19feef77b81c0c949f43e1ef77bb81c0c849ec3a1cf77bb81c0c749cb81c0c529ab81c0c5298b81c0c4297381c0c4295381c0c3294381c0c3292b81c0c2291b81c0c2291381c0c2290381c0c228f381c0c228e381c0c228d381c0c328c381c0c328b381c0c4289b81c0c5288b81c0c6287381c0c7285381c0c8283b81c0ca281b81c0cc27f381c0cf27cb81c0d2279381c0d5274381c0db24fa4055888159a10576811621fc5987d16a1ec5b47a1701e45c8e0701dc9d0e0701d89d6e0701d89dee0701d49e4e0701d09ece0701d09f2e0701d09f8e0701d09fee0701d0a06e0701d0a0ae0701d0a10e0701d4a16e0701d4a1ce0701d8a22e0701dca26e0701e0a2ce0701e4a30e0701e8a34e0701f0a38e0701f8a3ce070200a40e070208a42e070210a46e070218a48e070220a4ae07022ca4ce070238a4ee070244a50e070250a52e070260a54e07026ca54e07027ca56e07028ca56e07029ca56e0702aca590683381c0b0395c160ae0702d4e570582b81c0ba3954160ae070300e5304823c9e4e07031924f0381bc5e2e07033524d168b41e0ee972b81c0d759242612ee291bc0642e918f381c0dc28e381c0d728d381c0d328c381c0d028b381c0ce28a381c0cc289381c0ca288381c0c9286b81c0c7285b81c0c6284381c0c6282b81c0c5281381c0c627fb81c0c627db81c0c727b381c0c9278b81c0cb275381c0cf20000000000000000000000000000000073381c0d8274b81c0d3275b81c0cf276381c0cb276b81c0c6277381c0c1277b81c0bc277b81c0b7278381c0b2278381c0ae278b81c0a9279b81c0a427ab81c09f27c381c09b27db81c09627f381c092281381c08e283381c08a284b81c086286381c082286b81c07e287b81c07b287b81c077288381c074287b81c071287381c06e287381c06c286b81c06a285b81c068285381c066284b81c064284381c062283381c060282b81c05f281b81c05d280b81c05c27fb81c05a27eb81c05927d381c05827c381c05727ab81c056279381c055277b81c055276381c054274381c053272381c05326f14c5ac5216614858a521601485d4e070369785337ab81c0d55d14cdfae070341748743951208e070329768844155216e07033d9ec763b0d86be5f2e974b65b2b55a9b4d956a22e0702f97c9b4d9e4f25658b381c0be5f271385848db81c0bf5fa753a59490381c09e4f16ce48e0702793c5c394381c09f4f978e58e0702814060398381c0a150988e68e07028d466539c381c06829db81c06b29f381c06e2a0b81c0712a2b81c0752a4381c0782a5b81c07c2a7381c07f2a8b81c0822aa381c0852abb81c0882acb81c08c2ae381c0902af381c0932afb81c0972b0b81c09a2b1b81c09d2b2b81c0a02b3381c0a32b4381c0a62b4b81c0a92b5381c0ac2b5b81c0af2b6381c0b22b6b81c0b52b6b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨96,112,32,64,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 28525 :=
  Segment.checked (readColumns 256 0x86381c052284381c052282b81c051280b81c05127eb81c0994c944df2e070265325137ab81c0994c944de0e0702f57a994c9451d4e07033d9ebd5ea653252571381b05226b94c5b654172b81c055274b81c056276381c057277381c058278381c05a279381c05b279b81c05d279b81c05f279b81c061279b81c063279381c065278b81c067278381c06a277b81c06c277381c06f276b81c072276b81c075277381c078278381c07c278b81c080279b81c0d56ab2592b2592115e8e070349a4c35ea291eae070355aacf67b25569257bb81c0c927bb81c0c927c381c0c827c381c0c827c381c0c727cbc9e4ec76381c0c747dbb5dae07031cdfaee77381c0c737fbbddee070318e04e070318a08e070318a0ae070318a0ce07031ca0ee07031ca0ee07031ca0ee070320a0ce070324a0ae070324a06e070328a02e0703309fee0703349f8e07033c9f2e0703449e8e07034c9dee07035c9cee0703708015c9415c2385828b165a205a68516d20c5be81172381c080274381c07e276381c07d277b81c07c279b81c07b27b381c07a27cb81c07a27eb81c07a280381c079281b81c079283381c079284b81c07a286381c07a287b81c07a289381c07b28ab81c07c28bb81c07d28d381c07e28e381c08028f381c081290381c083291381c085292381c087293381c089294381c08b294b81c08e295b81c090296381c093297381c096297b81c099298b81c09c299381c09f299b81c0a329a381c0a729a381c0ab29ab81c0b029ac2a14e0702d0e6b0a85381c0ba39ac2a14e0702fce690a85381c0c639a42a14f57ab81c0cd499c2612f47a3a9d4e572b81c0d769943a1cea298bb0660e0197381c0d7296b81c0d2295b81c0ce295381c0ca294381c0c7293b81c0c4292b81c0c2291b81c0bf291381c0bd290381c0bb28f381c0ba28e381c0b828d381c0b728c381c0b528b381c0b528a381c0b4288b81c0b3287381c0b3286381c0b3284b81c0b3283381c0b3281381c0b427fb81c0b527db81c0b627bb81c0b8279381c0ba276b81c0be273b81c0c326f32c4000000000000000000001cae07036c9cee070371b8da6d3611d2e07035c9d4e07036db6d86c3551d6e070369b4d4376381c0d96cb48dd8e070361b0cf376b81c0ca276b81c0c5276b81c0bf276b81c0b9276b81c0b4276b81c0af276b81c0a9277b81c0a5279381c0a027ab81c09b27c381c09727e381c093280381c08f281b81c08b282b81c087283b81c083284381c07f284381c07c283b81c079283b81c076283b81c074283381c072283381c070282b81c06e282381c06c281b81c06a281381c069280381c06727fb81c06527eb81c06427e381c06227d381c06127c381c06027ab81c05f279b81c05e278381c05d276b81c05c275381c05b273381c05a2701685b259167964590581619605d4e07036d825837a381c0d660a351a5947db81c0d0612391c59481381c0d06832190bf5fa753a59684381c0bf5fa753a7c3e16961ce0702fd7e9d4e9f0f85a589b81c0bf5fa793c5b48c381c09e4f170e3ae07027d3e5d391381c09f4f978e4ee070281405f395b81c060298381c06229a381c06429c381c06629db81c06829f381c06b2a1381c06d2a2b81c0702a4381c0722a5b81c0752a7381c0782a8b81c07a2a9b81c07d2ab381c07f2acb81c0832adb81c0862aeb81c0892afb81c08c2b0381c0902b1381c0932b2381c0962b2b81c0992b3b81c09d2b4381c0a02b4b81c0a32b5b81c0a62b5b81c0aa2b6381c0ad2b6b81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨96,112,32,64,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 28205 :=
  Segment.checked (readColumns 256 0x85b81c04c284381c04b282381c04b280b81c0964b12cdfae0702552a4a37cb81c0954a928de8e0702ed76954a9291e0e0702ed76954a9291d4e07035daece672ed76964b12d9c4e06b12c9aa4c16c9305c8e0701349d0e0701389d6e07013c9dce0701449dee0701489e2e07014c9e4e0701549e4e07015c9e4e0701649e2e07016c9e2e0701749e0e07017c9dee0701849dce0701909dae0701989dae0701a49dee0701b09e2e0701bc9e4e0701c89e8e0701d89eae070351a8c763ab55a7a57bb81c0c8642c1607f47c381c0d0682fd6e8547d381c0d26932d96c4532355f6e07034da6cc6632592c557db81c0c527e3e1f0f57abb9dce0703155faf57abb9dce0703111feef77b81c0c4380bc1e0e070310e08f279381c0c33833cde6e07030ce12e07030ca14e07030ca16e07030ca18e070310a18e070310a16e070310a16e070314a14e070318a10e07031ca0ce070320a08e070324a04e07032c9fee0703349f6e07033c9ece0703489e2e0703589cee07036c80001629315e23858c8a16721c5aa8416da085c080172381c07f274381c07d276381c07c278381c07b279b81c07a27b381c07a27d381c07927eb81c079280381c079281b81c079283381c079284b81c07a286381c07a287b81c07b289381c07c28a381c07d28bb81c07f28cb81c08028db81c08228eb81c08428fb81c086290381c088291381c08a292381c08c292b81c08f293b81c091294381c094295381c097295b81c09a296b81c09e297381c0a1297381c0a5297b81c0aa297b81c0ae297c1e0ee0702cce5f0783b81c0b9397c1e0ee0702f8e5d0783bcde6e07031525b06833cde6e0703312591b8dc2a14e872b81c0d6595c3218ed2953bc650e5193b81c0da292b81c0d5291b81c0d1291381c0cd290381c0ca28f381c0c728eb81c0c528db81c0c328cb81c0c128c381c0bf28b381c0be28a381c0bc288b81c0bb287b81c0bb286b81c0ba285381c0ba283b81c0ba282381c0ba280b81c0ba27eb81c0bb27d381c0bc27b381c0be278b81c0c0276381c0c2272b81c0c82000000000000000000000000073381c0da274b99cce472381c0dc6e369b4d7675381c0db6db54dd8e070369b4d3376b81c0d96cb44ddae07035daece377381c0d56ab28ddce0703149dee0702fc9dee0702e89dee0702d09dce0702b89dce0702a49dae0702909dce07027c9dee0702689e4e0702589eae0702489f0e0702349f6e0702249fce070214a02e070208a06e0701f8a08e0701e8a08e0701dca08e0701d0a06e0701c8a06e0701bca06e0701b4a04e0701aca02e0701a4a00e0701a09fee0701989fce0701909fae07018c9f6e0701849f4e0701809f0e0701789ece0701749e8e0701709e2e07016c9dee0701689d8e0701649d2e0701609cae0701609c05716d95c5a6561651585865615f1585d4e070369745637a381c0d55c158df8e0703416e874395d206e07032d70884415d212e07031174894496121ee0702fd7eb75bab95c9d4e9ecf65978ab81c0bf5fa753a5a48d381c0bf5fa753a7c3e16963ee0702793c7d3e9b0d85b592381c09f4f974e52e07027d3e5e396b81c0a05017ce64e070285426139b381c06329d381c06529f381c0682a0b81c06b2a2b81c06e2a4381c0712a5b81c0742a7381c0772a8b81c07a2aa381c07c2abb81c07f2ad381c0822aeb81c0852afb81c0882b0b81c08c2b1b81c08f2b2b81c0922b3b81c0952b4b81c0982b5b81c09b2b6381c09f2b7381c0a22b7b81c0a52b8381c0a82b8b81c0ab2b9381c0ae2b9b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨96,112,64,96,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26825 :=
  Segment.checked (readColumns 256 0x220e07016ca18e070168a10e070168a08e070168a00e0701649f6e0701649ece0702753a59378b81c09d4e964dd6e0702fd7e9d4e9651c4e06d9689b45a16f16c5d0e0701709d8e0701749e0e0701789e6e0701809ece0701849f0e07018c9f4e0701909f6e0701989fae0701a09fae0701a89fce0701b09fce0701bc9fce0701c49fce0701d09fae0701d89f8e0701e49f6e0701f09f4e0702009f0e07020c9ece07021c9e8e07022c9e4e0702409e0e0702549dce0702789dae0702b89dae0703049dce0703289dce0703409dce0703489dce0703489dce0703489dce0703489dce0703489dce0703489dce0703489dce0703489dae0703489dae07034c9dae07034c9dae673381c0d3376b81c0d4277381c0d4277381c0d5276b81c0d6276b81c0d7276381c0d8275381c0d9273b81c0db271b81c0de20000000652845b49a1702545cce0702489d4e07023c9dae0702349e2e07022c9e8e0702289f0e0702209f6e07021c9fce07021ca04e070218a0ae070214a10e070214a16e070214a1ce070214a22e070214a28e070218a2ee070218a34e07021ca3ae070224a3ee070228a42e070230a46e070234a4ae07023ca4ee070244a52e07024ca56e070254a5ae07025ca5ee070268a60e070270a64e07027ca68e070288a6ae070294a6ce0702a0a70e0702aca72e0702bca74e0702cca76e0702dca790e87381c0bc39ec3a1ce070304e7b0e87381c0c739ec3a1cf77bb81c0ce49ec3a1cf77bbadd6e070361678e719dba8674e07036ca72e070350a70e07033ca6ee070328a6ce070318a6ae07030ca68e0702fca64e0702f0a62e0702e4a60e0702dca5ee0702d0a5ae0702c8a58e0702bca56e0702b4a52e0702b0a4ee0702a8a4ae0702a4a46e07029ca42e070298a3ee070294a3ae070290a36e070290a30e07028ca2ce07028ca26e070288a20e07028ca1ae07028ca14e070290a0ee070294a08e070298a00e0702a09fae0702a89f2e0702b09eae0702bc9e4e0702c89dae0702d89d2e0702ec9c8e0703049b8cc100000000000072381c0dd272b81c0dc273381c0db273381c0da273381c0d9273b81c0d9273b81c0d9273b81c0d9273b81c0d9273b81c0d9273b81c0d9273b81c0d9273b81c0da273381c0da273381c0db273381c0ca272b81c0bf273381c0b7274b81c0b0276381c0aa278381c0a427a381c09f27c381c09a27d381c09527db81c09127e381c08d27eb81c08a27eb81c08827f381c08527f381c08327f381c08127f381c07f27eb81c07d27eb81c07b27e381c07927db81c07727d381c07527cb81c07427bb81c07227b381c07127a381c06f279381c06e278381c06d276b81c06c275381c06b273b81c06a271b81c06926d1a059a6716399858866173381c0dd62a592c66477b81c0d862998deae0703498a6637db81c0d168b2994c26128d4666680381c0c26128d4666482b81c0c26128d4666485381c0a351998e1ee0702914867389b81c0a4521a0e30e0702954a6938e381c06b290381c06c292381c06e294381c06f296381c071298381c07329a381c07429bb81c07629db81c07829f381c0792a0b81c07b2a2b81c07c2a3b81c07e2a5381c0802a6b81c0822a7b81c0842a8b81c0872a9b81c0892aab81c08c2abb81c08f2acb81c0912ad381c0942ae381c0972aeb81c09a2afb81c09d2b0381c0a02b0b81c0a32b1381c0a62b1b81c0a92b2381c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨96,112,96,128,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26507 :=
  Segment.checked (readColumns 256 0x226e07015ca1ee07015ca16e070158a0ee070154a04e0701549fae0701509f0e0701509e6e0702693454376381c0bd5ea693454471381b85426d1545c055174b81c056277381c057279b81c05827b381c05927cb81c05a27e381c05b27fb81c05d280b81c05f281b81c060282381c062283381c064283b81c066284381c068284381c06b284b81c06d284b81c06f284b81c072284381c075284381c078283b81c07b282b81c07e282381c081281381c085280381c08927eb81c08f27d381c09527bb81c09d27ab81c0a4279b81c0ac278b81c0b4277b81c0bb277b81c0c1277b81c0c7277b81c0cb277381c0ce277381c0d1277381c0d96cb48ddae07034c9dae07034c9dae0703509d8e0703509d6e0703549d6e0703549d4e0703589d2e07035c9d0e0703609cee0703649cce371b81c0db371b81c0de2000000000006a2bc5bea5172381c09f274381c09b276381c098278381c09527a381c09327bb81c09127db81c09027f381c08f281381c08e282b81c08e284381c08d286381c08d287b81c08d289381c08e28ab81c08f28bb81c09028d381c09128e381c09228f381c094290b81c095291b81c097292b81c099293b81c09b294b81c09d295b81c09f296b81c0a2297b81c0a4298381c0a7299381c0aa29a381c0ad29ab81c0b129b381c0b529c381c0b929cc3218e0702f4e750d86b81c0c239d4361ae070320e770d86bd9ece07033d2770d86bd9eceb75b81c0d859db9c676ea19db81c0db29d381c0d429d381c0ce29d381c0ca29cb81c0c529c381c0c129bb81c0be29b381c0ba29ab81c0b729a381c0b4299b81c0b1299381c0af298b81c0ac298381c0aa297b81c0a8296b81c0a6295b81c0a4295381c0a2294381c0a1293381c0a0292381c09e291381c09d290381c09c28f381c09b28e381c09b28cb81c09a28b381c09a289b81c09a288381c09a287381c09b285b81c09b284381c09c282381c09d280b81c09e27f381c0a027db81c0a227bb81c0a427a381c0a6278381c0a9276b81c0ac274b81c0b1272b81c0b62702fc400000001cae0703749d2e07036c9d8e0703689dce0703689e0e0703649e2e0703649e4e0703609e4e0703609e2e0703609dee0703609d6e0703649cee572b8dc6e0703651cce0703649cce0703689cce0703689cae07036c9c8e07036c9c8e0703709c6e0703749c4e070378801aeb316faa45c6e07028c9cae0702749d0e0702649d4e0702589d8e0702509dae0702449dce0702389dee0702309e0e0702289e0e07021c9e0e0702149e0e07020c9e0e0702049dee0701fc9dee0701f49dce0701f09dae0701e89d6e0701e49d2e0701dc9cee0701d89cae0701d09c4e0701cc9ba721681c4590701619bc5806e173381c0dd5fa5d2e6e476b81c0d95fa5d2e6e479b81c0d55fa592c6d47cb81c0d05f9b4dfce07032182bc5e2dd6eac5625d2e6d781381c0c4622d96ca7539b560ee07031188a7539b5216e07029d4e6d388381c0a7539b8e28e0702a1506f38c381c07028e381c071290381c073292381c074294381c075296381c077298381c07829a381c07a29c381c07b29db81c07c29fb81c07e2a1381c07f2a3381c0802a4b81c0822a6381c0832a7b81c0852a8b81c0872aa381c0882ab381c08a2ac381c08c2ad381c08e2ae381c0912af381c0942b0381c0972b0b81c0992b1b81c09c2b2381c09f2b3381c0a32b3b81c0a62b4381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨96,112,64,96,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28505 :=
  Segment.checked (readColumns 256 0x222e070138a1ae070134a12e070130a0ae070130a02e07012c9f8e0702592c4b37bb81c0964b12cde4e0702ed76964b12d1d8e0703399cbb5da592c4b571381b44c26c1305b84d173b81c04e276381c04f277b81c050279b81c05127ab81c05227bb81c05327cb81c05527db81c05727e381c05827e381c05a27eb81c05c27eb81c05e27eb81c06127e381c06327e381c06527db81c06827d381c06a27c381c06d27bb81c07027b381c07327ab81c07627ab81c07a27ab81c07d27b381c08227bb81c08927c381c09227cb81c0a027cb81c0b527cb81c0d0682fcdf2e070349a4c337cb81c0d369b14df2e07034da6cd66b191f2e07031c9f2e070351a8ce6732d96c964b1d9f0e0703209f0e0703209f2ec76381c0c837cbb1d8e070324df4ed76b81c0c937d3b5dae070328df4e07032c9f4e0703309f2e0703349f0e0703389eee0703409eae0703449e4e0703509dae07035c9cce07037080000016ea0162a6059e9316b23c5b88c1702285cce0702209d4e0702189dae0702109e2e07020c9eae0702089f0e0702049f6e0702049fee070200a04e070200a0ae070200a10e070200a16e070200a1ce070204a22e070204a28e070208a2ee070210a32e070214a36e07021ca3ae070220a3ee070228a42e070230a46e070238a4ae070240a4ee07024ca52e070254a56e070260a58e07026ca5ce070278a5ee070284a62e070290a64e0702a0a66e0702b0a68e0702c0a6b0a85381c0b439b42e16e0702e4e6f0b85b81c0bf39bc2e16e070314e6f0b85bd5eae07033126d0b85bd5eaea75381c0d659b43e1ee929abb0668e070378a66e070358a64e070344a62e070330a5ee070324a5ce070314a5ae070308a58e0702fca54e0702f0a52e0702e4a50e0702dca4ce0702d4a4ae0702cca46e0702c4a42e0702bca40e0702b8a3ce0702b4a38e0702aca32e0702a8a2ee0702a8a2ae0702a4a26e0702a0a20e0702a0a1ce07029ca16e07029ca10e0702a0a08e0702a4a02e0702a89fce0702ac9f4e0702b09ece0702b89e4e0702c09dce0702cc9d2e0702dc9c8e0702f09bac3100000000000000073b81c0db275b81c0d8276b81c0d727739dcee070358ddae673381c0d5376b99cce070350dd8e0703509d8e0703509d8e0703509d8e0703509d8e0703509d8e0703549d6e0703549d6e070359accc375381c0d76bb359ab9474b81c0b1274381c0aa273b81c0a4274381c09f275b81c09a277381c095278b81c09127a381c08c27bb81c08827c381c08527c381c08127cb81c07f27d381c07c27d381c07a27d381c07827d381c07627d381c07427cb81c07227cb81c07027c381c06e27bb81c06d27b381c06b27ab81c06a279b81c068279381c067278381c066277381c064275b81c063274b81c062273381c061271381c06026e9805aa5f16617858c5e1609745d2e07036d7c5d379b81c0d65e974df4e0703457c8e47179200e07032d7e8f4797920ce070301809f4f9fcfe5e585b81c0c060281405f488b81c0c060281405f48b381c0a0502010070381a0d05f68d381c0a050180e3ee0702854261392381c0a150988e50e0702894463396b81c065298b81c06629ab81c06829d381c06a29eb81c06c2a0b81c06e2a2b81c0702a4b81c0722a6381c0742a7b81c0762a9b81c0782aab81c07a2ac381c07c2adb81c07f2aeb81c0822afb81c0852b0b81c0882b1b81c08b2b2b81c08e2b3b81c0912b4b81c0942b5381c0972b6381c09b2b6b81c09e2b7381c0a12b8381c0a52b8b81c0a82b9381c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨96,112,64,96,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28131 :=
  Segment.checked (readColumns 256 0x220e070120a18e07011ca12e070118a0ae070118a00e07024d264537e381c09349914deee07024d2645379381c0ba5d24d2645476381c0cd66ae97493499155c4e06c1149ae8e471149b646173381c047275b81c048277b81c049279381c04a27a381c04b27b381c04c27c381c04e27cb81c04f27d381c05127db81c05327db81c05527db81c05727db81c05927d381c05b27d381c05e27cb81c06027c381c06327bb81c06527b381c06827ab81c06b27b381c06f27b381c07227c381c07627cb81c07a27db81c08027db81c08827e381c09227e381c0a527eb81c0cb65ad4dfae0703399cbc37eb81c0d0682fcdf8e070345a2c137e381c0d168b2994c247e381c0d26932d96c347ebd5eaee77381c0c447ebb9dce070349a4cb65b2190c467f3bddee070314dfcef77b81c0c637fbbddee070318dfeef77b81c0c737fb81c0c827f381c0c927eb81c0ca27e381c0cc27d381c0ce27bb81c0d027a381c0d2277b81c0d6273b81c0db2000000005f26c59294168a405ae8d16ea285c4e0702209cce0702189d4e0702109dce07020c9e2e0702089eae0702049f0e0702009f8e0702009fee070200a04e070200a0ae070200a10e070200a16e070200a1ce070204a22e07020ca26e070210a2ae070214a30e07021ca34e070224a38e07022ca3ce070234a40e07023ca44e070244a46e070250a4ae070258a4ee070264a50e070270a54e07027ca56e07028ca5ae070298a5ce0702a8a5ee0702b8a610884381c0b339842210e0702e0e630884381c0be398c2210f47a381c0c449842210f47a381c0cc4984723908843d1e8ea7539dcee572b81c0d6897c361aec2973b865ae3196381c0d8295381c0d3294b81c0cf294381c0cb293b81c0c8292b81c0c5292381c0c2291b81c0bf290b81c0bd290381c0bb28f381c0b928eb81c0b728db81c0b528cb81c0b428bb81c0b328ab81c0b1289b81c0b1288b81c0b0287381c0af286381c0af284b81c0af283b81c0ae282381c0af280b81c0af27f381c0b027d381c0b127b381c0b3279381c0b5276b81c0b8274b81c0bb271b81c0c026cb204000000000000000001d0e0703689dae07035c9dee0703589e0e874381c0d4378ba1d0e07034cde0e874381c0d3377b9dcee070348ddce0703489dce0703489dce0703489dce07034c9dae07034c9dae07035daece376381c0d66b33198b8475b81c0da6d351a8c8642bd5d6e0702a09d2e0702889d0e0702749cee0702609d2e07024c9d8e07023c9dee0702289e4e0702189e8e07020c9eae0701fc9eae0701f09ece0701e49ece0701dc9eee0701d49eee0701cc9eee0701c49ece0701bc9ece0701b49eae0701b09e8e0701a89e6e0701a09e4e07019c9e2e0701949dee0701909dae07018c9d8e0701889d2e0701849cee0701809c8e07017c9c05e16e9745ae5c16797058e5b16096c5785b175381c0da5b96cde6e070355685b37db81c0d159970e02e07033566884417120ee07031d68894497521ae0703056c8a45175224e07030180b05827d3e7f3f979a2ee070301809f4f9fcfe5e58e381c0a05017ce42e0702814060393381c0a150984e54e0702854262397b81c0a251190e68e07028d466539c381c06729e381c0692a0381c06c2a2381c06e2a4381c0702a6381c0732a7b81c0752a9b81c0772ab381c0792acb81c07c2ae381c07e2afb81c0812b0b81c0842b1b81c0872b3381c08a2b4381c08d2b5381c0902b6381c0932b7381c0962b7b81c0992b8b81c09c2b9b81c09f2ba381c0a22bab81c0a62bb381c0a92bbb81c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨96,112,96,128,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 28158 :=
  Segment.checked (readColumns 256 0x8a381c04a288381c049286381c049284381c048281b81c04727f381c04727cb81c0944a11cde8e0702512847376b81c0cd66ae974944a11d5c4e06d91c9b24716f1205d0e0701209dce0701249e4e0701289ece07012c9f2e0701309f8e0701349fce07013ca00e070140a04e070148a08e070150a0ae070154a0ce07015ca0ee070164a0ee07016ca0ee070178a0ee070180a0ee070188a0ce070194a0ae0701a0a08e0701a8a06e0701b4a04e0701c0a00e0701d09fee0701dc9fae0701f09f8e0702049f6e07021c9f4e0702349f4e0702549f4e0702709f4e0702949f4e0702b49f4e0702cc9f4e0702e49f2e0702f49f2e0703049f0e070349a4c337c381c0d369b18deee070351a8c737b381c0d56ab24deae070355aaca37a381c0cc279bb9dce974b81c0cd4793a5d2e07035daed369b395e2e874381c0d03783a1d0e070348ddce773b81c0d4375b95cae07035cdcce07037080000000000190a41692745b29816fa505c8e0702449d0e07023c9d8e0702349e0e0702309e8e0702289f0e0702249f6e0702249fee070220a04e070220a0ae070220a12e070220a18e070220a1ce070224a22e07022ca28e070230a2ce070234a30e07023ca36e070240a3ae070248a3ee070250a42e070258a46e070260a4ae07026ca4ee070274a52e070280a56e07028ca58e070298a5ce0702a8a5ee0702b4a62e0702c4a650984b81c0b6399c2612e0702e8e690a85381c0c039a42a14e070318e690a853d5eae0703352690a853d5eaea75395cae070359a6b0f87ba4a6aec19a381c0de29a381c0d629a381c0d0299b81c0cc299381c0c7299381c0c4298b81c0c0298381c0bd297b81c0ba297381c0b7296381c0b4295b81c0b2295381c0b0294b81c0ad293b81c0ab293381c0a9292381c0a8291381c0a6290b81c0a528fb81c0a328eb81c0a228db81c0a128cb81c0a028bb81c09f28a381c09f288b81c09e287b81c09e286381c09f284b81c09f283381c09f281b81c0a0280381c0a127e381c0a227cb81c0a427b381c0a5279381c0a7277381c0aa275381c0ac273381c0b02702d05b6ba16731c4000000001d2e07036c9dce0703609e4e0703589ece0703549f0e0703509f4e07034c9f8e07034c9fae07034c9fce07034c9fce07034c9fae07034c9f6ed76b99cce0703511e2e874381c0d4375381c0d5274b81c0d6274b81c0d7274381c0d8273b81c0da272b81c0db272381c0dd60ad8dc4e0703799ea836b2845b69b16fa585c4e0702449c8e0702349cce0702289cee0702209d2e0702149d4e07020c9d6e0702049d8e0701fc9d8e0701f49d8e0701ec9d8e0701e49d8e0701dc9d8e0701d49d6e0701cc9d4e0701c89d2e0701c09d0e0701bc9cce0701b49c8e0701b09c4e0701ac9c06a16e1a45ac6816799c5906616199457a65174b81c0db5d194de2e07035d6e6537c381c0d35ba391c6547f381c0ce5c23d1e65481b81c0c95ca3d1e65484381c0c05eae170b25929d4e91489ecf665886b81c0c2612cd66a351995624e07030984a35199522ee07028d466638db81c0a351998e40e0702914867392b81c0a4521a0e52e0702954a69396b81c06a299381c06c29b381c06d29d381c06f29f381c0712a1381c0732a3381c0752a5381c0762a6b81c0782a8b81c07a2aa381c07b2abb81c07d2ad381c07f2aeb81c0822b0381c0842b1381c0862b2381c0882b3b81c08b2b4b81c08e2b5b81c0912b6381c0942b7381c0972b8381c09a2b8b81c09d2b9381c0a12ba381c0a42bab81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨96,112,96,128,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27783 :=
  Segment.checked (readColumns 256 0x8a381c045288381c044286381c043284381c042281b81c04127f381c09148904df2e070245224137a381c0b85c2412040476b81c0cc662e17090481015c4e06ca351a4036c1045b841174381c042276b81c042278b81c04327ab81c04427c381c04527db81c04627eb81c04827fb81c049280b81c04b281381c04d281b81c04e282381c050282b81c052282b81c054282b81c057282381c059282381c05b281b81c05e281381c061280b81c064280381c06627fb81c06a27f381c06d27eb81c07027eb81c07527e381c07a27e381c08027eb81c08627eb81c08d27eb81c09527f381c09e27f381c0a627eb81c0ad27eb81c0b327eb81c0b727e381c0bb27db81c0cf67af8df6e070341a0c037d381c0d26930cdf2e070349a4c437c3c9e4ec76381c0d369b195f0ec76381c0d46a3211eeeb75b81c0d56ab251eceb75b81c0d66b345a2cb57aba9d4e07035daed2693355e6e974b81c0d86c351a8cf578ba1d0e070365b2d66b3495dae673381c0d6373b81c0db200000000000060a945989d16a25c5b6941702445cae0702389d2e0702309dae07022c9e2e0702249eae0702209f0e0702209f8e07021c9fee07021ca06e07021ca0ce070220a12e070220a16e070224a1ce07022ca20e070230a26e070234a2ae07023ca2ee070244a32e07024ca36e070254a3ae07025ca3ee070264a42e070270a46e07027ca4ae070288a4ee070294a50e0702a0a54e0702b0a56e0702c0a590683381c0b5396c1a0ce0702e4e5b0683381c0bf39741e0ef379b81c0c5497492491a8d41e0ef379b81c0cc697472390a8539dcce07035965d0d86bb0a5cee196b8c65ae070360a58e07034ca58e070338a56e070328a54e070318a52e07030ca50e070300a4ee0702f4a4ce0702e8a4ae0702e0a48e0702d4a46e0702cca42e0702c4a40e0702bca3ce0702b8a38e0702b0a36e0702aca32e0702a8a2ee0702a0a2ae07029ca26e07029ca22e070298a1ce070294a18e070294a12e070294a0ce070294a06e070298a00e0702989fae07029c9f4e0702a09ece0702a49e6e0702ac9dee0702b89d6e0702c09cce0702d09c0b816d2f840000000000001d4e0703689e0e07035c9e8e0703549f0e0703509f6e07034c9fae070348a00e070348a02e070344a06e070344a08e070348a0ae070348a08f2793a5d2e070349206f178ba1d0e07034d1f6f47a3b5dae974b99cce0703519d6e0703549d4e0703589d2e07035c9cee0703649cce07036982af372381c0dc66290dc4e070379a69d36c2605b89216fa385c08a171b81c086272381c084273381c081273b81c07f273b81c07d274381c07b274b81c079274b81c077274b81c075274b81c074274381c072274381c070273b81c06f273381c06d272b81c06c271b81c06b2701a45be6816e99c5b26616a9945a0651649905866315f18c57062174b81c0da59988de4e0703595e6337cb81c0d25698cdfee0703395863382b81c0ca56a211063485381c0c5572251264487b81c0c057a29146448a381c0b8592b95ca954a7d3e8c46195e30e07030984a35199523ae07028d4666391381c0a351998e4ce0702914867395b81c0a4521a0e60e0702954a6a39a381c06b29cb81c06e29eb81c0702a0b81c0722a2b81c0742a4b81c0762a6b81c0782a8b81c07a2aa381c07c2ac381c07e2adb81c07f2af381c0812b0b81c0842b2381c0862b3b81c0882b4b81c08a2b5b81c08c2b6b81c08f2b7b81c0922b8b81c0952b9b81c0982bab81c09b2bb381c09e2bc381c0a22bcb81c0a52bd381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨96,112,0,128,32768,73728⟩ := (cutB 64 (cutF 53248 (cutB 32 b0_ok b1_ok) (cutB 32 (cutF 63488 b2_ok b3_ok) (cutF 63488 b4_ok b5_ok))) (cutF 53248 (cutB 96 b6_ok b7_ok) (cutB 96 (cutF 63488 b8_ok b9_ok) (cutF 63488 b10_ok b11_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
