import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
def b0 : Box := ⟨48,64,0,32,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26201 :=
  Segment.checked (readColumns 256 0x77b81c0a9549c4dd8e0702a55272374b81c0c562aa95473473381c0d369b158aaa551d15c4e06c9d89b27816d1e85c07c171b81c07e271b81c080271381c08427021c59e8b171381c0de63240dc4e0703757a97371b81c0dd56294dc8e0703709cae07036c9cce0703689cee0703689cee0703649d0e0703609d2e07035c9d4e07035c9dae0703589ece070354a3cff7fb81c0d5390b81c0d3291b81c0d2292381c0d0292b81c0cd291381c0cb290b81c0ca28fb81c0c828f381c0c628eb81c0c528e381c0c428db81c0c328d381c0c228cb81c0c128bb81c0c128b381c0c028a381c0c0289381c0c1288b81c0c1287381c0c2286381c0c4285381c0c5283b81c0c852a40e08e070329568b380381c0cd5721cdfae070341628337c381c0d359a69348047a381c0d65aa65327d477381c0d95b265327b473381c0dd5c1e0d767615f9d0588731679c85be71172b81c070274b81c06f276b81c06e278b81c06e27ab81c06e27c381c06e27e381c06e27fb81c06e281b81c06e283381c06f284b81c06f286381c070287b81c070289381c07128ab81c07228bb81c07328d381c07428eb81c07528fb81c076291381c078292381c079293381c07b293b81c07d294b81c07f295381c082295b81c084296381c087297381c08a297b81c08d297b81c090298381c093298b81c096299381c099299381c09d299b81c0a0299b81c0a4299b81c0a8299b81c0ac299b81c0b0299c2612e0702d4e670984b81c0b939942612e0702f8e630884381c0c339842210f47a381c0c949741e0ef379b81c0cf496ba5cce07035ce570b85bb0a52f01933b4648e070374a42e070360a3ee070354a38e070348a34e070340a30e070338a2ae070330a26e07032ca22e070328a1ce070324a16e070324a10e070324a0ae070324a04e0703289fce07032c9f2e0703349e6e0703449d4e07035c800000000000000000000000000000001c4e0703709c8e0703609cce07034c9d0e07033c9d4e0703289dae0703189e4e0703049f0e0702f4a10fe7f3d1e8e0702e5220f87c381c0b538a3e9f4e0702c0e2efb7db81c0ac38cb81c0a828d381c0a428e381c0a128eb81c09d28f381c09928f381c09528fb81c09228fb81c08e28fb81c08b28fb81c08728fb81c08428f381c08128eb81c07e28e381c07b28db81c07828cb81c07628c381c07428b381c07228ab81c070289b81c06e288b81c06c287b81c06b286b81c069285b81c068284b81c066283381c065282381c064280b81c06327f381c06227db81c06127c381c06127ab81c060278b81c05f276b81c05f274381c05e271381c05e2699785945e1639785cae07037990944a17d1dee0703618e934997d1eee0703458e944a1811fae070345a2c160a85428140985a04e07030582a25118d210e07030582a251191218e07028d4665388b81c0a45219ce2ae0702954a6938c381c0a6531ace38e07029d4e6d390381c070291b81c073293381c075294b81c079296381c07c297b81c07f298b81c08229a381c08529bb81c08729cb81c08a29e381c08d29f381c08f2a0b81c0912a1b81c0942a2b81c0972a3b81c09a2a4381c09d2a5381c0a02a5b81c0a32a6381c0a62a6b81c0a92a7381c0ac2a7b81c0af2a8381c0b22a8381c0b42a8b81c0b72a8b81c0ba2a8b81c0bd2a8b81c0c02a8b81c0c22a8b81c0c52a8b81c0c82a8381c0cb2a8381c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨48,64,32,64,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26352 :=
  Segment.checked (readColumns 256 0x7ab81c066278b81c066276b81c0a45219cdd2e07030984a4521a11c6e070365b2d26930d86a5529a59b66a16e1ac5cae0701b49d0e0701b89d4e0701c09d6e0701c89d8e0701d49d8e0701dc9d8e0701e89d6e0701f09d4e0702009d0e07020c9cce07021c9cae0702d96c8b373381c0d761244dcee0703616699374381c0d8274b81c0d7274b81c0d6275381c0d6275b81c0d5276381c0d4276381c0d4276b81c0d3276b81c0d3277381c0d2277381c0d2278b81c0d127a381c0d127c381c0d127e381c0d127fb81c0d0281381c0d0282381c0cf282b81c0ce283381c0ce283381c0cd283381c0cd283381c0cc282b81c0cc282b81c0cd281b81c0cd281381c0ce280381c0cf27f381c0d027db81c0d227c381c0d327ab81c0d5278b81c0d8276381c0da52a38dcce07037558883592105708015e9f858a7c16a1e85c079172b81c077274b81c076276b81c075278b81c07527a381c07427c381c07427db81c07427fb81c073281381c073282b81c074284381c074285b81c074287381c075288b81c07528a381c07628bb81c07728d381c07828e381c07928fb81c07a291381c07b292381c07c293381c07e294381c080295381c082296381c084296b81c086297b81c089298381c08b299381c08e299b81c09129a381c09429ab81c09729b381c09b29b381c09e29bb81c0a229bb81c0a629c381c0aa29c381c0ae29cb81c0b229cc3218e0702dce730c86381c0bc39c43218e070304e6f0b85bd5eae07031d26d0b85bd5eae07033926b0a853d5eaea75381c0d659a43e1eea2993b8660e9197b81c0da296b81c0d5295b81c0d1294b81c0ce293b81c0cb292b81c0c8292381c0c6291381c0c4290381c0c228f381c0c128e381c0bf28d381c0be28c381c0bd28b381c0bc28a381c0bc288b81c0bb287b81c0bb286381c0bb284b81c0bc282b81c0bd280b81c0be27eb81c0c027cb81c0c327a381c0c6276b81c0cb271b81c0d4200000000000000000000000071381c0dd272381c0db272b81c0d9272b81c0d6273381c0d3273b81c0cf274381c0ca275381c0c6276b81c0c2278381c0bd27a381c0b927cb81c0b5280381c0b1283381c0ad285381c0a9286b81c0a5287b81c0a1288b81c09d289381c099289b81c09528a381c09128ab81c08e28ab81c08a28ab81c08728ab81c08428a381c081289b81c07e289381c07c288b81c07a288381c077287381c075286b81c073286381c071285381c070284381c06e283b81c06c282b81c06b281b81c06a280381c06827f381c06727db81c06627cb81c06527b381c064279b81c063277b81c063275b81c062273b81c0612701845a26016498058c60172b81c0de63a512860477b81c0d863a51286047b381c0d163984dfae070345a2c160a854261581b81c0c160a854262484381c0c160a854262487381c0a25118ce24e070289446438bb81c0a351998e36e070291486838fb81c06a291381c06c293381c06f294b81c071296381c074298381c076299b81c07929b381c07c29c381c07e29db81c08129f381c0832a0b81c0852a1b81c0872a3381c08a2a4381c08c2a5b81c08f2a6381c0922a7381c0952a8381c0972a8b81c09a2a9b81c09d2aa381c0a02aab81c0a32ab381c0a62abb81c0a92ac381c0ac2acb81c0af2ad381c0b22ad381c0b52ad381c0b82adb81c0bb2adb81c0be2adb81c0c12adb81c0c42adb81c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨48,64,0,32,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28330 :=
  Segment.checked (readColumns 256 0x77b81c0a05017cdd8e07030180a05017d1d2e070341a0c0602814060573381c0d96cb45a2c160a854261671381ae6226ba753a6326d1945c066171b81c068271b81c06a271381c06c2701b85c4e070379a871371b81c0dd669cce5b2391c69c8e07036d8e77599c92491573381c0da609e966f2492449cee070365747e59d445d2e07035d688349e43dd4e070359588849f439d8e070355409249fc35dae07034ce810a77b81c0d23a0c1de2e070344e84fd7d3b5dae0703412871188b81c0ce3a1c4622e070334e84e070330a84e07032ca82e070328a82e070324a7ee07031ca7ae070318a72e070310a6ee07030ca68e070308a62e070304a5ce070300a58e0702fca54e0702fca4ee0702f8a4ae0702f8a46e0702f8a42e0702f8a3ce0702fca38e0702fca32e070300a2ce070304a26e07030ca20e070314a1ae07031ca12e0703252c8e382381c0cc4fa14dfee07033d488037d381c0d2541f0de6e0703555a78375381c0da591d4d6e7315f1c45886f1669b85ac6d16f1b05c6e0701ac9d0e0701ac9d8e0701a89dee0701a89e6e0701a89ece0701a49f4e0701a49fae0701a8a00e0701a8a08e0701a8a0ee0701aca14e0701aca18e0701b0a1ee0701b4a24e0701b4a2ae0701b8a2ee0701c0a34e0701c4a38e0701c8a3ee0701d0a42e0701d4a44e0701dca46e0701e8a4ae0701f0a4ce0701fca4ee070204a50e070210a52e07021ca54e070228a56e070234a56e070244a58e070250a5ae070260a5ae07026ca5ae07027ca5ae07028ca5ae07029ca5ae0702b0a5b0683381c0b039641a0ce0702d4e570582b81c0ba3954160ae070300e5104823c9e4e07031924d0381bc5e2e07033524908843b5cae0703552470a853c8a42f418f3c0638e418cb81c0dd28bb81c0d928a381c0d6289381c0d4287b81c0d3286381c0d2285381c0d1283b81c0d0281b81c0d0280381c0d127e381c0d227bb81c0d4278381c0d8200000000000000000000000000000000000072381c0da273b81c0d3274b81c0ce275381c0c9275b81c0c4276b81c0bf278381c0ba279b81c0b627bb81c0b127eb81c0ad282b81c0a8286381c0a4288381c0a0289b81c09c28ab81c09828bb81c09428c381c09028cb81c08c28d381c08928d381c08528d381c08228d381c07e28d381c07b28cb81c07828cb81c07528bb81c07328b381c07028ab81c06e289b81c06c289381c06a288381c068287b81c066286b81c065285b81c063284b81c062283b81c060282b81c05f281381c05e280381c05d27eb81c05c27d381c05b27bb81c05a27a381c05a278381c059276381c058274381c058271b81c05826e1605a25716415c58658173b81c0dc60960de6e0703597e5937e381c0d1602351a5a481381c0c96123d1e5b484b81c0c06027d3e7e3f17561ce070301809f4f9fcfe5e589b81c0c06028140804017d630e070285426138e381c0a25118ce42e0702894464392b81c0a351998e52e0702914868396381c0a6531ace60e0701b4a66e0701c0a6ce0701d0a72e0701dca78e0701e8a7ee0701f8a84e070204a8ae070214a90e070220a96e07022ca9ce070238aa0e070244aa6e070254aaae070264aaee070270ab0e070280ab4e07028cab6e070298ab8e0702a4abce0702b0abee0702bcac0e0702c8ac0e0702d4ac2e0702dcac4e0702e8ac4e0702f4ac4e070300ac4e07030cac4e070314ac4e070320ac4e07032cac52190b81c0ce3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨48,64,0,32,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 28272 :=
  Segment.checked (readColumns 256 0x1dee0702713857376381c0be5f2713857474b81c0cf67af97c9c4e1615cce070369a858371381aa5926b261305a26c9705be5d171381c05e271381c06029aca2511b71381c06249d455c06429f4a2511271381c0de6a999683289443dc6e0703719c685a24a6530e72b81c0db641ad68d2994c35cce070365846e5a3c35d0e07036178714a4c35d4e0703596c754a5431d8e07035560794a5c31dae07034d547e4a642ddee07034942844a6421e2e070340e99047abbddeea75381c0cf5a6c5a2cfb7dbb5dae07033569b168b381c0cc3a645a2ce07032ce96e070324a96e070320a94e07031ca90e070314a8ee070310a88e07030ca82e070308a7ae070304a74e070300a6ee070300a68e0702fca62e0702fca5ce0702f8a58e0702f8a52e0702f8a4ee0702f8a48e0702f8a44e0702fca3ee0702fca38e070300a32e070304a2ce07030ca26e070310a1ee070318a16e070320a0ce070328a02e0703349f6e070345328337a381c0d4509f4dd6e07036950793579d456c7315e9c4588701669b85aa6d16e1b05c06b172b81c06a274b81c06a276b81c069278b81c06927a381c06927c381c06927db81c06927f381c069280b81c06a282381c06a283b81c06b285381c06b286b81c06c287b81c06d289381c06e28ab81c06f28bb81c07128cb81c07228db81c07428eb81c07628f381c078290381c07a290b81c07d291381c07f291b81c082292381c085292b81c088292b81c08b293381c08e293b81c092293b81c095294381c099294381c09d294381c0a1294381c0a629441208e0702a8e4f0381b81c0af39340e06e0702d0e490281381c0b939140602e0702f8e4100803c1e0e07031523b158ac361afe7f3bddee070331a350783bd5cae070355230fc18abf0624f8187bc4618e5184b8060ee070374a08e07036ca04e0703689fee0703689f6e0703689eee07036c9e2e07037880000000000000000000000000000000000000001c8e0703649d0e0703489d4e0703309d6e07031c9d8e0703089dae0702f49dee0702e09e2e0702cc9e8e0702b89eee0702a49f6e070294a00e070280a0ce070270a16e070260a1ce070250a22e070240a24e070230a28e070220a2ae070214a2ae070204a2ce0701f8a2ae0701eca2ae0701dca2ae0701d0a28e0701c8a26e0701bca24e0701b4a22e0701aca1ee0701a4a1ce07019ca18e070194a14e07018ca12e070184a0ee070180a0ae07017ca06e070174a00e0701709fce07016c9f6e0701689f2e0701649ece0701609e6e0701609dee07015c9d8e07015c9d0e0701589c6e0701589bc5616b1585985616215857e56174381c0dc5d95cde8e0703596e5837eb81c0d15a964e08e0703316c8844169214e0703196c8944971220e0702fd708b4597522ae07030180b05828140804017da34e07030582a150a05026158f381c0a25118ce46e07028d4665393b81c0a45219ce56e0702954a69397b81c0a6531ace64e07029d4e6e39b381c0a9549c8e72e0702ad567639e381c07b2a0381c07f2a1b81c0842a3381c0892a4b81c08d2a6381c0902a7b81c0932a9381c0962aab81c0982ac381c09b2ad381c09e2ae381c0a12af381c0a42afb81c0a72b0b81c0aa2b1381c0ac2b2381c0af2b2b81c0b12b3381c0b42b3b81c0b72b4381c0b92b4381c0bc2b4b81c0be2b4b81c0c12b5381c0c42b5381c0c62b5381c0c92b54964ae070330ed52592b81c0ce3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨48,64,32,64,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 28058 :=
  Segment.checked (readColumns 256 0x7ab81c056278b81c09b4d958ddae0702713857374b81c0be5f2713857471b81c0dd6d960db45916e1685cae07016c9d0e0701709d4e0701789d6e0701809d6e0701849d6e07018c9d6e0701949d4e0701a09d2e0701a89d0e0701b49d0e0701bc9d2e0701c89d6e0703198cab559d51d8e07035daece639e51dce070345767d377b81c0d059a04de2e0703395487379381c0cd4ea48de8e0703309eae07032c9ece0703289eee0703249f2f2793b1d8e0703211faee77381c0c73813c5e2e070318e10e070318a1ce070314a24e070314a28e070310a2ae070310a2ce070310a2ce070310a2ce070310a2ce070310a2ae070310a28e070310a26e070310a24e070314a20e070314a1ce070318a18e07031ca14e070320a0ee070328a08e07032ca02e0703349f8e0703409eee0703489e2e0703593a8d374b81c0da53a14d608015c1f057c7a1631e059e7616b9d05bc73171b81c072273b81c071275b81c070277b81c070279381c06f27b381c06f27cb81c06e27e381c06e280381c06e281b81c06e283381c06f284b81c06f286381c070287b81c070289381c07128a381c07228bb81c07328d381c07428e381c07528fb81c077290b81c079291b81c07a292381c07c293381c07f294381c081295381c083295b81c086296381c088296b81c08b297381c08f297b81c092298381c095298b81c099298b81c09d299381c0a1299381c0a5299b81c0aa299c2612e0702b8e670984b81c0b339942612e0702e0e630884381c0be39842210f47a381c0c4497c1e0ef379b81c0cb49743218ea73381c0d4496c3a1cef295bc8652ec194381c0de293381c0d9292381c0d5291381c0d1290381c0cf28f381c0cc28e381c0ca28d381c0c828c381c0c728b381c0c628a381c0c5289381c0c4287b81c0c3286381c0c3285381c0c3283b81c0c3281b81c0c4280381c0c527e381c0c627bb81c0c9278b81c0cc275381c0d12000000000000000000000000000072381c0db273b81c0d7274381c0d3274b81c0cf275381c0cb275b81c0c7275b81c0c2276381c0bd276b81c0b9277b81c0b4278b81c0b027a381c0ab27c381c0a727eb81c0a3281381c09f283381c09b284b81c097285b81c093286b81c08f287381c08b287b81c088288381c084288381c081288381c07e288381c07b287b81c078287381c075286b81c073286381c071285b81c06f285381c06d284b81c06b283b81c069283381c068282381c066281381c065280381c06327f381c06227e381c06127d381c06027bb81c05f27a381c05e278b81c05d277381c05c275b81c05c273b81c05b271381c05b26d9685a05a16416858659173b81c0dc60168de6e0703597e5a37db81c0d1602391c5b481b81c0c96123d1e5b484b81c0bf5fa793c7d3e97161ee070301809f4f97522ae070301809f4f9f8fc5d58d381c09f4f9fcfe6f3797963ee0702814060391b81c0a150984e4ee0702894463395b81c0a351994e5ee0702914867399b81c06a29b381c06c29d381c06f29eb81c0722a0381c0752a1b81c0772a3b81c07a2a5381c07d2a6381c0802a7b81c0832a9381c0852aab81c0882abb81c08b2ad381c08f2adb81c0922aeb81c0962afb81c0992b0b81c09c2b1381c09f2b1b81c0a22b2b81c0a52b3381c0a82b3b81c0ab2b4381c0ae2b4381c0b12b4b81c0b42b5381c0b82b5381c0bb2b5381c0be2b5b81c0c12b5b81c0c42b5381c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨48,64,32,64,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27759 :=
  Segment.checked (readColumns 256 0x1eae07025d2e4e378b81c0984c13cddae0702f178984c13d1d2e0703399cbc5e261304f571b81c0de6c940db25116d9485c8e07014c9cee0701509d2e0701549d4e07015c9d6e0701649d6e0701689d4e0701709d4e0701789d2e0701849d0e07018c9d2e0701949d6e0701a09d8e07030d86a6531ad1dce070349a4c46229d4e6e578381c0d76bb49a4cd5f1c95e2e0703356a76379b81c0cc571e8deae07032d4a8037b381c0ca4d224df0e0703209f2e07031ca5f2b7db81c0c6398c95feef77b81c0c549947a0af279381c0c44873ddeee07030ce32e070308a36e070308a38e070304a38e070304a38e070304a38e070300a38e070300a36e070300a34e070300a32e070300a30e070304a2ee070304a2ae070308a26e07030ca22e07030ca1ee070314a1ae070318a14e07031ca0ee070324a06e07032c9fce0703389f2e0703449e6e0703549d4e0703689488515720056a7d15e9e858a781669d85aa7416d9cc5c071172b81c070274381c070276381c06f278381c06e279b81c06e27bb81c06e27d381c06e27eb81c06e280381c06e281b81c06e283381c06e284b81c06f286381c070287b81c070289381c07128a381c07228bb81c07428cb81c07528db81c07728eb81c07928fb81c07b290b81c07d291b81c07f292381c081293381c084293b81c086294381c089294b81c08c295381c090295b81c093296381c097296381c09b296381c09f296b81c0a3296c1a0ce0702a0e5b0683381c0ad39641a0ce0702c8e570582b81c0b73954160ae0702f4e531f8fc5a2d04823c9e4e07030da4f158ac0e06f178b81c0cb592c2a14f072b81c0d44923d8644f71903c863ce618e381c0dd28d381c0d928c381c0d628b381c0d328a381c0d1289381c0cf288381c0ce287381c0cd286381c0cc284b81c0cb283381c0cb281b81c0cb280381c0cc27e381c0cd27c381c0cf279b81c0d1275b81c0d620000000000000000000000000000000072381c0da273b81c0d5274b81c0d1275381c0cd275b81c0c9276381c0c4276b81c0bf276b81c0ba276b81c0b5277381c0b0277b81c0ac279381c0a727a381c0a327c381c09f27e381c09a280381c096281b81c092283381c08e284381c08b285381c087285b81c084285b81c080286381c07d286381c07a285b81c077285b81c074285381c072284b81c070284381c06d283b81c06b283381c06a282b81c068281b81c066281381c064280381c06327f381c06227e381c06027d381c05f27c381c05e27ab81c05d279b81c05c278381c05b276b81c05b274b81c05a273381c059271381c05926e1605a8581651605865815f1605d0e070371745837a381c0d65b964dfae0703456a59382381c0cc5b221105a485b81c0c65ba25125b488b81c0bf5fadd6eaf57a793c5c68bb81c0c06027d3e7e3f175638e070301809f4f9fcfe5e590b81c0a050180e4ae0702854281409c4e261595381c0a25118ce5ce07028d4665399381c0a45219ce6ce0702954a6a39cb81c06d29eb81c0702a0381c0742a2381c0772a3b81c07b2a5381c07f2a6b81c0822a8381c0852a9b81c0882ab381c08a2acb81c08d2ae381c0902af381c0942b0381c0972b1381c09a2b2381c09d2b3381c09f2b4381c0a22b4b81c0a52b5381c0a82b6381c0ab2b6b81c0ad2b7381c0b02b7b81c0b32b8381c0b62b8381c0b92b8b81c0bc2b8b81c0bf2b9381c0c22b9381c0c52b9381c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨48,64,64,96,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26722 :=
  Segment.checked (readColumns 256 0x1f2e0701789eae0701789e0e0701789d6e070281405f372381c0d86c341a0c060281405f66e1805ba61173b81c062275b81c064277381c065278b81c067279b81c06827a381c06a27ab81c06c27b381c06f27b381c07127b381c07427ab81c07627ab81c07927a381c07c279381c080278381c083277b81c087276b81c08c275b81c092275b81c0be5f26cdd6e07032c9d8e0703449dae07034c9dae07034c9dce0703489dce0703489dce0703489dee0703449dee0703449dee0703449dee0703449dee0703449dee0703449dee0703449e0e0703449e4e0703449e6e0703449eae0703449ece0703489eee0703489eee0703489eee07034c9eee07034c9ece0703509e8e0703549e6e0703589e0e07035c9dae0703649d4e0703689cae0703748015a9415b2385808a16821c5ba84171b81c082273b81c080275b81c07f277b81c07d279381c07c27b381c07c27cb81c07b27e381c07b280381c07a281b81c07a283381c07a284b81c07a286381c07a287b81c07b289381c07b28ab81c07c28c381c07c28db81c07d28eb81c07e290381c07f291b81c081292b81c083293b81c085294b81c087295b81c089296381c08b297381c08d298381c08f298b81c092299b81c09529ab81c09729b381c09a29bb81c09d29cb81c0a129d381c0a429db81c0a829db81c0ac29e381c0b129e43a1ce0702d8e790e87381c0bb39e43a1ce070300e790e873ddeee0703192770d86bd9ece0703352750d86bd9eceb75b81c0d659d44622e929c3b466ee619b381c0d929a381c0d3299b81c0cf298b81c0cb298381c0c8297b81c0c5296b81c0c2296381c0bf295381c0bd294b81c0bb293b81c0b9293381c0b7292381c0b6291381c0b4290b81c0b328fb81c0b228eb81c0b128db81c0b028c381c0af28b381c0af289b81c0af288b81c0af287381c0af285b81c0b0283b81c0b1282381c0b2280381c0b427e381c0b627c381c0b9279b81c0bd277381c0c2274381c0c826fb4c400000000000000001c4e0703789c8e0703709cae07036c9cae07036c9cce07036c9cce0703689cce0703689cce0703689cce07035c9cce0703449cce0703289cee0703109d2e0702fc9d8e0702e89e0e0702d49e8e0702c49f2e0702b09fae0702a0a00e07028ca06e07027ca0ae07026ca0ce07025ca0ee07024ca10e070240a10e070230a10e070224a10e070218a10e070210a0ee070204a0ee0701fca0ce0701f4a0ae0701e8a08e0701e0a06e0701dca04e0701d4a02e0701cc9fee0701c89fae0701c09f8e0701bc9f4e0701b49eee0701b09eae0701ac9e4e0701a89e0e0701a49d8e0701a09d2e07019c9cae0701989bc6616719458e641621905cae0703798a954a9911dce0703658a954a9911eae07034d8a954a9911f8e070345a2c964b0582a25120d0664780b81c0c26128d4665483b81c0c26128d4665486381c0a351998e22e07028d466638ab81c0a45219ce34e0702954a6938f381c06a291b81c06c293b81c06e295b81c070297b81c072299381c07429ab81c07629c381c07829db81c07b29f381c07d2a0b81c07f2a2381c0812a3b81c0832a4b81c0852a6381c0872a7381c0892a8381c08c2a9381c08f2aa381c0912ab381c0942abb81c0972acb81c09a2ad381c09d2ae381c09f2aeb81c0a22af381c0a52afb81c0a82b0381c0ab2b0b81c0af2b0b81c0b22b1381c0b52b1381c0b82b1381c0bc2b1b81c0bf2b1b81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨48,64,96,128,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26728 :=
  Segment.checked (readColumns 256 0x1f8e07015c9eee07015c9e4e07015c9d8e0702713858372381c0cf67af97c9c4e1615ba5916f1645d0e0701689dae07016c9e2e0701749eae0701789eee0701809f4e0701849f6e07018c9fae0701949fce07019c9fee0701a4a00e0701aca00e0701b8a00e0701c0a00e0701cca00e0701d89fee0701e49fce0701f09f8e0701fc9f4e07020c9f2e07021c9ece0702309e8e0702449e4e07025c9e2e0702809dee0702c89dee0702fc9dee07031c9dee0703309dee07033c9dee0703449dee0703449dee0703449dee0703449dee0703449dee0703449dce0703489dce0703489dce0703489dae0703489dae07034c9dae673381c0d3376b81c0d4276b81c0d5276b81c0d5276381c0d6275b81c0d7275381c0d9273b81c0da272381c0dd200000059a885969816d2485c08f173381c08c274b81c08a276b81c088278b81c08627a381c08527c381c08427db81c08327f381c082281381c082282b81c081284381c081285b81c081287381c081288b81c08228a381c08228bb81c08328d381c08428eb81c08528fb81c087290b81c089292381c08a293381c08c294381c08e295381c090296381c092296b81c095297b81c097298b81c09a299b81c09c29a381c09f29b381c0a329bb81c0a629c381c0a929d381c0ad29db81c0b129e43a1ce0702d8e7b0e87381c0ba39ec3a1ce070300e7d0f87bddeee07031927d0f87bddeee07033127b0e873ddeeeb75b81c0d559ec4e26e929e3b4676e419d381c0d829cb81c0d229c381c0ce29bb81c0c929b381c0c629a381c0c2299b81c0bf299381c0bc298b81c0ba298381c0b7297b81c0b5296b81c0b3296381c0b1295381c0af294b81c0ad293b81c0ab293381c0aa292381c0a8291381c0a7290381c0a628f381c0a628e381c0a528cb81c0a428bb81c0a428a381c0a4288b81c0a4287381c0a5285b81c0a6284381c0a7282381c0a9280b81c0aa27eb81c0ac27d381c0ae27b381c0b1279381c0b4277b81c0b8275381c0bd272b81c0c3270330400000000001c6e0703789cae0703709cce07036c9cce07036c9cce371b81c0da373381c0da273381c0da273381c0da273381c0da273381c0da272b81c0db272b81c0db272b81c0db272381c0dc272381c0dd271b81c0dd271381c0c6271b81c0bd273b81c0b6275381c0b0277381c0aa278381c0a5279b81c0a127ab81c09c27b381c09827c381c09427c381c09127cb81c08e27d381c08c27d381c08927d381c08727d381c08427d381c08227cb81c08027cb81c07e27c381c07d27bb81c07b27b381c07927ab81c078279b81c076279381c075278381c073277381c072275b81c071274381c070272b81c06f2701b85ae6d1651b058a6b1609a85c8e07037982964b1a91dae07036582964b1a91e8e07035582964b1a91f4e07033d826a37fb81c0c361af178b45a2954a6a682b81c0c361ad168a5529a9614e0702954a6a387381c0a6531ace26e0702994c6b38bb81c0a6531b0e38e07029d4e6e390381c06f292381c071294381c073296381c074298381c07629a381c07829bb81c07929db81c07b29fb81c07c2a1381c07e2a2b81c07f2a4381c0812a5b81c0822a7381c0842a8381c0862a9381c0892aab81c08b2abb81c08e2ac381c0902ad381c0932ae381c0952af381c0982afb81c09b2b0b81c09e2b1381c0a12b1b81c0a42b2381c0a72b2b81c0aa2b3381c0ad2b3b81c0b12b3b81c0b42b4381c0b82b4381c0bc2b4b81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨48,64,64,96,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28422 :=
  Segment.checked (readColumns 256 0x1f2e07013c9eae07013c9e0e070261304f375b81c0bc5e261304f472381c0d76bb399cbc5e261305066d9445ba52173b81c053275b81c054277381c055278381c056279381c058279b81c05a27a381c05b27ab81c05d27ab81c05f27ab81c06127a381c06427a381c066279b81c069279381c06b278b81c06e278381c071278381c074278b81c078279b81c07c27a381c0b058200deae0702cd668537bb81c0cf67af9668c47c381c0d269310df2e07034da6cd66b191f4e0703189f4e0703189f4e0703189f6e0703149f6e0703149f6f47a3b5dae0703151f8ee77381c0c537ebb9dce070314dfeef77b81c0c5380381c0c5281381c0c5281b81c0c5282381c0c6282381c0c6282381c0c7282381c0c8281b81c0c9281381c0ca280381c0cb27f381c0cc27e381c0ce27cb81c0d027ab81c0d3278381c0d6274b81c0da2053a485628c15ca1c58484165a045a87f16d1f45c07b172381c079274381c078276381c077278381c076279b81c07527b381c07527d381c07527eb81c074280381c074281b81c074283b81c074285381c075286b81c075288381c076289381c07628ab81c07728c381c07828db81c07a28eb81c07b28fb81c07d290b81c07f291b81c081292b81c083293b81c085294b81c087295381c08a296381c08c297381c08f297b81c092298b81c095299381c098299b81c09c29a381c0a029ab81c0a429b381c0a829b42e16e0702b4e6d0b85b81c0b239b42e16e0702dce6d0b85b81c0bd39ac2a14f57ab81c0c349a42a14f57ab81c0ca49a47e3f0a853d5eaea7539dcee572b81c0d4899c4220ed2993c0662ea197b81c0dc297381c0d6296381c0d2295b81c0ce294b81c0cb294381c0c8293381c0c6292b81c0c3291b81c0c1291381c0bf290381c0bd28f381c0bc28e381c0bb28d381c0b928c381c0b828b381c0b728a381c0b7289381c0b6287b81c0b6286381c0b6285381c0b6283b81c0b7281b81c0b7280381c0b827e381c0ba27c381c0bc279b81c0bf277381c0c3273b81c0c9200000000000000000000072381c0dc273381c0da274381c0d8274b81c0d7275381c0db6db65b2d6475381c0d6275381c0da6d350dd6e070361b0d0375b81c0c9275b81c0c3275381c0bd275381c0b7274b81c0b2275b81c0ad276b81c0a9278b81c0a427a381c0a027c381c09c27e381c09827f381c094280381c090280b81c08c281381c089281b81c085282381c082282381c07f281b81c07c281b81c07a281b81c078281381c076280b81c074280b81c072280381c07027fb81c06e27eb81c06c27e381c06b27db81c06927cb81c06827bb81c06727ab81c065279b81c064278381c063277381c062275b81c061274381c060272381c06026f97c5ae5e16717858c5e1609745cee0703717c5d379381c0d75e178df4e0703457a8e47179202e07032d7e8f47979210e07030180a050201005f586b81c0c06028140804017d626e07030180a050181230e070285426138eb81c0a150984e44e0702854262393b81c0a25118ce58e07028d4665398381c06629a381c06829cb81c06a29e381c06c2a0381c06f2a1b81c0712a3381c0742a4b81c0772a6381c0792a7b81c07c2a9381c07e2aab81c0802ac381c0832ad381c0862aeb81c0892afb81c08c2b0b81c08f2b1b81c0922b2381c0952b3381c0982b4381c09b2b4b81c09e2b5381c0a12b6381c0a42b6b81c0a82b7381c0ab2b7b81c0ae2b7b81c0b12b8381c0b52b8381c0b82b8b81c0bc2b8b81c0bf2b8b81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨48,64,64,96,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27998 :=
  Segment.checked (readColumns 256 0x1f2e0701209eae0702512848378381c0944a120dd6e0702e974944a1211c8e070371b8d76bb399cbb5da552a4976d1245b84a173381c04b275381c04c276b81c04d278381c04f278b81c050279b81c052279b81c05327a381c05527a381c05727a381c059279b81c05b279381c05e279381c060278b81c063278b81c066278b81c068279381c06c27a381c06f27ab81c07227bb81c0ab559d8df0e0702b95c7b37d381c0c8642c1608047db81c0ce672f1528847e381c0d068300dfae070345a2c964b051fce070345a2ca653091fce0703089fce0703089fef77bbbddee070309200f078381c0c13813c5e2e070304e06f178b81c0c1382bc9e4e070304e0ce070308a0ee070308a10e070308a12e07030ca12e07030ca10e070310a10e070314a0ee070318a0ae07031ca06e070324a02e0703289fce0703309f6e07033c9eee0703449e2e0703549d4e0703688001588e15b220580841642045a07e16b9f05b87a1701e05cae0701dc9d2e0701d89dae0701d49e2e0701d09e8e0701d09eee0701cc9f6e0701cc9fce0701cca02e0701cca08e0701cca0ee0701d0a14e0701d0a1ae0701d4a20e0701d8a26e0701dca2ae0701e0a30e0701e4a34e0701eca38e0701f4a3ce0701fca40e070204a44e07020ca46e070214a4ae070220a4ee070228a50e070234a54e070240a56e07024ca5ae070258a5ce070268a5ee070278a5ee070288a610884381c0a639842210e0702ace610884381c0b039842210e0702d8e5f0783b81c0bc39741e0ef379b81c0c2496c663306833cde6e0703296590c863b5cce07034d2570f87bcca54f41943bc64ee1192b81c0da292381c0d6291381c0d2290b81c0cf28fb81c0cc28f381c0ca28e381c0c828db81c0c628cb81c0c428bb81c0c328ab81c0c2289b81c0c0288b81c0c0287b81c0bf286381c0bf285381c0be283b81c0be282381c0bf280b81c0bf27f381c0c027d381c0c127b381c0c3278b81c0c6275b81c0ca271381c0d1200000000000000000000000072381c0dc273b81c0d9274b81c0d7275381c0d6275b81c0da6d350dd6e070369b4d3376381c0d86c340dd8e070355aaca376381c0c3276381c0bd275b81c0b7275b81c0b2275381c0ad275381c0a8276381c0a3277381c09f278b81c09b27ab81c09727c381c09327db81c08f27e381c08b27f381c08827f381c08427fb81c081280381c07e27fb81c07b27fb81c07827fb81c07627fb81c07427f381c07227eb81c07027e381c06e27db81c06c27d381c06b27cb81c06927c381c06827b381c06627a381c065279381c064278381c063277381c062276381c061274b81c060273381c05f271381c05e26f1785b05d1689745905c1609705785c174381c0dc5c170de6e070359685c37db81c0d159174e06e070335668844175212e07031d68894497921ee0703056c8b4597d22ae07030180b058281408040181a34e07030180a050201006058fb81c0a150a05027138985648e0702854262394b81c0a25118ce5ce07028d4665399b81c0a351998e6ee070291486839db81c06b29fb81c06d2a1b81c0702a3381c0732a5381c0772a6b81c07a2a8381c07c2a9b81c07f2ab381c0822acb81c0842ae381c0862afb81c0892b0b81c08c2b2381c08f2b3381c0922b4381c0952b5381c0982b5b81c09b2b6b81c09e2b7b81c0a02b8381c0a32b9381c0a62b9b81c0a92ba381c0ac2bab81c0af2bb381c0b22bb381c0b62bbb81c0b92bbb81c0bc2bc381c0c02bc381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨48,64,96,128,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 28334 :=
  Segment.checked (readColumns 256 0x7e381c04927c381c049279381c0954a924ddae0702552a49372381c0d76bb399cbb5da552a4a66e1285ba4b174381c04c276b81c04d278b81c04e27a381c04f27bb81c05027cb81c05227db81c05427e381c05527f381c05727fb81c05927fb81c05b27fb81c05d27fb81c05f27fb81c06227f381c06427eb81c06727e381c06a27db81c06d27d381c07027cb81c07327c381c07627c381c07a27c381c07e27cb81c08227d381c08a27db81c09527db81c0a727db81c0b627db81c0bc27db81c0d068300df6e070349a4c337db81c0d269310df6e07034da6cc663151f4e0703189f4e0703189f2e07031c9f2f2793b1d8e07031d1f2ec76381c0c837cbb1d8e070320df2ec76381c0c937cbb1d8e070328df2e07032c9f2e0703309f0e0703349ece07033c9e8e0703449e4e07034c9dce0703589d0e07036c8000015c9e15ea505908f16822c5ae8816ea145c4e07020c9cce0702049d4e0702009dce0701f89e4e0701f49eae0701f09f2e0701f09f8e0701ec9fee0701eca04e0701eca0ce0701eca12e0701eca18e0701f0a1ee0701f0a24e0701f4a2ae0701f8a2ee0701fca34e070204a38e070208a3ce070210a40e070218a44e070220a48e070228a4ce070234a50e07023ca54e070248a58e070250a5ae07025ca5ee070268a60e070278a62e070284a66e070294a68e0702a4a6b0a85381c0ad39b42e16e0702c8e6d0b85b81c0b739bc2e16e0702f0e6f0b85bd5eae07030d26f0b85bd5eae07032926f2190c2e16f57aba9d4e07034da6d1188bb4a6cf019aba4668e07036ca66e070354a62e070340a60e070330a5ee070324a5ce070318a5ae07030ca58e070300a56e0702f4a52e0702eca50e0702e4a4ce0702dca4ae0702d4a46e0702cca44e0702c8a40e0702c0a3ce0702bca38e0702b8a34e0702b4a30e0702b0a2ce0702aca28e0702aca22e0702a8a1ee0702a8a18e0702a8a12e0702aca0ae0702b0a04e0702b49fee0702b89f6e0702c09eee0702c89e6e0702d49dee0702e09d4e0702f09cae0703049bcc810000000000000073381c0dc275381c0d9276381c0d8276b81c0d7276b99cce070358dd8e673381c0d6375381c0d6275381c0d6275381c0d6275381c0d6274b81c0d7274b81c0d8274381c0d8273b81c0d9273381c0da68310dcae070379badb6db59accc662dd9c8e0702c09c6e0702a89cce0702949d2e0702809d8e07026c9dce07025c9e0e07024c9e2e0702409e6e0702309e8e0702209eae0702189eae07020c9ece0702049ece0701fc9ece0701f49ece0701ec9eae0701e49eae0701dc9e8e0701d49e6e0701cc9e4e0701c89e2e0701c09e0e0701bc9dce0701b49dae0701b09d6e0701ac9d0e0701a89cce0701a09c6e07019c9be6616d1985a6651651905886415f18c5cee0703717663378b81c0d75c18cdf2e070349708e4718d200e070335748f4799120ce07031d789048191216e07030582ba5d2c964a25120d0664788b81c0c160a8944834199162ce07030984a351995236e07028d4665390381c0a351998e48e0702914867394b81c0a4521a0e5ae0702954a69399381c06b29b381c06d29d381c06f29f381c0702a1381c0722a3381c0742a5381c0762a6b81c0782a8b81c07a2aa381c07c2abb81c07e2ad381c0802ae381c0822afb81c0852b0b81c0882b1b81c08b2b2b81c08d2b3b81c0902b4b81c0932b5b81c0962b6381c0992b7381c09c2b7b81c09f2b8381c0a32b9381c0a62b9b81c0a92ba381c0ad2ba381c0b02bab81c0b42bb381c0b72bb381c0bb2bb381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨48,64,96,128,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27834 :=
  Segment.checked (readColumns 256 0x7e381c04327bb81c043279381c0924910cdd8e0702e572924910d1c8e07035daecd66ae572924910d9b64316e1105d0e0701149dae0701189e2e07011c9e8e0701209ece0701249f0e07012c9f4e0701309f6e0701389f8e0701409fae0701489fae0701509fae0701589fae0701609fae0701689f8e0701749f6e07017c9f6e0701889f4e0701949f2e0701a09f2e0701ac9f2e0701bc9f2e0701c89f6e0701d89f8e0701e89fae0702089fce07022c9fce0702689fee0702b49fee0702d49fee0703359aba37fb81c0cf67af4dfee070341a0bf37f381c0d068300dfce070345a2c964b051fcf67b3bddee070345a2ca653099fcf67b3bddee07030d1fcef77b81c0c437f3bddee070310dfcef77b81c0c537f3bddee070318dfcef77b81c0c737f381c0c827eb81c0ca27db81c0cb27d381c0cd27bb81c0cf27a381c0d2278381c0d5274b81c0da200000005ca505888e1662285a88616d2105be81171b81c080273b81c07e275b81c07d277b81c07c279b81c07b27b381c07a27cb81c07a27eb81c07a280381c079281b81c07a283381c07a284b81c07a286381c07b287b81c07c289381c07d28a381c07f28bb81c08028cb81c08228db81c08428eb81c08628fb81c088290b81c08a291b81c08d292b81c08f293381c092294381c095294b81c098295b81c09c296381c09f296b81c0a329741e0ee07029ce5f0783b81c0ac39842210e0702c0e610884381c0b539842210e0702ece6108843d1e8e0703092611c8e42210f47a381c0c959843a1cec73381c0d3497c4220f12973cc65aee196380656e070360a52e070350a50e070340a4ee070330a4ce070324a4ae07031ca48e070310a44e070308a42e0702fca40e0702f4a3ce0702f0a3ae0702e8a36e0702e4a32e0702dca30e0702d8a2ce0702d4a28e0702d0a24e0702cca1ee0702cca1ae0702cca16e0702c8a10e0702c8a0ae0702c8a04e0702cc9fce0702d09f6e0702d89eee0702e09e6e0702e89dce0702f49d2e0703049c4e07031c8000000000000000001cee0703709d6e0703649dce07035c9e0e0703589e0e874381c0d5377b9dcee070350ddce773b81c0d43763a5d2e673381c0d4475b81c0d5275b81c0d5275381c0d6275381c0d6274b81c0d7274381c0d8273b81c0dd6eb6db0b6473381c0dd6eb69b4d46a31d8eae672381c0a8271381c0a3272b81c09e273b81c099275381c095276381c091276b81c08e277b81c08a278381c087278b81c084278b81c081279381c07f279381c07d279381c07a279381c078279381c076278b81c075278b81c073278381c071277b81c070277381c06e276b81c06d275b81c06b274b81c06a274381c069272b81c068271b81c0672701985ba6516c9905a66416618c58a6215f98857262173b81c0dc5a188de4e070359626237d381c0d25718ce02e0703395a63383b81c0c9572251263486b81c0c457a291464489381c0be5922d166448c381c0c2612cd66a351a11086568eb81c0c26128d4666491381c0a351a150a763b1b8dc66693b81c0a45219ce56e0702914868398381c0a5529a4e68e0702994c6b39cb81c06d29eb81c0702a0b81c0722a2b81c0752a4b81c0772a6b81c0792a8b81c07b2aab81c07d2ac381c07f2adb81c0812af381c0832b0b81c0852b1b81c0882b3381c08b2b4381c08d2b5381c0902b6381c0932b7381c0952b8381c0982b9381c09b2b9b81c09e2bab81c0a12bb381c0a42bbb81c0a72bcb81c0aa2bd381c0ae2bdb81c0b12bdb81c0b42be381c0b82beb81c0bc2beb81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨48,64,0,128,32768,73728⟩ := (cutB 64 (cutF 53248 (cutB 32 b0_ok b1_ok) (cutB 32 (cutF 63488 b2_ok b3_ok) (cutF 63488 b4_ok b5_ok))) (cutF 53248 (cutB 96 b6_ok b7_ok) (cutB 96 (cutF 63488 b8_ok b9_ok) (cutF 63488 b10_ok b11_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
