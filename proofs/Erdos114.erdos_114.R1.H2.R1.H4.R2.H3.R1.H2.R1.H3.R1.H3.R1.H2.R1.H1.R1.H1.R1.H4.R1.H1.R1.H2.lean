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
def b0 : Box := ⟨48,64,0,32,73728,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13901 :=
  Segment.checked (readColumns 128 0x72b81c0d8274381c0d1275381c0cc276381c0c6276b81c0c0277381c0bb277381c0b6278381c0b0278b81c0ab27a381c0a727b381c0a227d381c09d27eb81c099281381c095283381c091284b81c08c286381c089287381c085287b81c081288381c07e288b81c07a288b81c077288381c074288381c071287b81c06e287381c06c286b81c069286381c067285381c065284b81c063283b81c062283381c060282381c05e281381c05d280381c05c27f381c05b27db81c05a27cb81c05927b381c058279b81c057278381c056276b81c056275381c055273381c055271381c05526e9545ac551669545885515e95457056174381c0db5995cde8e0703555c5837eb81c0d155964e08e070335505b385381c0c953174e20e0703114a5f38ab81c0c05220d066148d381c0bc52211086348fb81c0b751a150a66492381c0b151a190c773b9a1650e0702ad469c4e2552a87439ada58e07029d4e994ca2d166e598381c0a954a71388e471c9666e0702b1589f4fa49247759bb81c09d47a21108049d381c09d29f381c09d2a0b81c09e2a2381c09e2a4381c09e2a5b81c09f2a7381c09f2a9381c0a02aab81c0a12ac381c0a22adb81c0a42af381c0a62b0381c0a82b1381c0aa2b2381c0ac2b3381c0ae2b3b81c0b02b4b81c0b22b5381c0b52b6381c0b72b6b81c0b92b7381c0bb2b7b81c0be2b7b81c0c02b8381c0c32b8b81c0c52b8b81c0c82b8ca250e070328ee32894381c0cd3b8ca2510482381c0cf4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13700 :=
  Segment.checked (readColumns 128 0x1dce0702f178984c13d1d8e0703399cbc5e261304f574b81c0d76bb4da6ce672f178984c141dcce07036da250371381a65126a14866d296c14ca7f1d6f150a8b1670154a911071381c0573a5cb2590d70160e9b2c9642dc05a3a7cb2590a71381c0de6b1716a32d96c29c8e0703719e5e5a94ba5d0a72b81c0da641856a70b73b81c0d96118d2a90b74b81c0d75e9992ab0c75b81c0d55b9a52ab0c76b81c0d4589b52ad0b77b81c0d2559c52ad0a78b81c0d0529d52ad0879bb9dce974b81c0cf4e9edaad037cbb1d8e07033520875aac6a34fd7ebb9dce0703316ab1a8d381c0ca3aa46a34e070324ea7198cb81c0c73a9381c0c62a8381c0c42a7b81c0c32a6b81c0c22a4b81c0c12a2b81c0c02a1381c0bf29f381c0bf29d381c0be29bb81c0be29a381c0bd298b81c0bd297381c0bd295b81c0bd294381c0bd293381c0be291b81c0be290381c0bf28f381c0c028d381c0c128bb81c0c228a381c0c4288381c0c5286381c0c7283b81c0ca281381c0cd27e381c0d027ab81c0d4275b81c0d94a218d427d1551e45627615c1d0582721651c05a26e16c1b45bc6c171381c06b273381c06b275381c06a276b81c06a278b81c06927a381c06927c381c06927db81c06a27f381c06a280b81c06a282381c06b283b81c06b284b81c06c286381c06d287b81c06e288b81c06f289b81c07128ab81c07228bb81c07428c381c07728d381c07928db81c07b28e381c07e28eb81c08128f381c08328fb81c086290381c089290381c08d290b81c090291381c094291381c097291381c09b291381c0a0290c0200e070290e430080381c0a839040200e0702b4e3cff7fb81c0b238dbf5fae0702e0e30fc7e381c0bd389be5f2f2793b1d8e070311612fe75381c0cb372b81c0d42000000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨48,64,32,64,73728,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14004 :=
  Segment.checked (readColumns 128 0x72b81c0d9274381c0d4275381c0d0275b81c0cc276381c0c7276b81c0c2276b81c0bd277381c0b7277381c0b2277381c0ad277381c0a9278381c0a4279381c09f27a381c09b27bb81c09727d381c09227f381c08e280b81c08a281b81c087282b81c083283381c080283b81c07c283b81c079283b81c076283b81c073283381c070282b81c06e282381c06c281b81c06a281381c068280b81c066280381c06427f381c06327eb81c06127db81c06027cb81c05f27bb81c05e27ab81c05d279381c05c278381c05b276b81c05a275381c059273b81c059272381c0582701605b65816a15c5965716195c5785715b9605d0e07036d645837a381c0d557164dfae070345545a382381c0cd5416ce16e0703214e5c388b81c0c453974e2ee0702fd4e8341979238e0702e5508442181242e0702c952a552a8542984c2190c62793381c0c160ac964a25120d0664695b81c0a351a150a763b19965ee0702954a69399b81c0a6531b0e6ee0702a1508c461bd276e0702a9548f479d127ce0702b55a7a3a1381c0b158a08e8ae070228a92e07023ca98e070244aa0e07024caa6e070250aace070254ab2e070258abae070260ac0e070268ac4e070270ac8e070278acce070280ad2e070288ad4e070294ad8e07029cadce0702a4ae0e0702b0ae2e0702b8ae4e0702c4ae8e0702ccaeae0702d8aece0702e0aeee0702ecaeee0702f4af0e070300af0e07030caf2e070318af32c96381c0c93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13001 :=
  Segment.checked (readColumns 128 0x7a381c0944a11cde0e0702512847376b81c0ba5d2512848474b81c0cd66ae974944a1215c6e070379ae4936c1245b44a172381c04b273b81c04c274b81c04d275381c04f275381c050275381c052274b81c054274b81c056274381c05829bca9d0e070168e752875381c05d39ec9dd8e07017ce7d2777381c0c160a8542625a049ddee070345a2c26128d46656a04a1e2e070355aaca5f9a16832879b81c0d66b345a2cb5a9b1a83287ab81c0ca571c1281297bb81c0c9531d5281297c381c0c84e9f127f287d381c0c639f49df8f87c3d5eaee77381c0c569ec99fef77bbbddee0703116792381bc5e2e07030d2751e85bd5eae0703092611c8e44a2508843d1e8e070305a3ee070300a3ee0702fca3ee0702fca3ee0702fca3ee0702f8a3ce0702f8a3ce0702f8a3ae0702f8a38e0702f8a36e0702fca34e0702fca32e070300a2ee070300a2ae070304a26e070308a22e07030ca1ce070314a16e070318a10e070320a08e0703289fee0703349f4e0703409e8e0703509d6e0703648014886156a0456c7d15f9e8590781681d45ac7416e1c85c071172b81c070274b81c06f276381c06f278381c06e279b81c06e27bb81c06e27d381c06e27eb81c06e280381c06e281b81c06e283381c06f284b81c06f286381c070287381c071288b81c072289b81c07428b381c07528c381c07728cb81c07928db81c07b28eb81c07d28fb81c07f290381c082290b81c085291381c088291b81c08b292381c08e292b81c092293381c095293381c099293381c09d29340e06e070288e4d0381b81c0a639340e06e0702ace4b0281381c0b0391c0602e0702d8e430080381c0bc38f3fdfeef77b81c0c248dc46230783bcdd8e0703296310984bedcae07035122b01189c04620ff186bdc616e9184b84610e070374a0ee07036ca0ae070364a06e070360a02e07035c9fce07035c9f6e0703609eee0703649e2e07036c9cee2100000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨48,64,0,32,86016,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13583 :=
  Segment.checked (readColumns 128 0x72b81c0d8274b81c0d0275b81c0ca276b81c0c4277381c0be277b81c0b8277b81c0b2278381c0ad278b81c0a8279381c0a327a381c09e27b381c09927cb81c09527e381c090280381c08c281b81c088283381c084284b81c080285b81c07d286381c079286381c076286381c073286381c070285b81c06d285b81c06a285381c067284b81c065283b81c063283381c061282381c05f281b81c05e280b81c05c27fb81c05b27eb81c05927db81c05827cb81c05727b381c05627a381c055278b81c055277381c054275b81c053274381c053272381c0532701485b85216b14859e5216314c57c5315b94c56454174b81c0db56154deae0703514e5737f381c0d051164e0ae0703313c5b386381c0c84d174e24e0703112e5f38bb81c0c14a188e38e0702f52265390b81c0ba471a4e4ce0702d9166e395381c0b3439d0e5ee0702bca64e0702b4a6ce0702aca74e0702a4a7ae0702a0a82e07029ca88e070298a90e070294a98e070294a9ee070294aa6e070294aace070294ab4e070298abae070298ac2e0702a0ac6e0702a4acce0702acad0e0702b0ad4e0702b8ad8e0702c0adce0702c8ae0e0702d0ae2e0702d8ae6e0702e0ae8e0702e8aeae0702f4aece0702fcaef2b95b81c0c13bc4b258e07030cef32c96381c0c63bccb258e070320ef52d96b81c0cb3bd4b65b0683381c0cd4bd4b65b0683381c0d04) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 14374 :=
  Segment.checked (readColumns 128 0x77381c0ba5d24d2646475b81c0cd66ae97493499195d2e07035d9a463a14b5cce07036d9e474a5489c4e06891ce9f1b69120aa7156b924aad106e928ab10b7012cab50771381c04c3ae4c6630670138ebb3198c15c04f3af4c6630571381c0dd6b9456bf3299419c8e07036da0535b041dcce07036992554b0c21d0e07036188584b0c25d4e0703597c5a4b0c29d8e070351725d4b0c29dce07034966604b0c29e0e0703415c634b0c21e6f0783b9dce974b81c0ce5419dec3057bbc5e2eb75b81c0cd511adac1209040200f078381c0cb4d9c5ac1209040200f078381c0c9491e1abf1f8fb81c0c73af47e3ee070318eb91e8f381c0c43adb81c0c32acb81c0c12abb81c0c02aab81c0be2a8b81c0bd2a6b81c0bc2a4b81c0bc2a2b81c0bb2a0b81c0bb29eb81c0ba29d381c0ba29b381c0ba299b81c0ba298381c0ba296b81c0ba295381c0bb293b81c0bb292381c0bc290b81c0bd28f381c0be28d381c0c028bb81c0c1289b81c0c3287b81c0c5285381c0c8282381c0cb27f381c0ce27bb81c0d3276381c0d9204da0054a7b1569e056a7515f1c858c701671b85a86d16d1b05bc6b171b81c06a273381c06a275381c069277381c069278b81c06927a381c06927c381c06927db81c06927f381c069280b81c06a281b81c06b283381c06c284b81c06d285b81c06e287381c06f288381c070288b81c072289b81c07428a381c07728ab81c07928bb81c07c28c381c07e28cb81c08128d381c08428d381c08728db81c08a28e381c08e28e381c09128e381c09528e381c09928e381c09d28dbf5fae070288e34fd7eb81c0a638c3f1f8e0702ace2afa7d381c0b03883e1f0e0702d8e10fe7f3e5f2f47a381c0bc577381c0c3274b81c0ca272b81c0d42000000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨48,64,32,64,86016,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13644 :=
  Segment.checked (readColumns 128 0x72b81c0d8274b81c0d3275b81c0ce276381c0c9276b81c0c4277381c0bf277b81c0b9277b81c0b4277b81c0ae277b81c0a9277381c0a4277b81c09f278381c09b279381c09627a381c09227bb81c08e27d381c08a27eb81c08627fb81c082280b81c07e281381c07b281b81c078281b81c074281b81c071281381c06f281381c06c280b81c06a280381c06827fb81c06627f381c06427eb81c06227db81c06027d381c05f27c381c05e27b381c05c27a381c05b279381c05a278381c059276b81c058275b81c058274381c057272b81c056271381c05626f1585b2551699545985516215457a5515b15856056174b81c0db5595cdeae0703514c5837f381c0d051164e0ce0703313c5a386b81c0c84e170e26e070311325d38cb81c0c04b97ce3ce0702f12c61392381c0b84a190e50e0702d1267d3e99d25ae0702c1247e3f1a9264e0702b1207f3f9b926ce0702a1167439d381c0a629f381c0a32a0b81c0a22a2b81c0a02a4b81c09f2a6381c09e2a8381c09e2aa381c09d2abb81c09d2adb81c09e2af381c09e2b1381c09e2b2b81c0a02b3b81c0a12b5381c0a32b6381c0a52b7b81c0a62b8b81c0a82b9b81c0aa2bab81c0ac2bb381c0ae2bc381c0b02bd381c0b32bdb81c0b52be381c0b72beb81c0ba2bf381c0bc2bfb81c0bf2c0381c0c12c0381c0c42c0cc260e07031cf033098381c0ca3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13436 :=
  Segment.checked (readColumns 128 0x1e6e070241203f378381c0b85c241203f476381c0cc662e17090480fd5d0e070359accc662e17090480fd9c6e070379ac4036b1005b241171b81c04229ccc1cce07010ce872574381c0443a3485d2e070114e933399c79d2e07011d299349a471d2e07012129b349a46dd2e07012929f359ac6dd0e0701312a1359ac6dd0e0701392a3369b471d2e0701412a51d75b81c0533a9479dae070154ea51f77b81c09c4e1612a52078b81c0d0682fd7e9e4f16daa52179b81c0d068301809f4f979aa5227ab81c0d369b1972615a8c89eee07034da6cd66b1962656a8c8df2e07031952694a848df6e070315446e4a7489fae07030d32744a6c8602f87c3c1e0e0703091a7f6a5c7a0cf379b81c0c14a545a20f87c381c0bf4a445228fa7d381c0be4a144622f87c381c0bd49d4361ae0702f0e64e0702f0a58e0702eca52e0702eca4ee0702eca4ce0702eca48e0702eca46e0702eca44e0702eca40e0702eca3ee0702f0a3ae0702f0a36e0702f4a32e0702f8a2ee0702fca28e070304a22e070308a1ce070310a16e070318a0ee070320a04e07032c9f8e07033c9eae07034c9d8e0703648001328e1542105647e15e1ec588781661d45a47316c1c85ba701701bc5cae0701b89d2e0701b89dae0701b49e0e0701b49e6e0701b49eee0701b09f4e0701b49fae0701b4a00e0701b4a06e0701b8a0ce0701bca12e0701bca16e0701c0a1ce0701c8a20e0701cca24e0701d4a28e0701dca2ce0701e4a2ee0701eca32e0701f4a36e070200a38e070208a3ae070214a3ce070220a3ee070230a40e07023ca40e07024ca40e07025ca42e07026ca410080381c0a039040200e070290e3cff7fb81c0a938ebf9fce0702bce34fd7eb81c0b438b3edf6e0702e8e1ef779381c0c1375381c0c9272b81c0d32000000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨48,64,64,96,73728,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13646 :=
  Segment.checked (readColumns 128 0x1e2e07033c9d6e07034c8000000000000000000000000000001cae07036c9d0e0703609d4e0703589d6e070369b4d4376381c0d96cb48dd8e070361b0d0376b81c0d66b330ddae070369b4d369b191dae0702fc9dae0702e49d8e0702cc9d8e0702b49d6e0702a09d4e07028c9d4e07027c9d8e0702689dee0702589e2e0702489e8e0702389eee0702289f2e07021c9f4e07020c9f6e0702009f6e0701f49f6e0701e89f6e0701dc9f6e0701d09f6e0701c89f4e0701c09f2e0701b89f2e0701b09f0e0701ac9eee0701a49eae07019c9e8e0701989e4e0701949e2e07018c9dee0701889dae0701849d6e0701809d0e07017c9cce07017c9c6e0701789c05d16e1745ac5c1681705905c1601705745b15a1705d0e07036d5e5c379b81c0d555974df8e070345505e381b81c0cd52978e12e070325465f387b81c0c551980e2ae070301488341985236e0702ed4a844218d240e0702d54c854299124ae07030984b359aad56a351a1108753a996254e0702914867397b81c0a4521a0e68e0702954a6a39c381c0a753a29146d49eb81c0a85423118704a0b81c0aa551d0e8ae0702b55a7a3a4381c07f2a6381c0842a7b81c0872a9b81c08a2ab381c08b2acb81c08d2ae381c08e2b0381c0902b1381c0922b2b81c0942b3b81c0962b5381c0992b6381c09b2b7381c09d2b8381c0a02b9381c0a22ba381c0a42bab81c0a72bbb81c0a92bc381c0ac2bcb81c0af2bdb81c0b22be381c0b42be381c0b72beb81c0ba2bf381c0bd2bf381c0c12bfb81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13214 :=
  Segment.checked (readColumns 128 0x7c381c09148904de8e0702452241378381c0b95ca452241475b81c0b95ca452241472381c0dd6d108db24216d90c5cce0701109d4e0701149dae0701189dee07011c9e2e0701249e4e0701289e4e0701309e4e0701389e4e07013c9e4e0701489e4e0701509e2e0701589e2e0701609e2e07016c9e2e0701789e4e0701849e8e0701909ece07019c9eee0702994c6b37cb81c0a8541bcdf4e0702a9547337e381c0c763ab55a7947eb81c0cb65ad9528047f381c0ce672ecdfee07033d9ebd380381c0cf67b1d8ebe480381c0d06832190bf480be1f0f078381c0d06832190c4622fde06fa7d3c5e2e0702fd208f279381c0bf3833cde6e0702fce0ef379b81c0bf384bd1e8e0702fce14e0702fca16e070300a16e070300a18e070304a16e070304a16e070308a14e07030ca12e070310a0ee070318a0ae07031ca06e070324a00e07032c9f8e0703349f0e0703449e4e0703509d4e070364800001568f15ba20582831652005a27d16b9ec5ba791701dc5cae0701d89d2e0701d49dae0701d09e2e0701d09e8e0701cc9eee0701cc9f6e0701cc9fce0701cca02e0701cca08e0701cca0ee0701d0a14e0701d0a1ae0701d4a1ee0701d8a24e0701e0a28e0701e8a2ce0701eca30e0701f4a34e0701fca38e070204a3ce070210a3ee070218a42e070224a46e07022ca48e070238a4ce070244a4ee070254a50e070260a52e070270a52e070280a530482381c0a5394c1208e0702a8e530482381c0af39441208e0702d0e4d0381b81c0bb392c72391389c0a04f178b81c0c1691c4a250180bc1e0e0703256430b85bd9cae07034d240fc18f3f0638f818d3b4630e018bb81c0db28ab81c0d828a381c0d5289b81c0d2288b81c0d0288381c0cf287381c0cd286381c0cc285381c0cb284381c0ca283381c0ca281b81c0ca280381c0ca27eb81c0ca27d381c0cb27b381c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨48,64,96,128,73728,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13190 :=
  Segment.checked (readColumns 128 0x82b81c0bd281381c0bd280381c0be27eb81c0be27d381c0bf27b381c0c0279381c0c2276b81c0c5273b81c0ca26eb4840000000000000000000001cee07036c9d8e0703609dee0703589e4e0703549e4e974b81c0d43793a5d2e070350de2e874381c0d3377b9dcee07034cddaeb75ba5d2e673381c0d4576381c0d4275b81c0d5275b81c0d6275381c0d6274b81c0dc6e369b2d76a2d55d0e070369b4d46a31d8ead573381c0dd6eb65b2d26931188a7672381c0a1271381c09c272381c098273381c094274381c090275381c08c275b81c089276381c085276b81c082276b81c07f277381c07d277381c07b277381c079277381c077276b81c075276b81c073276381c071276381c06f275b81c06e275381c06d274381c06b273b81c06a272b81c069272381c068271381c06726f9985b86516c9905aa6416818c594631619885786215b98856262174381c0db55988de6e0703554e6337d381c0d151990e02e0703394065383b81c0ca4f198e1ae0703193867389b81c0c24e1a0e30e0702f93a83419a523ae0702e53c84421a9244e0702d13e85429e0f06b593b81c0ad50a793c9b4da512887439b1e58e07029d4e994ca29146d598b81c0a854231186f49b381c0a954a351a7149d381c0aa5523d1e7449fb81c0ad569e4e86e0702bd5e7e3a3b81c0822a5b81c0852a7b81c0862a9b81c0872abb81c0882adb81c0892af381c08a2b0b81c08c2b2381c08d2b3b81c08f2b4b81c0912b6381c0932b7381c0962b8b81c0982b9b81c09a2bab81c09c2bbb81c09f2bc381c0a12bd381c0a42be381c0a72beb81c0aa2bf381c0ac2bfb81c0af2c0381c0b32c0b81c0b62c1381c0b92c1b81c0bd2c1b81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13443 :=
  Segment.checked (readColumns 128 0x1f6e0700f09eee0702391c3c379381c08e470f0dd8e0702dd6e8e470f11c8e07036db6d66b33198b75ba391c3c76d0f45b83d173b81c03e276381c03f278381c040279b81c04127ab81c04227bb81c04427cb81c04527d381c04727db81c04927db81c04a27db81c04c27db81c04f27db81c05127db81c05327d381c05627d381c05827cb81c05b27cb81c05e27cb81c06127cb81c06527d381c06827db81c06c27eb81c07027f381c07527fb81c07c280381c086280b81c096280b81c0a9280b81c0b1280b81c0cb65ad4e02e07033198b8380b81c0ce672ece02fc7e3e1f0f078381c0ce672f1a02f87c3c1e0e07033d9ebd580be1f0f078381c0d0682fd602f078381c0d06832190c0580bc1e0e070345a2c964b05602f078381c0d168b2592c1580bc1e0e07030ce02f078381c0c4380bc1e0e070314e00e0703189fee0703209fce070355aacf67b3198c957e381c0d66b345a2ce6732d5f2e0703389eae0703449e2e0703509d4e070364800000001549d15da4458a8b166a1c5a88416d2085be7f172381c07e274381c07c275b81c07b277b81c07a279b81c07a27b381c07927d381c07927eb81c079280381c079281b81c079283381c07a284b81c07b286381c07c287381c07d288b81c07f289b81c08028ab81c08228bb81c08428cb81c08628db81c08928eb81c08b28fb81c08e290381c090291381c093292381c097292b81c09a293381c09e293c0e06e070288e510482381c0a639441208e0702a8e510482381c0af39441208e0702d0e512391c7e3f168b41208e0702e9a4f1e8f4562b0381bc5e2e070305a4d148a40e06f178b81c0c95934361af472b81c0d3492be4646f91913d4640e818fb81c0de28f381c0d928eb81c0d528e381c0d128db81c0cf28d381c0cc28cb81c0ca28bb81c0c828b381c0c628ab81c0c4289b81c0c3289381c0c1288381c0c0287381c0bf286381c0bf285381c0be284381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨48,64,64,96,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14402 :=
  Segment.checked (readColumns 128 0x1cce371b81c0dd6eb691d6e572b81c0db6db591dae673381c0d96cb491dcea7539dcee070361b0d0577381c0d66b330ddeed76badd6e773b81c0d46a3219dee070349a4c3377b81c0d76bb399cbc477b81c0b6277b81c0b0277381c0ab276b81c0a6276b81c0a1275b81c09c275381c098276381c094277381c08f278381c08b279b81c08827b381c08427bb81c08027c381c07d27cb81c07a27cb81c07727cb81c07427cb81c07127cb81c06f27cb81c06d27c381c06b27bb81c06927b381c06727ab81c06627a381c064279b81c062279381c061278381c060277381c05e276381c05d275381c05c274381c05b273381c05a271b81c05a2701645ba5816c9605a85716715c590571609585765615a95c5d4e070369605737bb81c0d355960e00e0703394e58384381c0ca52964e1ce070315465a38ab81c0c15116ce36e0702f1445c390b81c0b652205025d493b81c0c0602c160ac562a1509f4f9fcfe5e896381c0c06028140804017d662e07028542814098526ee0702854282411c8e46259e381c0a25120d06743a191680e07028d46663a2b81c0a4521a0e92e0702994c6b3a6b81c0a8541bcea0e0702a954743aa381c0792abb81c07e2adb81c0822af381c0852b0b81c0882b2b81c08a2b4381c08c2b5b81c08f2b6b81c0912b8381c0942b9381c0972ba381c0992bb381c09c2bc381c09e2bd381c0a12be381c0a32beb81c0a62bfb81c0a92c0381c0ac2c1381c0ae2c1b81c0b12c2381c0b42c2b81c0b72c2b81c0ba2c3381c0bd2c3381c0c12c3b81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13904 :=
  Segment.checked (readColumns 128 0x7c381c08d468e4de8e0702351a39378381c0b75ba351a39475b81c0cc662dd6e8d468e55c8e070375b289448e51b23a16d8ec5cce0700ec9d4e0700f09dae0700f49dee0700f89e0e0701009e2e0701049e4e07010c9e4e0701149e4e0701189e4e0701209e4e0701289e2e0701309e4e07013c9e4e0701449e8e0701509ece0701589f0e0701649f4e0701709f8e07017c9fce0702854262380381c0a351998e04e07030d86a5529a5208e07031188a7539b920ae0703158aa9549c920f02813f5faf379b81c0c763ab55a7a784bf9fcf47a381c0c763ab9248d685c0200f57ab81c0ca652cd61af67b381c0cb65b0180b55883e1f0e07032d96c160ad9624f97cb81c0cc6630984b758a3e9f4e07033198c2612dd62cfb7db81c0cc6630984b858bbedf6e07033198c2612f57ab868c381c0cc6630984bd5eae1630e0702e4a30e0702e8a30e0703359ac4622fd7eba58bb81c0ce673158ac0602ed62ce0703399cc562b0582bc58a381c0be289381c0bf288381c0c1287381c0d168b2994c663309616e070314a0ee07031ca06e0703289fae0703389eee0703489dae070360800014c8c158a18572811609f85907b1671e45a67716c1d45ba73171381c072273381c071274b81c070276b81c070278b81c06f27a381c06f27c381c06f27db81c06f27f381c06f280b81c070282381c070283b81c071285381c072286b81c073287b81c075288b81c076289b81c07828ab81c07a28bb81c07c28cb81c07e28db81c08028eb81c08328f381c085290381c088290b81c08b291b81c08e292381c092292b81c095293381c09929340e06e070274e4d0381b81c0a239340e06e07029ce4b0281381c0ac39240a04e0702c8e450180b81c0b83904422100803c1e0e0702fd63d08843cddae07031d23afc73381c0d238dbfc632fe18bbe862af118a398624e0188b81c0db287b81c0d9287381c0d6286381c0d4285381c0d3284381c0d2283381c0d1282381c0d0280b81c0d027f381c0d027d381c0d127bb81c0d2279381c0d4275b81c0d820) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨48,64,64,96,92160,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 14366 :=
  Segment.checked (readColumns 128 0x73b8dc6e070368dd8e673381c0db6db551dce773b81c0d96cb451dee773b81c0d76bb391e0ec763a1d0e070355aaca5783b1d8e874381c0d369b195dee070361b0d0683011e0e07035daecd66ae51e0e0702cc9dee0702b49dee0702a09dce07028c9dae0702789d8e0702689d4e0702549d6e0702449dae0702349dee0702249e4e0702149e8e0702049ece0701f89eee0701ec9eee0701e09f0e0701d49f0e0701c89f0e0701bc9eee0701b49eee0701ac9ece0701a49eae07019c9e8e0701949e6e07018c9e4e0701889e2e0701809dee07017c9dce0701789d8e0701749d4e0701709d0e07016c9cae0701689c6e0701649c05816e95c5b25716a9585a25616595858a5615f154570551591585d4e0703695a5637bb81c0d35415ce00e0703394858384381c0c950164e1ee0703153c5a38b381c0c04e16ce38e0702f1365c391381c0b74d974e50e0702c9385e397381c0ab502010060499b81c0a150a05026149c381c0a25120d066349eb81c0a351a1108753a995684e07029148683a3b81c0a5529a8e96e07029d4e6e3a7b81c0aa5523d1e734a9381c0ad569e8eace070208ab4e07021cabae070228ac0e070230ac8e070238acee07023cad4e070240adae070248ae0e070254ae4e07025caeae070264aeee07026caf2e070278af6e070280afae070288afee070294b02e07029cb04e0702a8b08e0702b4b0ae0702bcb0ce0702c8b0ee0702d4b10e0702e0b12e0702ecb14e0702f8b14e070304b17359ab81c0c43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13842 :=
  Segment.checked (readColumns 128 0x7c381c08b458d4de8e07022d1635378381c0b65b22d1635475b81c0cb65ad96c8b458d55c8e070375b087438d51b03616d0d85cae0700dc9d4e0700e09dae0700e49dee0700e89e0e0700f09e2e0700f49e2e0700fc9e2e070100a793478b81c0423a0ce6733178b81c0444a1ce6733078b81c0464a2cc1e2e070120e8d3079381c04a3a34c5e6e070134e8f327ab81c04f3a3ccdeee070148e8d347cb81c0553a2cd9f6e07015ce89377f381c05a3a1ce200e07027d3e5e4a04ea04e0702854261482381c0c26128d4665482b81c0c361a954a69483b81c0c46229d4e6e4853fdfef57ab81c0c6632ad567568640602f67b381c0c8642c160984c201e1ef77bb81c0c763ab9224f97cb81c0c964ac522afa7d381c0c964ac922efb7db81c0ca652fd7eb458cbf1f8e07032994bf5fad1636fd7eb81c0cb65b0180b558dbf5fae07032d96c160ad9638e07032d96c160ad9238e07033198c2612dd236e0702e0a36e07033198c2612e1234e0703359ac361af97cb958c381c0bb28bb81c0bc28ab81c0cf67b198cc2612f5624e070341a0c86431188bf588381c0d168b2592c562b05618e070349a4cb65b1d8ec3584b81c0c6282381c0c927fb81c0cd27c381c0d96cb55aad1476b81c0d820000054a285668415d9fc5847c1649e459e7716a1d45b27416f1c85c4e0701c49cce0701c09d4e0701bc9dae0701bc9e2e0701b89e8e0701b89f0e0701b89f6e0701bc9fce0701bca02e0701bca08e0701c0a0ee0701c4a14e0701c8a18e0701cca1ce0701d4a22e0701dca26e0701e4a2ae0701eca2ce0701f4a30e0701fca34e070208a38e070210a3ae07021ca3ee070228a40e070234a42e070244a44e070250a46e070260a470180b81c09c391c0602e070284e450180b81c0a6390c0200e0702b0e3eff7fb81c0b138ec562b0d86bf9fce0702e1635128942e16fd7ebb9dce0702fda2f08843e9d8e07031d2290573381c0d2388c1c61f0718640c616fb1853b8612e5184b8060ee070374a0ce07036ca08e070368a04e070360a00e0703609fae07035c9f4e0703609ece0703649e2e07036c9d4e010000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨48,56,96,128,86016,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13530 :=
  Segment.checked (readColumns 128 0x7b381c0ca279381c0cc276b81c0cf273381c0d3200000000000000000000000000073b81c0dc277381c0d7279b81c0da6d35daed447bb81c0d96cb59acd247d381c0d96cb55aad147e3b9dce070361b0d46a3415fcef77b81c0d86c351a8cf57fbbddee07035daed369b395feef77b81c0d76bb49a4cd57f3bddee070355aac947c3b1d8e070361b0d46a33d9ebd677b81c0d56ab2994b4477381c0d46a31d8ead476b81c0d96cb49a4c46229d5d8e070365b2d168b0582a1575b81c09d274b81c098273b81c094273381c090274381c08c275381c089275b81c085276381c082276b81c07f277381c07c277381c079277381c077277381c075277381c072277381c070277381c06f276b81c06d276381c06b275b81c069275381c068274b81c067274381c065273381c064272b81c063271b81c0622701845be6116e1805b45f16b17c5a65e1671785925e1611785785e15a9785cae0703755e5e379b81c0d55417cdf8e0703414460381b81c0cc4f184e12e0703213462388381c0c54b190e2ae070309266538db81c0be4899ce40e0702e91e69392b81c0b7471ace54e0702cd1c6d398381c0ae471fcfe6f49a381c0aa47201007249cb81c0a5461d4e7ce0702850e7a3a1381c09c2a3b81c0982a5b81c0942a8381c0922aa381c0902ac381c08f2ae381c08e2b0381c08e2b1b81c08e2b3b81c08f2b5381c0902b6b81c0912b8381c0922b9381c0942bab81c0952bbb81c0972bcb81c0992be381c09b2bf381c09d2c0381c09f2c0b81c0a12c1b81c0a42c2b81c0a62c3381c0a92c3b81c0ac2c4381c0ae2c4b81c0b12c5381c0b52c5b81c0b82c5b81c0bb2c6381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 14134 :=
  Segment.checked (readColumns 128 0x7eb81c03427c381c08a450d0de6e0702291434376b81c0b55aa291434472b81c0d66b32d96b55aa29143466d8d05cee0700d49d8e0700d89e0e0700d89e6e0700dc9ece0700e49f0e0700e89f4e0700ec9f6e0700f49f8e0700f89f8e0701009f8e0701089fae0701109f8e0701189f8e0701209f8e07012c9f8e0701349f8e0701409f8e07014c9fae0701549fce070164a00e070170a02e07017ca06e07018ca08e07019ca0ce0701aca0ce0701c8a0ee0701e4a0ee07020ca0ee070244a110381bf9fcf47a381c0a05843f9fcf47a381c0c4622a1612fe7f3d1e8e07031d8ead584bf9fcf47a381c0c8642c1614f57ab81c0c964ac9214f57ab81c0ca652d1216f57ab81c0cb65ad9216f57ab81c0cc662e1216f57ab81c0cd66ae5216f57ab81c0ce672ed216f57ab81c0ce672f1214e07033d9ebe384b81c0d0682fce10e070345a2c964b0520ce070349a4cb65b0d208e07034da6cc66315202e070351a8c737eb81c0d56ab28df2e07035daece37a381c0d96cb48dd6e070371b8d8300000005226856c8d16021c590831679fc5aa7d16d1e85be79171b81c077273b81c076275b81c075277381c074279381c07427ab81c07427cb81c07327e381c07427fb81c074281381c074282b81c075284381c076285381c077286b81c079287b81c07a289381c07c28a381c07e28b381c08028c381c08228d381c08528db81c08728eb81c08a28fb81c08d290381c090290b81c093291381c097291c0602e07026ce490281381c09f39240a04e07028ce490281381c0a8391c0602e0702b4e471a8d44a250180b81c0b2591446230180b81c0b8490c422100803c1e0e0702fd6410a853d1dce07031d23efb73381c0d238f3e463af418e3a0636e018d381c0db28cb81c0d828bb81c0d528b381c0d328ab81c0d128a381c0cf289381c0cd288381c0cb287b81c0ca286b81c0c9285b81c0c8284381c0c8283381c0c8281b81c0c7280381c0c827eb81c0c827d381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨56,64,96,128,86016,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13532 :=
  Segment.checked (readColumns 128 0x1f8e0703149f0e0703189e8e0703209e0e0703249d6e0703309cae070344800000000000000000000000001d2e0703689e0e0703589eae070369b4d76bb4d1f0e0703489f8e0703449fce070340a02f0783a1d0e070361b0d46a33da04f178ba1d0e070361b0d46a33da08f2793a5d2e07035daed369b39a08f2793a5d2e07035daed269335a0af2793a5d2e07034da6c5581bc5e2ec763a1d0e070359accb65ad9ddeed76badd6e773b81c0d46a31d8eae777381c0d96cb49a4c46229d5d8e070365b2d168b0582a2575b81c0d86c341a0bf5fa755d4e0702609d0e0702509cae0702409cce0702309d0e0702209d4e0702149d6e0702089d8e0701f89d8e0701ec9dae0701e49dae0701d89dae0701d09dae0701c89dae0701c09d8e0701b89d8e0701b09d6e0701a89d4e0701a49d2e0701a09d0e0701989cee0701949cce0701909c8e07018c9c4e0701889c06116f1805b85f16c97c5aa5e16917859a5e1639745825d15d1745685d174b81c0db56978deae0703514e5f37eb81c0cf50980e08e0703313a61385381c0c84c988e20e0703112c6338b381c0c149994e36e0702f92266390381c0ba479a0e4ce0702d91e6a395b81c0b2471b0e60e0702b51e7f3f9b9268e0702a51e80401e4f27159cb81c0a4461d0e7ce07027d10783a1381c09a2a3b81c0962a5b81c0922a8381c0902aa381c08f2ac381c08e2ae381c08d2b0381c08d2b1b81c08d2b3b81c08d2b5381c08e2b6b81c0902b8381c0912b9381c0932bab81c0942bbb81c0962bd381c0982be381c09a2bf381c09c2c0381c09e2c1381c0a12c1b81c0a32c2b81c0a62c3381c0a82c3b81c0ab2c4b81c0ae2c5381c0b12c5381c0b42c5b81c0b82c6381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 14230 :=
  Segment.checked (readColumns 128 0x202e0700d09f8e070229143437c381c08a450ccde6e0702d56a8a450cd1d8e07032d96b55aa291433571381b83426e8d05cee0700d49dae0700d49e2e0700d89e8e0700dc9ece0700e09f2e0700e49f4e0700ec9f8e0700f09fae0700f89fae0700fc9fae0701049fce07010c9fae0701149fae0701209fae0701289fae0701309fae07013c9fae0701489fae0701549fce0701609fee07016ca02e070178a06e070188a08e070198a0ae0701a8a0ce0701c0a0ee0701dca0ee0701fca0ee070228a0ee070260a0ee07028ca10fe7f3d1e8e0703158aa95843f9fcf47a381c0c763ab5612f47a381c0c964ac5212f47a381c0ca652cd214f57ab81c0cb65ad5214f57ab81c0cc662dd214f57ab81c0cd66ae5214f57ab81c0cd66ae9214f57ab81c0ce672f1212f47a381c0cf67af9210e070341a0bf383b81c0d168b04e0ae070349a4c3381b81c0d369b14e00e070351a8c837e381c0d66b32cdf0e07035daece379381c0d96cb48dd2e0703688000000015c9715da3458a881662105a48116c1f85ba7c1701e85cae0701e49d2e0701e09dae0701dc9e2e0701d89e8e0701d89eee0701d89f6e0701d89fce0701d8a02e0701dca08e0701dca0ee0701e0a12e0701e8a18e0701eca1ce0701f0a22e0701f8a26e070200a2ae070208a2ee070210a32e07021ca36e070224a38e070230a3ce07023ca40e070248a42e070254a44e070264a470180b81c09c391c0602e070280e490281381c0a539240a04e0702a4e470180b81c0ae39140602e0702d0e451188c0602e0702e9243108840200f078381c0c1590c2a14f376381c0c94903e5cae070354e3ef718f3c063ae418e381c0dd28db81c0d928cb81c0d628c381c0d328bb81c0d128b381c0ce28ab81c0cc289b81c0cb288b81c0c9288381c0c8287381c0c7286381c0c6285381c0c5283b81c0c5282b81c0c4281381c0c427fb81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨48,64,0,128,73728,98304⟩ := (cutB 64 (cutF 86016 (cutB 32 b0_ok b1_ok) (cutB 32 b2_ok b3_ok)) (cutF 86016 (cutB 96 b4_ok b5_ok) (cutB 96 (cutF 92160 b6_ok b7_ok) (cutA 56 b8_ok b9_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
