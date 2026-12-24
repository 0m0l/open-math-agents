import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
def b0 : Box := ⟨192,208,0,32,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26888 :=
  Segment.checked (readColumns 256 0x264e0701b0a5ee0701a8a56e0701a4a50e0701a0a48e070198a42e070194a3ae070190a34e07018ca2ce070188a24e070184a1ce070180a14e070180a0ce07017ca04e070281405f37f381c09f4f978df2e07027d3e5e37a381c0c06027d3e5e477b81c0d068301809f4f9795d0e07036da65f36997c5a46016d1805cae0701849d4e0701889dae0701909e0e0701949e4e0701989e8e0701a09ece0701a49eee0701ac9f0e0701b49f2e0701b89f4e0701c09f4e0701c89f4e0701d49f4e0701dc9f2e0701e89f0e0701f09eee0701fc9eae0702089e6e0702149e2e0702249dce0702309d8e0702409d4e0702549d2e0702709d4e0702a49d6e0703289d6e0703549d6e0703549d8e0703549d8e0703549d8e0703509d8e0703509d8e0703509d8e0703509d8e0703509d8e0703509d8e0703509d8e673381c0d4376b81c0d4277381c0d4277b81c0d5277b81c0d5277b81c0d6277b81c0d7277381c0d7276381c0d9274b81c0da273381c0dc200000000692c05bca5171b81c0a0273b81c09c275b81c099277b81c096279381c09427b381c09227cb81c09127eb81c08f280381c08e281b81c08e283381c08d284b81c08d286381c08c287b81c08c289381c08c28ab81c08d28c381c08d28db81c08e28eb81c08f28fb81c090290b81c092291b81c093292b81c095293b81c097294b81c098295b81c09a296b81c09c297381c09f298381c0a1298b81c0a4299b81c0a629a381c0a929ab81c0ac29bb81c0b029c381c0b329cb81c0b729d381c0bb29db81c0c029e381c0c529e381c0cb29e381c0d229e43a1cf77bbadd6e572b81c0dd69e38c676e070374a74e070350a72e070338a70e070324a6ee070310a6ae070300a68e0702f0a66e0702e4a62e0702d8a60e0702cca5ce0702c4a5ae0702b8a56e0702b0a52e0702a8a4ee0702a0a4ae07029ca46e070294a42e070290a3ee070288a3ae070284a36e070280a30e070280a2ce07027ca26e070278a22e070278a1ce070278a16e070278a0ee07027ca08e070280a02e0702889fae07028c9f4e0702949ece07029c9e4e0702a89dce0702b49d4e0702c49cae0702dc9c0be10000000000000072b81c0dc27338dc6e070368dcee572b8dc6e0703651cee0703649d0e0703609d0e07035c9d2e07035c9d2e07035c9d2e07035c9d4e07035c9d4e07035c9d4e07035c9d4e07036db6d6375381c0d2275381c0c9274b81c0c0274b81c0b7275b81c0af276b81c0a8278381c0a2279b81c09c27bb81c09727db81c09227f381c08d280381c089280b81c085281381c083281b81c080282381c07d282381c07b282381c079281b81c076281b81c074281381c072280b81c070280381c06e27fb81c06d27f381c06b27e381c06a27db81c06827cb81c06727b381c06527a381c064278b81c063277381c062275381c061273381c06027017c5a25f16617859a964b1789d4e0703699a5e379381c0d266b2994c763b0180b2592592c5e87c381c0c06027d3e5e47eb81c0c06027d3e5e481381c09f4f978e0ee070281405f386381c0a050180e20e070285426138a381c06228c381c06328e381c065290381c066292381c067294381c069296381c06b297b81c06c299b81c06e29b381c06f29d381c07129eb81c0732a0381c0752a1381c0772a2b81c0792a3b81c07b2a5381c07d2a6381c0802a6b81c0822a7b81c0852a8b81c0882a9b81c08b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨192,208,32,64,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26818 :=
  Segment.checked (readColumns 256 0x26ae0701a4a64e0701a0a5ee070198a56e070194a50e07018ca4ae070188a42e070180a3ae07017ca34e070178a2ce070174a24e070170a1ce07016ca14e070168a0ae070164a00e0702753a5937e381c09c4e160dece0702f97c9c4e1611e0e07033d9ebe5f2713858574b81c0da6b25d2e783c1615aa5916a1645bc5a173b81c05a276381c05b278381c05c279b81c05d27b381c05e27cb81c06027db81c06127eb81c06327fb81c064280b81c066281381c068281b81c069282381c06b282b81c06e282b81c070282b81c072282b81c075282381c077282381c07a281b81c07d280b81c080280381c08327f381c08627db81c08b27c381c09027ab81c096279b81c09c278381c0a4277381c0ac276b81c0b5276381c0be276381c0c6276b81c0cc276b81c0d1276381c0da6d34cdd8e0703509d8e0703509d8e0703509d8e0703549d6e0703549d6e0703549d4e0703589d4e0703589d2e07035c9d0e0703609d0e472381c0d9373b81c0da272b81c0dc20000000000006baec5c0b0172b81c0a9274b81c0a4276b81c0a1278b81c09e27ab81c09c27cb81c09a27e381c098280381c097281b81c096283381c095284b81c094286b81c094288381c094289b81c09528ab81c09528c381c09628d381c09728eb81c09828fb81c09a290b81c09b291b81c09c292b81c09e293b81c0a0294b81c0a2295b81c0a4296381c0a6297381c0a9298381c0ac298b81c0af299b81c0b229a381c0b529b381c0b929bb81c0bd29c381c0c129d381c0c629d381c0cc29db81c0d329e43a1cf77bbadd6e572b81c0dd69e38c678e070374a76e070350a76e070334a74e070320a74e07030ca72e0702fca70e0702eca6ee0702dca6ae0702d0a68e0702c4a66e0702b8a62e0702aca60e0702a4a5ee07029ca5ae070294a56e07028ca54e070284a50e07027ca4ce070274a48e070270a44e07026ca40e070264a3ce070260a38e07025ca34e070258a2ee070258a28e070258a22e070258a1ce070258a16e070258a10e07025ca0ae070260a04e0702649fee0702689f6e07026c9f0e0702749eae07027c9e2e0702849dce0702909d4e0702a09cce0702b49c0b416c3044000000001cce0703709d2e0703689d8e0703649dae0703609dce0703609dce07035c9dce07035c9dae0703589d8e0703589d4e572b81c0d6374b81c0d6274b81c0d6274b81c0d6274b81c0d7274b81c0d7274b81c0d7274b81c0d8274381c0d8274381c0d9273b81c0d9273b81c0da273381c0ae272b81c0a4273b81c09d275381c096276b81c092277b81c08f279381c08b27a381c08927ab81c08627b381c08327bb81c08127bb81c07f27c381c07c27c381c07a27bb81c07827bb81c07627b381c07427ab81c07327a381c071279b81c06f278b81c06e277b81c06d276b81c06b275381c06a273b81c069271b81c06826d19c59c66164994592974b9949d2e07036d9265378381c0d664a5d2e7e3f1915ece070345a2c964b0582a2511919f6e07030582a251191200e07030582a251191208e0702894464384381c0a351994e1ae07028d4666388b81c06728ab81c06828cb81c06928eb81c06a290b81c06b292381c06d294381c06e296381c06f298381c071299b81c07229bb81c07429d381c07529f381c0762a0b81c0782a2381c0792a3b81c07b2a5381c07d2a6381c07f2a7b81c0812a8b81c0832a9b81c0852aab81c0882) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨192,208,0,32,53248,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 26257 :=
  Segment.checked (readColumns 256 0x260e070198a5ae070190a54e070188a4ce070180a46e07017ca40e070174a38e070170a32e070168a2ae070164a22e070160a1ce07026d3656385381c09b4d954e0ce0702693454381381c09a4d150dfce0702f57a9a4d14d1f2e0702f57a9a4d14d1e8e07033594c361af178ad56a3d1e53777b81c0d66494cdd0e0703719453365a3d1e5326694c5a8541701505cae0701549d2e0701589d8e07015c9dee0701609e2e0701649e6e07016c9e8e0701709eae0701789ece07017c9eee0701849eee07018c9eee0701949ece07019c9eae0701a89e8e0701b09e6e0701bc9e2e0701c49dee0701d09dce0701dc9d8e0701ec9d8e0701f89dae0702089dce0702209dee07023c9e0e0702689e0e070359accc662e11e2e070359accc378b81c0d76bb4da6ce479381c0d76bb4da6d168b395e4e0703389e4e0703389e4e0703389e4e0703389e6ee773a5d2e0703391e6e974b81c0ce37a3a9d4e070338deceb75b81c0ce37b381c0ce27bb81c0cf27bb81c0cf27bb81c0d027b381c0d127a381c0d2279b81c0d3278381c0d5276b81c0d7274b81c0da2000000000000682bc5b4a61702845cae0702749d2e0702689dae07025c9e0e0702549e8e0702509eee0702489f6e0702449fce070240a02e070240a08e070240a10e07023ca16e07023ca1ae070240a20e070244a24e070248a28e07024ca2ce070250a30e070254a34e07025ca38e070264a3ce070268a40e070270a44e07027ca46e070284a4ae07028ca4ce070298a50e0702a4a52e0702b0a56e0702bca58e0702cca5ae0702d8a5ce0702eca5ee0702fca60e070310a630884381c0ca39842210e070348e6108843d1e8ea75395cae271381c0dd797b9065ce1196b81c0d5296381c0cf295b81c0ca294b81c0c6294381c0c2293381c0be292b81c0bb291b81c0b9291381c0b6290381c0b428f381c0b228e381c0b028db81c0ae28cb81c0ac28bb81c0ab28a381c0aa289381c0a9288381c0a8286b81c0a7285b81c0a7284381c0a7283381c0a7281b81c0a7280381c0a727e381c0a827c381c0a927ab81c0ab278381c0ad276381c0b0273b81c0b4271381c0b926cb044000000000000000001c4e0703789d0e0703689d4e572b81c0d8375b95cae070358dd8e673381c0d5376b99cce070350ddae07034c9dae07034c9dce0703489dce0703489dce0703489dee070365b2d56ab451dee070361b0cf377b81c0d56ab28ddee0703089dce0702e09dce0702b89dae0702989dae0702789d8e0702609dae0702489dee0702349e2e0702209e6e0702109ece0701fc9f0e0701ec9f4e0701e09f8e0701d49fae0701cc9fce0701c09fce0701b89fce0701b09fce0701a89fce0701a09fae0701989f8e0701909f6e07018c9f4e0701849f0e0701809eee0701789eae0701749e6e0701709e0e07016c9dce0701689d6e0701649d0e0701609c8e0701609bc571699585925616195858056175b81c0da5f2291456479381c0d65f229145647cb81c0d15ea29145747f381c0cb5e2291457481b81c0cf67b1d8ebe5f2d96cad56a713858884381c0bf5fab95c9d4e96561ae0702fd7e9d4e969222e0702793c5b38ab81c09e4f170e32e07027d3e5d38eb81c0a05017ce42e0702854261392b81c063294b81c065296b81c068298b81c06a29a381c06c29c381c06e29e381c07029fb81c0722a1381c0742a2b81c0772a4381c0792a5b81c07c2a6b81c07e2a8381c0812a9381c0842aa381c0872ab381c08a2ac381c08d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨192,208,32,64,53248,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26148 :=
  Segment.checked (readColumns 256 0x268e07018ca62e070184a5ce07017ca54e070174a4ee070170a48e070168a40e070160a3ae070158a32e070154a2ae07014ca24e070148a1ce070144a14e0702613050382b81c0984c13ce02e0702f178974b9391f8e0702f178974b9391ece0703399cbc5e25d2e72391359e0e0703519acb65b2592c562af57aad56a351a4d974b81c0db66a351a4d466a351a4d2671345ac4e171b81c04e274381c04f276381c050278381c051279b81c05227ab81c05327c381c05427d381c05527e381c05627eb81c05827f381c05a27fb81c05b280381c05d280381c05f280381c062280381c06427fb81c06627fb81c06927eb81c06b27e381c06e27d381c07127cb81c07427bb81c07727ab81c07c27a381c081279381c086278b81c08c278b81c093279381c09b279381c0a5279b81c0af279b81c0b8279b81c0c0279b81c0c5279b81c0d56ab24de4e070359accb379381c0d76bb34de4e07035daed369b391e2e07033c9e2e07033c9e0e0703409e0ec763a1d0e0703451dee773b81c0d1377b9dcee070348ddce773b81c0d4376b99cce070354dd6e07035c9d0e07036880000000000000001a4b516e2b05c4e07029c9cee07028c9d6e0702809dee0702749e6e07026c9eee0702689f6e0702609fce070260a02e07025ca0ae07025ca0ee07025ca14e070260a1ae070264a1ee070264a24e070268a28e07026ca2ce070274a30e070278a34e070280a38e070288a3ce070290a40e070298a44e0702a0a46e0702aca4ae0702b8a4ee0702c4a50e0702d0a54e0702e0a56e0702f0a5ae070300a5ce070314a5f0783b81c0cb397c1e0ee070348e6108843d1e8ea75395cae271381c0dd79839065ee1197b81c0d5297381c0ce297381c0c9296b81c0c5295b81c0c1295381c0bd294b81c0ba294381c0b6293381c0b4292b81c0b1292381c0af291381c0ac290b81c0aa28fb81c0a828eb81c0a728db81c0a528d381c0a428c381c0a228b381c0a128a381c0a0288b81c09f287b81c09f286b81c09e285381c09e283b81c09e282381c09e280b81c09f27f381c0a027db81c0a127bb81c0a227a381c0a4278381c0a6276381c0a9274381c0ac272381c0b026fad45acbe1000000000000071381c0de274b81c0da276b81c0d7278381c0d6279381c0d527a381c0d427ab81c0d327ab81c0d227ab81c0d227ab81c0d2279ba5d2e070344de2e874381c0d1377badd6e773b81c0d1477381c0d2277381c0d2277381c0d2276b81c0d3276b81c0d3276381c0d4276381c0d5275b81c0da6d35daed369b158aa9675381c0d86c341a0bf5fa795d2e0702589d0e0702409cee0702289cee0702149d2e0702089d8e0701fc9dce0701f09e0e0701e49e2e0701dc9e4e0701d49e4e0701cc9e6e0701c49e6e0701bc9e6e0701b49e4e0701ac9e4e0701a49e2e0701a09e0e0701989dce0701949dae0701909d6e07018c9d0e0701849cce0701809c6e0701809be5f16c17859a5d1631745805c15e1705d4e07036d745d378b81c0d75ca2d165d47b381c0d35c22d165d47e381c0ce5ba29145d480381c0c95b178e0ae0703096eac56285428b45979a12e07030180a05017d21ae07030180a050181224e070285426138b381c0a150988e34e070289446438eb81c0a351998e42e0702914868392b81c06a294b81c06c296b81c06e298b81c07029ab81c07229c381c07429e381c0752a0381c0772a2381c0792a3b81c07a2a5381c07c2a7381c07e2a8381c0802a9b81c0822ab381c0842ac381c0872adb81c0892) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨192,208,64,96,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26402 :=
  Segment.checked (readColumns 256 0x9a381c06a299381c068297b81c066296381c064295381c062293b81c060292381c05e290381c05d28e381c05c28c381c05a28a381c059288381c058286381c057283b81c056281381c09b4d954dfae07026d365537c381c0bd5ea693454478b81c0bd5ea693454474b81c0d86c351a8cf67af57a9a4d151dac5416a9505c09b4d9549d2e0701549dce0701589e4e07015c9ece0701609f2e0701649f8e0701689fee07016ca04e070170a08e070178a0ce07017ca10e070184a14e07018ca16e070190a18e070198a1ce0701a0a1ce0701aca1ee0701b4a20e0701bca20e0701c8a20e0701d0a20e0701dca20e0701e8a1ee0701f4a1ce070200a1ae070214a14e070224a0ce070238a06e07024c9fee0702609f8e0702789f0e07028c9eae0702a49e6e0702bc9e2e0702d09dee0702e89dae0702fc9dae0703109d8e0703249d8e0703349d8e0703409d6e0703489d6e0703509d4e07036db6d6374b81c0d7274381c0d8273b81c0d9273381c0da272381c0dc2000000000000000006cb005c4e0702d49cee0702bc9d8e0702a89e2e07029c9eae0702909f2e0702889fae070280a00e07027ca08e070278a0ee070278a14e070278a1ae070278a20e07027ca26e07027ca2ae070280a30e070284a34e070288a3ae07028ca3ee070294a42e07029ca46e0702a0a4ae0702a8a4ee0702b4a52e0702bca56e0702c4a5ae0702d0a5ee0702dca60e0702eca64e0702f8a68e070308a6ae07031ca6d0b85b81c0cc39bb81c0d329c43218f67b3add6e572b89c4e070379e70e319c381c0dd29c381c0d429c381c0ce29c381c0c829c381c0c429c381c0bf29bb81c0bb29bb81c0b729b381c0b329b381c0b029ab81c0ad29a381c0aa299b81c0a7299381c0a4298381c0a2297b81c0a0297381c09e296381c09c295b81c09a294b81c098293b81c097292b81c095291b81c094290b81c09228fb81c09128eb81c09028d381c09028c381c08f28ab81c08f289381c08f287b81c08f286381c08f285381c08f283b81c090282381c090280381c09127eb81c09227d381c09327bb81c09527a381c096278381c098276381c09b274b81c09d272381c0a12702985a4ae100000713805d0e0703709dae0703689e2e0703609e8e07035c9eee0703589f2e0703549f6e0703509fae0703509fce0703509fee070350a00e070354a00e070354a00e0703589fee0703589fae0703589f4e07035c9e6e07035c9d0e0703609cee0703609cee0703649cce0703649cce0703689cae07036c9c8e0703709c6e0703749c4e07037898ca71682805b29b16fa5c5c4e0702509cae0702449cee0702389d0e07022c9d2e0702249d4e0702189d6e0702109d6e0702089d6e0702009d6e0701f89d4e0701f09d2e0701e89d0e0701e09cce0701dc9c8e0701d49c07416d9c85a0711651c058a6f1621bc5d0e07037188994c9b91dce070361866e379b81c0d3619b4df0e07033586be5f2e572ae57261306d77e381c0c361ad56aa6531b1600e07030d86a6531b1208e07029d4e6d384381c0a7539b4e18e07029d4e6e388381c06f28a381c07028c381c07128e381c07228fb81c073291b81c074293b81c075295b81c076297b81c077299381c07829b381c07929d381c07a29eb81c07c2a0b81c07d2a2381c07e2a3b81c0802a5381c0822a6381c0842a7b81c0862a8b81c0882aa381c08a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨192,208,96,128,32768,43008⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 28816 :=
  Segment.checked (readColumns 256 0x26ae0701a4a64e07019ca60e070194a5ae07018ca54e070184a4ee07017ca48e070174a42e07016ca3ce070168a36e070160a2ee07015ca26e070154a1ee070150a14e07014ca0ce070148a00e070265325137d381c0994c944de6e0702f57a994c9451d6e0703399cbc5e26130743a1419b2954a9409b051172381c051275b81c051278b81c05227ab81c05327d381c05327eb81c054280b81c055282381c056283b81c058285381c059286b81c05a287b81c05c288b81c05d28a381c05f28b381c06128bb81c06328cb81c06528db81c06728e381c06928eb81c06b28fb81c06e290381c070290b81c073291381c075291b81c078292381c07c292381c080292381c083291b81c087291381c08b290b81c09028fb81c09428eb81c09828cb81c09d289b81c0a1284b81c0a6281381c0aa27e381c0af27c381c0b327ab81c0b8279381c0bc278381c0c1277381c0c5276b81c0c9276381c0cc275b81c0d0274b81c0d3273b81c0d6272b81c0d920000000000000000000006fae45cce0702cc9d8e0702b89e2e0702ac9ece0702a09f4e07029c9fee070298a04e070294a0ce070294a12e070294a1ae070298a20e070298a26e07029ca2ae07029ca30e0702a0a36e0702a4a3ae0702aca40e0702b0a44e0702b8a4ae0702c0a4ee0702c8a52e0702d0a56e0702dca5ae0702e8a5ee0702f4a62e070300a66e070310a68e070320a6ce070338a6ee070350a710c863d9eceb75b95cae070379a72e319d381c0dd29d381c0d429d381c0ce29d381c0c929d381c0c429db81c0c029d381c0bc29d381c0b829d381c0b429d381c0b029cb81c0ad29cb81c0a929c381c0a629c381c0a329bb81c0a029b381c09d29ab81c09a29a381c097299b81c095299381c093298381c091297b81c08f296b81c08d295b81c08b295381c089293b81c088292b81c087291b81c086290381c08528eb81c08428db81c08428c381c08328ab81c082289381c082287b81c082286381c082284b81c082283381c082281b81c082280381c08227e381c08227cb81c08327ab81c084279381c084277381c085275381c086272b81c08726fa205a48a16522c5888d171381848f276381c0da612a95492479b81c0d661ab1589547c381c0d261ab55aa25125d5f8e070339889a380381c0c862270e08e070341a0bf5fa7920ee07030582a1384b81c0c361af178b45a295618e0703158abe5f2dd6ea9587381c0c8642f178b95cad96cb0688381c0bd289381c0bf28a381c0c028b381c0c228c381c0c428cb81c0c628d381c0c828e381c0ca28eb81c0cc28f381c0cf28fb81c0d2290381c0d5290b81c0d8291381c0db291b81c0dc2913a1c6e070374e3ef018d3dc625021000005eaa458ea116726c5a69616ba4c5b49016e2345bc8a16f21c5bc8516ea085b68016b9f85a27c1669ec590791629e05d0e0703718a9e4f1dd1dae0703618c9e4f1d91e4e0703518e7537b381c0cb64b1188bf5fad1689f4f9d1df4e0703158aaa551cd1fce0703158aa9549c9204e0702a55272383381c0a9549c8e14e0702a55271387381c072289381c07228ab81c07228cb81c07328eb81c073290b81c074292b81c075294b81c075296b81c076298b81c07729ab81c07829cb81c07929eb81c07a2a0b81c07b2a2381c07c2a4381c07e2a5b81c0802a6b81c0822a8381c0852a9381c0872aab81c0892) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨192,208,96,128,43008,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 28157 :=
  Segment.checked (readColumns 256 0x9ab81c065299b81c063298381c061297381c05e295b81c05c294381c05a292b81c058291381c05728fb81c05528db81c05328c381c05228a381c050288381c04f285b81c04e283381c0974b934e02e0702592c4c37db81c0bb5da592c4c47a381c0bb5da592c4b475b81c0d76bb399cbb5da592c4b66b92c5aa4b17012c5d4e0701309dee0701309e8e0701349f0e0701389f8e0701389fee07013ca04e070140a0ae070148a10e07014ca16e070150a1ae070158a1ee07015ca22e070164a26e07016ca2ae070174a2ce070178a30e070184a32e07018ca34e070194a36e07019ca38e0701a8a3ae0701b0a3ce0701bca3ce0701c8a3ee0701d8a3ce0701e8a38e0701f4a34e070204a30e070218a28e070228a20e070238a16e07024ca0ce070260a04e0702709fce0702849f6e0702989f0e0702ac9ece0702c09e8e0702d09e6e0702e49e4e0702f49e2e0703049e0e0703149dce0703249dae0703349d6e0703409d2e0703509cce07036080000000000000000000001aabd1702d45cee0702bc9d8e0702b09e2e0702a49ece0702a09f4e07029c9fce070298a02e070298a0ae070298a10e070298a16e07029ca1ce07029ca22e0702a0a26e0702a4a2ce0702aca32e0702b0a36e0702b8a3ae0702c0a40e0702c8a44e0702d0a48e0702dca4ce0702e4a50e0702f0a54e070300a58e070310a5ce070320a5f0783b81c0cd398b81c0d329942612f47a3a9d4e572b89c4e070379e64e3199b81c0de299b81c0d5299b81c0cf299b81c0ca29a381c0c529a381c0c1299b81c0bd299b81c0b9299b81c0b5299b81c0b1299381c0ae299381c0ab298b81c0a7298b81c0a4298381c0a1297b81c09f297b81c09c297381c099296b81c097295b81c095295381c093294381c091293b81c08f292b81c08e291b81c08c290b81c08b28fb81c08a28e381c08928d381c08828bb81c08728a381c087289381c086287b81c086286381c086284b81c086283381c086281b81c086280381c08627eb81c08727d381c08727b381c088279b81c089277b81c08a275b81c08b273b81c08c271b81c08d26ea3c5a491163a485809515c2605c6e070379609e377381c0d927a381c0d627d381c0d327f381c0d1281b81c0ce283381c0cc285381c0cb286b81c0c9288381c0c8289381c0c828ab81c0c728bb81c0c728cb81c0c828db81c0c828eb81c0c928fb81c0ca290b81c0cc291b81c0cd292381c0cf293381c0d1294381c0d4294b81c0d6295b81c0d8296381c0d9296b81c0db296b99c6e070374e56ec71381c0de394bc464cf6190bf862b0d105da885849b163a5859692167a385a68b16aa205ae8616c20c5b28116c9fc5b07d16b9ec5a8791681e0598761641d45867415f9cc5d2e07036d7872377381c0d85e25d2e71479381c0d45e25d2e7147bb81c0d05e9c0df6e07032d7a6f37fb81c0c4622d96ca8541bd606e07031188b65b29d4e6e583b81c0c46229d4e6e485b81c0a7539b8e1ce07029d4e6e389381c0a7539b8e2ce0702a1506f38d381c07028f381c070291381c071293b81c072295b81c073297b81c074299b81c07529bb81c07629e381c0772a0381c0782a1b81c07a2a3b81c07b2a5b81c07d2a7381c07f2a8b81c0822a9b81c0842ab381c0862ac381c0882) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨192,208,64,96,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 28413 :=
  Segment.checked (readColumns 256 0x272e07017ca6ee070170a68e070168a62e070160a5ce070158a56e070150a50e070148a48e070144a40e07013ca38e070138a30e070134a26e070130a1ee07012ca14e0702552a4a382b81c0954a924e00e0702ed76954a9251f4e0702e974944a1b8dc48579b81c0cd66ae974944a1215d6e070365a848369a391c482699205ba49173b81c049276381c04a278b81c04a27a381c04b27c381c04c27db81c04d27f381c04e280381c04f281b81c051282b81c052283b81c054284381c055285381c057285b81c059286381c05b286b81c05d286b81c05f287381c062287381c064286b81c067286b81c069286381c06c285b81c06f285381c072284381c076282b81c07a281381c07f280381c08327eb81c08827db81c08d27cb81c09227c381c09827bb81c09d27bb81c0a327bb81c0a927bb81c0af27b381c0b427b381c0b927ab81c0be27a381c0c2279b81c0c5279381c0c8278b81c0d66b32cde0e07035daecd377381c0d86c340ddae974b99cce070365b2d2575ba1d0e572b81c0db6db555cee070371b8d83000000000000000000682dc5b4ae1702a45cee0702949d6e0702889e0e0702809e8e0702789f0e0702749f8e070270a00e070270a06e070270a0ce070270a12e070270a18e070274a1ce070278a22e07027ca26e070280a2ce070284a30e07028ca34e070290a3ae070298a3ee0702a0a42e0702aca46e0702b4a4ae0702c0a4ee0702cca50e0702d8a54e0702e4a58e0702f4a5ae070304a5ee070318a610884381c0cc398c2210e070348e650984bd1e8ea75395cae271381c0dd799390664e070378a64e070354a64e070338a64e070324a62e070310a62e070300a62e0702f0a60e0702e0a60e0702d0a5ee0702c4a5ce0702b8a5ae0702aca58e0702a0a56e070294a54e07028ca50e070284a4ee07027ca4ae070274a48e07026ca44e070264a40e070260a3ce070258a38e070254a34e07024ca30e070248a2ce070244a26e070244a22e070240a1ce070240a16e070240a10e070240a0ae070240a04e0702449fee0702449f8e0702489f2e07024c9ece07024c9e4e0702549dee0702589d6e0702609cee0702689c6e0702749bea016c29059eaa100000071b81c0de276b81c0d9279b81c0d627c381c0d427e381c0d2280381c0d1281b81c0d0282b81c0cf284381c0ce285381c0ce286381c0ce287381c0ce287b81c0ce288b81c0ce289381c0cf289b81c0cf28a381c0d028ab81c0d128b3edf6ed76b81c0d148bbedf6ed76b81c0d248bbe5d8e07034ce310275b81c0d538d41dd4e070358e390a74b81c0d738f42dd0e0703657a9d48ec39cce0703698c95472381c0dc66240dc4e070379a48d36ba245b68616fa0c5c4e0702049c6e0701f89cae0701f09cce0701e89cee0701e09d0e0701d89d0e0701d09d0e0701c89d0e0701c09cee0701b89cee0701b49cae0701ac9c8e0701a89c4e0701a09c06716e1985ae651681905946316218858062175b81c0da5e984de2e0703597a8f479851eee0703497a8f479851f8e0703357a8f47985200e0703197eba5d2d168a8542412061782b81c0c160ac562a150985612e07030582a15098521ae0702854261388b81c0a150984e2ce070285426238d381c0a25118ce3ce0702894464391381c065293381c066295381c068297b81c069299b81c06a29bb81c06c29db81c06d29fb81c06f2a1b81c0702a3b81c0722a5b81c0742a7381c0762a9381c0782aab81c07a2abb81c07d2ad381c07f2ae381c0812afb81c0842) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨192,208,64,96,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28425 :=
  Segment.checked (readColumns 256 0x9cb81c05b29bb81c05929a381c056298b81c054297381c052295b81c050294381c04e292381c04c290381c04b28e381c04928c381c04828a381c047287b81c09349918e14e07024d2645382b81c09249110e00e0702e57292491111f4e0702e572924910d1e6e0703359ab95ca492443575b81c0da6810cd9e89449089a04316d10c5cae07010c9d4e0701109dee0701109e6e0701149ece0701189f2e07011c9f8e0701209fee070124a02e07012ca06e070130a0ae070134a0ce07013ca10e070144a12e07014ca12e070154a14e07015ca14e070164a14e07016ca14e070178a14e070180a12e07018ca10e070198a0ce0701a0a0ae0701b0a06e0701c0a02e0701d09fee0701e09fae0701f49f6e0702089f4e07021c9f4e0702309f4e0702489f4e07025c9f4e0702749f4e07028c9f2e0702a49f2e0702bc9f0e0702d09eee0702e49eee0702f49ece0703009eae0703109e6e070351a8c7379381c0d56ab24de2ec763a1d0e070359accc577badd6e773b81c0d86c33d5dae673381c0d96cb491d2e472381c0dc6e35d000000000000000000001a2b316d2b05c0a7173381c0a4275b81c0a1278381c09f27a381c09e27c381c09d27db81c09d27fb81c09d281381c09d282b81c09e284381c09e285381c09f286b81c0a0287b81c0a1289381c0a328a381c0a428b381c0a628c381c0a828d381c0aa28eb81c0ad28fb81c0af290381c0b2291381c0b5292381c0b9293381c0bd294381c0c1294b81c0c62954160ae07032ce570582bc9e4e07034925906833cde6e974b91c8e271381c0dd796394658e2196381c0d5295b81c0cf295b81c0ca295b81c0c5295381c0c1295381c0bd294b81c0b9294b81c0b6294381c0b2294381c0af293b81c0ac292b81c0aa292381c0a7291b81c0a5290b81c0a3290381c0a128f381c09f28eb81c09d28db81c09c28cb81c09a28bb81c09928ab81c098289b81c097288b81c096287b81c095286381c095284b81c094283381c094281b81c095280381c09527eb81c09527d381c09627bb81c09727a381c098278381c099276b81c09b274b81c09c272b81c09e2702845b8a516aaa8596b210000000072381c0de277381c0d827ab81c0d527d381c0d227f381c0d0281381c0cf283381c0ce284b81c0cd286381c0cd287381c0cc288b81c0cc289b81c0cc28ab81c0cc28bb81c0cc28cb81c0cd28db81c0cd28eb81c0ce290381c0cf29140602f0783a1d0e07034164902813c5e2e874381c0d159340e06f178bb1d8e874381c0d26943d9dae07034ce54fc75b81c0d43963fdd4e0703597697497405d0e070361889049740dcee070365948a496419c8e0703719e86494c29c4e070379a883491c45b08026e1f45be7a1701e05c4e0701d89c8e0701d09cae0701c89cae0701c09cae0701b89cce0701b09cae0701ac9cae0701a49c8e0701a09c6e0701989c4e0701949c06416f1885b66116b9805a45f16617c58c5e1601745765d175b81c0d95b974de4e0703556a5d37bb81c0d25a225125d47e381c0ce5a225125d480b81c0c95a225125d483381c0c45a225125d485381c0c0602f178b85c2c1609f4f979e1ce070301809f4f979224e070301809f4f97922ce070281405f38d381c0a050180e3ee0702854261391b81c0a150988e4ee0702894464395b81c065297b81c06729a381c06929c381c06a29eb81c06c2a0b81c06e2a2b81c06f2a4b81c0712a6b81c0732a8b81c0752aa381c0772ac381c07a2ad381c07d2aeb81c07f2b0381c0822b1381c0842) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨192,208,96,128,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27948 :=
  Segment.checked (readColumns 256 0x26ae070184a66e07017ca60e070170a5ce070168a56e070160a50e070158a4ae070150a44e070148a3ee070140a38e070138a30e070134a28e07012ca20e070128a18e0702552a49383b81c0944a120e02e070251284737db81c0ba5d24d264647a381c0cd66ae97493499195d6e070361aa4636a2351a452699145bc46174381c046277381c046279381c04727b381c04827d381c04827f381c049280b81c04a282381c04b283381c04d284b81c04e285b81c04f286b81c051287b81c053288b81c054289b81c05628a381c05828ab81c05a28b381c05d28bb81c05f28c381c06128c381c06428cb81c06628cb81c06928cb81c06c28c381c07028b381c074289b81c078288381c07c286b81c080285381c084283381c089281b81c08e280381c09327f381c09727e381c09c27d381c0a227c381c0a727bb81c0ac27b381c0b027ab81c0b527a381c0ba279b81c0be279381c0c2278381c0c6277b81c0ca276b81c0cd275381c0d1273b81c0d620000000000000000000000006cadc5c4e0702c49d0e0702b49dae0702ac9e2e0702a49eae0702a09f2e07029c9fae07029ca00e07029ca08e07029ca0ee0702a0a14e0702a0a18e0702a4a1ee0702aca24e0702b0a28e0702b4a2ee0702bca32e0702c4a36e0702d0a3ce0702d8a40e0702e4a44e0702f0a48e0702fca4ce07030ca50e070320a530482381c0cd3954160ae07034ce570582bc9e4e974b91c8e271381c0dd796390658e0196381c0d5296b81c0d0296b81c0ca296b81c0c6296b81c0c2296b81c0be296381c0ba296381c0b6296381c0b3295b81c0af295b81c0ac295b81c0a9295381c0a6294b81c0a3294b81c0a1294381c09e293b81c09b293381c099292b81c097291b81c095291381c093290381c09228f381c09028e381c08f28d381c08e28c381c08d28ab81c08c289b81c08b288381c08b287381c08b285b81c08a284381c08a282b81c08a281381c08a27fb81c08b27e381c08b27cb81c08b27b381c08c279b81c08d277b81c08e275b81c08f274381c091272381c09226fa505b0971672685829d15b28c401c6e0703789dee0703609ece0703549f8e07034ca00e070344a0ae07033ca12e070338a1ae070330a20e07032ca26e07032ca2ce070328a32e070328a38e070328a3ce070328a42e07032ca46e07032ca4ae070330a50e070338a54e07033ca58e070340a5ce070348a60e070350a64e070354a66e07035ca6ae070360a6ce070368a6f0b85bd5eaea75395c4e070371a6cea71381c0de39a3b8666f21983d96c9f2963f5789929341982942622405908d165a2859c871682105a48116a1fc5aa7d16a9ec5aa7916a9dc5a6761691d059e731659c458e701619bc57c6e15c9b45d2e0703696a6d377b81c0d7599b4de6e070351646c37c381c0d159a41206c47e381c0cd599b0e00e070325666b382381c0c45a1ace0ee07030d86bc5e2d56aa6531ada16e07030d86a6531ad21ee0702994c6b389b81c0a6531ace2ee0702994c6c38db81c0a7539b4e3ee07029d4e6e391b81c06f293b81c070296381c071298381c07229ab81c07429cb81c07529f381c0762a1381c0772a3381c0792a5381c07a2a7381c07d2a8b81c07f2aa381c0812abb81c0842acb81c0862ae381c0882) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨192,208,96,128,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27863 :=
  Segment.checked (readColumns 256 0x26ae070178a64e07016ca60e070160a5ae070158a56e070150a50e070144a4ae07013ca44e070134a3ee07012ca38e070128a30e070120a28e070118a20e07024d2645386381c0924910ce0ee0702452242380b81c0b95ca45224247db81c0b95ca45224147a381c0cd66ae57291489055d6e070369a289449011a088441009a24016d9005cce0701009d8e0701049e2e0701049eae0701089f0e07010c9f8e0701109fee070110a04e070118a0ae07011ca0ee070120a12e070124a18e07012ca1ae070134a1ee070138a20e070140a22e070148a24e070150a26e07015ca28e070164a28e07016ca28e070178a28e070180a26e07018ca26e070198a22e0701a8a1ee0701b8a18e0701c8a12e0701d8a0ee0701e8a08e0701fca04e070210a00e0702209fce0702349fae07024c9f8e0702609f6e0702749f4e0702889f2e07029c9f2e0702b09f0e0702c49eee0702d89eae0702ec9e8e0702fc9e4e07030c9e2e07031c9dce07032c9d8e07033c9d0e07035080000000000000000000000001a4ba16eac85c6e0702bc9d2e0702b09dae0702a89e4e0702a49ece0702a09f2e0702a09fae0702a0a00e0702a0a06e0702a4a0ce0702a8a12e0702aca16e0702b0a1ce0702b4a20e0702bca26e0702c4a2ae0702cca2ee0702d8a34e0702e0a38e0702eca3ce0702fca40e07030ca44e07031ca490281381c0cc392c0a04f178b81c0d3492c0a04f178ba1d0e472389c4e070375e4ce519339064ce070358a4ce070340a4ce07032ca4ce07031ca4ce07030ca4ce0702fca4ce0702eca4ae0702dca4ae0702d0a4ae0702c4a48e0702b8a48e0702aca46e0702a0a44e070294a44e07028ca42e070280a40e070278a3ee07026ca3ce070264a38e070260a36e070258a32e070254a2ee07024ca2ae070248a26e070244a22e070240a1ce070240a18e07023ca12e07023ca0ce07023ca08e07023ca02e07023c9fce07023c9f6e07023c9f0e0702409eae0702449e2e0702449dce0702489d6e0702509cee0702589c6e0702609bc9a16c2745a0a116229c400001c8e0703789e0e0703609eee0703509fae070348a06e070340a0ee070338a16e070334a1ee070330a26e07032ca2ee07032ca34e070328a3ae070328a40e070328a46e07032ca4ce07032ca52e070330a56e070334a5ce070338a62e07033ca66e070340a6ae070344a6ee070348a72e070350a76e070358a7ae07035ca7ee070368a7f0f87bddeeeb75b95cae371381c0dc79fba1c4e0703795c9e49f3ad6e9629ebbd7a9129dbcd828d29cbe1888a29b3f98c87298c15928429544196822669fc59e7d1681e85a4781691d85a6751699cc5a4711689c05a06f1671b45966c1639ac5866a15f9a45746815a1a05d4e0703656068378381c0d6561a0de8e07034d546837cb81c0d0549a0dfae0703355289449a1202e0703255289449a1208e0703195268384381c0c1549a0e18e0702f154a653289449a4d2251268788381c0b356a71388b459a1628e07030984a4521a1230e0702954a6938db81c0a5529a8e40e0702994c6c392381c0a7539b4e50e0702a1506f396381c070298b81c07129b381c07329d381c07429fb81c0762a2381c0772a4381c0792a6381c07a2a8381c07d2aa381c07f2abb81c0822ad381c0842aeb81c0862b0381c0892) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨192,208,0,128,32768,73728⟩ := (cutB 64 (cutF 53248 (cutB 32 b0_ok b1_ok) (cutB 32 b2_ok b3_ok)) (cutF 53248 (cutB 96 b4_ok (cutF 43008 b5_ok b6_ok)) (cutB 96 (cutF 63488 b7_ok b8_ok) (cutF 63488 b9_ok b10_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
