import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def b0 : Box := ⟨16,32,0,32,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26263 :=
  Segment.checked (readColumns 256 0x1c6e07036db4ac561f91b28016ca0c5b48616b22459c8d16324c5769a171381c0de271381c0de271b81c0dd272381c0dc272b81c0db273381c0db29045dcee070368e4f1173b81c0d9395431d2e070364e590778381c0d839741e0ee07035ce5f0783b81c0d5398381c0d2298381c0d0298381c0ce298b81c0cb298b81c0c9298381c0c7298381c0c4297b81c0c2296b81c0c0295b81c0be294b81c0bc293b81c0bb292b81c0b9292381c0b8291381c0b7290381c0b628fb81c0b628eb81c0b528db81c0b528cb81c0b428bb81c0b528a381c0b54fa54e24e0702d954a351a6d368c587b81c0b857a954a9b4da19618e0702f164ac562994c9a4d209a12e070301687f383381c0c55b1f0e04e070325707a37f381c0ce5c9e0df2e07034974984c21d0e7557a381c0d65da5d2e73476b81c0da5e25d2e71472381c0de5e9c0d7e6e1619b45946c16c9ac5c6e0701a89d0e0701a89d8e0701a49e2e0701a49e8e0701a09f0e0701a09f8e0701a09fee0701a0a04e0701a4a0ce0701a4a12e0701a8a18e0701aca1ee0701aca24e0701b0a2ae0701b4a2ee0701b8a34e0701c0a38e0701c4a3ee0701cca42e0701d0a44e0701d8a48e0701e0a4ce0701e8a4ee0701f4a52e0701fca54e070208a56e070210a58e07021ca5ae070228a5ce070234a5ce070240a5ee070250a5ee07025ca60e07026ca60e070278a60e070288a60e070298a60e0702a8a60e0702b8a610884381c0b2397c1e0ee0702dce5d0783b81c0bb396c1a0ce070300e570582b81c0c5394c1208f279381c0cb493c0e06f178bb1d8e874381c0d16923bdc6e070364e450b85bd0a3ef618dbcc630e518a381c0dd288b81c0da287381c0d8285b81c0d6284b81c0d5283381c0d4281b81c0d4280381c0d527e381c0d627bb81c0d7278b81c0db20000000000000000000000000000000000000071b81c0da272b81c0d4274381c0cf276381c0ca279381c0c62883e1f0e070304e2afa7d381c0bd38cbf1f8e0702e4e38fe7f381c0b438f3fdfee0702c0e3eff7fb81c0ac390381c0a8290b81c0a5291381c0a1291381c09d291b81c099291b81c096291b81c092291b81c08f291b81c08c291381c088291381c085290b81c082290b81c07f290381c07c28f381c07a28eb81c07828db81c07528d381c07328c381c07128b381c07028a381c06e289381c06c288381c06a287381c069286381c067284b81c066283381c065282381c064280b81c06327f381c06327db81c06227bb81c06127a381c061278381c060275b81c060273381c06026f98059c6116398458a61173b81c0dd62a512862478381c0d762a51286347bb81c0d162994dfae070345a2ca6530984a351999a06e07030984a45219d210e07030984a4521a1218e0702954a6a388381c0a6531b0e28e07029d4e6e38c381c0a8541c0e36e0702a9547338fb81c076291381c079292b81c07d293b81c080295381c084296b81c087297b81c08b299381c08e29ab81c09129bb81c09329cb81c09629e381c09829f381c09b2a0b81c09d2a1b81c0a02a2381c0a32a3381c0a72a3b81c0a92a4381c0ac2a4b81c0af2a5381c0b22a5381c0b52a5b81c0b72a5b81c0ba2a6381c0bd2a6381c0bf2a6381c0c22a6381c0c52a6381c0c72a5b81c0ca2a5b81c0cc2a5381c0cf2a4b81c0d12a4381c0d42a3c4e26e070358e8b1289381c0d93a244a24f97cb81c0db4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨16,32,32,64,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26100 :=
  Segment.checked (readColumns 256 0x73381c0a7539b8dbc7016e9c45c073172b81c075273381c077273b81c07a273b81c07c273381c07f272b81c083272381c0ca652d16887472381c0db63a2cdc8e07036d7a91372b81c0da58a68dcce0703649cee0703649d0e0703609d2e07035c9d2e07035c9d4e0703589d6e0703549d8e0703549d8e0703509dae0703509dee07034c9e6e07034c9f4e070348a00e070344a0ce070340a14e07033ca18e070334a1ce070330a1ee070328a20e070324a20e070320a20e07031ca20e070318a20e070318a1ee070318a1ce070314a1ae070318a16e070318a14e07031ca10e070320a0ce070324a06e07032ca02e070335469237f381c0cf54230df4e070349588737b381c0d457a653283478b81c0d758a653280476381c0da599f4dc8e0703796e7a35d1dc57e751629d05a07216f9c45cae0701c09d2e0701bc9dae0701b89e2e0701b89eae0701b49f2e0701b49f8e0701b49fee0701b4a06e0701b4a0ce0701b4a12e0701b8a18e0701b8a1ee0701bca24e0701c0a2ae0701c0a30e0701c4a34e0701cca3ae0701d0a40e0701d4a44e0701d8a4ae0701e0a4ee0701e8a52e0701f0a56e0701f8a58e070200a5ae070208a5ee070214a60e070220a62e07022ca64e070238a66e070244a68e070250a68e070260a6ae07026ca6ae07027ca6ce07028ca6ce07029ca6ce0702aca6ce0702bca6d0b85b81c0b439b42e16e0702e4e6b0a85381c0be39ac2a14e07030ce670984bd1e8e0703252650984bd1e8ea75381c0d05983adc8e070364e5d0e873bca58f21953b0650e070374a4ce070360a46e070350a42e070348a3ee07033ca3ae070334a36e07032ca32e070328a2ee070320a2ae07031ca24e07031ca20e070318a1ae070318a16e070318a10e07031ca08e07031ca02e0703249f8e07032c9f0e0703349e2e0703449cee070368800000000000000000000000000001c4e0703709c8e0703609cae0703509cee0703409d2e0703309d8e0703209dee07030c9e8e0702fc9fae0702eca0ef379b81c0b7386bd9ece0702cce20f87c381c0af389381c0ab28a381c0a728b381c0a428bb81c0a028c381c09c28cb81c09928cb81c09528cb81c09228d381c08e28d381c08b28cb81c08828cb81c08528cb81c08228bb81c07f28b381c07d28ab81c07a28a381c078289381c076288b81c074287b81c072287381c070286381c06e285381c06d284381c06b283381c06a281b81c069280b81c06827f381c06627e381c06627cb81c06527b381c064279381c063277381c062275381c062273381c06126f98459c6116398458a61173b81c0dd632512861478b81c0d763251286147c381c0d063188dfee07030582a25118d208e07030582a251191212e07030984a35199521ce07028d4666389b81c0a4521a0e2ee0702954a6a38db81c0a6531b0e3ee07029d4e6e391381c071292b81c073294b81c076296381c079297b81c07c299381c07f29ab81c08229bb81c08429d381c08729eb81c08929fb81c08c2a1381c08e2a2b81c0902a3b81c0932a4b81c0962a5b81c0992a6b81c09b2a7381c09e2a7b81c0a12a8b81c0a42a9381c0a72a9b81c0aa2aa381c0ad2aa381c0af2aab81c0b22ab381c0b52ab381c0b82ab381c0bb2ab381c0be2abb81c0c02ab381c0c32ab381c0c62ab381c0c92aab81c0cc2aab81c0cf2aa381c0d22a9b81c0d62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨16,32,0,32,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28291 :=
  Segment.checked (readColumns 256 0x71b81c0dc6b9a0db06916c9ac5b66d16c1bc6591a699c4a6712669d0a710d71381c0de641dd2770a71b81c0dd612793c7a59f425c8e070371769d4e9f9683249241dcce0703696a835a1c1dcee0703655a894a2c19d2e07036142934a3419d4e07035ce8f0476381c0d63a4c05dce070350e93148a3e9f4e07034d295158ab81c0d23a54562ae070344e95158ab81c0cf3a5381c0ce2a5381c0cc2a4b81c0ca2a4381c0c82a4381c0c62a3b81c0c42a3381c0c22a2381c0c02a0b81c0be29fb81c0bc29e381c0bb29cb81c0ba29b381c0b9299b81c0b8298b81c0b7297381c0b6296381c0b6294b81c0b6293b81c0b6292381c0b6290b81c0b728fb81c0b828e381c0ba4da3ce32e0702ed468738ab81c0be53a0ce24e07030554954aa29147f587381c0c456251287b485381c0c756a4d2678482b81c0cb57249247547fb81c0cf571c8df2e0703496070379381c0d6599b8dcee0703716e6c35e1a85846816499c5a66616e1985c4e0701949cee0701909d6e0701909dee0701909e6e07018c9eee07018c9f4e07018c9fae070190a02e070190a08e070194a0ee070194a14e070198a1ae07019ca20e07019ca24e0701a0a2ae0701a8a2ee0701aca32e0701b0a36e0701b8a3ae0701c0a3ee0701c8a42e0701d0a44e0701d8a46e0701e4a4ae0701eca4ce0701f8a4ee070204a4ee070210a50e07021ca52e070228a54e070234a54e070244a54e070254a54e070260a56e070270a54e070280a54e070290a550582b81c0a9394c1208e0702b4e510482381c0b2393c0e06e0702dce4b0281381c0bc391c0602f078381c0c149040200f078381c0c848e446230783bc9d2e07033d6330984be5c8e07036122efe18abf0622f9186bcc612e818338c606e01803805fae017c3805e4e3100000000000000000000000000000000000000000072381c0d8273b81c0d1274b81c0cb276381c0c5277b81c0c027a381c0bb27e381c0b72863d9ece0702c8e24f97cb81c0ae38abe9f4e0702a4e30fc7e381c0a538cb81c0a128db81c09d28e381c09928eb81c09528eb81c09128f381c08e28f381c08a28f381c08728f381c08428eb81c08028eb81c07d28e381c07a28e381c07828db81c07528cb81c07228c381c07028b381c06e28ab81c06c289b81c06a288b81c069288381c067287381c065285b81c064284b81c062283b81c061282381c060281381c05f27fb81c05e27e381c05d27cb81c05c27b381c05c279b81c05b277b81c05b275b81c05a273381c05a2701685b05b16696c58c5b1609705d4e0703697c5d37ab81c0d55e178dfae0703417a8e4717d206e0703297c9048185212e07030582a150a090462587b81c0c160a89448341991628e07030984a351a11086558c381c0a45219ce3ae0702954a69390b81c0a6531ace48e07029d4e6d394381c0a8541bce56e0702a55272397b81c0ab559d4e64e0701e4a6ae0701f4a70e070204a76e070214a7ce070228a82e070238a88e070244a8ee070250a94e07025ca98e070268a9ee070274aa4e070280aa6e070290aaae07029caace0702a8ab0e0702b4ab2e0702c0ab4e0702c8ab6e0702d4ab8e0702e0ab8e0702ecabae0702f4abce070300abce070308abce070314abce070320abce070328abce070334abae07033cabae070348ab91e8f381c0d43adc763ae07035ceb51d8ebf9fce0703652b31c8e3f9fcef77b81c0db5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨16,32,0,32,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 28011 :=
  Segment.checked (readColumns 256 0x71381c0dd6a978dae5f19bc6db06129ec49b6622a149e4f0d6c190e8b0a69998a8f07671a0a952894419c4e070379926b5a5c15c6e07037186984c1b569b0572b81c0db5f25d2e705a7caa550573381c0da5c1d16a10574381c0d8591e12a30575381c0d756251287c5a9415d8e070355489349a096a70476b81c0d44b2392a70078ba1d0e07034d2a91a8d3f5fae0703452a91a8d381c0d03a9c6632e070338ea7198cb81c0cd3a9b81c0cb2a9381c0ca2a8b81c0c82a8381c0c72a7b81c0c52a7381c0c32a6b81c0c12a5b81c0c02a4381c0be2a2b81c0bd2a0b81c0bc29f381c0bb29db81c0ba29c381c0b929ab81c0b9299381c0b9298381c0b9296b81c0b9295381c0b9293b81c0b9292381c0ba291381c0bb28f381c0bd28db81c0be28c381c0c028a381c0c2288381c0c546228e18e07031d2e7f383b81c0cb4e1e8e02e070339427637db81c0d1529c8de6e070355546f374381c0db581b4d6a6a15e1a4586681659985a86616e1945c064173381c063275381c063277381c063278b81c06227ab81c06227c381c06227db81c06327fb81c063281381c064282b81c064284381c065285b81c066286b81c067288381c068289381c06928a381c06a28b381c06c28c381c06e28d381c07028e381c07228eb81c07428fb81c076290381c079290b81c07c291381c07e291381c081291b81c084292381c088292b81c08b292b81c08e292b81c092292b81c096292b81c09a292b81c09e292c0a04e070288e490281381c0a7391c0602e0702ace430080381c0b038fbfdfee0702d4e38fe7f381c0ba38c3f1f8ee77381c0c0488be1dce070318dd0e0703389c8e07035c800000000000000000000000000000000000000000000000000001cae07035c9d0e0703409d2e0703249d6e0703109dce0702f89e2e0702e49e8e0702d09f2e0702bca02e0702aca14f57ab81c0a6387bddeee070288e24f97cb81c09e38a381c09a28b381c09628bb81c09228c381c08e28cb81c08a28cb81c08728cb81c08428cb81c08028cb81c07d28c381c07a28c381c07728bb81c07428b381c07228ab81c06f289b81c06d289381c06b288381c069287b81c067286b81c066285b81c064284b81c063283b81c061282b81c060281381c05f280381c05e27eb81c05d27d381c05c27c381c05b27ab81c05b278b81c05a277381c05a275381c059273381c0592701645b6591689645905a1609685765b175b81c0da5b970dece070351685e37f381c0d05897ce0ae0703316261385b81c0c758a291462488381c0c15922d166448b381c0ba59a351a6648d381c0c2612cd66a4522190c6868fb81c0c361a954a88441e4f26a691b81c0a7539b4e4ee0702a1506f395b81c0a9549c8e5ce0702ad5675399381c0ad56a4d267949ab81c0af57a5d2e7e49c381c0b359a18e78e070240a7ee07025ca84e070268a8ae070270a90e070278a96e07027ca9ce070284aa2e070288aa8e070290aaee07029cab2e0702a4ab6e0702b0ab8e0702b8abce0702c0abee0702ccac0e0702d4ac4e0702e0ac6e0702e8ac6e0702f0ac8e0702fcacae070304acae070310acce070318acce070324acce07032cacce070334acce070340acd2391b81c0d23b2c8a44e070354ec9229140602e07035d2c9229140602f078381c0d95b1c864300803c1e0e874381c0db6) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨16,32,32,64,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27939 :=
  Segment.checked (readColumns 256 0x1cce0702fd7e9e4f1711ba5d16e9785c060172b81c061273381c063273b81c065273b81c067273381c069272b81c06b272b81c0c46229d4e6e473381c0d3681c4dd0e07035d8a74374b81c0d65f1dcdd6e070351707b376381c0d358a00ddce0703495285377b81c0d14f23cde2e07033ca592879381c0ce398c8de8e070334e67207ab81c0cc39ac71eef178badd6e07032d66d177e3b9dce07032926d0c84381c0c939b42e16e070320e6d0b85b81c0c739a381c0c6298381c0c5296381c0c4294b81c0c3293b81c0c3292b81c0c2291b81c0c2291381c0c1290381c0c128fb81c0c028f381c0c028e381c0c028d381c0c028cb81c0c128bb81c0c128a381c0c2289381c0c3287b81c0c5286b81c0c6284b81c0c8283381c0ca281381c0cd4da1cdfae070341428137bb81c0d3539f0de2e07035d5878373b81c0dc591d4d707215f1c058a6f1671b45ae6c16f1ac5c8e0701a89d0e0701a49d8e0701a49e0e0701a09e6e0701a09eee07019c9f4e07019c9fae0701a0a02e0701a0a08e0701a0a0ee0701a0a14e0701a4a1ae0701a8a20e0701a8a26e0701aca2ae0701b0a30e0701b4a36e0701bca3ae0701c0a3ee0701c8a44e0701cca48e0701d4a4ae0701dca4ee0701e8a50e0701f0a52e0701fca56e070208a58e070214a5ae070220a5ce07022ca5ce070238a5ee070248a5ee070258a60e070264a60e070274a60e070288a630884381c0a6398c2210e0702ace610884381c0af397c1e0ee0702d0e5d0783b81c0ba396c1a0cf379b81c0bf495c160af279381c0c6494c1208f2793b5dae974b81c0cd69443218f172381c0d74933dc64af6191bc0640e418f381c0dd28e381c0d928d381c0d728bb81c0d428ab81c0d2289b81c0d1288b81c0d0287381c0cf286381c0cf284b81c0ce283381c0cf281381c0cf27f381c0d127cb81c0d327a381c0d6275381c0dd200000000000000000000000000000000072381c0d9273b81c0d4274381c0cf274b81c0cb275381c0c6276381c0c1277381c0bd278b81c0b827ab81c0b427d381c0af280b81c0ab283b81c0a7285b81c0a3287381c09f288381c09b288b81c097289b81c09328a381c09028a381c08c28a381c08928a381c08628ab81c08328a381c07f28a381c07c28a381c07a289b81c077288b81c075288381c073287b81c071287381c06f286381c06d285b81c06b284b81c069283b81c068282b81c066281b81c065280b81c06327fb81c06227e381c06127d381c06027bb81c05f27a381c05e278b81c05e276b81c05d275381c05d272b81c05c2701705b05b16696c58c5b16096c5d4e0703697e5c37ab81c0d55f170dfce07033d7e8e4717520ae070321829048179216e07030180a050201005f588b81c0c06028140804018162ce07030582a150989236e070289446338fb81c0a351994e48e07028d4666394381c0a4521a0e56e0702954a6a397b81c0a7539b4e66e0701c0a6ce0701c8a72e0701d8a7ae0701e4a80e0701f0a86e0701fca8ce070208a92e070214a98e070220a9ee07022caa4e070234aa8e070240aaee070250ab2e07025cab4e07026cab8e070278abce070284abee070290ac0e07029cac4e0702a8ac6e0702b4ac8e0702c0acae0702ccacae0702d4acce0702e0acce0702ecacee0702f8acee070304acee070310acee07031cacee070328acce070334acce070340acae07034cacb2291381c0d63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨16,32,32,64,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27778 :=
  Segment.checked (readColumns 256 0x1cce0702f57a9a4d1511b85516e1585c057172381c058273381c05a273381c05c273381c05d273381c05f272b81c0a150988dcce07030582a2511911cee070345a2c26128d466659a495d2e07036db6d86c3558c6969c4b65b2275b81c0d45f9b16772176381c0d35c1bd27b2077381c0d1591cd27d2078381c0d0561dd2812078b81c0ce529f52811f79b81c0cd4e2112831e7ab81c0cc3a1475ece070328e851b7c381c0c93a1465f8ee77381c0c84a144e06f178b81c0c74a0c4220e070314e811088381c0c439fc3e1ee07030ce7ae070308a70e070304a68e070300a60e070300a5ae0702fca54e0702fca50e0702fca4ce0702f8a4ae0702f8a46e0702f8a42e0702f8a40e0702f8a3ce0702fca38e0702fca34e070300a2ee070304a2ae070308a24e07030ca1ee070314a18e07031ca10e070324a08e07032c9fee0703389f2e0703493083379381c0d6509f0dd0e07036d52773581d056e7115f1bc58c6e1679b05ac6b16e9a85c4e0701a49cce0701a09d4e07019c9dce07019c9e2e0701989eae0701989f0e0701989f8e0701989fee07019ca04e07019ca0ae07019ca10e0701a0a16e0701a4a1ce0701a4a20e0701a8a26e0701aca2ce0701b4a30e0701b8a36e0701bca3ae0701c4a3ee0701cca40e0701d4a44e0701dca46e0701e8a48e0701f0a4ce0701fca4ee070208a50e070214a52e070224a52e070230a54e07023ca54e07024ca54e07025ca56e07026ca56e070280a570582b81c0a43954160ae0702a4e550582b81c0ad39441208e0702cce4d0381b81c0b839240a04f178b81c0be491466331188c0602f078381c0c568fc2a14f575381c0cc48ebf5c8e070358e370018cbf862cfa189bc8622e6187b8061ae070374a16e07036ca10e070368a0ce070364a06e070364a00e0703649f8e0703689f0e07036c9e2e010000000000000000000000000000000000000072b81c0d8273b81c0d3274b81c0ce275381c0c9275b81c0c4276381c0bf276b81c0ba277b81c0b5279381c0b127ab81c0ac27cb81c0a827f381c0a4281b81c09f283b81c09b285381c097286381c094287381c090287b81c08c287b81c089288381c085288381c082288381c07f288381c07c287b81c079287b81c076287381c074286b81c072286381c06f285381c06d284b81c06c284381c06a283381c068282381c066281b81c065280b81c06327fb81c06227eb81c06127d381c06027c381c05f27ab81c05e279381c05d277b81c05d276381c05c274b81c05b272b81c05b27016c5b45a1689685905a1609685785a175b81c0da5c16cdece0703516a5c37fb81c0d05a170e0ce07032d68894497921ae0703156a8a4517d224e0702f56e8c46185230e07030582b158a85428241189a3ae07030582a25120d0664591381c0a351998e4ce0702914886431dcee67595381c0a5529a8e5ce0702994c6c399381c0a7539b8e6ce0702a5527139cb81c0ab559d4e7ae0702b55a793a0381c07e2a1b81c0822a3b81c0872a5381c08a2a6b81c08e2a8381c0902a9b81c0932ab381c0952acb81c0972ae381c09a2af381c09d2b0381c0a02b1381c0a22b1b81c0a52b2b81c0a82b3381c0aa2b4381c0ad2b4b81c0b02b5381c0b22b5b81c0b52b6381c0b72b6b81c0ba2b6b81c0bd2b7381c0bf2b7381c0c22b7381c0c52b7381c0c82b7381c0ca2b7381c0cd2b7381c0d02b6c9a4ce07034cedb2693381c0d63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨16,32,64,96,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26448 :=
  Segment.checked (readColumns 256 0x74381c063270365b2d168b0582a2511915bc65171b81c067274381c068275b81c06a276b81c06c277b81c06e278381c070278381c072278b81c075278381c077278381c07a277b81c07e276b81c081276381c085275381c0b55aa28dd2e0702e1708f374b81c0cf59a60dd4e0703509d4e0703549d6e0703509d8e0703509d8e07034c9dae07034c9dce0703489dce0703489dee0703449dee0703449dee0703449dee0703449e0e874381c0d0378b81c0d0279b81c0d027ab81c0d027c381c0d027d381c0d027e381c0d027eb81c0d027f381c0cf27fb81c0cf27fb81c0cf27fb81c0cf27f381c0d027eb81c0d027e381c0d127d381c0d227c381c0d327ab81c0d5279381c0d7277b81c0d9275381c0db272381c0de54234d608715ba0c57a801629f85a87c1701e85cae0701e09d2e0701dc9dae0701d89e0e0701d49e8e0701d09eee0701cc9f6e0701cc9fce0701cca02e0701cca0ae0701cca10e0701cca16e0701cca1ce0701d0a22e0701d0a28e0701d4a2ee0701d8a34e0701dca38e0701e0a3ee0701e4a44e0701e8a48e0701f0a4ce0701f4a50e0701fca54e070204a58e070210a5ce070218a60e070220a62e07022ca66e070234a68e070240a6ce07024ca6ee070258a70e070264a70e070274a72e070284a74e070294a74e0702a4a76e0702b4a770d86b81c0b239dc361ae0702dce770d86b81c0bc39d4361ae070308e750d86bd9ece0703212730c863d9ece07033d26eea72381c0d839b3b466af0199ba0664e070368a60e070354a5ce070344a5ae070338a56e07032ca52e070320a50e070318a4ce070310a48e070308a46e070300a42e0702f8a3ee0702f4a3ae0702f0a36e0702eca32e0702e8a2ee0702e4a2ae0702e4a26e0702e4a20e0702e4a1ce0702e4a16e0702e4a10e0702e8a08e0702eca00e0702f49f8e0702fc9eee07030c9e2e07031c9d4e07033880000000000000000000001c4e0703789c8e0703709c8e0703709cae0703689cae0703609cce0703509cce07033c9cee07032c9d2e0703189d8e0703089dee0702f49e8e0702e49f2e0702d49fce0702c4a06e0702b4a0ce0702a4a10e070294a14e070284a16e070274a18e070268a1ae070258a1ce07024ca1ce07023ca1ee070230a1ee070224a1ce070218a1ae07020ca1ae070204a18e0701fca16e0701f4a14e0701e8a12e0701e0a0ee0701d8a0ce0701d0a0ae0701cca06e0701c4a02e0701bc9fee0701b89fae0701b49f6e0701b09f0e0701a89ece0701a49e6e0701a09e0e07019c9d8e07019c9d2e0701989c8e0701949b86516619058c641621905cee0703758a954a9911e0e07035d8a954a9911f0e0703458a954a9911fce070345a2c160a89448341991a08e07030984a351995212e07030984a35199521ce07028d4666389b81c0a45219ce30e070291486838eb81c0a5529a4e42e0702994c6b392b81c06e294381c070296381c073297b81c075299381c07829ab81c07a29c381c07d29db81c07f29f381c0812a0b81c0832a2381c0862a3381c0882a4b81c08a2a5b81c08c2a7381c08f2a8381c0912a8b81c0942a9b81c0972aab81c09a2ab381c09c2abb81c09f2acb81c0a22ad381c0a52adb81c0a82ae381c0ab2aeb81c0ae2aeb81c0b12af381c0b42af381c0b72afb81c0ba2afb81c0bd2afb81c0c02afb81c0c42afb81c0c72af381c0cb2af381c0cf2aeb81c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨16,32,96,128,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26691 :=
  Segment.checked (readColumns 256 0x75381c05b271381c0d86c341a0bf5fa793c5c66f1745c6e0701789d4e07017c9dce0701809e2e0701889e8e07018c9ece0701949f0e07019c9f2e0701a49f4e0701ac9f6e0701b89f6e0701c09f6e0701cc9f4e0701d49f4e0701e09f2e0701f09eee0701fc9ece07020c9e8e0702209e4e0702349e0e07024c9dee0702749dce0702e89dae0703189dce0703309dee0703409dee0703449dee0703449dee0703449e0e0703449e0e0703449e0e0703409e0e0703409dee0703409dee0703409dee0703449dee0703449dee773b81c0d1377b81c0d1278381c0d2278b81c0d2279381c0d2279381c0d3279381c0d4279381c0d4278b81c0d5277b81c0d6277381c0d8275b81c0d9274381c0db271b81c0de200058a505788e165a285b486171381c084273381c081275381c07f276b81c07e278b81c07c27a381c07c27c381c07b27db81c07a27f381c07a281381c07a282b81c079284381c07a285b81c07a287381c07a288b81c07a28a381c07b28bb81c07c28d381c07d28eb81c07e290381c07f291381c081292381c083293381c084294381c086295381c088296381c08b297381c08d298381c08f299381c092299b81c09529ab81c09829b381c09b29bb81c09e29cb81c0a129d381c0a529db81c0a929e381c0ad29ec3a1ce0702c4e7d0f87b81c0b639f43e1ee0702ece7d0f87b81c0c039ec3a1cf77bb81c0c749ec3a1cf77bb81c0ce49e3a5cae070360e76ec19d3bc672e419c381c0d929b381c0d329ab81c0cf29a381c0cb299381c0c8298b81c0c5298381c0c2297b81c0bf296b81c0bd296381c0bb295b81c0b9294b81c0b7294381c0b5293381c0b3292b81c0b2291b81c0b1290b81c0b028fb81c0af28eb81c0ae28db81c0ad28cb81c0ac28bb81c0ac28a381c0ac288b81c0ac287381c0ac285b81c0ae283b81c0af282381c0b1280381c0b327e381c0b527cb81c0b827a381c0bb278381c0bf275b81c0c4272b81c0cb200000000000000071381c0de272381c0dc272381c0dc272b81c0db272b81c0db272b81c0db272b81c0db272b81c0db272b81c0db272b81c0dc272381c0dc272381c0d2271b81c0c9273381c0c3274b81c0bd276b81c0b8278b81c0b327ab81c0ae27bb81c0aa27cb81c0a627db81c0a227eb81c09e27f381c09a280381c096280381c093280b81c08f280b81c08d280b81c08a280b81c088280381c085280381c083280381c08127fb81c07f27f381c07d27eb81c07b27e381c07927db81c07727cb81c07627bb81c07427b381c07327a381c072278b81c070277b81c06f276381c06e274b81c06d273381c06c2701ac5ac6a1649a8588691609a45cee07037584964b1a51dee07036184964b1a51ece07034d846937e381c0cb619a4e04e07030d86a5529a520ee07030d86a5529a5218e0702954a69388b81c0a5529a8e2ce0702994c6b38db81c0a6531b0e3ee07029d4e6e391b81c06f293b81c071295b81c073297b81c075299b81c07729bb81c07929d381c07a29f381c07c2a0b81c07e2a1b81c0802a3381c0822a4b81c0842a6381c0862a7381c0882a8b81c08a2a9b81c08d2aab81c08f2abb81c0922ac381c0942ad381c0972ae381c09a2aeb81c09c2af381c09f2b0381c0a22b0b81c0a52b1381c0a82b1b81c0ab2b2381c0ae2b2381c0b22b2b81c0b52b2b81c0b82b3381c0bc2b3381c0bf2b3381c0c32b3381c0c72b3381c0cc2b2b81c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨16,32,64,96,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28116 :=
  Segment.checked (readColumns 256 0x74381c09a4d14cdc0dc6e361b0cf67af57a9a4d1519ba55171381c056273b81c057275b81c059276b81c05a277381c05c277b81c05e278381c060278381c062278381c064277b81c066277381c069277381c06b276b81c06e276b81c0a9549c4ddce0702a95474378381c0ac561e0de2e07031d8eae571f11e4e070355aac959a051e8e070355aad068329508757ab81c0ca27bb81c0c927c381c0c827cb81c0c727d381c0c627db81c0c527db81c0c527e3d5eaee77381c0c447f3bddee070310e00f078381c0c4381381c0c3282b81c0c3283b81c0c3284b81c0c3285381c0c3285b81c0c3286381c0c4286381c0c4286381c0c4285b81c0c5285b81c0c6284b81c0c6284381c0c7283381c0c9282381c0ca280b81c0cc27f381c0ce27d381c0d127ab81c0d3277b81c0d7273381c0dc53218d5e8015c1f057c7a1631e059e7616b9d05bc73171b81c071273b81c070275b81c06f277381c06e279381c06e27ab81c06d27cb81c06d27e381c06d27fb81c06d281b81c06d283381c06d284b81c06d286381c06e287b81c06f289381c06f28a381c07028bb81c07128d381c07228eb81c07428fb81c075290b81c077291b81c079292b81c07b293b81c07d294b81c07f295381c082296381c084296b81c087297b81c08a298381c08d298b81c090299381c094299b81c09829a381c09c29a381c0a029ab81c0a429ac2a14e0702a4e6b0a85381c0ad39ac2a14e0702cce690a85381c0b8399c2612e0702f8e650984bd1e8e0703152631c8e42210f47a3a9d4e070331a610f87bb9c8e07035925f1188bcca5cf31963b0656e0194b81c0d9294381c0d5293381c0d2292381c0cf291b81c0cd290b81c0ca28fb81c0c828eb81c0c728e381c0c528d381c0c428c381c0c328ab81c0c2289b81c0c1288b81c0c1287381c0c1285b81c0c1284b81c0c1283381c0c2281381c0c327fb81c0c427db81c0c627b381c0c8278381c0cc274381c0d22000000000000000000000000072381c0dc273381c0dd6eb64dd0e070371b8d7374381c0d3274b81c0d0274b81c0cb275381c0c7275381c0c2275381c0bd275b81c0b8276b81c0b4278381c0af27a381c0ab27c381c0a727eb81c0a3280381c09f281b81c09b282b81c097283381c094283b81c090284381c08d284b81c089284b81c086285381c083284b81c080284b81c07d284381c07b284381c079283b81c077283381c074282b81c073282381c071281b81c06f280b81c06d280381c06b27f381c06a27e381c06927d381c06727c381c06627b381c06527a381c064278b81c063277381c062275b81c061273b81c060271b81c06026f17c5aa5f16617858a5e1601785d4e0703697a5e37ab81c0d55e17cdfae0703417a8e4717d208e07032580904817d214e07030180a0502010060588381c0c160a8542814098562ce07030582a150a05026158db81c0a150988e42e0702894463392b81c0a251190e54e07028d4666397381c0a4521a0e64e0702954a6a39b381c06c29cb81c06f29eb81c0712a0381c0742a1b81c0772a3381c07a2a5381c07c2a6b81c07f2a8381c0812a9381c0842aab81c0862ac381c0892adb81c08c2aeb81c08f2afb81c0922b0381c0952b1381c0982b2381c09b2b2b81c09e2b3b81c0a12b4381c0a42b4b81c0a72b5381c0aa2b5b81c0ad2b6381c0b12b6b81c0b42b6b81c0b72b7381c0ba2b7381c0bd2b7381c0c02b7381c0c42b7381c0c72b7381c0cb2b7381c0cf2b6b81c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨16,32,96,128,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28353 :=
  Segment.checked (readColumns 256 0x75381c04c271381c0d76bb399cbc5e25d2e4d66f1385c6e0701389d2e07013c9dce0701449e2e0701489e6e07014c9ece0701549eee07015c9f0e0701609f2e0701689f4e0701709f4e07017c9f4e0701849f2e07018c9f2e0701989f0e0701a09eee0701ac9ece0701b89eae0701c49eae0701d49eae0701e49ece0701f49eee0702049f0e0702d1688737cb81c0b75ba38df6e0702e49f6e070341a0c037e381c0d168b08df8e070349a4cb65b111f8e0703109f8e0703109f8e0703109f8e0703109f6e0703109f8f57abb9dce0703111f8ee77381c0c537ebb9dce070314dfaee77381c0c537f381c0c627fb81c0c627fb81c0c727fb81c0c827f381c0c927f381c0ca27eb81c0cb27db81c0cd27cb81c0cf27b381c0d1279381c0d4277381c0d7273381c0dc2050a6455c8e15ba24580851652085a47f16c9f45bc7b171b81c079273b81c077275b81c076277b81c075279381c07427b381c07427cb81c07327e381c073280381c073281b81c073283381c073284b81c073286381c074287b81c074289381c07528ab81c07628c381c07728d381c07828eb81c07a28fb81c07c290b81c07e291b81c080292b81c082293b81c084294b81c087295b81c089296381c08c297381c08f297b81c092298b81c095299381c098299b81c09c29a381c09f29b381c0a329bc2e16e0702a0e6f0b85b81c0ac39c43218e0702c4e710c86381c0b739bc2e16e0702f4e6f2c96486430b85bd5eae070311a6d209042e16f57aba9d4e07032da6b1188bb5c8e07035926b1389bc8a68f2199ba8662e070374a60e07035ca5ee07034ca5ce07033ca58e070330a56e070324a54e070318a50e070310a4ee070304a4ce0702fca48e0702f8a44e0702f0a42e0702e8a3ee0702e4a3ae0702e0a36e0702dca32e0702d8a2ee0702d4a2ae0702d0a26e0702d0a22e0702d0a1ce0702d0a16e0702d0a10e0702d0a0ae0702d4a02e0702dc9fae0702e49f2e0702ec9eae0702f89e0e0703049d4e0703189c6e0703348000000000000000001cae271381c0dc373b8dc6e070368dcee0703649d0e0703609d0e07035c9d2e07035c9d2e07035c9d2e0703609d2e0703609d0e070371b8da6d3611d0e07036db6d56ab291cee0703009cce0702e89cae0702d09cee0702bc9d6e0702ac9dce0702989e2e0702889e8e0702789ece0702689eee0702589f2e07024c9f4e07023c9f6e0702309f8e0702209f8e0702149f8e07020c9f8e0702049f8e0701fc9f8e0701f09f6e0701e89f6e0701e09f4e0701d89f2e0701d49f0e0701cc9eee0701c49ece0701c09e8e0701b89e4e0701b49e2e0701b09dee0701a89d8e0701a49d4e0701a09cee07019c9c8e0701989c06616d1945a4641649905866315f18c5d4e07036d766337a381c0d65c98cdf8e070345748f4798d204e07032d769048191212e07030d7ebd5eae974b45a2a552924919221ce07030582a25120d066458a381c0c26128d466548cb81c0a351a1108753a99563ce07028d4666391b81c0a45219ce50e0702914868396381c0a5529a4e62e0702994c6b39ab81c06d29cb81c06f29eb81c0712a0b81c0732a2b81c0752a4b81c0772a6381c0792a7b81c07c2a9381c07e2aab81c0802ac381c0822ad381c0842aeb81c0872afb81c08a2b0b81c08d2b1b81c0902b2b81c0922b3b81c0952b4b81c0982b5381c09b2b6381c09e2b6b81c0a12b7381c0a42b8381c0a82b8b81c0ab2b8b81c0ae2b9381c0b12b9b81c0b52b9b81c0b82ba381c0bc2ba381c0bf2ba381c0c32ba381c0c72ba381c0cc2ba381c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨16,32,64,96,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27651 :=
  Segment.checked (readColumns 256 0x1d0e0702ed76964b1311c0de6f371b8d76bb399cbb5da592c4c76e9345c4e0701389cee07013c9d4e0701449d8e0701489dce0701509dee0701549dee07015c9dee0701649dee07016c9dce0701749dce0701809dce0701889dce0701949dee0702914868378381c0a6531acde4e07029d4e6e37a381c0c562aa5527247ab81c0d26930d6a7647bb81c0d369b19567b47c381c0d369b359ac650a095f4e07034da6cc6632592c557db81c0c527e381c0c427eb81c0c327fbedf6f77bbbddee070309600f87c3c1e0e070305204f178b81c0c13823c9e4e070300e0cf379b81c0c0384b81c0c0285b81c0c0286b81c0bf287381c0c0287b81c0c0288381c0c0288381c0c0288381c0c1288381c0c1287b81c0c2287381c0c3286b81c0c4285b81c0c5284b81c0c6283381c0c8281b81c0ca280381c0cc27e381c0cf27bb81c0d2278b81c0d6273b81c0db25221455e7f15a9f057a791629d859c7416a9cc5b6711701c05cae0701b89d0e0701b49d8e0701b49e0e0701b09e6e0701b09eee0701ac9f4e0701ac9fae0701aca02e0701aca08e0701b0a0ee0701b0a14e0701b4a1ae0701b4a1ee0701b8a24e0701bca2ae0701c0a30e0701c4a34e0701cca38e0701d4a3ce0701dca40e0701e4a44e0701eca48e0701f4a4ae0701fca4ee070208a52e070214a54e07021ca56e070228a58e070238a5ae070244a5ce070254a5ce070264a5ee070278a5f0783b81c0a2397c1e0ee07029ce5f0783b81c0ac39741e0ee0702c4e5b0683381c0b739648a45198cc1a0cf379b81c0bd69545e2f0582bc9e4e07030d6530c863c1d8e07032d24f0e873d9c8e07035924cfa192be4646f3190b9c63ee018f381c0da28e381c0d728d381c0d428cb81c0d228bb81c0d028ab81c0ce289b81c0cd288b81c0cc287b81c0cb286b81c0ca285381c0ca284381c0ca282b81c0ca281381c0cb27f381c0cc27d381c0ce27b381c0d0278381c0d3273b81c0da20000000000000000000000000000072b81c0db273b81c0dc6e35cdd2e070369b4d4374b81c0d1275381c0cd275b81c0c8275b81c0c3275b81c0be275b81c0b9275381c0b4276381c0b0277381c0ab278b81c0a727a381c0a327c381c09f27e381c09b27fb81c097280b81c093281381c090281b81c08c282381c089282381c086282b81c082282b81c07f282b81c07c282381c07a282381c077281b81c075281381c073281381c071280b81c06f27fb81c06e27f381c06c27eb81c06a27db81c06927cb81c06727c381c06627b381c065279b81c064278b81c063277b81c062276381c061274b81c060273381c060271381c05f26e9785ae5e16797858c5d1601745745d175b81c0da5b178dece070351665e37f381c0d05917ce0ae07032d64894497d218e070319688a45181224e0702f96e8c46185230e07030582a150a09046258f381c0c160a8944834198d646e0702894464394381c0a351994e5ae0702914867398b81c0a5529a4e6ae0702994c6b39cb81c0a7539b8e78e0701c4a80e0701d0a86e0701dca8ee0701eca94e0701f8a9ae070204aa2e070210aa8e07021caaee070224ab4e07022cabae070238abee070244ac4e070250ac8e07025cacce070264ad0e070270ad2e07027cad6e070288adae070290adce07029cadee0702a8ae0e0702b4ae2e0702bcae4e0702c8ae6e0702d4ae8e0702e0ae8e0702ecaeae0702f8aeae070304aeae070310aeae070320aeae07032caeae07033caeb2a95381c0d33) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨16,32,96,128,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27845 :=
  Segment.checked (readColumns 256 0x1d4e07024d2645371381c0dc6e35daecd66ae9749349919dba46171b81c047274b81c048276b81c049278381c04b279b81c04c27ab81c04d27b381c04f27bb81c05127c381c05327c381c05527c381c05727c381c05927c381c05b27bb81c05e27bb81c06027b381c06327b381c06627b381c06927b381c06d27bb81c07027cb81c07427d381c0ac561e0df8e0702bd5e7d37eb81c0b259210dfce0702ad4c9137fb81c0cd66ae4e00e0703399cbc380381c0cf67af8e00e070341a0c8642fd200e070341a0c864301200e070341a0c86431188c05803e1f0f078381c0d06832190c462301e00f87c3c1e0e070305200f078381c0c1380bc1e0e070304e04f178b81c0c13813c5e2e070308e06e070308a06e07030ca06e070310a06e070314a04e070318a02e07031ca00e0703249fce07032c9f6e0703349f0e07033c9e8e0703489dee0703589cee07036c8001548e15aa2057e83163a0059e7d16b1ec5b8791701dc5cae0701d49d2e0701d09d8e0701cc9e0e0701c89e8e0701c89eee0701c49f4e0701c49fce0701c4a02e0701c4a08e0701c4a0ee0701c8a14e0701c8a1ae0701cca20e0701d0a26e0701d4a2ae0701d8a30e0701e0a34e0701e4a38e0701eca3ce0701f4a40e0701fca44e070208a48e070210a4ce07021ca4ee070224a52e070230a54e07023ca58e070248a5ae070258a5ce070268a5ee070274a610884381c0a1398c2210e070298e630884381c0aa398c2210e0702c0e630884381c0b539842210f47a381c0bc497c6e370783bcde6e07030965d1a8d41e0ef379bb9dce974b81c0cb796c4220f372381c0d6496be0656f71953c0652e3193b81c0db293381c0d7292b81c0d3292381c0d0291381c0cd290b81c0cb290381c0c928f381c0c728eb81c0c528db81c0c328d381c0c228c381c0c128b381c0c028a381c0bf289381c0be288381c0bd287381c0bd285b81c0bd284b81c0bd283381c0bd281b81c0bd280381c0be27eb81c0bf27cb81c0c127a381c0c4277381c0c8273b81c0ce200000000000000000000007338dc6e07036cdd0e472381c0d9374b99cce472381c0d8474b81c0d7275381c0d6275381c0d6275381c0d6275381c0db6db64dd4e07036db6d96cb591d2e070371b8da6d35daece574381c0d96cb45a2c1474381c0b9273b81c0b4272b81c0ae273381c0aa274b81c0a5276381c0a1277b81c09d278b81c099279b81c09527a381c09227ab81c08e27b381c08b27bb81c08827c381c08427c381c08227c381c07f27c381c07d27c381c07b27bb81c07927bb81c07727b381c07527ab81c07327a381c072279b81c070279381c06e278b81c06d277b81c06c276b81c06b275b81c069274b81c068273b81c067272381c0662701985bc6516c9905a46416598c5866315e98857062175b81c0da5a188deae070355606337eb81c0d05718ce08e0703315c64385381c0c757a291464488381c0c258a2d166548b381c0b95aa391c6648db81c0c2612cd66a351a150a66690b81c0a4522190c773b99d64ce0702914868395381c0a5529a4e5ee0702954a6a39a381c0a6531b0e70e07029d4e6e39eb81c0702a0b81c0732a2b81c0752a4b81c0782a6381c07b2a8381c07d2a9b81c0802ab381c0822acb81c0842ae381c0862afb81c0882b1381c08b2b2381c08e2b3381c0902b4381c0932b5b81c0962b6381c0982b7381c09b2b8381c09e2b9381c0a12b9b81c0a32ba381c0a62bb381c0a92bbb81c0ac2bc381c0af2bcb81c0b22bcb81c0b62bd381c0b92bd381c0bc2bdb81c0c02bdb81c0c42bdb81c0c82bdb81c0cc2bdb81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨16,32,0,128,32768,73728⟩ := (cutB 64 (cutF 53248 (cutB 32 b0_ok b1_ok) (cutB 32 (cutF 63488 b2_ok b3_ok) (cutF 63488 b4_ok b5_ok))) (cutF 53248 (cutB 96 b6_ok b7_ok) (cutF 63488 (cutB 96 b8_ok b9_ok) (cutB 96 b10_ok b11_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
