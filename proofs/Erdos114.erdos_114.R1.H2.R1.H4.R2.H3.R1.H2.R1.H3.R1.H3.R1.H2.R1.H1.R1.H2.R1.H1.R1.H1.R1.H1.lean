import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def b0 : Box := ⟨64,80,0,32,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26222 :=
  Segment.checked (readColumns 256 0x1ece0701b49e6e0701b89e0e07029d4e6e376b81c0a8541bcdd2e07031188a8541c11cae070369b4d369b158aa9549c59b27316c1d05b876171b81c078272b81c07a272b81c07c272b81c07f272381c081271b81c0852702205c4e0703799a8d371b81c0dd61248dc8e0703716e9a372381c0db272b81c0db273381c0da273b81c0d9274381c0d8274b81c0d8274b81c0d7275381c0d6275b81c0d6277b81c0d527bb81c0d4285381c0d428bb81c0d328cb81c0d128c381c0d028c381c0ce28c381c0cc28bb81c0cb28bb81c0c928b381c0c828b381c0c728ab81c0c628a381c0c6289b81c0c5289381c0c5288b81c0c5287b81c0c5286b81c0c6285b81c0c7284b81c0c8283b81c0c9282381c0cb280b81c0cd5025cdfce07033d4e8f37d381c0d25626d369349a295ece0703555e9b4da191e2e070361629a4d2091d6e07036d667f3713816c7c25d1e857e781629dc5a4751701d05cae0701cc9d2e0701c89dce0701c89e2e0701c89eae0701c49f0e0701c49f8e0701c49fee0701c4a04e0701c4a0ce0701c8a12e0701c8a18e0701c8a1ee0701cca24e0701d0a28e0701d0a2ee0701d4a34e0701d8a3ae0701dca3ee0701e4a44e0701e8a48e0701eca4ce0701f4a50e0701fca52e070204a56e07020ca58e070218a5ae070220a5ce07022ca5ee070238a60e070244a62e070250a64e07025ca66e07026ca66e070278a68e070288a68e070294a68e0702a4a68e0702b4a6ae0702c8a6ae0702d8a690a85381c0bb39a42a14e070300e670984b81c0c539942612f47a381c0cb498c2210f47a381c0d2497ba1c6e07036ce5aec195bb86530482380a4ee070364a4ae070354a44e070344a40e070338a3ce070330a38e070328a34e070320a30e07031ca2ae070314a26e070310a22e070310a1ce07030ca16e07030ca10e07030ca0ae070310a02e0703149fae07031c9f0e0703249e4e0703349d4e07034c8000000000000000000000000000001c6e07036c9c8e07035c9cce07034c9cee07033c9d2e0703289d8e0703189dee0703089e6e0702f49f0e0702e4a02e0702d4a18f67b381c0b1388be1f0e0702b4e28e0702a4a2ce070294a30e070284a34e070274a36e070264a38e070254a38e070244a3ae070238a3ae070228a3ae07021ca3ae07020ca38e070200a36e0701f4a34e0701e8a32e0701e0a30e0701d8a2ce0701cca2ae0701c4a26e0701bca22e0701b4a20e0701b0a1ce0701a8a18e0701a4a14e07019ca0ee070198a0ae070194a04e070190a00e07018c9fae0701889f4e0701849eee0701809e6e07017c9dee07017c9d6e0701789cce0701789be5e1671745925d1641745d4e07036d9093499791e4e0703559093499791f2e070341a0c86430180a05017d9fee07030180a05018120ae07030582a150985214e0702854262387381c0a251190e26e07028d466638bb81c0a45219ce34e0702954a6a38f381c06c291381c06f292b81c071294381c074295b81c077297381c07a298b81c07d299b81c07f29b381c08229cb81c08529db81c08729f381c08a2a0381c08c2a1b81c08f2a2b81c0912a3b81c0952a4b81c0982a5381c09b2a6381c09e2a6b81c0a12a7381c0a42a7b81c0a72a8381c0aa2a8b81c0ac2a9381c0af2a9381c0b22a9b81c0b52a9b81c0b82aa381c0bb2aa381c0be2aa381c0c12aa381c0c42a9b81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨64,80,32,64,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26485 :=
  Segment.checked (readColumns 256 0x7e381c06327cb81c06327ab81c064278b81c0a251190dd8e07028d4665373b81c0d168b0984a3519955b66616d2854267271381c069273b81c06a275381c06c276381c06d276b81c06f277381c071277b81c074277b81c076277381c079276b81c07b276381c07e275b81c082274b81c085273b81c08a273b81c0b85c23cdcee0703517e95374381c0d7274b81c0d6275381c0d6275381c0d5275b81c0d5276381c0d4276381c0d4276b81c0d3277381c0d2277381c0d2277381c0d2277badd6e773b81c0d1478b81c0d127a381c0d127bb81c0d127d381c0d127eb81c0d127fb81c0d0280381c0d0280b81c0d0281381c0cf281381c0cf280b81c0cf280b81c0cf280381c0d027fb81c0d027eb81c0d127db81c0d227cb81c0d327b381c0d5279381c0d7277381c0d9274b81c0db2713814e91257a2856c8615e20c58a8116a1fc5c07d172b81c07c274b81c07b276b81c07a278381c07927a381c07827bb81c07827db81c07727f381c077280b81c077282381c077284381c077285b81c077287381c078288b81c07828a381c07928b381c07928cb81c07a28e381c07b28fb81c07c290b81c07d291b81c07f293381c081293b81c083294b81c085295b81c087296b81c089297b81c08b298381c08d299381c090299b81c09229a381c09529ab81c09929b381c09c29bb81c0a029c381c0a329c381c0a729cb81c0ab29cb81c0b029cb81c0b429d4361ae0702e4e730c86381c0be39cc3218e07030ce710c863d9ece0703252710c863d9ece07034526ce771b81c0db39aba8668ec199381c0dd298381c0d7297b81c0d2296b81c0ce295b81c0cb295381c0c8294381c0c5293381c0c3292b81c0c1291b81c0bf290b81c0bd28fb81c0bb28eb81c0ba28db81c0b928cb81c0b828bb81c0b728ab81c0b7289381c0b6287b81c0b6286381c0b7284b81c0b7283381c0b8281b81c0b927fb81c0bb27d381c0bd27ab81c0c0278381c0c4274b81c0ca26e36040000000000000000000001c6e0703749c8e0703709cae0703689cce0703609cce0703549cee0703449cee0703349d0e0703249d4e0703109d8e0703009e0e0702ec9e6e0702dc9f0e0702c89fae0702b8a06e0702a8a0ee070294a14e070284a1ae070274a1ee070264a20e070254a22e070248a24e070238a24e070228a24e07021ca24e07020ca22e070204a20e0701f8a1ee0701f0a1ee0701e4a1ce0701dca18e0701d4a16e0701cca14e0701c4a10e0701c0a0ee0701b8a0ae0701b4a06e0701aca02e0701a89fee0701a09f8e07019c9f4e0701989eee0701949e8e0701909e2e07018c9dae07018c9d2e0701889cae0701849ba61166980590601631805d2e0703718e944a1811e4e0703598e944a1811f2e07033590c562b0984bc5e2bd5e954a9861fee07030582a15098520ae07030582a150989214e0702854262387b81c0a25118ce28e070289446438c381c0a351994e3ae0702914867390b81c069292381c06c294381c06e295b81c070297381c073298b81c07529a381c07829bb81c07a29d381c07d29eb81c07f2a0381c0812a1381c0842a2b81c0862a3b81c0882a5381c08a2a6381c08d2a7381c0902a8381c0932a8b81c0962a9b81c0992aa381c09c2aab81c09e2abb81c0a12ac381c0a42acb81c0a72ad381c0aa2adb81c0ad2adb81c0b02ae381c0b32ae381c0b62aeb81c0ba2aeb81c0bd2aeb81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨64,80,0,32,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28349 :=
  Segment.checked (readColumns 256 0x7b381c09e4f170de6e0702793c5c378381c09f4f974ddae070301809f4f9751d2e070341a0c06027d3e5e572b81c0db6b17cdae6016b9845b862171381c064272381c065272b81c067272b81c069272381c06b271381c06d271381c070271b81c0dc6a1c8dcae0703699675373381c0d9621e4e5d1b74381c0d85f1f12671774b81c0d65ba0526d1575b81c0d5582192711376381c0d453a352751277381c0d239e441e0e070344e7b0d78b81c0d039ec21e8ef77ba9d4e07033d67d0f87bddeeeb75b81c0ce59f43e1ee070330e7ce07032ca7ce070328a7ae070324a76e070320a70e07031ca6ae070318a64e070314a5ee070310a58e070310a54e07030ca50e070308a4ce070308a48e070304a44e070304a3ee070304a3ae070304a36e070308a32e070308a2ce07030ca26e070310a22e070314a1ae07031ca14e070324a0ce07032ca04e0703349fae0703413e8737bb81c0d352a08de0e07035d567d371b81c0de589e8d6e7715f1d458a741671c85ae7116f1c05c6e0701bc9cee0701b89d6e0701b89dee0701b49e6e0701b49ece0701b49f4e0701b49fae0701b4a00e0701b4a06e0701b4a0ce0701b8a12e0701b8a18e0701bca1ee0701bca24e0701c0a28e0701c4a2ee0701c8a34e0701cca38e0701d4a3ce0701d8a40e0701e0a44e0701e8a48e0701f0a4ae0701f8a4ce070204a50e07020ca52e070218a54e070224a56e070230a56e07023ca58e070248a5ae070258a5ce070264a5ce070274a5ce070284a5ee070294a5ee0702a4a5ee0702b4a5f0783b81c0b239741e0ee0702dce5b0683381c0bc39641a0ce070308e570582bc9e4e07032125304823c9e4e974b81c0d0593c2612eb71b81c0da49342e16f12923c0644e818fb81c0dd28eb81c0d828db81c0d528c381c0d228b381c0d028a381c0ce288b81c0cd287b81c0cc286381c0cb284b81c0ca283381c0ca281b81c0cb27fb81c0cb27db81c0cd27b381c0cf278381c0d2272b81c0db200000000000000000000000000000000072b81c0d7274381c0d2274b81c0cd275b81c0c8276381c0c4276b81c0bf277b81c0ba278b81c0b527a381c0b127c381c0ac27eb81c0a8281b81c0a4284b81c09f287381c09b288b81c097289b81c09328ab81c08f28b381c08c28bb81c08828c381c08428c381c08128c381c07e28c381c07a28c381c07728bb81c07428b381c07228a381c06f289b81c06d289381c06b288381c069287b81c067286b81c066285b81c064285381c062284381c061282b81c060281b81c05e280b81c05d27f381c05c27e381c05b27cb81c05a27b381c059279381c059277b81c058275b81c058273b81c05727015c5b25716695858e561619585dae070365825737bb81c0d460a351a5847fb81c0cd612391c59482b81c0d0682fd7e9d4e969616e0702fd7e9e4f1f4fa5b588381c0bf5fa793c7d3e97162ae070301809f4f979234e070281405f38f381c0a150984e46e0702854262393b81c0a251190e54e07028d4666397381c069299381c06c29ab81c06e29c381c07129db81c07529f381c0782a0b81c07b2a2381c07e2a3b81c0812a5381c0842a6b81c0872a8381c08a2a9381c08e2aab81c0922ab381c0952ac381c0992ad381c09c2adb81c0a02aeb81c0a32af381c0a62afb81c0a92b0381c0ac2b0b81c0af2b1381c0b22b1b81c0b52b1b81c0b82b2381c0bb2b2381c0be2b2381c0c12b2381c0c42b2381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨64,80,0,32,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 28413 :=
  Segment.checked (readColumns 256 0x1ece0702693454379b81c09a4d150de0e0702f97c9b4d9551dae07033d9ebe5f26d3655574b81c0d86c33d9ebe5f26d3656672b81c0dc69958daa5716a9605b65917016c5c8e0701709cae0701749c8e07017c9c8e070184a631f71381c06339bca2511971b81c06549e4a2511572381c0db6b1a167f2994c4dcce0703699a6a5a0c49cee0703618c6d4a1c45d2e07035980704a2c45d6e07035572744a3441d8e07034d66784a3c41dce0703495a7c4a4439e0e0703414a824a4431e4e07033d348b4a4425e8e070338e91148a41e0f00803e9f4ed76b81c0cc7a445228fa7d3b5dae07032d691148a381c0c93a3b81c0c82a3381c0c72a2b81c0c62a1b81c0c42a0381c0c329e381c0c329cb81c0c229b381c0c1299b81c0c1298381c0c1296b81c0c0295381c0c0294381c0c0293381c0c0291b81c0c0290b81c0c028fb81c0c128e381c0c128cb81c0c228b381c0c3289b81c0c4288381c0c6286381c0c8284381c0ca282381c0cc27fb81c0cf27c381c0d2278b81c0d64ea14dc8e0703754e7f3579ec56c7815e9d858a741671cc5aa7116e1c05c06f172b81c06e274b81c06e276b81c06d278381c06d27a381c06d27bb81c06d27d381c06d27f381c06d280b81c06d282381c06d283b81c06e285381c06e286381c06f287b81c070289381c07128a381c07228bb81c07328cb81c07528db81c07628eb81c07828fb81c07a290381c07c290b81c07f291381c081291b81c084292381c087292b81c08a293381c08d293b81c090294381c094294381c097294b81c09b294b81c09f294b81c0a3294b81c0a7294c1208e0702b0e530482381c0b139441208e0702d8e4f0381b81c0bb392c0a04e070304e470180bc1e0e07031d24100803c1e0ec763a1d0e07033da3d0783bc5c6e070369238f718d3d8630f018ab8c624e070374a20e070368a1ae07035ca16e070354a12e070350a0ce07034ca06e070348a00e0703489f8e07034c9f0e0703509e4e07035c9d4e07037080000000000000000000000000000000000001cce0703589d2e0703449d4e07032c9d8e0703189dae0703049dce0702f09dee0702dc9e0e0702c89e4e0702b89eae0702a49f0e0702909f6e070280a00e070270a0ae07025ca12e07024ca18e07023ca1ee07022ca22e07021ca24e070210a26e070200a28e0701f4a28e0701e4a28e0701d8a26e0701cca24e0701c0a22e0701b8a20e0701b0a1ee0701a4a1ce07019ca18e070194a16e070190a12e070188a0ee070180a0ae07017ca08e070178a02e0701709fee07016c9fae0701689f4e0701649eee0701609eae07015c9e2e07015c9dce0701589d6e0701549cee0701549c4e0701549b8541691505925416115057c55176b81c0d95d154df0e0703517056380381c0cf5ba1d0e57483381c0c95c2211058486381c0c25ca29145a489381c0bf5fabd5e9e4f1f4fa5b68bb81c0c06027d3e7e3f175638e07030180a05017d240e0702814080401c0e060592b81c0a150988e52e0702894464396b81c0a351998e62e0702954a6939a381c0a6531b0e70e0701bca76e0701cca7ce0701dca82e0701eca8ae0701fca90e070210a96e07021ca9ce07022caa2e070238aa8e070240aaee070250ab2e07025cab6e070268abae070278abee070284ac2e07028cac4e070298ac8e0702a4acae0702b0acce0702b8acee0702c4ad0e0702d0ad2e0702dcad4e0702e4ad6e0702f0ad6e0702fcad6e070308ad8e070310ad92693381c0c73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨64,80,32,64,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 28246 :=
  Segment.checked (readColumns 256 0x7eb81c05427cb81c05427ab81c09a4d150de2e0702693454376b81c0be5f26d3655474381c0cf67af97c9b4d9555b45616c95c5c058173381c059274b81c05a275b81c05c276b81c05d277381c05f277381c061277381c063276b81c065276b81c067275b81c06a275381c06c275381c06f275381c072275b81c075276b81c0ac561e0ddce070351a8c763ab95c7c578381c0d76bb4da6ce5da015e2e0703396286379b81c0cc53234de8e07032c9ece0703289eee0703249f0e0703209f2e07031c9f4f379bb5dae07031d1faee77381c0c6380bc1e0e070318e0ae070314a12e070314a18e070314a1ce070314a20e070314a20e070314a22e070314a20e070314a20e070314a1ee070314a1ce070318a1ae070318a16e07031ca12e070320a0ee070324a08e07032ca02e0703349fce0703389f4e0703449eae0703509dce07035c9c6e070379468e35721856c8215e9fc58a7d1671ec5ac7916e9e05c4e0701dc9cce0701d49d4e0701d09dce0701d09e2e0701cc9eae0701cc9f0e0701c89f8e0701c89fee0701c8a04e0701c8a0ae0701c8a10e0701c8a16e0701cca1ce0701cca22e0701d0a28e0701d4a2ce0701d8a32e0701dca38e0701e0a3ce0701e8a40e0701eca44e0701f4a48e0701fca4ce070204a4ee07020ca52e070218a56e070220a58e07022ca5ce070234a5ee070240a60e070250a62e07025ca62e07026ca64e07027ca66e07028ca66e07029ca66e0702b0a690a85381c0b039a42a14e0702d4e670984b81c0bb399c2612e070300e650984bd1e8e07031d26108843d1e8ea75381c0cf597c3218ea71b81c0d949743a1cee296bb8656e2195381c0da294381c0d5293381c0d1292381c0ce291b81c0cb290b81c0c928fb81c0c628eb81c0c528db81c0c328cb81c0c128bb81c0c028ab81c0bf289b81c0be288381c0be287381c0bd285b81c0bd284381c0bd282b81c0be280b81c0bf27eb81c0c027cb81c0c227a381c0c4277b81c0c7274381c0cd20000000000000000000000000072b81c0dd6eb68dcee070371b8d7374b81c0d3275381c0d0275b81c0cd275b81c0c8276381c0c4276381c0bf276381c0ba276b81c0b5277381c0b0278b81c0ac27a381c0a727bb81c0a327e381c09f280381c09b282381c097283b81c093284b81c08f285b81c08b286381c087286b81c084286b81c080287381c07d286b81c07a286b81c077286381c075285b81c073285381c071284b81c06e284381c06c283b81c06b283381c069282381c067281381c066280b81c06427fb81c06327eb81c06227db81c06027c381c05f27b381c05e279b81c05d278381c05c276b81c05c274b81c05b272b81c05a2701685ae5916616458c591611645d8e0703697e5937b381c0d4602351a5a47f381c0ce60a391c5a482b81c0d06832190bf5fa793c5b685b81c0bf5fa793c7d3e96d622e0702fd7e9e4f1f4fa5c58b381c09f4f974e36e07027d3e5e390381c0a05017ce4ae0702814060394b81c0a150988e5ae0702894464398b81c06629ab81c06829c381c06b29db81c06d29fb81c0702a1381c0732a2b81c0762a4381c0782a5b81c07b2a7381c07e2a8b81c0802aa381c0832ab381c0862acb81c0892adb81c08d2aeb81c0902af381c0932b0381c0972b1381c09a2b1b81c09d2b2b81c0a02b3381c0a32b3b81c0a62b4381c0aa2b4b81c0ad2b5381c0b02b5b81c0b32b5b81c0b62b6381c0b92b6381c0bd2b6381c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨64,80,32,64,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27913 :=
  Segment.checked (readColumns 256 0x1f8e0701349f2e07025d2e4d37ab81c0974b934de2e07025d2e4d376b81c0bc5e25d2e4d474381c0d76bb399cbc5e25d2e4e66c24d264e26c13c5be50173381c051274b81c052275b81c054276381c055276b81c057276b81c058276b81c05a276381c05c276381c05e275b81c061275381c063275381c066275b81c068276b81c06b277b81c0a7539b8de2e07034da6c562aa55272579381c0d369b19847547a381c0d56ab41a0ca5a9e95ece070329567f37bb81c0c950a18df0e07031c9f4e0703189f6e0703149fcf67b3bddee070311202f078381c0c3382bc9e4e07030ce14f57ab81c0c2387381c0c2289381c0c228a381c0c128ab81c0c128ab81c0c128b381c0c128ab81c0c128ab81c0c228a381c0c2289b81c0c2289381c0c3288381c0c4287381c0c5286381c0c6285381c0c7283b81c0c9282381c0cb280381c0cd27e381c0cf27bb81c0d2278381c0d6272381c0dd24e24855688159a10576801619f85987b1699e45b47816f9d85c6e0701d49cee0701d09d6e0701cc9dee0701cc9e4e0701c89ece0701c89f2e0701c49f8e0701c49fee0701c4a06e0701c8a0ce0701c8a10e0701c8a16e0701cca1ce0701d0a22e0701d0a28e0701d4a2ce0701dca32e0701e0a36e0701e8a3ae0701f0a3ee0701f4a40e0701fca44e070208a48e070210a4ae070218a4ee070224a50e070230a52e07023ca54e070248a56e070254a58e070264a5ae070274a5ae070284a5ce070294a5d0783b81c0aa39741e0ee0702bce5b0683381c0b4396c1a0ce0702e4e590683381c0bf3954160af279381c0c6494c5a2d04823c9e4e974b81c0ce69442e16ee71b81c0d94933d064af2191ba8642e070378a3ee070360a3ae070354a36e070348a32e07033ca30e070334a2ce07032ca28e070324a24e070320a20e07031ca1ae070318a16e070314a10e070314a0ae070314a04e0703149fee0703189f6e07031c9ece0703249e2e0703309d4e0703408000000000000000000000000000001cce070375bad9374381c0db6db54dd4e0703449d6e0703389d8e0703289dae0703149dae0703009dae0702ec9dce0702d89dae0702c49dce0702b09dee07029c9e2e07028c9e8e0702789eee0702689f6e0702589fce070248a04e070238a08e070228a0ee070218a10e07020ca12e0701fca12e0701f0a12e0701e4a12e0701d8a10e0701cca10e0701c4a0ee0701bca0ce0701b4a0ae0701aca08e0701a4a06e07019ca02e070194a00e0701909fce0701889fae0701849f6e0701809f2e0701789ece0701749e8e0701709e2e07016c9dee0701689d6e0701689d0e0701649c8e0701609c05816c9605a05716415c5825715e15c5dae070365725837bb81c0d45b160dfee07033d6c59383381c0ca5ba211059486381c0c35ca29145a489381c0bf5fa793c7d3e96d630e0702fd7e9e4f1f4fa5c58eb81c0c06027d3e7e3f175644e07027d3e5e393b81c0a050180e56e0702854261398381c0a25118ce68e07028d466539bb81c06829db81c06b29f381c06e2a1381c0712a2b81c0752a4381c0782a6381c07b2a7b81c07f2a9381c0822aab81c0842ac381c0872adb81c08a2aeb81c08d2afb81c0912b0b81c0942b1b81c0972b2b81c09a2b3b81c09d2b4b81c0a02b5381c0a32b6381c0a62b6b81c0a82b7381c0ab2b7b81c0ae2b8381c0b12b8b81c0b42b9381c0b72b9381c0ba2b9b81c0bd2b9b81c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨64,80,64,96,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26797 :=
  Segment.checked (readColumns 256 0x80b81c05c27eb81c05c27c381c05c27a381c05c277b81c09e4f170dd2e070301809f4f9751b85d16d9785c6e07017c9d2e0701809dae0701889e0e07018c9e4e0701949e8e0701989ece0701a09eee0701a89f0e0701b09f2e0701b89f2e0701c49f2e0701cc9f0e0701d89eee0701e49ece0701f09eae0701fc9e6e07020c9e2e07021c9dee07022c9dae0702449d8e0702609d8e07030d86a6376381c0c9276b81c0d0276b81c0d2277381c0d2277381c0d2277381c0d2277b81c0d2277b81c0d1277b81c0d1277b81c0d1277b81c0d1277381c0d1277381c0d1277b9dcee070344de0e0703449e2e0703489e4e0703489e6e0703489e6e07034c9e6e07034c9e6e0703509e6e0703549e4e0703549e0e0703589dce0703609d6e0703649d0e07036c9c4e010005626c574931652385b48b1702205cce0702189d4e0702109dae07020c9e2e0702089e8e0702009f0e0702009f6e0701fc9fce0701f8a04e0701f8a0ae0701f8a10e0701f8a16e0701f8a1ce0701f8a22e0701f8a28e0701fca2ee0701fca34e070200a3ae070204a3ee070208a42e070210a48e070218a4ce07021ca50e070224a54e07022ca56e070234a5ae070240a5ee070248a62e070250a64e07025ca68e070268a6ae070274a6ee070280a70e07028ca72e07029ca74e0702a8a76e0702b8a78e0702cca7b0e87381c0b739ec3a1ce0702f4e7b0e87381c0c239e43a1cf77bb81c0c949e43a1cf77bb81c0d049db99c6e070368e74ea19cbac670e070370a6ee070354a6ae070340a68e070330a66e070320a62e070314a60e070308a5ee0702fca5ae0702f0a58e0702e8a56e0702e0a52e0702d8a50e0702d0a4ce0702c8a48e0702c4a46e0702bca42e0702b8a3ee0702b4a38e0702b0a34e0702b0a30e0702aca2ae0702aca26e0702aca20e0702aca1ae0702aca14e0702b0a0ce0702b4a06e0702bc9fee0702c09f6e0702cc9eee0702d89e6e0702e49dce0702f49d2e0703089c6e07032880000000000000001c6e0703749c8e0703709cae07036c9cce0703689cce0703689cce0703689cce0703689cee0703689cee0703689cce0703689cce0703509cce0703309cce0703149d0e0702f89d4e0702e49dce0702cc9e4e0702b89ece0702a89f4e0702949fae070280a00e070270a04e070260a06e070250a08e070240a0ae070230a0ae070224a0ae070218a08e070210a08e070204a08e0701fca06e0701f4a06e0701eca04e0701e4a02e0701dca00e0701d49fce0701d09fae0701c89f6e0701c49f4e0701bc9f0e0701b89ece0701b49e6e0701ac9e2e0701a89dce0701a49d6e0701a09cee07019c9c4e07019c9b06616599458c651621905d2e0703718a954a9911e2e07035d8a954a9911f0e0703418a6537eb81c0d168b0984a351995606e07030984a351995210e07028d4665386b81c0a351998e24e070291486738b381c0a4521a0e36e0702954a6938fb81c06b291b81c06c293b81c06e295b81c070297b81c072299b81c07429b381c07629d381c07829eb81c07a2a0381c07c2a1381c07e2a2b81c0802a4381c0822a5381c0842a6b81c0862a7b81c0882a8b81c08b2a9b81c08e2aab81c0902abb81c0932ac381c0962ad381c0992adb81c09b2aeb81c09e2af381c0a12afb81c0a42b0381c0a72b0b81c0ab2b1381c0ae2b1b81c0b12b1b81c0b42b2381c0b82b2381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨64,80,96,128,32768,53248⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26659 :=
  Segment.checked (readColumns 256 0x82381c057280381c05627db81c05627b381c056278381c09b4d958dd4e0702f97c9b4d9591ba5716e15c5c8e0701609d6e0701649dee0701689e6e07016c9ece0701749f2e0701789f6e0701809fae0701849fee07018ca00e070194a04e07019ca04e0701a4a06e0701b0a06e0701b8a06e0701c4a06e0701cca04e0701d8a02e0701e4a00e0701f09fee0702009fae07020c9f6e07021c9f2e0702309ece0702449e8e0702609e4e0702889e0e0702b89dee0702e89dee0703089dee0703209dee0703349dee0703409dee070365b2d1377b81c0d2277b81c0d2277381c0d2277381c0d2277381c0d2276b81c0d3276b81c0d3276381c0d3276381c0d4275b81c0d4275b95cae070354dd6e0703589d4e07035c9d4e0703609d0e0703649cce07036c9c4e010000000068a7c5ba99171b81c094273b81c091275b81c08e277b81c08c279381c08a27b381c08927cb81c08827e381c087280381c086281b81c086283381c085284b81c085286381c085288381c085289b81c08628b381c08628cb81c08728db81c08928f381c08a290381c08c291381c08d292381c08f293381c091294381c093295381c095296381c097297381c09a298381c09c298b81c09f299b81c0a229ab81c0a529b381c0a829bb81c0ac29cb81c0b029d381c0b429dc361ae0702e0e790e87381c0bd39e43a1ce070308e7b0e873ddeee07032127b0e873ddeee07034127ae672381c0da39ec4e26e929e3ac676e07036ca74e070350a72e07033ca70e07032ca6ee07031ca6ce07030ca6ae070300a68e0702f4a66e0702e8a64e0702dca62e0702d0a60e0702c8a5ce0702c0a5ae0702b8a58e0702b0a54e0702a8a52e0702a0a4ee07029ca4ae070294a46e070290a42e07028ca3ee070288a3ae070288a34e070284a30e070284a2ae070284a24e070284a1ee070284a18e070288a12e07028ca0ce070290a04e0702989fee07029c9f8e0702a49f0e0702b09eae0702b89e2e0702c49dae0702d49d2e0702e89c8e0703009bcca1000000000072b81c0dd273b81c0dc274381c0db274b81c0da274b81c0da274381c0da273381c0d9273381c0d9273381c0da273381c0da273381c0da273381c0da272b81c0db272b81c0db272381c0dc272381c0dd271b81c0de271381c0de2702f85c6e0702d49cee0702b89d4e0702a09dae07028c9dee0702789e2e0702649e6e0702549e8e07024c9eae0702409ece0702349ece0702289eee0702209eee0702189eee0702109eee0702089ece0702009ece0701f89eae0701f09e8e0701e89e6e0701e49e2e0701dc9e0e0701d89dce0701d09d8e0701cc9d2e0701c89cce0701c49c6e0701bc9ba6e1681b858e6d1619b05826b174381c0dc60a592c6b477b81c0d860a592c6b47b381c0d3609acdf6e070331826b380b81c0c361ad56aa6531ad60ce07030d86b55aa994c6b585381c0a6531ace1ee0702994c6c389b81c0a6531b0e30e07029d4e6d38e381c06f290381c070292381c072294381c073296381c075298381c07729a381c07829c381c07a29db81c07b29fb81c07d2a1381c07e2a2b81c0802a4b81c0812a6381c0822a7b81c0842a8b81c0862a9b81c0882aab81c08b2abb81c08d2acb81c08f2adb81c0922aeb81c0952af381c0972b0381c09a2b0b81c09d2b1b81c0a02b2381c0a32b2b81c0a62b3381c0aa2b3b81c0ad2b4381c0b12b4381c0b42b4b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨64,80,64,96,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28504 :=
  Segment.checked (readColumns 256 0x202e0701389fae0701349f2e0701349e8e07025d2e4d377b81c0974b938dd2e0703399cbc5e25d2e4e56d93c5b44f171b81c050274381c051276381c052278381c053279381c05527a381c05627ab81c05827bb81c05a27bb81c05b27c381c05d27c381c05f27bb81c06227bb81c06427b381c06627ab81c06927a381c06c279b81c06e279381c072279381c075279381c078279b81c07c27ab81c08027b381c08527bb81c0b55aa28df0e0703359ab95725d1f2e070349a4c337d381c0d369b3198c547d381c0c627d381c0c627d381c0c627d381c0c627d381c0c627dbd1e8ed76b81c0c647dbb5dae070318df8ee77381c0c637f3bddee070318dfee070318a00e07031ca00e07031ca02e070320a00e070324a00e0703289fee07032c9fce0703309f8e0703349f2e07033c9ece0703449e4e0703509dae0703609c6e0703788014e9a15a24457c8c1642205a28516c20c5bc81171381c07f273381c07d275381c07c277381c07b278b81c07a27ab81c07927c381c07927e381c07827fb81c078281381c078282b81c078284381c078285b81c079287381c079288b81c07a28a381c07a28bb81c07b28cb81c07d28e381c07e28f381c080290381c082291381c084292381c086293381c088294381c08a294b81c08d295b81c08f296b81c092297381c095298381c098298b81c09b299381c09f29a381c0a229ab81c0a629b381c0aa29b42e16e0702bce6f0b85b81c0b439bc2e16e0702e4e6d0b85b81c0bf39b42e16f57ab81c0c649ac2a14f57aba9d4e070339668e971b81c0d939a44220ed299bb8662e0198381c0d8297b81c0d3296b81c0cf296381c0cb295b81c0c8294b81c0c5294381c0c2293b81c0c0292b81c0be291b81c0bc291381c0ba290381c0b828f381c0b728e381c0b528db81c0b428c381c0b328b381c0b228a381c0b2288b81c0b1287b81c0b1286381c0b1284b81c0b1283381c0b2281b81c0b227fb81c0b327e381c0b527c381c0b7279b81c0ba277381c0bd274b81c0c227032440000000000000000001cce371b81c0db374391c8e070364dd2e07035c9d4e0703589d4e0703589d6e0703589d6e0703549d6e07036db6d86c3551d6e070369b4d3375b81c0d66b32cdd6e0703089d4e0702ec9d4e0702d49d2e0702bc9d4e0702a89d8e0702949dee0702849e4e0702709ece0702609f2e0702509f8e0702409fce0702309fee070224a00e070214a00e070208a00e0701fca00e0701f0a00e0701e8a00e0701e0a00e0701d89fee0701d09fce0701c89fce0701c09fae0701b89f6e0701b09f4e0701ac9f2e0701a49eee0701a09eae07019c9e6e0701949e2e0701909dee07018c9d8e0701889d2e0701849cce0701809c4e07017c9b85f16a1785945e1621745805d176381c0da5e974deae0703557a8e471791fae07033d7c8e47179206e070321808f47979212e07030180a050201005f587b81c0c06028140804017d628e07030180a050181232e070281406038f381c0a150984e46e0702854262394381c0a25118ce58e0702894464398b81c06629ab81c06829cb81c06a29eb81c06c2a0b81c06e2a2381c0702a4381c0732a5b81c0752a7381c0782a8b81c07a2a9b81c07c2ab381c07f2acb81c0812adb81c0842af381c0872b0381c08a2b1381c08d2b2381c0902b2b81c0932b3b81c0972b4b81c09a2b5381c09d2b5b81c0a02b6b81c0a32b7381c0a62b7b81c0aa2b8381c0ad2b8b81c0b02b8b81c0b42b9381c0b72b9381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨64,80,64,96,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28093 :=
  Segment.checked (readColumns 256 0x202e07011c9fae07011c9f2e070251284737a381c0944a11cddee0702e974944a11d1d2e0703359aba5d251284756d1205b248171381c049274381c04a276381c04b277b81c04c278b81c04d279b81c04f27ab81c05027b381c05227b381c05427b381c05627b381c05827b381c05a27ab81c05c27a381c05e27a381c061279b81c063279b81c066279381c069279b81c06c27ab81c07027b381c07327c381c07727cb81c07b27d381c0b058200df8e07032994b45a2211fae0703359aba37eb81c0d0682fcdfae070345a2c964b051fce070345a2ca653091fce070345a2ca653198cc257f3e9f4f67b3bddee0703095fef77bbbddee070309200f078381c0c2380bc1e0e070308e04f178b81c0c3381bc5e2e07030ce08e07030ca0ae070310a0ae070310a0ae070314a0ae070318a08e07031ca06e070320a02e0703289fee07032c9f8e0703349f2e0703409e8e07034c9dce07035c9c8e070378800015c9415d234588891662145a88316d2005be7e171b81c07d273b81c07b275b81c07a277b81c079279381c07827b381c07827cb81c07727e381c077280381c077281b81c077283381c077284b81c078286381c078287b81c079288b81c07a28a381c07b28b381c07d28cb81c07e28db81c08028eb81c08228fb81c084290b81c086291381c088292381c08b293381c08d293b81c090294b81c093295381c096296381c099296b81c09d297381c0a0297b81c0a429842210e0702a4e630884381c0ad398c2210e0702cce610884381c0b839842210e0702f8e5f0783bcde6e07031525d1a8d41e0ef379ba5d2e070335a5b0c863b1c6e070365258f2195bc4654e6194381c0db293b81c0d6292b81c0d2292381c0ce291381c0cb290b81c0c9290381c0c628f381c0c428eb81c0c228db81c0c028cb81c0bf28bb81c0bd28b381c0bc28a381c0bb288b81c0ba287b81c0b9286b81c0b9285381c0b9283b81c0b9282381c0b9280b81c0ba27f381c0ba27db81c0bb27bb81c0bd279381c0c0276b81c0c3273381c0c826e34440000000000000000000001cee371b81c0da374b91c8e070360dd4e0703589d6e0703549d8e070369b4d76bb511d8e0703509d8e070369b4d76bb4d1dae070365b2d1376b81c0d66b330dd8e070365b2d26930d1d8e0702ec9d8e0702d09d6e0702bc9d4e0702a49d2e0702909d4e0702809dae07026c9e0e07025c9e6e0702489ece0702389f2e07022c9f4e07021c9f6e0702109f8e0702009f8e0701f49fae0701e89f8e0701e09f8e0701d89f8e0701cc9f8e0701c49f6e0701bc9f4e0701b89f2e0701b09f0e0701a89eee0701a49ece07019c9e8e0701989e6e0701949e2e07018c9dee0701889dae0701849d4e0701809cee07017c9c8e0701789c05e16e1745ac5c16697058c5c15f96c5745b176b81c0d95b170dece070351685c37f381c0d059174e08e07032d668844175214e0703156a8a45179220e0702f56e8b4597922ce07030180b05828140804017da36e07030180a050181240e0702854261392b81c0a150988e54e0702894463397b81c0a251190e66e07028d466639c381c06829e381c06a2a0381c06d2a2381c06f2a4381c0722a5b81c0752a7381c0782a8b81c07a2aa381c07d2abb81c07f2ad381c0822aeb81c0842b0381c0872b1381c08a2b2381c08d2b3b81c0902b4b81c0932b5381c0962b6381c0992b7381c09c2b8381c09f2b8b81c0a22b9381c0a52ba381c0a82bab81c0ab2bb381c0ae2bbb81c0b12bbb81c0b52bc381c0b82bcb81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨64,80,96,128,53248,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 28248 :=
  Segment.checked (readColumns 256 0x208e070124a00e0701249f6e0701209ece0702512848378b81c0944a120dd4e0702e974944a1211b84916d9245c8e0701289d4e07012c9dee0701309e6e0701349ece0701389f2e07013c9f6e0701449fae0701489fce070150a00e070158a02e070160a02e070168a04e070170a04e070178a04e070180a02e07018ca02e070194a00e0701a09fee0701ac9fae0701b89f8e0701c49f6e0701d09f4e0701dc9f2e0701ec9f2e0702009f2e0702189f4e0702389f4e0702609f6e0702949f6e0702c49f6e0702e49f6e0702f89f6e070345a2c137d381c0d26930cdf4e07034da6c537cb81c0d369b359ac647cb81c0d46a3399cc747c381c0c827c3c9e4ec76381c0c847bb81c0c927bbadd6e070328deeeb75b81c0cb37bbadd6e070330deceb75b81c0cd37b381c0ce27a381c0d0279381c0d2278381c0d4276381c0d8271b81c0de200000005f26c592951692405b28d16fa285c6e0702209cee0702189d6e0702109dee07020c9e6e0702089ece0702049f4e0702009fae0701fca00e0701fca06e0701fca0ee0701fca14e0701fca1ae070200a20e070200a26e070208a2ae07020ca30e070210a34e070218a38e070220a3ce070224a42e07022ca46e070234a4ae070240a4ce070248a50e070254a54e07025ca58e070268a5ce070274a5ee070280a60e070290a64e0702a0a66e0702b0a690a85381c0b039ac2a14e0702d4e6d0b85b81c0ba39b42e16e0702fce6d0b85bd5eae07031926d0b85bd5eae07033926d0f87ba1c6e07036526d1188bb4a6ced19ab80668e07035ca66e070348a64e070334a62e070324a60e070318a5ee07030ca5ce070300a5ae0702f4a56e0702e8a54e0702e0a52e0702d8a4ee0702d0a4ce0702c8a48e0702c0a46e0702b8a42e0702b4a3ee0702aca3ae0702a8a36e0702a4a32e0702a0a2ee07029ca2ae07029ca26e070298a20e070298a1ae070298a14e07029ca0ee07029ca08e0702a0a00e0702a49fae0702ac9f2e0702b09ece0702b89e4e0702c49dce0702d09d2e0702dc9c8e0702f09bcc21000000000000074381c0db276381c0d8277b81c0d7278b81c0d6279381c0d5279381c0d52783a1d0e070354ddae673381c0d5375ba1d0e572b81c0d5475381c0d5275381c0d6274b81c0d7274b81c0d7274381c0d8273b81c0d9273381c0db272b81c0dc69adcdc6e070375b6ae37029c5c6e0702889cce0702749d0e0702609d6e0702509dae0702409dce0702309dee0702249e0e0702189e2e0702109e4e0702049e4e0701fc9e6e0701f49e6e0701ec9e6e0701e49e4e0701dc9e4e0701d49e2e0701d09e0e0701c89dee0701c49dce0701bc9d8e0701b89d6e0701b09d2e0701ac9cce0701a89c8e0701a49c06816e99c5ae6616799458e6416099057a64175b81c0da5c990de8e070355706437db81c0d15c2391c64480b81c0cc5d23d1e64483b81c0c55e2412064486381c0c160ae974b259289448341991e22e07030984a35199522ce07028d466538db81c0a351994e40e07028d4666392b81c0a45219ce52e0702914868397381c069299381c06b29b381c06d29d381c06f29f381c0712a1381c0722a3381c0742a5381c0762a6b81c0782a8b81c07a2aa381c07c2abb81c07d2ad381c07f2aeb81c0822afb81c0842b0b81c0872b2381c08a2b3381c08c2b4381c08f2b4b81c0922b5b81c0952b6b81c0982b7381c09b2b8381c09f2b8b81c0a22b9381c0a52b9b81c0a92ba381c0ac2bab81c0b02bb381c0b42bbb81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨64,80,96,128,63488,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27818 :=
  Segment.checked (readColumns 256 0x208e07010ca00e0701089f6e0701089ece0702452242378b81c0b95ca452242475381c0cd66ae57291489095b64216d2391c42271b81c043275381c044277381c045279381c04627ab81c04727c381c04827d381c04a27e381c04b27eb81c04d27f381c04e27fb81c050280381c052280381c054280381c05727fb81c05927fb81c05b27f381c05e27eb81c06127eb81c06327e381c06627db81c06927db81c06d27d381c07027db81c07427db81c07827eb81c07e27eb81c08627f381c08f27f381c09b27f381c0a827f381c0b127f381c0b727f381c0ce672ecdfce07033d9ebd37eb81c0d0682fcdfae070345a2c137e381c0d168b08df8f57abb9dce070349a4cb65b0d9f8f57abb9dce070349a4cb65b119f8ee77381c0c637e3b9dce07031cdf6ed76b81c0c837dbb5dae070324df4ed76b81c0d56ab41a0cd66b299f2e0703309f0e0703389eae0703409e4e07034c9dae07035c9c8e070378800000001709c162a5059a8f16a2305b4891702185c8e0702109d0e07020c9d8e0702049e0e0702009e8e0701fc9eee0701fc9f4e0701f89fce0701f8a02e0701f8a08e0701f8a0ee0701f8a14e0701fca1ae070200a20e070204a24e07020ca2ae070210a2ee070218a32e070220a36e070224a3ae070230a3ee070238a42e070240a46e07024ca4ae070254a4ee070260a50e07026ca54e07027ca56e070288a58e070298a5b0683381c0aa39741e0ee0702bce5f0783b81c0b3397c1e0ee0702e0e5f0783b81c0be397c1e0ef379b81c0c5497c6e370783bcde6e974b81c0cd697c361aec71b81c0d9497bc465cf0196b90658e070368a56e070354a54e070340a52e070330a50e070324a4ee070318a4ce07030ca4ae070304a46e0702f8a44e0702f0a42e0702e8a3ee0702e0a3ce0702d8a38e0702d4a36e0702cca32e0702c8a2ee0702c4a2ae0702c0a26e0702bca22e0702bca1ee0702b8a18e0702b8a14e0702b4a0ee0702b8a08e0702b8a00e0702bc9fae0702c09f4e0702c49ece0702cc9e4e0702d89dae0702e49d0e0702f09c6e0703049b4c91000000000000000075381c0da277381c0d7278b81c0d6279b81c0d527ab81c0d427b381c0d427aba9d4e07034cde6e974b81c0d3377b9dcee070350dd8e0703509d6e0703549d6e0703549d4e0703589d2e07035c9d0e0703609cee0703699eb4372b81c0db6baacdc6e070375bad96cb49a4c361a959c09f171381c09a272b81c096273b81c092274b81c08e275381c08a276381c087276b81c083277381c081277381c07f277b81c07d277b81c07a277b81c078277b81c076277381c075277381c073276b81c071276b81c070276381c06e275381c06d274b81c06b273b81c06a273381c069272381c06827019c5bc6616d9945ac64168190592631611885786215b9885d8e070365666237ab81c0d457988df8e0703415a63381381c0cc5698ce10e0703215c894498d21ce07030d5e8a45191226e0702f1628b45991230e07030984b359a8d468442195a3ae07030984a351999244e07028d4666393b81c0a45219ce58e0702914868398381c0a5529a4e6ae0702994c6b39cb81c06d29eb81c0702a0b81c0722a2b81c0742a4b81c0772a6b81c0792a8b81c07b2aab81c07d2ac381c07e2adb81c0802afb81c0822b0b81c0842b2381c0872b3381c0892b4381c08c2b5b81c08f2b6b81c0912b7b81c0942b8b81c0972b9381c09a2ba381c09d2bab81c0a02bbb81c0a32bc381c0a62bcb81c0aa2bd381c0ad2bdb81c0b02be381c0b42beb81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨64,80,0,128,32768,73728⟩ := (cutB 64 (cutF 53248 (cutB 32 b0_ok b1_ok) (cutB 32 (cutF 63488 b2_ok b3_ok) (cutF 63488 b4_ok b5_ok))) (cutF 53248 (cutB 96 b6_ok b7_ok) (cutB 96 (cutF 63488 b8_ok b9_ok) (cutF 63488 b10_ok b11_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
