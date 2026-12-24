import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def b0 : Box := ⟨80,96,256,288,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 28096 :=
  Segment.checked (readColumns 256 0x84381c05c282b81c05b280b81c05927f381c05827cb81c05627ab81c055277b81c09a4d150dcee07033d9ebd5ea69345356e9485b852174381c051277b81c05127a381c05127cb81c05127f381c051281381c052283381c052285381c052287381c053289381c05428ab81c05528c381c05628e381c05728fb81c058291381c059292b81c05b294381c05c295381c05e296381c060297381c062298381c064299381c06629a381c06929b381c06b29c381c06e29cb81c07129db81c07429e381c07729eb81c07b29f381c07e29fb81c0822a0381c0862a0b81c0892a1381c08d2a1b81c0912a2381c0962a2b81c09a2a3381c09e2a3c4e26e070288e8f1389b81c0a73a445228e0702ace8f1389b81c0b03a3c4e26e0702d4e8d1389be5f2e0702e528d399ccb2591389c1a0cff7fbe5f2e0702fa28b3399c8642fd79b81c0c45a248642ff76b81c0c94a1c8a450174b81c0cf4a140dcae07035ce85021a0bfc67efb19ebd4678ed19cb9866ee219ab80664e070378a60e070374a5ae070370a56e070370a50e070370a4ae070370a44e070374a3ce070378a36e018bb84624e41863a4608f110000000000000000071381c0cc273b81c0c9276381c0c7278381c0c727a381c0c727bbadd6e07031cdf4ed76b81c0c837ebb9dce070324e00f078381c0cb381bc5e2e070334e0cf379ba5d2e070341210f47a3a9d4e07034d214ec72381c0d83863b861ef11893b4628e018b381c0da28c381c0d528d381c0d228e381c0ce28f381c0cb28fb81c0c7290b81c0c4291381c0c1291b81c0bd292381c0ba292b81c0b7293381c0b4293381c0b1293b81c0ae293b81c0ab293b81c0a8293b81c0a5293b81c0a2293b81c09f293b81c09d293381c09a292b81c098292b81c095291b81c093291381c091290b81c08f28fb81c08e28f381c08c28e381c08a28d381c08928c381c08728b381c08628a381c085289381c084287b81c083286b81c082285381c081283b81c080282381c07f280b81c07e27eb81c07d27d381c07d27b381c07d278b81c07c276b81c07c273b81c07c26f1f05a27c1682994c7c273381c0dd69aa1507d478b81c0d46a32190af57a592c7d67c381c0c8642bd5e7e47fb81c0c8642bd5e7e482381c0b0581fce12e0702c16080387381c0b158a04e24e0702c5628238b381c0b25920ce32e070214a3ae07021ca40e070224a46e07022ca4ce070234a52e07023ca58e070244a5ce07024ca62e070254a66e07025ca6ae070264a6ee07026ca72e070278a76e070280a7ae07028ca7ce070298a80e0702a4a82e0702b4a82e0702c0a84e0702cca84e0702dca84e0702e8a84e0702f8a82e070304a82e070310a80e07031ca7ee07032ca7ae070338a78e070348a74e070354a6ee070364a6ae070378a62e3196bac650f718fc1840000001cae07036c9cee0703649d0e0703609d4e0703589d6e0703549d8e0703509dae07034c9dce0703449dee773b81c0d0378b81c0cf279381c0ce27ab81c0cd27bb81c0cd27d381c0cc27f381c0cb281381c0c9283381c0c7285b81c0c4288381c0c028b381c0bd28e381c0b9291381c0b4294b81c0b0297b81c0ac29ab81c0ab29d381c0a929eb81c0a92a0b81c0a82a2381c0a82a3b81c0a82a5381c0a82a6b81c0a92a8381c0a92a9381c0aa2aab81c0ab2abb81c0ac2ad381c0ae2ae381c0af2af381c0b12b0381c0b32b1381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨80,96,288,320,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 28354 :=
  Segment.checked (readColumns 256 0x81b81c063280b81c06127f381c06027db81c05e27bb81c05c279b81c09e4f16cddce0702753a5a373b81c0cf67af97c9c4e1615b85716e15c5d0e0701589dce0701589e6e0701549eee0701549f8e070154a00e070154a08e070154a10e070158a16e070158a1ee07015ca24e07015ca2ce070160a32e070164a38e070168a3ee07016ca44e070170a4ae070178a50e07017ca56e070184a5ce070188a62e070190a66e070198a6ce0701a0a70e0701a8a74e0701b0a78e0701bca7ae0701c8a7ee0701d4a80e0701e0a84e0701eca86e0701fca88e070208a8ce070218a8ee070228a90e070238a94e070248a96e070258a98e070268a9b168b381c09f3a745e2ee07028ce9f178bb81c0a83a7c5e2ee0702b0e9f178bb81c0b13a7c5e2efb7db81c0b64a7c5e2efb7db81c0bb4a745e2efb7db81c0c14a748e46f878b81c0c74a749248fa75381c0ce4a6c9248fb72b81c0d64a6bf0698fa1a5bd4694ec1a438868ee070374a8ae070368a86e07035ca84e070354a80e07034ca7ce070344a78e070340a74e07033ca70e070338a6ce070334a68e070330a62e070330a5ee070330a58e070330a54e070330a4ee070334a4ae070334a44e070338a3ee070340a38e070344a32e07034ca2ae070354a20e070360a16e07036ca0ae017f39040000000000001c4e0171381c0da271b81c0d7271b81c0d6272381c0d7271b81c0d8271381c0db2000007c380600e070368a08e070358a10e07034ca18e07033ca1ce070330a22e070324a26e070314a2ae070308a2ee0702fca32e0702f0a34e0702e4a36e0702d4a38e0702c8a3ae0702bca3ce0702b0a3ce0702a8a3ce07029ca3ce070290a3ce070284a3ce070278a3ce07026ca3ae070264a38e07025ca36e070254a34e07024ca32e070244a2ee07023ca2ce070238a28e070230a24e07022ca20e070224a1ce070220a18e07021ca14e070214a10e070210a0ae07020ca04e0702089fee0702049f8e0702009f2e0701fc9eae0701f89e2e0701f49dae0701f09d0e0701ec9be7a1689e85a0a5529e49cce070375a8a7539e51e2e070351a8c763ab55a7a57cb81c0c763ab55a7a480381c0c763ab55a7a483381c0ae571ece16e0702b95c7b388381c0ae571f0e28e0702bd5e7d38c381c0b0581fce38e070200a40e070204a46e07020ca4ee070214a54e070218a5ae070220a60e070228a64e070230a6ae070238a6ee070240a74e070248a78e070250a7ce070258a82e070260a84e070268a88e070274a8ce070280a8ee07028ca90e07029ca92e0702a8a94e0702b4a94e0702c0a94e0702cca94e0702dca94e0702e8a94e0702f4a94e070300a92e07030ca90e07031ca90e070328a8ce070334a8ae070344a88e070350a84e070360a80e070370a7ae019dba0670f219a3f065f0519443841c0de172b81c0d9273b81c0d7274b81c0d6275381c0d5275b81c0d4276b81c0d4277381c0d3277381c0d2277b81c0d1278381c0d0278b81c0cf278b81c0cf279381c0ce279381c0cd279b81c0cc279b81c0cc279b81c0cc27ab81c0cb27b381c0cb27cb81c0cb27eb81c0cb280b81c0c9284381c0c8288b81c0c528eb81c0c3293b81c0c1296b81c0be299b81c0bc29bb81c0ba29db81c0b929fb81c0b72a1b81c0b72a3381c0b62a4b81c0b62a6381c0b52a7b81c0b62a8b81c0b62aa381c0b72ab381c0b82acb81c0b92adb81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨80,96,256,288,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 26748 :=
  Segment.checked (readColumns 256 0x20ee070150a0ae07014ca02e0701449fce0701409f4e0701389eae07025d2e4d377b81c0bb5da592c4c473b81c0ce672ed76964b12d5b64a16d9285d0e0701289dce0701249e8e0701249f0e0701249fae070124a02e070128a0ae070128a12e07012ca1ae07012ca20e070130a28e070134a2ee070138a34e07013ca3ae070140a40e070148a46e07014ca4ce070154a50e07015ca54e070164a58e07016ca5ce070174a5ee070180a62e070188a66e070194a68e07019ca6ce0701aca6ee0701b8a6ee0701c4a70e0701d4a72e0701e4a74e0701f0a76e070200a78e070210a7ae070224a7ce070234a80e070244a831088381c0963a144622e070268e851188b81c09f3a144622e07028ce831088381c0a83a0c422104823e1f0e0702b56810c7fb81c0b239fcca652693439f2e0702dd67d2793c45e8e0702f127d1478381c0c239ec59dae07031ce7b1575381c0ce39e44dcce070358e790f19e4286750619cc0c66efe19abe4664f41983c065ced195bac652ea1933a8646ea1903ac63aec18d3b462cf0188bcc614f910000000000000000006cb345c0c7172b81c0c4274b81c0c3276381c0c3277381c0c3277b81c0c4278381c0c5278381c0c7277b81c0c9276b81c0cb275381c0cf273b81c0d2272381c0d82000813cc60ee0185381c0da286b81c0d6287b81c0d3289381c0cf289b81c0cc28ab81c0c928bb81c0c528c381c0c228d381c0bf28db81c0bc28e381c0b928e381c0b628eb81c0b328f381c0b028f381c0ad28f381c0aa28f381c0a828f381c0a528f381c0a228f381c0a028eb81c09d28eb81c09b28e381c09928d381c09728cb81c09528c381c09428b381c09228ab81c091289b81c08f288b81c08e287b81c08d286b81c08c285b81c08b284b81c08a283381c089282381c088280b81c08727f381c08627db81c08627c381c08527a381c085278381c085276381c085273b81c0852702145a68516521458e85173b81c0dd64aa15086479381c0d7662a5528647d381c0ca652d1689e4f21d600e07032994b45a22120ce07032994b45a221216e0702d56a89388381c0b55aa24e2ae0702d56a8a38cb81c0b65b22ce3ae0702d96c8c390381c0b75ba38e48e070240a4ee070248a54e070250a5ae070254a60e07025ca66e070264a6ae07026ca70e070274a74e07027ca78e070288a7ce070290a80e070298a84e0702a4a88e0702aca8ae0702bca8ce0702c8a8ee0702d8a8ee0702e4a90e0702f0a90e0702fca8ee07030ca8ee070318a8ce070324a8ae070334a88e070340a86e070350a82e070360a7ee070370a7ae019d39866eed199bd865b011914404000001c4e0703789cce0703689d2e07035c9d6e0703549d8e07034c9dce0703489dee0703409e2ec763a1d0e07033d1e4e0703349e8ea75381c0cc37b381c0cb27c381c0ca27d381c0c827e381c0c727fb81c0c6281381c0c6282b81c0c5284b81c0c4286b81c0c3289381c0c128bb81c0bf28eb81c0bc292b81c0ba296381c0b729a381c0b429d381c0b229fb81c0b02a1b81c0af2a3b81c0ae2a5b81c0ad2a7381c0ac2a8b81c0ac2aa381c0ac2abb81c0ac2ad381c0ac2ae381c0ad2afb81c0ae2b0b81c0af2b2381c0b12b3381c0b22b4381c0b42b5381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨80,96,288,320,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27507 :=
  Segment.checked (readColumns 256 0x81381c05b280381c05927f381c05727db81c05627bb81c09a4d150de6e0702693453377381c0bd5ea653251473b81c0d76bb399cbc5e261305066d93c5b64e173b81c04e276b81c04d279381c04d27bb81c04d27db81c04d27fb81c04d281b81c04d283381c04e285381c04e287381c04f288b81c04f28a381c05028bb81c05128d381c05228eb81c054290381c055291b81c056293381c058294b81c05a295b81c05b297381c05d298381c05f299b81c06129ab81c06329bb81c06629c381c06929d381c06c29db81c06f29e381c07229f381c07629fb81c0792a0381c07d2a1381c0812a1b81c0852a2b81c0892a3381c08d2a445228e070248e93148a381c0963a54562ae07026ce95158ab81c0a03a5c562ae070290e97158ab81c0a93a5cf67b30984562b0783be9f4e0702b9e95158ac1e0efa7d381c0b45a549e4f057cb81c0b94a54a2510779b81c0bf4a54a6530977381c0c54a542dd4e070330e950a73381c0d53a541c693031a43f868ef81a33c0688e81a1b8c682e01a0381c0de29f381c0dc29e381c0da29d381c0d929cb81c0d729bb81c0d629ab81c0d6299b81c0d5298b81c0d5297b81c0d5296381c0d5295381c0d5294381c0d6292b81c0d6291b81c0d7290381c0d828eb81c0da28d381c0db28b381c0dd28938061ae2184398602eb1000000000000071381c0de271b81c0d7272381c0d4272381c0d4272381c0d5272381c0d7271b81c0da20000000773845ece07036c9f8e07035ca00e07034ca06e07033ca0ce070330a10e070324a16e070314a1ae070308a1ce0702fca20e0702f0a22e0702e4a24e0702d8a26e0702cca28e0702c0a28e0702b4a2ae0702a8a2ae07029ca2ae070294a2ae070288a28e070280a28e070278a26e070270a24e070268a22e070260a20e070258a1ce070254a1ae07024ca16e070248a12e070240a10e07023ca0ce070238a06e070234a02e0702309fee07022c9f8e0702289f2e0702249ece0702209e6e07021c9e0e0702189d8e0702149cee0702109c08416a20c596821642085cee07037596a753a091e6e0703599ca8542091f6e07032592b158a693482581381c0c964ac96483484381c0c964ac96483486b81c0b25920ce24e0702c9648438bb81c0b359a14e36e0702cd668538fb81c0b45a21ce46e0702d16888393b81c08a295381c08b297381c08d298b81c08f29a381c09029bb81c09229d381c09429e381c09629fb81c0982a0b81c09a2a1b81c09c2a3381c09e2a4381c0a02a4b81c0a32a5b81c0a62a6381c0a92a6b81c0ac2a7381c0af2a7b81c0b22a7b81c0b52a7b81c0b92a8381c0bc2a7b81c0bf2a7b81c0c22a7b81c0c52a7381c0c92a6b81c0cc2a6381c0cf2a5b81c0d32a5381c0d72a4381c0da2a3380688e41a13ac67ef419dbf466f06198440401c4e0703789cce0703609d2e0703549d6e07034c9dae0703449dee0703409e0e070361b0cf378b81c0d86c33cde4e0703389e8e0703349eae0703309eae07032c9ece0703289eee0703249f0e0703209f0e07031c9f2e0703189f4ed76b81c0c637db81c0c527eb81c0c527fb81c0c5281381c0c5282b81c0c5285381c0c4288b81c0c328eb81c0c2295381c0c1299b81c0c029cb81c0bf29f381c0bd2a1b81c0bc2a3b81c0bb2a5381c0ba2a7381c0b92a8b81c0b82aa381c0b82abb81c0b82ad381c0b82ae381c0b92afb81c0b92b0b81c0ba2b1b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨80,88,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27121 :=
  Segment.checked (readColumns 256 0x85381c04a283b81c049281b81c04727fb81c04627db81c09349914dece0702492444378381c0b95ca492443474381c0d76bb359ab95ca45224266d9045cce0701049dae0701049e4e0701009f0e0701009f8e070100a00e070104a0ae070104a10e070104a18e070108a20e07010ca26e070110a2ce070114a32e070118a38e07011ca3ee070120a44e070128a4ae070130a4ee070134a52e07013ca54e070148a58e070150a5ce070158a5ee070164a62e07016ca64e070178a66e070184a68e070190a6ae0701a0a6ce0701aca6ce0701bca6ee0701cca6ee0701d8a70e0701eca72e0701fca74e07020ca7724924361ae07022127724924361ae0702312792592c3a1ce0702452772492462310d86b81c09559d46a20e070268e71349a4c6632b95c7a10e07027da6b2c9648e06e0702911fee0702a49f6e0702b89f0e0702d09eae0702e4a632c79381c0bf39ac99dee070314e6f2175b81c0cc39c46dcee070350e731419c43c66f0b19b41866902199bf4662fa197bdc65af5195bd0650f31933cc648f3190bd063cf518dbdc62ef91893f061304100000000000000006cb005bebc172381c0ba274381c0ba275b81c0b9277381c0ba278381c0bb278b81c0bc279381c0bd279381c0bf278b81c0c2278381c0c4276b81c0c8275b81c0cb274381c0d0272b81c0d62007c3d8602e3182b81c0dd284381c0d9285381c0d6286381c0d2287381c0cf288381c0cc288b81c0c9289b81c0c628a381c0c328ab81c0c028b381c0bd28b381c0ba28bb81c0b828bb81c0b528c381c0b228c381c0b028c381c0ad28c381c0ab28c381c0a828bb81c0a628bb81c0a328b381c0a128b381c09f28ab81c09d289b81c09b289381c09a288b81c098288381c097287381c095286381c094285b81c093284b81c092283b81c090282b81c08f281b81c08f280381c08e27f381c08d27e381c08c27cb81c08c27b381c08b279b81c08b277b81c08b276381c08b274381c08b272381c08c26f2305a48c164a305c8e070379888d378b81c0d860a38df4e07034988aa5523d202e07033198b85c291488f584381c0cc662e170a45224161ae0702e170a4522693490589b81c0b95ca44e2ee0702e5729138e381c0b95ca44e40e0702e57292392381c0ba5d24ce50e0702e97494395b81c0bb5da54e5ce07025ca64e070260a6ae070268a6ee070270a74e070278a7ae070280a7ee070288a82e070290a88e070298a8ce0702a0a8ee0702aca92e0702b4a96e0702c0a98e0702cca9ae0702dca9ae0702e8a9ce0702f4a9ce070300a9ce070310a9ce07031ca9ae070328a9ae070334a98e070344a96e070354a94e070360a90e070370a8ce11a2398682ec19f3cc672fb19a41465712100000074391c8e070371b8d8475b95cae070369b4d447739dcee070365b2d24783a1d0e070361b0d04793a5d2e07033cde8ea75381c0cd37b3add6e07032cdf0ec76381c0ca37d381c0c827eb81c0c727fb81c0c5280b81c0c4282381c0c2283b81c0c1284b81c0c0286b81c0bf288381c0bf28ab81c0be28cb81c0bd28fb81c0bb292b81c0ba296b81c0b829a381c0b629db81c0b42a1381c0b22a3b81c0b02a5b81c0af2a7b81c0ad2a9b81c0ac2ab381c0ab2ad381c0ab2aeb81c0aa2b0381c0aa2b1381c0aa2b2b81c0aa2b4381c0ab2b5381c0ac2b6381c0ad2b7b81c0ae2b8b81c0b02b9b81c0b22ba381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨88,96,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27303 :=
  Segment.checked (readColumns 256 0x216e070130a12e07012ca0ce070124a04e0701209fce0701189f4e07024d264537ab81c09249110ddee0702e572924910d1cce07035daecd66ae572924910d9b642173b81c041277381c041279b81c04127c381c04127e381c041280b81c041282b81c041284381c042286381c043288381c043289b81c04428b381c04528cb81c04628e381c04728fb81c049291381c04a292b81c04c293b81c04e294b81c050295b81c052296381c054297381c056298381c059298b81c05b299381c05e29a381c06129ab81c06429ab81c06829b381c06b29bb81c06f29bb81c07329c381c07729cb81c07b29d381c07f29db81c08329e43a1ce070220e7b0e87381c08c39ec964b0e87381c09149e4964b198cc3a1ce070259677289447e3f1a8d45a26e070269a731b84b81c09f39bcae572081b81c0a449ac99fee0702a4e692b7db81c0af399cb1eee0702d0e692a7a381c0ba39b49de2e0702fce712277381c0c639cc75d6e070334e751873381c0d639d4446750c19c42066f0319b3f8668fa1993d8660f41973c8658f11953c0650ef1933bc646f01903c463af218d3cc62ef61893e4618fe100000000000000006d3085c0bf172381c0bd274381c0bc276381c0bc277381c0bd277b81c0be278381c0bf278381c0c1277b81c0c3277381c0c6276381c0c9275381c0cd273b81c0d1272381c0d820007fb88606e070374a0ce070364a10e070354a14e070348a18e07033ca1ce070330a1ee070324a22e070318a24e07030ca26e070300a28e0702f4a2ae0702e8a2ae0702dca2ce0702d4a2ce0702c8a2ce0702bca2ce0702b4a2ce0702a8a2ce0702a0a2ce070298a2ae07028ca2ae070284a28e07027ca26e070274a24e07026ca22e070268a20e070260a1ce070258a1ae070254a16e070250a12e070248a10e070244a0ce070240a08e07023ca04e0702389fee0702349fae0702349f4e0702309f0e07022c9eae07022c9e4e07022c9dce07022c9d6e07022c9cee07022c9c6e07022c9b88b167a2c58e8b174381c0dc61a30de8e07035d828d37e381c0d1622a5528e481b81c0cc662dd6ea351a39612e07033198b85c291488f587b81c0b85c291489a4d23d628e0702e1709038cb81c0b85c240e3ae0702e17090390b81c0b95ca44e4ae0702e57292394b81c0ba5d24ce5ae0702e97494398381c0bb5da54e66e07025ca6ce070264a72e07026ca78e070274a7ce07027ca82e070284a86e07028ca8ae070294a8ee07029ca92e0702a4a96e0702b0a9ae0702bca9ce0702c8a9ee0702d4a9ee0702e4aa0e0702f0aa0e0702fcaa0e070308aa0e070314aa0e070324a9ee070330a9ce07033ca9ae07034ca98e070358a96e070368a92e070378a8ee31a23a4684ef19f3d8674ff19a428651191000071381c0dd274381c0dc6e35cdd6e070369b4d437739dcee070365b2d14783a1d0e070361b0d04793a5d2e07035daece47a3a9d4e070334deceb75b81c0cb37c3b1d8e070328df4ed76b81c0c837e381c0c727f381c0c5280381c0c4281381c0c2282b81c0c1284381c0c0285b81c0bf287381c0bf289381c0be28b381c0bd28db81c0bc291381c0ba294b81c0b9298b81c0b729cb81c0b52a0381c0b32a3381c0b12a5381c0b02a7381c0af2a9381c0ae2aab81c0ad2acb81c0ac2ae381c0ab2afb81c0ab2b1381c0ab2b2381c0ab2b3b81c0ac2b4b81c0ad2b6381c0ae2b7381c0af2b8381c0b12b9381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨80,96,288,320,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26327 :=
  Segment.checked (readColumns 256 0x80b81c05327fb81c05127eb81c04f27d381c0974b934deee0702592c4c379b81c0954a928ddce0702ed76954a9251cee07035daecd66ae974944a1219b24716c9185cce0701189d8e0701149e2e0701149ece0701149f4e0701149fce070114a04e070114a0ae070118a12e070118a18e07011ca1ee070120a24e070124a2ae070128a30e07012ca36e070130a3ce070138a42e07013ca46e070144a4ce07014ca50e070150a54e070158a58e070164a5ce07016ca60e070174a64e070180a66e07018ca68e070198a6ae0701a4a6ce0701b4a6ce0701c0a6ee0701d0a70e0701e0a74e0701f0a76e070200a7ae070214a7f2793c3e1ee0702252831088381c08e3a0c4220e070248e851188b81c0973a14a6531d8ec4622e0702716851485b81c0a13a14de6f2c9645e08e0702996852d96c65fce0702b12852f97c71f4e0702c52871e7b381c0b73a1c79e4e0702f4e891c77b81c0c33a2469d8e07032ce8b1673b81c0d43a2c4868b0d1a2420687031a13f4682f719fbc467ced19eba4676e719d390670e319bb8466ae0199b80662e0198381c0de297381c0de296381c0de295381c0de293b81c0de292b80646e019038063ce118db8c630e518a39c61ee91853b0608f01000000000000071b81c0de271b81c0d2272381c0d2272b81c0d2272b81c0d4272381c0d6271b81c0da20000000000077b81c0dc27ab81c0d727c381c0d227e381c0cf27f381c0cb280b81c0c8281b81c0c4282381c0c1283381c0be283b81c0bb284381c0b8284b81c0b5285381c0b2285381c0af285b81c0ad285b81c0aa285b81c0a7285381c0a5284b81c0a3284b81c0a2284381c0a0283b81c09e283381c09d282381c09b281b81c09a280b81c099280381c09727f381c09627e381c09527d381c09427c381c09327ab81c093279381c092278381c091276b81c090274b81c090272b81c08f27023c5ac8e1652345868c1602305cee0703757e8c37a381c0d76029d4e8d47e381c0d162aa5528d482381c0cc6631d8ec2612dd6ea251235e14e07033198b75ba39220e0702dd6e8e38ab81c0b75ba38e34e0702dd6e8e38f381c0b75ba38e46e0702e1708f393b81c0b85c240e56e0702e57291397381c092299381c09429ab81c09529c381c09729db81c09829f381c09a2a0b81c09c2a1b81c09d2a3381c09f2a4381c0a12a5381c0a32a6381c0a52a7381c0a82a8381c0ab2a8b81c0ae2a9381c0b12a9b81c0b42aa381c0b72aa381c0ba2aa381c0bd2aab81c0c02aa381c0c42aa381c0c72aa381c0ca2a9b81c0ce2a9381c0d12a8b81c0d52a8381c0d92a7b81c0dd2a6b84696e71a4bb468cf51a1bf467f0619cc406631c10071381c0dd274381c0d6275b81c0d2276b81c0d0277b81c0ce278b81c0cd279b81c0d66b32cdeae070355aaca37b381c0d56ab28deee0703249f2e0703209f4e0703189f6e0703149f8e0703109faf57abb9dce07030d1fcef77b81c0c237fbbddee070304e00f078381c0c1380b81c0c0281b81c0c0282b81c0bf283b81c0bf285381c0bf286b81c0bf289b81c0c028e381c0c0296b81c0bf29c381c0bf29fb81c0be2a2b81c0be2a5381c0bd2a7381c0bc2a9381c0bb2ab381c0bb2acb81c0ba2ae381c0ba2afb81c0ba2b1381c0ba2b2381c0ba2b3b81c0bb2b4b81c0bc2b5b81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨80,88,256,288,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 28313 :=
  Segment.checked (readColumns 256 0x214e070108a0ee070100a08e0700fca00e0700f89f8e07023d1e3d37bb81c08e470f0de2e0702dd6e8e470ed1d0e070359accc662dd6e8d468e99b63a173381c039276b81c039279381c03927bb81c03927e381c039280381c039282381c039284381c03a286381c03b288381c03b289b81c03c28bb81c03d28d381c03e28eb81c040290381c041291b81c043292b81c044293b81c046294b81c048295b81c04a296b81c04d297b81c04f298381c051299381c054299b81c05729ab81c05a29b381c05d29bb81c06029bb81c06429c381c06729cb81c06b29d381c06f29db81c07329e381c07729ec3a1ce0701f0e7b0e87381c08039ec3a1ce070214e770d86b81c08939d4d2692e9748e470d86b81c08e69c4c2612994c6e28e07024d66b2986381c098384381c09d282381c0a2280381c0a827eb81c0ad29bcb1f2e0702cce75277b381c0b939dc89e4e070300e791d77381c0c739ec5dd2e070344e7d1019ec286790619dc0c672ff19c3f466cfb19abe4666f8198bdc65ef6196bd8654f61943dc64af81913e463efa18e3f062eff189410400000000000001a4bc16cae05beb6171b81c0b5273b81c0b4275381c0b5276b81c0b5277b81c0b6277b81c0b8278381c0ba278381c0bc277b81c0bf277381c0c2276b81c0c5275b81c0c9274381c0ce272b81c0d420007e3a4600e1181b81c0dd283381c0d9284381c0d6284b81c0d2285b81c0cf286381c0cc287381c0c9287b81c0c6288381c0c3288381c0c1288b81c0be289381c0bb289381c0b8289381c0b6289b81c0b3289b81c0b0289b81c0ae289b81c0ab289381c0a9289381c0a7288b81c0a4288b81c0a2288381c0a0287b81c09f287381c09d286b81c09b285b81c099285381c098284381c097283b81c095282b81c094281b81c093280b81c09227fb81c09127eb81c09027d381c08f27c381c08f27ab81c08e279b81c08e277b81c08d276381c08d274b81c08d272b81c08e2702385b48e168a385928e172b81c0dd61a3cde8e0703597e9037eb81c0d15ea48e0ae0703258aac5624d216e0702e974a753a51222e0702ed76a85425522ce0702ed76a954a81409658db81c0bb5daa552a050259640e0702ed76a954a81409b4da653296792381c0bc5e25ce50e0702f17897396381c0bc5e260e60e0702f57a99399b81c0bd5ea68e6ce070270a74e070274a7ae07027ca7ee070284a84e07028ca88e070294a8ee07029ca92e0702a4a96e0702aca9ae0702b4a9ee0702c0aa0e0702ccaa2e0702d8aa4e0702e4aa6e0702f0aa6e0702fcaa8e070308aa8e070318aa8e070324aa6e070330aa6e070340aa4e07034caa2e07035caa0e07036ca9ee01a6b8c698e81a4bb468ef31a23e46810019dc1c66b1110000075395cae07036db6d5477b9dcee070361b0d0479ba5d2e07035daecd47b3add6e070359accb47c3b1d8e070355aac947dbb5dae070351a8c747f3bddee07034da6cc66315600f078381c0c4381b81c0c2282b81c0c0284381c0be285b81c0bc287381c0ba288b81c0b928ab81c0b728c381c0b628eb81c0b5291381c0b4294381c0b3297b81c0b229b381c0b129eb81c0b02a1b81c0af2a4b81c0ad2a7b81c0ac2a9b81c0ab2abb81c0aa2ad381c0a92aeb81c0a92b0381c0a82b1b81c0a82b3381c0a82b4b81c0a82b6381c0a82b7381c0a92b8381c0aa2b9b81c0ab2bab81c0ac2bbb81c0ad2bcb81c0af2bdb81c0b12be381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨80,88,256,288,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27524 :=
  Segment.checked (readColumns 256 0x214e0700f8a0ee0700f4a08e0700eca00e0702351a3a37e381c08d468e4deee0702311838378b81c0b65b2311837474381c0d66b32d96b65b22d163666d0d85cae0700d49d8e0700d49e4e0700d49eee0700d49f8e0700d4a00e0700d4a08e0700d8a10e0700d8a18e0700dca1ee0700e0a26e0700e4a2ce0700e8a32e0700eca38e0700f0a3ee0700f8a44e0700fca48e070104a4ce07010ca50e070114a54e07011ca56e070124a5ae070130a5ce070138a5ee070144a62e070150a64e07015ca64e070168a66e070174a66e070184a66e070190a66e0701a0a66e0701b0a64e0701c0a64e0701d4a651d8ec2612e0701e525f1b8dc1e0ee0701f923ce070208a2ee07021ca24e070230a1ce070244a14e070258a0ee07026ca06e070284a00e0702989fae0702b09f4e0702c89eee0702e09e6e0702fca6d2777b81c0c639cc79d2e070340e751619d4446730d19c42866f0719ac1066902199400660ff1973f8658fe1953f4650fe192bf8646ff1904006390218c410625091000000000000000692e45b2b516f2cc5c6e0702c89cce0702c89d2e0702cc9d8e0702cc9dae0702d49dce0702d89dce0702e09dce0702ec9dce0702f49dae0703049d8e0703109d4e0703209d0e0703349cce07035080001ece817db845fce070374a02e070364a06e070358a0ae07034ca0ce070340a0ee070334a12e070328a14e07031ca16e070310a16e070308a18e0702fca18e0702f0a1ae0702e4a1ae0702dca1ae0702d0a1ae0702c8a1ae0702bca1ae0702b4a1ae0702aca18e0702a4a18e070298a16e070290a14e07028ca12e070284a10e07027ca0ce070278a0ae070270a08e07026ca04e070268a00e0702609fee07025c9fae0702589f6e0702549f2e0702549ece0702509e8e07024c9e4e0702489dee0702489d8e0702489d2e0702489cae0702489c09216ea4c5ac93166a4c58a94172b81c0dd5fa54deae070359729637f381c0d15b260e0ce0703316a9a386381c0c45f2b55a9c489381c0bf5fab95c9d48c381c0bf5fab95ca65327563ae0702fd7eae572994ca251275a44e070274a4ce070270a54e070270a5ce070274a64e070274a6ae070278a72e07027ca78e070284a7ee070288a82e070290a88e070298a8ee07029ca92e0702a4a96e0702aca9ae0702b4a9ee0702c0aa2e0702c8aa6e0702d4aa8e0702e0aaae0702ecaaae0702f8aace070304aace070314aace070320aace07032caace070338aace070348aaae070358aa8e070364aa6e070374aa4e11a839869ceb1a63c0692f51a33f06870219f42866f1410000075b95cae070369b4d44783a1d0e070361b0cf47a3a9d4e070359accc47bbadd6e070355aac947d3b5dae070351a8c747ebb9dce07034da6c54803c1e0e070349a4c34813c5e2e070345a2ca6530960ae070341a0c864301210e07033d9ec763b0d86be585b81c0bc286b81c0ba288381c0b928a381c0b728bb81c0b528db81c0b428fb81c0b3292381c0b2295381c0b1298b81c0b029c381c0b029fb81c0af2a3381c0ae2a6381c0ad2a9381c0ac2ab381c0ab2ad381c0ab2aeb81c0aa2b0b81c0aa2b2381c0a92b3b81c0a92b5381c0a92b6381c0a92b7b81c0a92b9381c0aa2ba381c0aa2bb381c0ab2bcb81c0ac2bdb81c0ae2beb81c0af2bf381c0b12c0381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨88,96,256,288,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28482 :=
  Segment.checked (readColumns 256 0x86381c044284b81c043283381c041281b81c04027fb81c090480fcdf6e07023d1e3d37b381c0b75ba391c3c477b81c0cc662dd6e8e470f15cce07036db6d66b33198b75ba391c3b76d0e85cee0700e89dae0700e49e6e0700e49f0e0700e49f8e0700e4a00e0700e8a0ae0700e8a10e0700e8a18e0700eca20e0700f0a26e0700f4a2ce0700f8a34e0700fca3ae070100a40e070104a46e07010ca4ae070114a50e070118a54e070120a56e07012ca5ae070134a5ee07013ca62e070148a64e070150a68e07015ca6ae070168a6ce070174a6ee070180a70e070190a72e0701a0a74e0701aca74e0701bca76e0701cca7b0e87381c07739ec3a1ce0701f0e7d0f87b81c08039ec3a1ce070214e790e87381c08a39dcd66b2f97c92490d86b81c08e69ccb65b229145e2f0c86381c09369c4961ae070260e6d2c83b81c09d39acbe06e07028ce6d2e80381c0a839c4b1f8e0702b8e75287cb81c0b439dc91eae0702e8e7b2079381c0c139f469dae070324e7d1473b81c0d339fc3467d0819ec106790019d3f4672fa19bbe066af719a3d4664f41983d065cf4195bd0652f4193bd0648f5190bd863cf818dbe862efd188c04400000000000001a6bf16daec5c0b9172381c0b8273b81c0b8275b81c0b8276381c0b9276b81c0ba277381c0bc277381c0be277381c0c1276b81c0c3275b81c0c7275381c0cb273b81c0d0272b81c0d620007cba05fce0180b81c0dc281b81c0d9282b81c0d5283b81c0d2284b81c0cf285381c0cc286381c0c9286b81c0c6287381c0c3287b81c0c0287b81c0be288381c0bb288381c0b8288b81c0b5288b81c0b3288b81c0b0288b81c0ae288b81c0ab288b81c0a9288381c0a6288381c0a4287b81c0a2287381c0a0286b81c09e286381c09c285b81c09b285381c099284381c098283b81c096282b81c095282381c094281381c093280381c09227f381c09127db81c09027cb81c08f27bb81c08e27a381c08d278b81c08d277381c08d275b81c08c274381c08c272381c08d26fa345b08d167a3458e8d174b81c0db60a38dece0703557c8f37fb81c0d05ea40e0ce0703359ac361ae57292586b81c0ba5d29d4e93489b81c0ba5d29d4e9448c381c0ba5d29d4e9e4f25163ae0702ed76a85427d3e95590b81c0bb5da54e4ce0702ed7695395381c0bb5da58e5ce0702f17897398b81c0bc5e260e6ae0702f57a9939c381c09a29db81c09c29f381c09e2a0b81c0a02a2381c0a12a3381c0a32a4381c0a52a5b81c0a72a6b81c0a92a7b81c0ac2a8381c0ae2a9381c0b12a9b81c0b42aa381c0b82aab81c0bb2aab81c0be2ab381c0c12ab381c0c42ab381c0c72ab381c0cb2aab81c0ce2aab81c0d22aa381c0d52a9b81c0d92a9381c0dd2a838469ee61a6ba8694f01a43d4688fc1a0c0c6790b19ac504001c6e0703709d6e572b81c0da6d34d1dee773b81c0d86c33d1e6e974b81c0d66b3311eaea75381c0d56ab291f0ec76381c0d46a3211f6ed76b81c0d46a31d1faee77381c0d369b3198c55803c1e0e070349a4cb65b0d604f178b81c0c2382381c0c0283b81c0be285381c0bc286381c0ba287b81c0b9289b81c0b728b381c0b628d381c0b528fb81c0b4292b81c0b3295b81c0b2299b81c0b229db81c0b12a1381c0af2a4381c0ae2a7381c0ad2a9381c0ac2ab381c0ab2acb81c0aa2ae381c0aa2afb81c0a92b1381c0a92b2b81c0a92b4381c0a92b5b81c0a92b6b81c0aa2b8381c0aa2b9381c0ab2ba381c0ad2bb381c0ae2bc381c0b02bd381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨88,96,256,288,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27637 :=
  Segment.checked (readColumns 256 0x218e070104a12e0700fca0ce0700f4a06e0702391c3c37fb81c08e470ecdf6e0702351a3a37b381c0b75ba351a39477b81c0cb65ad96c8c460e15cce07036db6d66b32d96b65b231183776d0d85cee0700d89dae0700d89e4e0700d89eee0700d89f8e0700d8a00e0700d8a08e0700d8a10e0700dca18e0700dca1ee0700e0a24e0700e4a2ce0700e8a32e0700eca38e0700f4a3ee0700f8a42e070100a48e070104a4ce07010ca50e070114a54e07011ca56e070128a5ae070130a5ce070138a60e070144a62e070150a64e07015ca66e070168a66e070174a66e070184a66e070194a68e0701a4a68e0701b4a68e0701c4a68e0701d4a690a85381c0793994763b0984b81c07e496c8e44e07020ce2ee07021ca24e070230a1ae070244a14e070258a0ce070270a06e070284a00e07029c9fae0702b09f4e0702c89ece0702e4a692c79381c0c039c48ddce070320e751b74381c0d339dc4c6770e19d42c6730719bc1066d0219a3fc666fe198bf065efb196bec656fa194be864efb1923ec644fc18fbf4636ff18c40462505100000000000000069aec5b4b816fad85c6e0702d89cee0702d89d4e0702d89d6e0702dc9d8e0702e49dae0702ec9dae0702f49dae0702fc9d8e0703089d6e0703189d2e0703289cee07033c9cae07035880001e6e817cb845f8e0703749fee070364a02e070358a04e07034ca08e070340a0ae070334a0ee070328a10e07031ca12e070310a12e070304a14e0702fca16e0702f0a16e0702e4a16e0702dca16e0702d0a16e0702c8a16e0702bca16e0702b4a16e0702a8a16e0702a0a14e070298a12e070290a10e070288a0ee070284a0ce07027ca0ae070274a08e070270a04e070268a02e0702649fee0702609fae07025c9f6e0702589f2e0702549eee0702509eae07024c9e6e07024c9e0e0702489dce0702449d6e0702449cee0702449c8e0702449c09116da485a89216524858693175381c0db5ea50deee0703557095380381c0d05aa5ce0ee07032d6a99387381c0cf67af57aac56269628e0702f97cad56a6d232e0702f97cad56a954a9c58f381c0be5f2b55aa552a85429c691b81c09c293b81c09b296381c09b298381c09b299b81c09c29bb81c09d29d381c09e29eb81c0a02a0381c0a12a1b81c0a32a3381c0a42a4381c0a62a5b81c0a82a6b81c0aa2a7b81c0ac2a8b81c0ae2a9b81c0b12aab81c0b42ab381c0b72abb81c0ba2abb81c0bd2ac381c0c02ac381c0c32acb81c0c62acb81c0c92ac381c0cd2ac381c0d02abb81c0d42abb81c0d72ab381c0db2aa3806a6e31a8ba069eed1a6bc8694f81a3bf86870519f43466f17100071b81c0dc276399cce070365b2d24783a1d0e07035daece47a3a9d4e070359accb47bbadd6e070351a8c847d3b5dae07034da6c647ebb9dce07034da6c547fbbddee070349a4c34813c5e2e070345a2c964b05608f279381c0c0383b81c0be284b81c0bc286381c0ba287b81c0b9289381c0b728ab81c0b528cb81c0b428e381c0b3290b81c0b2293b81c0b1296b81c0b029ab81c0b029eb81c0af2a2b81c0ae2a5b81c0ad2a8b81c0ad2aab81c0ac2acb81c0ac2ae381c0ab2b0381c0ab2b1b81c0aa2b3381c0aa2b4b81c0aa2b6381c0aa2b7381c0aa2b8b81c0ab2b9b81c0ab2bb381c0ac2bc381c0ad2bd381c0af2be381c0b02bf381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨80,88,288,320,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 26661 :=
  Segment.checked (readColumns 256 0x208e070120a04e0701189fee070249244437e381c0924910cdf2e070245224137a381c0b85c2412040477b81c0b85c241203f474381c0d66b33198b85c23d1e3e66d231183d272b81c03d275b81c03c278381c03c27ab81c03c27d381c03c27f381c03c280b81c03c282b81c03c284b81c03d286381c03e287b81c03e289381c03f28ab81c04028c381c04128db81c04328eb81c044290381c046291381c047292381c049293b81c04b294b81c04d295b81c04f296381c052297381c054297b81c057298381c05a298b81c05d298b81c060298b81c063298b81c067298b81c06b298b81c06f298b81c073298381c077297b81c07b297381c0802984ba42e070210e30e070224a24e070238a1ae07024ca12e070260a0ae070274a02e07028c9fae0702a09f4e0702b89eee0702d0a792d7a381c0ba39fc9de2e070304e812276b81c0c93a146dd0e070348e87141a1c3c6850a1a1410682fe1a03e467ef419f3c467aee19e3b0676ea19d3a4670e719bb9866ae519a390664e419838c65ee3196b8c656e3194b8c64ee4192b90644e519039863ae718d3a062ce9189bac61eed185bbc60cf117f3dc40000001aec9171b81bada6d351a8c7472b81c0c6273381c0c7273b81c0c8273b81c0ca274381c0cc273b81c0cf273381c0d2272b81c0d7200000000000076b81c0dd278b81c0d827ab81c0d427bb81c0d027cb81c0cc27db81c0c927eb81c0c627f381c0c327fb81c0c0280381c0bd280b81c0ba280b81c0b7281381c0b5281381c0b2281381c0b0281381c0ae281381c0ab280b81c0a9280b81c0a8280381c0a627fb81c0a427f381c0a227eb81c0a127e381c0a027d381c09e27cb81c09d27bb81c09c27b381c09b27a381c09a279381c099277b81c098276b81c098275b81c097274381c096272b81c0962702585ba9516aa54594941612505c8e0703797a94379b81c0d75c254df8e07034d6e96382381c0cd5c258e16e0703399cc562b0d86c160af178aa5525e222e0702f178aa5525d22ee0702ed76a954a81409658e381c0bb5da58e42e0702ed7695392b81c0bb5da54e54e0702ed7695397381c0bb5da54e62e0702ed769639ab81c0bc5e25ce72e070260a78e070264a7ee07026ca84e070270a8ae070278a90e070280a94e070284a9ae07028ca9ee070294aa2e07029caa6e0702a8aaae0702b0aace0702bcaaee0702c8ab0e0702d4ab2e0702e0ab4e0702ecab4e0702f8ab6e070304ab6e070314ab4e070320ab4e07032cab4e070338ab2e070348ab0e070358aaee070364aace070374aa8e11a93986a0ec1a73c8696f91a44046870a19f4506692110074381c0d5276381c0d0277b81c0cc279381c0ca27a381c0c827b381c0c627c381c0d369b14df4f379bb5dae070349a4c457db81c0d26930cdfaf57abb9dce070345a2c257fbddeeef77b81c0d168b05600f078381c0d06832190c05813c5e2e070341a0c8642fd606f178b81c0be382bc9e4e0702f4e0cf379b81c0bc384381c0bb285381c0bb285b81c0ba287381c0ba288381c0b928a381c0b928c381c0b928fb81c0b9296b81c0b929e381c0ba2a2381c0ba2a5381c0b92a7b81c0b92aa381c0b92ac381c0b82ae381c0b82afb81c0b72b1381c0b72b3381c0b72b4381c0b72b5b81c0b72b7381c0b72b8381c0b72b9381c0b82bab81c0b92bbb81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨88,96,288,320,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26714 :=
  Segment.checked (readColumns 256 0x82b81c04a281b81c049280b81c0944a11cdfce07024d264537db81c09249110df0e0702452242379b81c0b95ca452241477381c0cc662e17090481015cae070371b43f36c8f85cce0700f89d8e0700f49e2e0700f49eae0700f49f4e0700f09fce0700f4a02e0700f4a0ae0700f4a10e0700f8a18e0700f8a1ee0700fca24e070100a2ae070104a30e070108a34e07010ca3ae070114a3ee070118a44e070120a48e070128a4ce070130a50e070138a54e070140a58e070148a5ce070150a5ee07015ca60e070168a62e070174a62e070180a62e070190a64e07019ca64e0701aca64e0701bca62e0701cca62e0701dca62e0701f0a67289447a3d0984b81c08059a4a6531f8fc2a14e0702156672a8c381c089389381c08e286b81c093284381c099282381c09e280381c0a327eb81c0a927d381c0af29ccc5eee0702d4e7b2b7a381c0bb3a0495e0e070308e832076381c0ca3a1c65cee070354e87121a1c34687081a1408682fc1a03d867ef219f3bc67aec19e3a8676e819d39c670e519bb9066ae319a388664e2198b8465ee1196b84656e1194b8464ee1192b88646e2190b8c63ce418d39462ee618a3a0620e91863ac610ed181bc05f6f51000000071381c0de6b338dc8e070379bcdb6db59accb572b81c0ca273381c0cb273b81c0cc273b81c0ce273b81c0d1273381c0d4272381c0d92000000000000076b81c0da278b81c0d527a381c0d127b381c0cd27c381c0ca27d381c0c627db81c0c327eb81c0c027f381c0bd27f381c0bb27fb81c0b8280381c0b5280381c0b2280381c0b0280381c0ae280381c0ac27fb81c0aa27fb81c0a827f381c0a627eb81c0a427e381c0a327db81c0a127d381c0a027cb81c09e27bb81c09d27b381c09c27a381c09b279381c09a278381c099277381c098276381c098274b81c097273381c097271b81c0962702585b49516925458e941602505d0e070371769437ab81c0d65ba54dfce0703496c95383381c0cc5c258e1ae0703399cc562aed76a954a59a26e0702ed76a954a59230e0702ed76a954a81409658eb81c0bb5daa1509f4fa693495691381c0bb5da54e4ee0702e97494395b81c0ba5d250e5ee0702e97494399b81c0bb5da54e6ee0702ed769639d381c09729eb81c0992a0b81c09a2a2381c09b2a3381c09d2a4b81c09f2a6381c0a02a7381c0a22a8381c0a42a9b81c0a62aab81c0a92ab381c0ab2ac381c0ae2acb81c0b12ad381c0b42adb81c0b72ae381c0ba2ae381c0bd2ae381c0c02aeb81c0c32ae381c0c72ae381c0ca2ae381c0cd2adb81c0d12ad381c0d42acb81c0d82ac381c0dc2abb806aae41a9ba86a2f01a73d8696fe1a441c6870f19ec6465f2a171b81c0dc274b81c0d3276b81c0cf2783b9dcec763a1d0e0703315e4e0703249e8e07031c9ece0703189f0e0703109f4e070349a4c337e3d5eaee77381c0d168b095fae070345a2c137fbddeeef77b81c0d168b05600f87c3c1e0e070341a0c0580be1f0f078381c0d06832190bf681bc5e2e0702f8e08f279381c0bd382bc9e4e0702f0e0ef379b81c0bb384381c0bb285381c0ba286381c0b9287381c0b9288b81c0b928a381c0b928cb81c0b9291381c0ba29a381c0ba2a044220e0702e8e8f1389b81c0ba3a6b81c0ba2a9381c0ba2ab381c0b92ad381c0b92af381c0b82b0b81c0b82b2381c0b82b3b81c0b82b5381c0b82b6b81c0b82b7b81c0b82b8b81c0b92ba381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨80,96,320,352,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 28518 :=
  Segment.checked (readColumns 256 0x1f8e0701b49f6e0701a89f2e0701a09eee0701989e8e0701909e0e0702894463376381c0c160a854261473381c0d06830180a0501815b85e16da71385d273381c05d276381c05c278b81c05b27ab81c05b27cb81c05a27eb81c05a280b81c05a282381c05a284381c05a285b81c05b287b81c05b289381c05c28ab81c05c28c381c05d28e381c05e28fb81c05f291381c060292b81c062294381c063295b81c064296b81c066298381c068299b81c06929b381c06b29c381c06e29d381c07029e381c07329f381c0752a0381c0782a1381c07b2a2381c07e2a3381c0812a4381c0842a5381c0882a5b81c08b2a6b81c08f2a7381c0932a8381c0972a8b81c09c2a946632e070280ea7198cb81c0a53aa46a34e0702a8ea91a8d381c0af3aac6a34e0702d0eab1a8d3f5fae0702e52ab379bc6a34fd7eb81c0bf5aacde6f1a8d3f5faf57abb9dce070315eab2592bd5d6e0703312a92592bddcae0703552a8f91aa3dc6a6f21a93946a2e070374aa0e070364a9ce070354a9ae070348a98e07033ca94e070334a90e07032ca8ee070324a8ae07031ca86e070314a84e070310a80e070308a7ce070304a78e070300a74e070300a70e0702fca6ce0702f8a66e0702f8a62e0702f8a5ee0702f8a58e0702f8a54e0702f8a4ee0702f8a46e0702fca40e070300a38e070308a32e07030ca2ae070314a22e07031ca1ae070328a12e070334a0ae07033ca02e07034c9fae0703589f0e0703649e6e0703749d6e11000703785c4e0703789c4e0703789c6e0703749c6e0703749c6e0703749c4e070378800000000001dee0703689ece0703549f6e070340a00e070330a06e070324a0ce070314a12e070308a16e0702f8a1ae0702eca1ee0702e0a20e0702d0a22e0702c4a24e0702b8a26e0702aca28e0702a0a28e070294a28e070288a26e070280a26e070274a24e07026ca22e070264a22e07025ca1ee070254a1ce07024ca1ae070248a16e070240a14e070238a10e070234a0ce07022ca08e070228a04e0702209fee07021c9fae0702189f4e0702109eee07020c9e8e0702089e0e0702049d8e0702009cee0701fc9bc7e1681f45a0a6531f09cce070375a6a7539ed1e2e070351a8c763ab95c7b57cb81c0c763ab55a7a480381c0c763ab55a7a483381c0ad569e8e18e0702b55a7a388b81c0ad569e8e2ce0702b95c7b38d381c07c28f381c07d291381c07e292b81c080294b81c081296381c083297b81c084299b81c08629ab81c08729c381c08929db81c08b29eb81c08d2a0381c08f2a1381c0902a2b81c0922a3b81c0952a4b81c0972a5b81c09a2a6381c09d2a6b81c0a02a7381c0a32a7b81c0a62a8381c0a92a8b81c0ac2a8b81c0af2a8b81c0b22a9381c0b62a9381c0b92a9381c0bc2a8b81c0bf2a8b81c0c22a8b81c0c62a8381c0c92a7b81c0cc2a7381c0d02a6b81c0d32a6381c0d72a5381c0db2a438068eea1a23d0684fb19fc086770970378a6d0f72b81c0d7397461d0e070350dd2e0703449d6e07033c9d8e0703349dae0703309dce07032c9dee07032c9e0e07032c9e2e0703309e4e0703309e4e0703349e6e0703349e6e0703389e8e0703349e8e0703349e8e0703349e8e0703309e8e0703309e8e0703309e8e07032c9e8e07032c9e8e07032c9e8e07032c9e8e0703309eae0703309eee0703349f4e0703349fee070334a12e070330a510482381c0ca398381c0c929b381c0c729db81c0c529fb81c0c42a1381c0c32a3381c0c22a4b81c0c22a6381c0c22a7381c0c22a8b81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨80,96,320,352,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 27786 :=
  Segment.checked (readColumns 256 0x1f6e07018c9f4e0701849f0e07017c9ece07027d3e5d37a381c09e4f16cde0e0702753a5a376381c0be5f2713858473381c0d86c33d9ebe5f271385766d1585b455173381c054275b81c053278381c05327a381c05227c381c05227e381c052280381c052281b81c052283381c052285381c053286b81c053288381c054289b81c05528b381c05528cb81c05628e381c05828fb81c059291381c05a292b81c05c294381c05d295381c05f296b81c061298381c063299381c06529ab81c06729bb81c06a29cb81c06c29db81c06f29eb81c07229f381c0752a0381c0782a1b81c07b2a2381c07f2a3381c0832a4381c0872a5381c08b2a5b81c08f2a6c5a2ce070250e9d178bb81c0983a7c5e2ee070274ea1188c381c0a23a846230e07029cea3188c3f1f8e0702b12a3188c3f1f8e0702c52a3349a462310a8540e06fc7e381c0b77a94a653007b381c0bd4a94aa550378381c0c44a94ae570575b81c0cb4a9415cce070350ea5031a8bfc6a2fa1a83c469ee81a738469ae070374a98e070368a94e07035ca92e070350a90e070348a8ce070340a8ae070338a86e070334a82e07032ca80e070328a7ce070324a78e070320a74e07031ca70e07031ca6ce070318a68e070318a64e070314a60e070314a5ce070314a58e070318a52e070318a4ae07031ca44e070320a3ee070324a36e07032ca30e070330a28e070338a22e070340a1ae070348a12e070350a0ae07035ca02e0703649fae0703709f0e0703789e4e1100071381c0de271b81c0dd271b81c0dd271b81c0dd272381c0dd271b81c0dd271b81c0de200000000000000077b81c0d627ab81c0d127cb81c0cc27e381c0c827fb81c0c4280b81c0c0281b81c0bd282b81c0ba283381c0b6284381c0b3284b81c0b0284b81c0ad285381c0aa285381c0a8284b81c0a5284b81c0a3284b81c0a1284381c09f283b81c09d283381c09b282b81c09a282381c098281381c096280b81c09527fb81c09427eb81c09227db81c09127cb81c09027b381c08e27a381c08d278b81c08c277381c08b275381c08a273381c0892702205a48616521458e84173b81c0dd6529d4e84479381c0d666aa1508347db81c0c964ac9649b4da0d604e07032592b158a693482584381c0c964ac56282487381c0b158a08e28e0702c5628138c381c0b158a08e3ae0702c56282390b81c0b25920ce4ae070214a52e070218a5ae07021ca60e070224a66e070228a6ee070230a74e070234a7ae07023ca7ee070244a84e070248a8ae070250a8ee070258a92e070260a96e070268a9ae070270a9ee07027caa2e070288aa4e070294aa6e0702a0aa8e0702acaaae0702b8aaae0702c4aace0702d0aace0702dcaace0702e8aace0702f8aace070304aace070310aace07031caaae07032caa8e070338aa6e070348aa4e070354aa2e070364aa0e070378a9ce31a63ac694f51a43f468b041a0c306791571381c0de399485cee070358dd2e0703489d8e07033c9dce0703309dee0703289e2e0703249e4e0703209e6e0703209eae07031c9ece07031c9eee07031c9eee07031c9f0e07031c9f2e070351a8c737cb81c0c827d381c0c727d381c0c727d381c0c627d381c0c627d381c0c627d381c0c527d381c0c527d381c0c527d381c0c527dbb5dae070318df8e07031c9fae07031c9fce070320a02e070324a0ce070324a630884381c0c939cc3218e070320e7f0f87b81c0c73a244a24e070318e91148a381c0c53a6381c0c42a7b81c0c42a9381c0c32aab81c0c32ac381c0c32ad381c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨80,96,352,384,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 28426 :=
  Segment.checked (readColumns 256 0x79b81c07a279381c0ac561dcde4e0702a95474378b81c0a9549c8ddee0702a1506f376b81c0a7539b4dd2e07030d86a6531ad1cae070365b2d26930d86a5529a59b66816d9985cae0701949d4e0701909dce07018c9e4e0701889eae0701889f2e0701849f8e070184a00e070184a06e070184a0ce070184a12e070184a1ae070184a20e070188a26e070188a2ce07018ca32e070190a38e070194a3ee070198a46e07019ca4ce0701a0a52e0701a4a58e0701aca5ee0701b0a64e0701b8a68e0701c0a6ee0701cca72e0701d4a76e0701e0a7ae0701e8a80e0701f4a84e070200a88e07020ca8ce070218a90e070224a94e070230a98e07023ca9ce07024caa0e07025caa4e070268aa91a8d381c09e3aac6a34e07028cead1b8db81c0a83abc6e36e0702b4eb11c8e381c0b23ac47238fe7f381c0b84accea751c8e3f9fce0702f56b33a9d47238fe7f3bddee070311ab326933cddae07032d2b32793bd5cae0703552b2f71acbd86b0f01abb886aee07036caace070358aaae070348aa8e07033caa4e070330aa2e070324aa0e070318a9ce070310a9ae070304a96e0702fca94e0702f4a90e0702f0a8ce0702e8a8ae0702e0a86e0702dca82e0702d8a7ee0702d4a7ae0702d0a76e0702cca72e0702c8a6ee0702c4a68e0702c0a64e0702c0a5ee0702c0a56e0702c0a50e0702c0a4ae0702c4a44e0702c8a3ce0702cca36e0702d0a30e0702d4a28e0702dca22e0702e0a1ae0702e8a14e0702f0a0ce0702fca06e0703049fee0703109f6e0703209eee0703389e8e0703549e0e0703649d8e0703709cee0703749c8e0703749c4e0703749c4e07037880000000000000000001d4e0703549e4e0703389eee0703209f6e0703109fce0702fca00e0702eca06e0702dca08e0702cca0ae0702c0a0ce0702b4a0ce0702a8a0ee0702a0a0ee070294a0ee07028ca0ce070280a0ce070278a0ae070270a08e070268a06e070260a04e070258a00e0702509fee07024c9fae0702449f6e07023c9f2e0702389ece0702309e8e07022c9e2e0702249dce07021c9d4e0702189cae0702149b483167a0859ca8542049cce070375a4a954a011e2e070351a8c8642c160984c1fd9f0e07032190af579f91fee07032190af579f920ae0702bd5e7d385381c0af579f4e1ee0702bd5e7d38a381c0af579f4e32e0702bd5e7d38eb81c07e291381c07f293381c07f295381c080296b81c081298b81c08229a381c08329c381c08529d381c08629eb81c0882a0381c0892a1381c08b2a2b81c08d2a3b81c08f2a5381c0912a6381c0932a7381c0952a7b81c0982a8b81c09b2a9381c09e2a9b81c0a12aa381c0a42aab81c0a72ab381c0aa2abb81c0ad2abb81c0b02ac381c0b32ac381c0b62ac381c0ba2ac381c0bd2ac381c0c02ac381c0c42abb81c0c72abb81c0cb2ab381c0ce2aab81c0d22aa381c0d62a9b81c0db2a93806a2ec1a7bd469cfb1a5bf9c0de2a4c92490073381c0d64a3492490274b81c0d04a1c8e470476381c0cc4a04c6632391c1ddee0703256790a78b81c0c639c439e6e070310e69127ab81c0c2396c65ece070300deee0702fc9eee0702f89f0e0702f89f0e0702f89f0e0702f89eee0702fc9eee0703009ece0703049eae07030c9eae0703149eae07031c9eae0703249eae07032c9eae0703309eae0703309eae0703309e8e0703309e8e0703309e6e0703349e6e0703349e4e0703389e4e07033c9e2e07033c9e2e0703409e0e0703449e0e0703489e2e07034ca531679b81c0d3399421f0e070348e6f0b85bd5eae0703452790e87381c0d03a044220e070338e871188b81c0ce3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨80,96,352,384,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27551 :=
  Segment.checked (readColumns 256 0x1e4e0702a1506f379381c0a6531b0de2e0702954a69378381c0a45219cddee07030984a3519951dae07030582a25118d1d2e070345a2c160a854261572b81c0dc6c180db25e16c9745c8e07016c9d2e07016c9dae0701689e2e0701649eae0701609f0e0701609f6e0701609fce070160a04e070160a0ae070160a10e070160a16e070164a1ce070164a22e070168a28e07016ca2ee070170a34e070174a38e070178a3ee07017ca44e070184a4ae070188a50e070190a56e070198a5ce07019ca60e0701a8a66e0701b0a6ae0701bca6ee0701c8a72e0701d0a76e0701dca7ae0701e8a80e0701f8a84e070204a8ae070210a8ee070220a92e07022ca98e07023ca9d178bb81c0933a846230e07025cea5198cb81c09b3a9c6632e070280ea91a8d381c0a53aa46a34e0702a8eab379bc6a34fd7eb81c0af5ab4e2711b8dbf5fae0702d56ad389c46e36fd7ebd5eaee77381c0bb7ab4aa54ff78b81c0c24abcb2590175b81c0ca4abc09cce070350eaf001abbf46acf71ab3b46aae31aa381c0dd2aa381c0d92a9381c0d62a8b81c0d22a8381c0d02a7b81c0cd2a7381c0cb2a6b81c0c82a5b81c0c62a5381c0c42a4381c0c32a3b81c0c12a2b81c0bf2a1b81c0be2a1381c0bd2a0381c0bc29f381c0bb29e381c0ba29d381c0b929c381c0b929b381c0b8299b81c0b8298381c0b7296b81c0b8295381c0b8293b81c0b9292381c0b9290b81c0ba28f381c0bb28d381c0bd28bb81c0be28a381c0bf288381c0c1286b81c0c3284b81c0c5283381c0c7281381c0ca27f381c0ce27d381c0d427b381c0d8279381c0db277381c0dc274b81c0dc273381c0dc271b81c0dd271381c0dd20000000000000000000000073381c0d3276b81c0cb278b81c0c527ab81c0c027bb81c0bc27cb81c0b827d381c0b527db81c0b227e381c0af27e381c0ad27e381c0aa27e381c0a827e381c0a627db81c0a427d381c0a227cb81c0a027c381c09e27bb81c09c27ab81c09b27a381c099279381c098278381c096276b81c095275381c093273b81c092271b81c09026e23c59e8d16423058a8a173381c0dd63aa15089479381c0d765aa9548947d381c0ca652d1689e4f221602e07032994b45a21d20ee07032994b359a1921ae0702cd6685389381c0b259210e2ee0702c9648438e381c0b259210e42e0702c96484392b81c085294b81c086296b81c086298b81c08729ab81c08829cb81c08929e381c08b29fb81c08c2a1381c08e2a2381c08f2a3b81c0912a5381c0922a6381c0942a7381c0962a8381c0982a9381c09b2aa381c09d2aab81c0a02abb81c0a32ac381c0a62acb81c0a92ad381c0ac2adb81c0af2adb81c0b22ae381c0b52ae381c0b82ae381c0bb2ae381c0be2ae381c0c22ae381c0c52ae381c0c82adb81c0cc2adb81c0d02ad381c0d32acb81c0d72ac381c0dc2abb846acea1aa3d46a4fc1a840c69b0871381c0de3a5439cee070350e8f1275381c0cf3a1c5dd8e07032ce7b1c77b81c0c739b491e2e070310de6e0703089e8e0703009ece0702f89eee0702f49f0e0702f09f2e0702ec9f2e0702ec9f4e0702ec9f4e0702ec9f6e0702f09f6e0702f49f6e0702fc9f6e0703009f6e0703049f6e07030c9f6e0703109f6e07034da6c537db81c0c627db81c0c627d381c0c627d381c0c627cb81c0c727c381c0c827c381c0c927bb81c0c927b381c0ca27b381c0cc27ab81c0cd27a381c0ce27ab81c0cf29c469eae070340e7d107bb81c0d03a1c1df6e070340e8f1389be5f2e07033d297158abe9f4e07033d29d178bb81c0ce3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨80,96,320,352,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 26813 :=
  Segment.checked (readColumns 256 0x7d381c09d4e968df2e070271385837c381c09b4d958dece0702693454379b81c0994c948de0e0702f57a994c9451d8e0703399cbc5e261304f573381c0db6c938db04d16c9305cae07012c9d6e07012c9dee0701289e6e0701289eee0701249f6e0701249fce070128a04e070128a0ae070128a10e07012ca16e07012ca1ce070130a22e070134a28e070138a2ee07013ca34e070140a38e070148a3ee07014ca42e070154a48e070158a4ce070160a52e070168a56e070170a5ae07017ca60e070184a62e070190a66e07019ca68e0701a8a6ce0701b4a70e0701c0a74e0701cca78e0701d8a7ce0701e8a80e0701f8a84e070208a891289381c0873a344e26e07022ce91148a381c0903a4c5228e070250e93148a381c0993a54562ae070278e973d9ecc261158ac1e0efa7d381c0a47a5cb2590e81b81c0a94a64ba5d117eb81c0af4a64be5f137c381c0b54a6c55e8e0702ece9d1478381c0c23a744dd8e070324e9d1073b81c0d33a7c3069d081a740869afc1a6bd0698ec1a5b9c694e21a438068ee070370a8ce070368a8ae070360a86e070358a84e070354a82e07034ca7ee070348a7ce070344a78e070340a74e07033ca72e070338a6ee070338a6ae070334a66e070334a62e070334a5ee070334a5ae070334a54e070334a4ee070338a48e07033ca42e070340a3ce070344a36e070348a2ee07034ca28e070354a20e070358a1ae070360a12e070368a0ce07036ca04e0703749fae017cb845e0e710071381c0de271b81c0dd272381c0dc272381c0dc272381c0dc272381c0dc271b81c0dd2000000000000000000073381c0d8276b81c0d0278b81c0cb27a381c0c627bb81c0c227cb81c0be27db81c0bb27e381c0b727eb81c0b427f381c0b227f381c0af27f381c0ad27f381c0aa27f381c0a827eb81c0a627e381c0a527e381c0a327db81c0a127cb81c0a027c381c09e27bb81c09d27ab81c09c279b81c09b278b81c09a277b81c099276381c098275381c097273381c096271b81c09526ea505a6931642485849015f23c5cee0703757a8f379b81c0d75fa9d4e8e47e381c0d1622a5528e482381c0cc6631d8ec2612dd6ea251235e14e07032d96b65b28542974ba31a20e0702d96ca150a592c8b58b381c0b65b22ce36e0702d56a8a390381c0b55aa28e48e0702d96c8b394b81c0b65b230e5ae0702dd6e8d398381c08e29a381c08f29bb81c09129db81c09229f381c0932a0b81c0952a2381c0962a3b81c0982a4b81c09a2a6381c09b2a7381c09d2a8381c09f2a9381c0a22aa381c0a42ab381c0a72abb81c0aa2ac381c0ad2acb81c0b02ad381c0b32ad381c0b62adb81c0b92adb81c0bc2adb81c0bf2adb81c0c22adb81c0c62adb81c0c92ad381c0cc2acb81c0d02acb81c0d42ac381c0d72ab381c0db2aab806a6e51a93b06a0f51a6bf4695051a3c306871519dc85c4e070374dd0e0703549d6e0703409dce0703349e0e0703289e4e0703209e8e0703189eae0703149eee0703109f0e07030c9f4e0703089f6e0703089f8e0703089fae0703089fce070345a2c237f381c0d168b08dfee0703089fee070345a2c964b051fee070304a00e070304a00e070300a00e070300a00e070300a00e070300a00e070300a02f078381c0c0380b81c0c1281381c0c2281b81c0c3282b81c0c4284381c0c529d47e1ae070318e871188b81c0c63a4c5228e070318e9b168b381c0c63a8c6230e070314eab1a8d381c0c53ac47238e070314eb71d8eb81c0c43af47e3ee070310ec32090381c0c43b1b81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨80,96,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 26571 :=
  Segment.checked (readColumns 256 0x1e4e07030582a2511911e2e07030582a1509891e2e07030180a05017d1e0e070301809f4f9751dce0702fd7e9e4f16d1d8e070341a0bf5fa753a59574b81c0d86c33d9ebe5f2713858672b81c0dd6b158dac5516c14c5c6e0701489d0e0701449d8e0701449e0e0701409e8e07013c9eee07013c9f4e07013c9fae07013ca00e07013ca06e070140a0ce070140a12e070140a18e070144a1ce070148a22e07014ca28e070150a2ce070154a32e070158a36e070160a3ce070164a40e07016ca46e070174a4ae07017ca50e070184a54e07018ca58e070198a5ce0701a4a60e0701b0a62e0701bca66e0701c8a6ae0701d4a70e0701e0a74e0701f0a7ae0701fca82e07020ca891289381c0873a3c4e26e07022ce93148a381c08f3a5c562ae07024ce99168b381c0973a750281329945e2ee07027169f3399c5e2ee0702892a1349a462310a853f1f8e07029daa32e9742e00e0702b52a52f97c35f4e0702cd2a5309843deae0702e52a71078381c0c03aa43dd8e070324ea90c73b81c0d33aa4246a9051aa3fc6a8f71a9bb86a6e61a93846a2e070374aa0e070368a9ee07035ca9ce070350a9ae070348a98e070340a96e070338a92e070330a90e070328a8ee070320a8ae07031ca88e070314a84e070310a82e07030ca7ee070308a7ae070304a76e070300a72e070300a6ee0702fca6ae0702fca64e0702fca5ee0702fca58e0702fca54e070300a4ee070300a46e070304a40e070308a3ae07030ca34e070310a2ee070314a26e07031ca20e070320a1ae070328a12e07032ca0ce070338a04e0703489fce0703589f4e0703649eae07036c9e2e0703709d8e07036c9cee0703709c8e0703709c6e07037480000000000000000000000000001c0ce173381c0c7274b81c0c2276381c0be276b81c0bb277381c0b8277b81c0b5277b81c0b2277b81c0b0277b81c0ae277b81c0ac277381c0aa276b81c0a8276381c0a7275381c0a5274b81c0a4273b81c0a2272381c0a1271381c0a026f27c5ae9d165a705869a15f26457498173b81c0dd5c25cde6e070361729637db81c0d25faa95494481381c0ca632b55aa05024d612e0703359ab95ca954a9b4da45a1ee0702e1709038ab81c0b75ba38e34e0702dd6e8d38fb81c0b65b230e48e0702d96c8c394381c0b65b230e5ae0702d96c8c398b81c08d29ab81c08e29cb81c08e29eb81c08f2a0381c0912a1b81c0922a3381c0932a4b81c0952a5b81c0962a7381c0982a8381c0992a9b81c09b2aab81c09d2abb81c0a02acb81c0a22ad381c0a52adb81c0a82aeb81c0ab2af381c0ae2af381c0b12afb81c0b42b0381c0b72b0381c0ba2b0381c0bd2b0b81c0c02b0b81c0c32b0b81c0c72b0381c0ca2b0381c0ce2afb81c0d12afb81c0d52af381c0d92aeb81c0dd2ae38c6b4ea1acbcc6aefc1aac0c6a70a1a7c45c4e070374e991874381c0d33a3c81d6e070338e812877381c0c9378b81c0c5279b81c0c227ab81c0c027bb81c0be27c381c0bc27d381c0ba27db81c0b927e381c0b827eb81c0b827f381c0b727fb81c0b7280381c0b8280381c0b9280381c0ba280381c0bb280381c0bc280b81c0bd280b81c0be280381c0d0682fce00e070300a00e070300a00e0703009fee0703049fce0703089fae07030c9fae0703109f8e0703149f6e0703189f4e07031c9f2e0703249f2e070328a7b277c381c0cb3a2c75f0e070334e95167cb81c0cd3a743df4e070338ea5087e381c0ce3ab46e36fd7eb81c0ce4acc7238fe7f381c0ce4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨80,88,320,352,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27451 :=
  Segment.checked (readColumns 256 0x7f381c0974b938df8e0702592c4c37db81c0954a928df0e0702552a4937b381c0944a11cde4e0702e97493499191dae0703359aba5d24d2645573b81c0dc6e35daecd66ae572924910ddb28e471089c8e0701089d4e0701049dee0701049e6e0701009eee0701009f6e0701009fce070100a04e070100a0ae070100a10e070104a16e070104a1ce070108a22e07010ca28e070110a2ee070114a32e070118a38e070120a3ce070124a40e07012ca46e070134a4ae07013ca4ee070144a52e07014ca56e070154a5ae070160a5ce070168a5ee070174a62e070180a64e07018ca66e070198a68e0701a8a6ce0701b4a6ee0701c4a72e0701d4a770d86b81c07939f49a4d0f87b81c07e49fc9e4f0f87b81c0824a0ca2511088381c0874a0ca2511c8e44220e07022d685389c4be5f1d8b381c0905a1cc6632087381c0954a24ce672384381c09b4a2c9608e070280e8f2680381c0a63a4495f8e0702b0e93237c381c0b23a5481eae0702e0e991d78b81c0bf3a6465dae070320e9b1474381c0d23a743469d071a6c0469afa1a6bcc698ee1a5ba4694e61a4b8c692e01a4381c0de2a3381c0dd2a2b81c0db2a2381c0d92a1b81c0d82a0b81c0d72a0381c0d629fb81c0d529eb81c0d429db81c0d329d381c0d229c381c0d229b381c0d129a381c0d1299381c0d1298381c0d1297381c0d1295b81c0d1294381c0d2293381c0d2291b81c0d3290381c0d428eb81c0d528d381c0d628b381c0d7289b81c0d8288381c0d9286381c0db284b81c0dc282b81c0de280b805f8e317a3a9c6e070374dc8e0703709cae07036c9cce0703689cee0703689cee0703649cee070375badb6db651cce070375bad9372381c0dd6eb68c0000000000000000000001cae07034c9d4e0703349dae0703209e0e0703109e2e0703009e6e0702f49e8e0702e89e8e0702dc9eae0702d09eae0702c89eae0702bc9eae0702b49e8e0702ac9e8e0702a89e6e0702a09e4e0702989e2e0702949e0e07028c9dee0702889dae0702809d6e07027c9d4e0702789cee0702749cae0702709c4e0702709be9b16d2685a499163a6058098172381c0de5da5cde6e07035d6e9737e381c0d35b258e08e0703357296385b81c0ce673158abb5daa15095689381c0ba5d29d4e9448c381c0b95ca994c9c4e24963ae0702e57292391381c0b95ca44e4ee0702e57291395b81c0b95ca44e5ee0702e57291399b81c0b95ca44e6ee0702e5729239db81c09329f381c0952a0b81c0962a2b81c0972a4381c0992a5381c09a2a6b81c09c2a8381c09e2a9381c09f2aa381c0a22ab381c0a42ac381c0a62ad381c0a92adb81c0ac2aeb81c0ae2af381c0b12afb81c0b42b0381c0b72b0381c0ba2b0381c0bd2b0b81c0c02b0b81c0c32b0b81c0c72b0b81c0ca2b0381c0cd2b0381c0d12afb81c0d42af381c0d82aeb81c0dc2adb806b4e51ac3a86acf11aa3e46a3011a7424697101a2c686772a74381c0d4376381c0ce277b81c0ca279381c0c627a381c0c327bb81c0c127cb81c0c027d381c0be27e381c0bd27eb81c0bc27fb81c0bb280381c0bb280b81c0bb281381c0ba281b81c0ce672ece08e0703399cbb382381c0ce672ece0ae0703399cbb382b81c0bb2833f1f8f379b81c0cd66b1188bf5fae9e0ce0702e8a0ef379b81c0ba3843d1e8e0702e8e12f47a381c0ba385381c0ba286381c0ba286b81c0bb288381c0bc28a381c0bd2a1c4622e0702fce95158ab81c0bf3a846230e070300eab1a8d381c0c03acc7238e070304eb91e8f381c0c13b048240e070304ec72190b81c0c03b348e46e070300ed32492381c0c03b5c964ae070304edd2793b81c0c13b8381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨88,96,320,352,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27399 :=
  Segment.checked (readColumns 256 0x7f381c0994c944dfae070261304f37db81c0974b934df4e0702592c4c37bb81c0954a928deae0702e974944a1211e2e0702e974944a11d1d8e0703359aba5d24d2646572b81c0dd6ca3d1e4446c90c5c8e07010c9d4e0701089dee0701049e6e0701049eee0701049f6e0701049fce070104a02e070104a0ae070104a10e070108a16e070108a1ce07010ca22e070110a26e070114a2ce070118a32e07011ca36e070120a3ce070128a40e070130a44e070134a48e07013ca4ce070144a50e07014ca54e070158a58e070160a5ce07016ca5ee070178a60e070184a62e070190a64e07019ca66e0701a8a6ae0701b8a6ee0701c4a72e0701d4a770d86b81c07a39f49a4d0f87b81c07e49fc9e4f0f87b81c0824a04a2511088381c0874a0ca2511c8e44220e070231685389c4be5f1c8ab81c0915a1cc6631f86b81c0964a24ce672384381c09b4a2c9606e070284e8f257fb81c0a63a4491f6e0702b0e93227bb81c0b33a547de8e0702e4e971c78381c0c13a6461d8e070324e9b1273b81c0d43a6c3069b061a6bfc69af81a63c4698ec1a5ba0694e51a4b88690e01a3b81c0dd2a3381c0db2a2b81c0da2a2381c0d82a1b81c0d72a0b81c0d62a0381c0d429f381c0d329eb81c0d229db81c0d229d381c0d129c381c0d029b381c0d029a381c0d0299381c0cf298381c0cf297381c0cf295b81c0d0294381c0d0292b81c0d1291b81c0d1290381c0d228eb81c0d328d381c0d428bb81c0d5289b81c0d6288381c0d7286b81c0d9284b81c0da283381c0dc281381c0dd27eb805f0e371381c0de371b81c0dc272b81c0db272b81c0da273381c0da273381c0da273381c0da272b81c0dd6eb68dc8e070370800000000000000000000001c8e0703449d0e07032c9d8e0703189dce0703089dee0702f89e0e0702ec9e2e0702e09e4e0702d49e4e0702cc9e4e0702c09e4e0702b89e4e0702b09e4e0702a89e2e0702a49e0e07029c9dee0702949dce0702909dae0702889d6e0702849d4e0702809d0e07027c9cce0702789c6e0702749c09c16ea6c5ae9b1672685889915f2605d0e070371729837ab81c0d65aa60dfce0703496897383381c0cc5ba58e1ae0703399cc562aed76a854255a26e0702e974a753a51232e0702e974a753a753a9358f381c0b95ca48e48e0702e57291394381c0b85c240e5ae0702e17090398b81c0b85c240e6ae0702e5729139cb81c0b95ca48e78e07024ca80e070250a86e070254a8ce07025ca92e070260a98e070268a9ce07026caa2e070274aa8e07027caace070284ab0e07028cab4e070294ab8e0702a0abae0702acabce0702b8abee0702c0ac0e0702ccac2e0702d8ac4e0702e4ac4e0702f0ac4e0702fcac6e07030cac6e070318ac4e070324ac4e070330ac4e070340ac2e07034cac0e07035cabee07036cabce01ae3906b6e91acbbc6aef71aa3fc6a5071a74386951871b81c0dc3a1495d2e070348ddae0703349e0e0703209e6e0703149eae07030c9eee0703009f2e0702fc9f6e0702f49f8e0702f09fce0702ec9fee0702eca00e0702e8a04e0702e8a06e0702e8a06e0702e8a08e0703359aba382b81c0cd66ae8e0ae0703359aba382b81c0cd66b1188ba483381c0ba283381c0ba283bf5faf379b81c0ba483bcde6e0702e4e10f47a381c0b9384bd1e8e0702e8e12e0702e8a14e0702eca16e0702f0a1ae0702f4a713288381c0be3a3cb65b1389b81c0c04a6c5a2ce070300ea5198cb81c0c13abc6e36e070304eb71d8eb81c0c13af47e3ee070304ec32090381c0c13b248a44e070304ecf2391b81c0c13b54964ae070308ed92693381c0c23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨80,88,352,384,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 27317 :=
  Segment.checked (readColumns 256 0x7b381c0be5f26d365647ab81c0bd5ea69345447a381c0bd5ea653252479b81c0bc5e2613050478b81c0bc5e261304f477b81c0ce672f178974b9355d6e0703399cbb5da592c4b573381c0dc6b928db049171381c048274381c047276381c046278381c04627a381c04527bb81c04527d381c04527eb81c045280381c045281b81c045283381c046284b81c046286381c047287381c048288b81c049289b81c04a28b381c04b28c381c04c28db81c04e28eb81c04f28fb81c051290b81c053291b81c055292b81c057293b81c05a294b81c05c295381c05f295b81c062296381c065296b81c068297b81c06b298381c06f299381c07229ab81c07629cc3218e0701e8e7b2592c3a1ce0701f9281289444220e0702092852994c4622e07021928b3e9f4e2712b95c4a24e070229a8f3a9d4b65b209044e26e07023da932e97486431a8d45228e070251a95329946a18e070265299349a4760ce07027929b1f80b81c0a43a747dfae0702a8ea11d7cb81c0b03a8c6deae0702dcea51878b81c0be3a9c55dae07031cea71074381c0d13aa4286a9031aa3f06a8f41aa3b46a6e81a9b8c6a4e01a8b81c0dd2a8b81c0da2a8381c0d82a7b81c0d62a7381c0d42a6b81c0d22a6381c0d02a5381c0ce2a4b81c0cd2a4381c0cb2a3381c0ca2a2b81c0c92a1b81c0c72a1381c0c62a0381c0c529f381c0c529e381c0c429d381c0c329c381c0c329ab81c0c3299b81c0c3298381c0c3296b81c0c3295381c0c3294381c0c4292b81c0c4291381c0c528f381c0c628db81c0c728c381c0c828ab81c0ca288b81c0cb287381c0cd285381c0d0283381c0d4281381c0d727f381c0d927d381c0d927ab81c0d9278381c0d9276381c0d9274391c8e070368dcae271381c0dc3000000000000000000000000000000006eb285c0c4171b81c0c0272381c0bc272b81c0b9273381c0b6273381c0b4273381c0b1273381c0af272b81c0ad272381c0ac271b81c0aa2702a45c0a716ea985b2a516a290596a3160a88576a1172381c0de5aa80de4e07035d60a137e381c0d357284e06e070339609f385381c0c75e2b1589c488b81c0bd5eab1589a48bb81c0bc5e2a954a150a5d638e0702ed76a85427d3e9a4d255a42e0702e974a753a753a984c2592c93793381c0b95ca48e56e0702e57291398381c0b95ca44e68e0702e1709039c381c09129e381c0912a0381c0922a1b81c0932a3381c0942a4b81c0962a6381c0972a7b81c0992a9381c09a2aa381c09c2abb81c09e2acb81c0a02adb81c0a22aeb81c0a42af381c0a72b0381c0aa2b0b81c0ac2b1381c0af2b1b81c0b22b2381c0b52b2b81c0b82b2b81c0bb2b3381c0be2b3381c0c12b3381c0c42b3381c0c82b3381c0cb2b2b81c0ce2b2b81c0d22b2381c0d62b1b81c0d92b1381c0dd2b0b886c0e71af3b86baf61adbfc6b1061ab4386a51774381c0d33a6c7ddae070330e8f2978381c0c7379b81c0c227ab81c0bf27c381c0bc27d381c0b927e381c0b727eb81c0b527fb81c0b4280381c0b2281381c0b2281b81c0b1282381c0b0282381c0b0282b81c0b1282b81c0b1283381c0b2283381c0b3283381c0b4283381c0b5283b81c0b6283381c0cc662dce0ce07033198b8383381c0cd66b0d86b9483381c0ba282b81c0bb282381c0bc282381c0bd281b81c0be281be9f4f178b81c0bf4813c5e2e070300e7b3481381c0c23a4c9e04e07030ce9f1e81381c0c53aa45a08e070318eb10c84381c0c83adc763afe7f381c0c84afc7e3eff7fb81c0c94b1486430080381c0c94b2c8a450180b81c0ca4b3c8e470180b81c0ca4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨88,96,352,384,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27127 :=
  Segment.checked (readColumns 256 0x7ab81c0bf5fa753a5a47ab81c0be5f271385847a381c0be5f26d3656479b81c0bd5ea693454479381c0bd5ea653252478381c0ce672f178984c1415dce0703399cbc5e25d2e4e575381c0d76bb55aad369b399cbc5e25d2e4d872381c0de6b245224b46c1285c6e0701249d0e0701209d8e07011c9e0e07011c9e6e0701189eee0701189f4e0701189fae070118a00e070118a06e070118a0ce07011ca10e07011ca16e070120a1ce070124a20e070124a26e07012ca2ae070130a2ee070134a34e07013ca38e070140a3ce070148a40e070150a44e070158a48e070160a4ce070168a50e070174a52e070180a54e07018ca56e070198a58e0701a4a5ae0701b0a5ce0701c0a60e0701cca66e0701dca6f0b85b81c07b39e4964b0e87381c07f49fc9e4f0f87b81c0834a0ca2511088381c0874a1caa551d8ec4622e07022d68b389c4ae571e8f44a24e070241a913098492491e8f46e371889381c0947a54ca651b85b81c09a4a5c7a0ae07027ce9b1f80381c0a53a7479f8e0702ace9f1d7c381c0b13a846de8e0702e0ea31778b81c0c03a9451d8e070324ea70e73b81c0d43a9c206a7021a9be86a6f21a9bac6a4e61a93886a2e01a8b81c0dc2a8381c0da2a7b81c0d72a7381c0d52a6b81c0d32a6381c0d12a5b81c0cf2a5381c0cd2a4b81c0cc2a3b81c0ca2a3381c0c92a2381c0c72a1b81c0c62a0b81c0c529fb81c0c429f381c0c329e381c0c329d381c0c229bb81c0c229ab81c0c1299381c0c1298381c0c1296b81c0c2295381c0c2293b81c0c2292381c0c3290b81c0c428f381c0c428db81c0c528c381c0c628a381c0c8288b81c0c9287381c0cb285381c0cd283381c0d2281381c0d527f381c0d827d381c0d927b381c0d9278b81c0d9276381c0da274381c0da272b89c4e070370c000000000000000000000000000000001b2cb16f3105c0c01702f05c4e0702e49c6e0702d89c6e0702d09c6e0702c49c4e0702bc9c4e0702b89c0ac16faa85baa916d2a05aca7167a9858aa515ea9056ea3174381c0dc58290de8e07035c9fae070348a0ae07033954a4386381c0c75c2b1589f489381c0be5f2b55aa45226d630e0702f178aa55285429858eb81c0bb5da58e44e0702e97494393b81c0b95ca48e58e0702e57291398b81c0b95ca44e6ae0702e5729139cb81c0b95ca44e7ae070244a82e070248a88e07024ca90e070250a96e070254a9ce07025caa0e070260aa6e070268aace07026cab0e070274ab4e07027cab8e070284abce070290ac0e070298ac2e0702a4ac6e0702b0ac8e0702b8acae0702c4acce0702d0acce0702dcacee0702e8acee0702f4ad0e070300ad0e070310ad0e07031cacee070328acee070338acee070344acce070354acae070364ac8e070374ac6e11b139c6c2ed1afbd86bafe1adc146b10e71b81c0dc3aac59d2e070344ea31e76b81c0ca3a6499e0e070314e893079b81c0c137b381c0be27c381c0bb27d381c0b827e381c0b627f381c0b427fb81c0b3280b81c0b1281381c0b0281b81c0b0282381c0af282b81c0af282b81c0af283381c0b0283381c0b0283381c0b1283b81c0b3283b81c0b4283b81c0b5283b81c0b6283b81c0cc662dce0ce07033198b8383381c0ba282b81c0bb282381c0bb282381c0bc281b81c0be281381c0bf280b81c0c0280bc1e0e070308e872f80381c0c33a649600e070314ea31d80381c0c63ab45e00e070320eb31080b81c0c93aec7a3d0e8741a0cff7fb81c0ca6b0482410080381c0ca4b1c86430080381c0ca4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨80,96,384,416,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 28313 :=
  Segment.checked (readColumns 256 0x1cee0703616a91373b81c0d85e22cdcee07035d86b45a2954a86574381c0d764208dd0e07035d9ac4622e974a6531fd9cee07035da27c373381c0da6a1e4dc6e070379ae7736c2994c7426c9c85c6e0701c49cee0701bc9d4e0701b89dae0701b09e2e0701ac9e8e0701a89eee0701a89f4e0701a49fae0701a4a00e0701a0a06e0701a0a0ce0701a0a12e0701a0a18e0701a4a1ee0701a4a24e0701a8a2ae0701a8a30e0701aca36e0701b0a3ce0701b4a44e0701b8a4ae0701bca50e0701c4a56e0701c8a5ee0701d0a62e0701d8a68e0701e4a6ce0701eca70e0701f8a76e070200a7ae07020ca80e070218a84e070224a88e070230a8ee07023ca92e070248a96e070258a9ce070264aa0e070274aa5198cb81c0a13a9c6632e070294eab1a8d381c0a93ab46e36e0702b4eaf1b8db81c0b23acd26933a9d47238fe7f381c0b76acc7238fe7f381c0bd4ad4763afe7f381c0c34adc9a4d0b85bf9fcf77bbd1e8f277381c0cb8adc9e4ef473381c0d44ae3d86b8f51adbb86b6e01ad381c0d92ad381c0d42acb81c0d02ac381c0cd2abb81c0c92ab381c0c62aab81c0c32a9b81c0c02a9381c0be2a8b81c0bb2a7b81c0b92a7381c0b72a6381c0b52a5b81c0b32a4b81c0b12a3b81c0af2a3381c0ae2a2381c0ac2a1381c0ab2a0381c0a929f381c0a829e381c0a729cb81c0a629b381c0a5299b81c0a5298381c0a5296b81c0a5295381c0a5293b81c0a5292381c0a5290b81c0a628eb81c0a728d381c0a728bb81c0a8289b81c0a9288381c0aa286381c0ac284b81c0ad282b81c0af280b81c0c964ac4dfce07032994b437d381c0cc662dcdece0703399cbc379381c0d168b08ddce0703589d4e07036c9cce0703788000000000000000000000000001c4e0703509d4e0703289dee07030c9e4e0702f89e8e0702e89ece0702d89eee0702cc9f0e0702bc9f2e0702b49f2e0702a89f2e07029c9f0e0702949f0e0702889eee0702809ece0702789eae0702709e6e0702689e2e0702609dee0702589dae0702509d4e0702489cce0702409c4e0702389aa8c166a2859889173381c0de682b15887478381c0d569ab55a9a4d2195eee07032994b359a151fae07032592b259211206e0702c96483384381c0b158a08e1ae0702c56282389381c0b158a04e2ee0702c5628138db81c08228fb81c082292381c083294381c083295b81c084297b81c084299b81c08529b381c08629d381c08729eb81c0882a0381c0892a1b81c08a2a3381c08c2a4b81c08d2a5b81c08f2a6b81c0912a8381c0932a8b81c0952a9b81c0982aab81c09a2ab381c09d2abb81c0a02ac381c0a32acb81c0a62ad381c0a92adb81c0ac2ae381c0af2ae381c0b22aeb81c0b52aeb81c0b92aeb81c0bc2aeb81c0c02aeb81c0c32aeb81c0c72aeb81c0cb2ae381c0ce2ae381c0d32adb81c0d72ad381c0dc2ad39c6b2f21abbdc6ad2793be1c0de3aa49a4cf873381c0d44a94964af975b81c0ce4a83e9e0e070324e9d178bbedf6ed76b81c0c45a645a2d08843edf6e070305695158ac1e0efa7d381c0be5a3c4e26f97cb81c0bb4a244a24e0702e0e831088381c0b639f43e1ee0702d0e750d86b81c0b239ac7e3f0a85381c0b149741e0ee0702bce24e0702b8a18e0702b8a12e0702b4a0ee0702b4a08e0702b4a04e0702b4a00e0702b89fce0702bc9f8e0702c09f4e0702cc9f0e0702d89ece0702e89e8e0703009e6e0703189e4e0703289e4e0703349e2e0703389e0e07033c9e0e07033c9dee0703409dce0703449dce0703489dae07034c9d8e0703509d8e0703549d6e0703589d4e07035ca491874b81c0d83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨80,96,384,416,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 27136 :=
  Segment.checked (readColumns 256 0x74b81c0d559a04dd2e070359727c374381c0d75f1e0dd0e07035d8675374381c0d8641c8dcee0703659870373381c0db681b4dc6e070379a66b36a9a45ae671701985cce0701909d2e07018c9dae0701889e0e0701849e6e0701809eae0701809f0e07017c9f6e07017c9fce07017ca02e07017ca08e07017ca0ce07017ca12e070180a18e070180a1ee070184a24e070188a28e07018ca2ee070190a34e070194a3ae070198a40e0701a0a46e0701a4a4ce0701aca52e0701b4a58e0701c0a5ce0701c8a60e0701d4a66e0701e0a6ae0701eca70e0701f8a74e070204a7ae070210a80e07021ca86e070228a8ae070238a91148a381c0913a5c562ae070254e9b168b381c0993a7c5e2ee070274ea1188c381c0a13a946632e070298ea7198cb81c0aa3aacde6f1a8d3f5fae0702c16ad389c46e36fd7eb81c0b55abce6731b8dbf5faee77381c0bb6ac4aa54fd79381c0c24accb258ff75b81c0c94ad401cce07034ceb4ff1ad3f06b4f61acbac6b2e01ac381c0db2ac381c0d72abb81c0d32ab381c0d02aab81c0cc2aa381c0ca2a9b81c0c72a9381c0c42a8b81c0c22a8381c0c02a7381c0bd2a6b81c0bb2a5b81c0b92a5381c0b82a4381c0b62a3b81c0b52a2b81c0b32a1b81c0b22a0b81c0b129fb81c0af29eb81c0ae29db81c0ad29c381c0ad29ab81c0ac299381c0ac298381c0ac296381c0ac294b81c0ad293381c0ad291b81c0ad290381c0ae28eb81c0af28cb81c0b028b381c0b1289381c0b2287b81c0b3285b81c0b4284381c0b6282381c0cd66ae4e00e0703399cbc37e381c0d168b04df0e070355aad0683291e8e0703549dee0703649d6e0703709cce070374800000000000000000000000000000001c0cc172b81c0c5274381c0c0275381c0bc276381c0b8276381c0b5276b81c0b2276b81c0af276b81c0ad276381c0ab275b81c0a8275381c0a6274b81c0a4273b81c0a2272b81c0a0271381c09e26ea705a69a164a6058896160a505cce0703758493378b81c0d8632b1589247c381c0d165ab95c9f4fa415fee07033198b75ba8d46994ca39a0ae07033198b75ba35216e0702d96c8b388381c0b55aa28e2ae0702d56a8938d381c0b55aa24e3ce0702d56a89391b81c0b55aa24e4ee070224a56e070228a5ee070228a66e07022ca6ee07022ca76e070230a7ce070234a82e070238a8ae07023ca90e070240a96e070244a9ae070248aa0e070250aa4e070258aa8e070260aace070268ab0e070274ab2e070280ab6e070288ab8e070294abae0702a0abce0702acabee0702b8abee0702c4ac0e0702d0ac0e0702dcac2e0702e8ac2e0702f8ac2e070304ac2e070310ac2e070320ac2e070330ac0e07033cac0e07034cabee070360abee070374abce41aebbc6b6f81ad3f86b10271381c0dd3ab415cee07034cea92d96c1dd6e0703352a32d96c25dce07031d29f2c96429e4e07030d2992c96431eae0702fd2930f7c381c0bc3a3449f6e0702e4e85157eb81c0b639f465fee0702d0e731f80b81c0b2381381c0b0281b81c0af282381c0ad282381c0ac281b81c0ac281b81c0ab281381c0ab281381c0ab280b81c0ab280381c0ac27fb81c0ae27f381c0af27eb81c0b227e381c0b527d381c0b827cb81c0bd27cb81c0c127c381c0c427bb81c0c727b381c0d46a3399cc847ab81c0c927ab81c0cb27a381c0cc279b81c0cd279381c0ce278b81c0cf278381c0d0277b81c0d2277381c0d3298c81dae070350e751576381c0d53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨80,96,416,448,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 28218 :=
  Segment.checked (readColumns 256 0x1d0e0703609cee0703649cce0703689cae07036c9c8e0703709c6e070375629c371381c0de5ea4cd8a8d165aa954882692145b2811701fc5c8e0701f09cee0701e89d4e0701e09d8e0701dc9dee0701d89e2e0701d09e8e0701d09eee0701cc9f2e0701c89f8e0701c89fee0701c4a04e0701c4a0ae0701c4a10e0701c8a16e0701c8a1ce0701c8a22e0701cca28e0701d0a2ee0701d0a36e0701d4a3ce0701d8a44e0701e0a4ae0701e8a52e0701f0a56e0701f8a5ce070200a60e07020ca66e070214a6ce070220a72e07022ca76e070234a7ce070240a82e07024ca86e070258a8ce070264a92e070270a97158ab81c0a03a6c5a2ce07028ce9f178bb81c0a73a8c6230e0702acea7198cb81c0af3aa46a34e0702d0eab1a8d3f5fae0702e52ad1b8dbf5fae0702f92af1b8dbf5faf57abb9dce070311ab326933cddae0703312b32793bd5cae0703552b4f61adbd46b6ee1adb806b6e070364ab6e070350ab6e07033cab4e07032cab2e070320ab2e070310ab0e070304aaee0702f8aaae0702ecaa8e0702e0aa6e0702d8aa4e0702ccaa0e0702c4a9ee0702bca9ce0702b4a98e0702aca94e0702a4a92e07029ca8ee070294a8ae07028ca86e070288a82e070280a7ee07027ca78e070278a72e070274a6ce070274a66e070270a60e070270a5ae07026ca54e07026ca4ee07026ca48e07026ca42e07026ca3ae070270a34e070270a2ce070270a26e070274a1ee070278a16e07027ca0ee070280a08e070284a00e07030984a337db81c0c361a94deee07031188a7379b81c0d369b158aaa477381c0d46a31d8eae474381c0db6b2c8da0b91000000000000000000000000000000000006cb4c5c4e07031c9cce0703049d0e0702f09d2e0702e09d4e0702d09d4e0702c49d2e0702b89d2e0702ac9d0e0702a09cce0702949c8e0702889c09f16ca7459c9a164a5c58e95172b81c0de65abd5e93477381c0d867248deae07033198b85c2411f6e07033198b75ba39202e07032d96b65b23120ce0702d56a8a385b81c0b55aa24e1ee0702d1688838a381c0b45a220e30e0702d1688838e381c088290381c088292b81c088294381c088296381c089298381c08929a381c08a29bb81c08b29db81c08b29f381c08c2a0b81c08d2a2381c08e2a3b81c08f2a5381c0902a6b81c0922a7b81c0942a8b81c0952a9b81c0972aab81c0992abb81c09c2acb81c09e2ad381c0a02adb81c0a32ae381c0a62aeb81c0a92af381c0ac2afb81c0af2b0381c0b32b0381c0b62b0b81c0b92b0b81c0bd2b0b81c0c02b0b81c0c42b0b81c0c82b0b81c0cc2b0b81c0d02b0b81c0d52b0381c0da2b03886bef01af3d46bb28943d1c0de3ae4a250f473b81c0d34ad3d1dee070330eb33a9d47238fe7f3bddee070319aaf1b8dbf5fae0703052ab1a8d3f5fae0702f52a91a8d381c0b93a946632e0702d8e9f178bb81c0b23a6c5a2ce0702bce95158ab81c0ad3a445228e0702a8e88e0702a0a82e070298a7ae070290a72e070288a6ae070280a60e070278a56e070274a4ae07026ca40e070268a36e070260a2ee070258a28e070254a20e07024ca18e070244a10e070240a08e070240a02e0702409fce0702449f6e0702489f0e07024c9eae0702e97494379381c0bb5da58de0e0703155699377381c0cc276381c0d0275b81c0d3275b81c0d4275381c0d5274b81c0d6274381c0d72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨80,96,416,448,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 27077 :=
  Segment.checked (readColumns 256 0x1d4e0703589d2e07035c9d0e0703609cce0703654297372b81c0db57a2cdc8e0703716e85371b81c0dd5f200d887c1651e45a27616c1cc5be71172381c06f273381c06e274b81c06c275b81c06b276b81c06a278381c069279381c06927ab81c06827bb81c06827d381c06827e381c06827fb81c068281381c068282381c068283b81c069285381c06a286381c06a287b81c06b289381c06c28ab81c06e28c381c06f28db81c07028f381c072290b81c075291b81c077292b81c07a294381c07d295381c080296b81c082298381c08529a381c08829bb81c08b29db81c08e29fb81c0922a144622e070254e8b1289381c0993a3c4e26e070270e93148a381c0a03a5c562ae070290e9b168b381c0a83a7c5e2efb7db81c0ad4a846230fc7e381c0b14a94d66b198cbf1f8e0702dd6a92994bf9eee0702f12ab2a95401e2e07030d2ad2b95c05d6e0703292af0273381c0d43ac4006b2fc1acbd86b4eb1ad3806b4e070368ab4e070358ab2e070348ab2e070338ab0e07032caaee07031caace070310aaae070308aa8e0702fcaa6e0702f0aa4e0702e8aa2e0702e0aa0e0702d4a9ce0702cca9ae0702c4a96e0702bca94e0702b8a90e0702b0a8ce0702a8a88e0702a4a84e0702a0a80e070298a7ce070294a76e070290a70e070290a6ae07028ca66e07028ca60e07028ca5ae07028ca52e07028ca4ce07028ca46e07028ca40e07028ca38e07028ca32e070290a2ae070290a22e070294a1ce070298a14e0702a0a0ce0703158aa9381381c0c6632acdfae07031d8eae37cb81c0c964ac4de8e070359accb65ad91dee07035da2bd374b81c0dc2000000000000000000000000000000000000000000069b2c5acc516b3045a8bf166af840016eac1592ac5cce07037566a8377b81c0d95ba90deee07035182b158aa552a057eb81c0cd63a70e06e0703399cbc5e261210e0702ed7695386b81c0ba5d24ce24e0702e5729238bb81c0b85c240e38e0702e1708f390381c0b85c23ce48e07023ca50e07023ca5ae07023ca60e07023ca68e070240a70e070240a78e070244a7ee070244a84e070248a8ce07024ca92e070250a98e070254a9ce070258aa2e07025caa8e070264aace07026cab0e070274ab4e07027cab6e070284abae07028cabce070298ac0e0702a0ac2e0702acac4e0702b8ac4e0702c4ac6e0702d0ac8e0702dcac8e0702ecacae0702f8acae070308acae070314acae070324acae070334acae070344ac8e070354ac8e070368ac6e01b1bb06c4f51b0bec6c0fe71381c0dd3af4be5f0073b81c0d24ae4ba5d0076381c0cb4adcba5d0178b81c0c54accb65b017b381c0c04abce6731b8dc321904823f5fae0702edea91a8d42e16fd7eb81c0b75a9466330a853f1f8e0702d16a1188c3f1f8e0702c529b168b381c0ad3a5c562ae0702ace8f1389b81c0a83a244a24e070298e7f2793c3e1ee07028d2730c86381c0a139842210e07027ce3ce070274a32e070270a2ce070268a26e070260a22e07025ca1ee070254a1ae07024ca16e070244a12e07023ca0ee070230a08e07022ca04e0702289fee0702289fae0702289f6e0702d56a8a37cb81c0b55aa28deee0702d56a8a37ab81c0bd54a2cde6e070311488b378b81c0c950a30de0e0703353e8d377b81c0cf4f23cddce0703413493376b81c0d2276381c0d3275b81c0d52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨80,88,384,416,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 27846 :=
  Segment.checked (readColumns 256 0x1dae070341766d376b81c0d1602552a6a476381c0d162ab95c964b19d5d8e07034992b05825d2e64575b81c0d366b0180b359a613062675381c0d668180dd0e070365a65e372381c0dd6aa65325c46b96c5c059173381c058274b81c057276b81c056278381c055279b81c05527b381c05427cb81c05427e381c05427f381c054280b81c054282381c054283b81c054284b81c055286381c055287b81c056288b81c05728a381c05828b381c05928cb81c05b28e381c05c28f381c05e290b81c05f292381c061293381c063294b81c066295b81c068296b81c06b297b81c06e298b81c071299b81c07429b381c07729cb81c07a29e381c07d29fb81c0812a1c4622e070214e8b1289381c0883a445228e070230e95158ab81c0903a645a2ce070250e9b168b381c0993a7d06833399c5e2ee0702756a3349a46230fc7e381c0a25a94d66b198cc2a14fc7e381c0a76aa4b65b198cc3e1f0a85422110682381c0ac8aacbe5f0a7db81c0b24abc31ece0702e0eb10b78b81c0bf3acc25d8e070320eb30573b81c0d23ad4006b4fa1ad3c46b4e71acb846b2e070374ab0e070364ab0e070358aaee07034caace070340aace070334aaae070328aa8e070320aa6e070318aa4e070310aa0e070304a9ee070300a9ce0702f8a98e0702f0a96e0702e8a92e0702e4a8ee0702e0a8ce0702d8a88e0702d4a84e0702d0a80e0702cca7ae0702c8a76e0702c8a70e0702c4a6ae0702c4a66e0702c4a60e0702c4a5ae0702c4a54e0702c4a4ee0702c8a46e0702c8a40e0702cca3ae0702d0a34e0702d4a2ce0702d8a26e0702dca1ee0702e4a16e0703399cbb383b81c0cf67af8e06e070349a4c337fb81c0ca27db81c0d227bb81c0d6279381c0d9276b81c0da274381c0dc2000000000000000000000000000000000006e3285c0c3171b81c0be272381c0ba272b81c0b7272b81c0b4272b81c0b1272b81c0af272b81c0ac272381c0aa271381c0a82702985bca516ca8c5a4a116427c5849d172381c0de5ea70de0e070361729b37cb81c0d45d268e00e07033586ae5726120ee0703399cbb5daa55296586b81c0ba5d29d4e9e4f251624e0702e5729238c381c0b85c240e3ae0702e1708f390b81c0b75ba38e4ce0702dd6e8d395381c0b75ba34e5ee0702dd6e8d399b81c08d29bb81c08e29d381c08e29f381c08f2a1381c0902a2b81c0912a4381c0922a5b81c0932a7381c0942a8b81c0952aa381c0972ab381c0992ac381c09b2ad381c09d2ae381c09f2aeb81c0a22afb81c0a42b0381c0a72b1381c0aa2b1b81c0ac2b2381c0af2b2381c0b22b2b81c0b52b3381c0b82b3381c0bb2b3381c0bf2b3381c0c22b3381c0c52b3381c0c92b3381c0cc2b3381c0d02b2b81c0d42b2381c0d82b2381c0dc2b1b846c2e81b03c86befa1aec086b70874381c0d33acc39d6e07032cead1277b81c0c63a9c59e4e070304ea11a7ab81c0bd3a6475eee0702e4e91217d381c0b63a14d269267e381c0b349bcc1fce0702c0e00e0702b8a02e0702b0a06e0702a8a08e0702a0a08e07029ca0ae070298a0ae070294a0ae070290a0ae070290a08e070290a08e070290a06e070294a06e070298a04e07029ca04e0702a4a02e0702b0a00e0702c0a00e0702d49fee0702e49fce0702f49fae0702fc9f8e0703089f6e07030c9f4e0703149f2e0703189f0e07031c9eee0703249ece070328a75277ab81c0cc3a1c75e8e070338e911679b81c0cf3a6441e4e070344ea10a78b81c0d23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨88,96,384,416,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 27719 :=
  Segment.checked (readColumns 256 0x77381c0d0591c8ddae0703456e6f376381c0d25e1b0dd6e07034d8269375b81c0d562998dd4e0703599264374b81c0d866988dcee07036da260371b81c0de69978dae5c17016c5cae0701689d2e0701609d8e07015c9dee07015c9e4e0701589eae0701549f0e0701549f6e0701549fce070154a00e070154a06e070154a0ce070154a10e070158a16e070158a1ce07015ca20e070160a26e070164a2ae070168a30e070170a34e070174a3ae070178a40e070180a44e070188a4ae070190a4ee070198a52e0701a4a56e0701b0a5ae0701bca60e0701c8a64e0701d4a6ae0701e0a70e0701eca76e0701f8a7ce070208a851188b81c0863a244a24e070224e8f1389b81c08d3a4c5228e070244e95158ab81c0953a645a2ce070268e9d40a04ca65178bb81c09e5a84d269188c3f1f8e07028d6a3349a462310a853f1f8e0702a1aa72e9742600e0702b92a92f97c2df4e0702cd2ad0c7a381c0ba3abc2de0e070304eb10975b81c0ca3acc11cce070354eb2ff1acbe06b2ee1acb986b2e01ac381c0dc2ac381c0d82abb81c0d52abb81c0d22ab381c0cf2aab81c0cc2aa381c0ca2a9b81c0c72a9381c0c52a8b81c0c32a8381c0c12a7381c0bf2a6b81c0bd2a6381c0bb2a5381c0ba2a4b81c0b82a3b81c0b72a2b81c0b52a1b81c0b42a0b81c0b329fb81c0b229eb81c0b129d381c0b129c381c0b029ab81c0b0299381c0b0297b81c0b0296381c0b0294b81c0b0293381c0b0291b81c0b1290381c0b128eb81c0b228cb81c0b328b381c0b4289381c0b5287b81c0b7285b81c0b9283b81c0ce672ece06e070341a0bf37fb81c0d369b14df6e07033c9ece0703549e2e0703649d8e07036c9cee0703708000000000000000000000000000000000001aecb16eb0c5c0be1702e85c4e0702dc9c4e0702d09c4e0702c49c4e0702bc9c0ad1702ac5bca916d29c5aaa516628c588a115fa7c5cee070371729e379381c0d85b274df4e07034d6e9c380b81c0cd602b55a9a484381c0ce672f178aa5525d61ce0702ed76a85427d3e95589b81c0ba5d24ce30e0702e5729138eb81c0b85c23ce44e0702dd6e8e393b81c0b75ba34e56e0702dd6e8d397b81c0b75ba34e68e070238a70e070238a76e070238a7ee07023ca84e070240a8ce070244a92e070248a98e07024ca9ee070250aa4e070254aaae07025caaee070260ab2e070268ab6e070274abae07027cabee070284ac0e070290ac4e07029cac6e0702a4ac8e0702b0acae0702bcacce0702c8acce0702d4acee0702e0acee0702ecad0e0702f8ad0e070308ad0e070314ad0e070324acee070330acee070340acce070350acce070360acae070370ac8e11b1ba06c4f21b0bec6bf0271381c0dc3aec21d0e070344eb70d76381c0ca3ac445e0e070310eab1479b81c0c03a945dece0702ece9f349a469f2e0702e1297349a475f6e0702d528f349a485fce0702c92833a9d4ce672680381c0af59b4c204e0702b4e06e0702a8a08e0702a4a0ae07029ca0ce070294a0ce070290a0ce07028ca0ce070288a0ce070288a0ce070288a0ae070288a0ae070288a08e070288a06e07028ca04e070294a04e07029ca02e0702b0a00e0702c89fee0702dc9fce0702ec9fae0702f89f8e0703049f6e07030c9f4e0703109f2e0703189f0e07031c9eee0703249ece0703289eae070330a7b247a381c0cd3a246de6e07033ce931478b81c0d03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨80,96,416,448,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 26268 :=
  Segment.checked (readColumns 256 0x2772276381c0d439cc91d6e070354e692674b81c0d7512111d0e070361567d373381c0da591e0dcae07036d7074371b81c0dc5f1c4dc4e070379866e3641ac5a06916b19c5ba65171381c063273381c062274381c061275381c060276381c05f277b81c05f278b81c05e279b81c05e27ab81c05e27c381c05e27d381c05e27e381c05e27fb81c05f280b81c05f281b81c060283381c061284381c062285381c063286b81c065287b81c066288b81c067289b81c06928b381c06c28bb81c06e28cb81c07128d381c07428db81c07728db81c07a28e381c07d28eb81c08028f381c08328f381c087290381c08a293b81c08d29ac7e3f0a85381c09149d48e470d86b81c09549f49a4d1a8d43e1ee0702656832894472391088381c09d5a1caa551d8ec5e2f1187381c0a16a34e6732c9644a0ee0702956912d96c4a02e0702a92972e97449fae0702bd29b2f97c49f0e0702d129f127a381c0ba3a8c45e0e070304ea70f76381c0c93aac31cee07034cead081abc106aefd1ac3d46b0ea1ac3886b0e070374ab0e070364ab0e070354aaee070344aaee070338aace07032caaae070320aa8e070318aa6e07030caa4e070304aa2e0702f8aa0e0702f0a9ee0702e8a9ce0702e0a98e0702d8a96e0702d0a92e0702cca8ee0702c4a8ce0702c0a88e0702b8a84e0702b4a7ee0702b0a7ae0702aca74e0702aca6ee0702a8a6ae0702a8a64e0702a8a5ee0702a4a58e0702a4a50e0702a4a4ae0702a8a44e0702a8a3ee0702a8a36e0702aca2ee0702aca28e0702b0a20e0702b4a18e07031d8eae384381c0c964ac4e06e07032994b337fb81c0cc662dcdf4e07033d9ebd37ab81c0d3278381c0d9274b81c0dc20000000000000000000000000000000000000000000000000000073381c0dd278381c0d927c381c0d527fb81c0d1282b81c0cd285b81c0c65dab0e20e07030984a338ab81c0c06027ce34e0702f97c9c38fb81c0bd5ea64e48e0702f17898394381c0bc5e25ce58e0702ed7696398b81c09629ab81c09629c381c09629e381c0962a0381c0972a1b81c0972a3b81c0972a5381c0982a6b81c0992a8381c09a2a9b81c09b2ab381c09c2ac381c09e2ad381c0a02ae381c0a22af381c0a42b0381c0a62b0b81c0a82b1b81c0aa2b2381c0ad2b2b81c0b02b3381c0b32b3b81c0b62b3b81c0b92b4381c0bc2b4381c0c02b4381c0c32b4b81c0c62b4b81c0ca2b4b81c0ce2b4381c0d22b4381c0d62b4381c0da2b3b806cce81b33cc6cafb1b24046c50671381c0dd3b0429d0e070344ebd0d76381c0ca3ae43de0e070310eb5359ac41e8e0702f92af349a449eee0702e92ab349a44df6e0702d92a543a1cd269167fb81c0b25a7d06833399c6204e0702bd6971b82b81c0ac3a447a10e0702a4e872385381c0a639ecaa18e07028ce1ce070284a1ce07027ca1ce070274a1ce07026ca1ce070264a1ce070260a1ae070258a18e070250a16e070248a14e070240a12e070238a10e07022ca0ce070220a08e070218a04e070214a00e0702109fee0702c9648337eb81c0b158a08df6e0702c5628137cb81c0b453a00df0e0702f5448037b381c0c2501fcdeae0703193e7f379b81c0c94f1f8de4e0703313c7e378b81c0cd4f1fcde0e07033d3e80377381c0d14fa04ddae0703493c823) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨80,96,384,416,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 26882 :=
  Segment.checked (readColumns 256 0x1dce0703416665376b81c0d15c188dd6e07034d7860375381c0d560174dd2e07035d885b374381c0d964164dcce07036d9657371b81c0de67958da25416a9485bc51172b81c050274381c04f276381c04e277b81c04e278b81c04d27a381c04d27bb81c04d27cb81c04d27e381c04d27f381c04d280b81c04e281b81c04e283381c04f284381c050285b81c051286b81c052288381c053289381c05428ab81c05528bb81c05728d381c05928e381c05a28fb81c05c290b81c05f291b81c062292b81c064293381c067294381c06a294b81c06e295b81c071297381c074298b81c07829b381c07b29dc361ae0701fce7f0f87b81c0833a144622e070218e891289381c08a3a3cea752d96c4e26e07023d6933b9dcba5d148a381c0935a5cc261158ab81c0984a74ca65178bbedf6e0702756a1349a462310a853f1f8e070289aa53198c4206e07029d2a9137eb81c0ad3aac4df2e0702d0eaf117a381c0bb3ac439dee070310eb30b74b81c0cf3ad4206b5031ad3f46b4f61acbb86b2e71acb886b0e070378aaee070368aaee07035caace070350aaae070344aa8e07033caa6e070330aa4e070328aa2e070320aa0e070318a9ee070310a9ae070308a98e070300a96e0702fca92e0702f4a8ee0702f0a8ce0702eca88e0702e8a84e0702e4a80e0702e0a7ae0702dca76e0702dca70e0702dca6ae0702d8a64e0702d8a5ee0702dca58e0702dca52e0702dca4ce0702e0a46e0702e0a3ee0702e4a38e0702e8a30e0702eca2ae0702f0a22e0702f4a1ae070300a12e070349a4c3382b81c0c9280b81c0d027eb81c0d527c381c0d8279b81c0da277381c0db274381c0dc20000000000000000000000000000000000000000000000000000074381c0dc27a381c0d727eb81c0d3282381c0ce285b81c0c859abce22e07030582a238bb81c0bf5fa74e38e0702f57a9a390b81c0bc5e25ce4ce0702ed7696395b81c0bb5da54e5ee0702e9749439a381c0ba5d250e70e070250a78e070250a80e070254a86e070254a8ee070258a94e070258a9ce07025caa2e070260aa8e070264aaee070268ab2e070270ab6e070274abae070280abee070288ac2e070290ac4e07029cac8e0702a8acae0702b0acce0702bcacee0702c8ad0e0702d4ad0e0702e0ad2e0702ecad4e0702f8ad4e070304ad4e070314ad4e070320ad4e070330ad4e07033cad4e07034cad2e07035cad2e070370ad0e01b3b986ccee1b2bd86c8fd1b14106c10a71b81c0dc3af441d4e07033ceb91577381c0c83acc65e4e070308ead1d7b381c0bd3a9485f2e0702e4e9d257e381c0b53a54a9fee0702c4e873080b81c0ae381b81c0ac282b81c0a9283b81c0a7284b81c0a4285381c0a2285b81c0a1286381c09f286381c09e286381c09d286381c09d286381c09c285b81c09c285b81c09b285b81c09b285381c09a285381c099284b81c096284381c0a0283381c0ac282b81c0b2282381c0b6281381c0cd66ae8e02e0703399cc562af1200e0702f89fce0703009fae0703089f8e0703109f4e070318a8d297cb81c0c83a6489eee070328ea11c7ab81c0cc3aa45de8e070338eb11279381c0d03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨80,96,384,416,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 26641 :=
  Segment.checked (readColumns 256 0x1dee07033d645f376b81c0d15b174dd8e07034d745a375b81c0d45f160dd4e0703598456374381c0d963150dcce07036d9452371b81c0de66944da0904813c9aa4e16e9305c8e07012c9d0e07012c9d6e0701289dce0701249e2e0701249e6e0701249ece0701209f0e0701249f6e0701249fae070124a00e070124a04e070128a08e07012ca0ee070130a12e070134a16e070138a1ce07013ca20e070140a24e070148a28e07014ca2ee070154a32e07015ca36e070164a3ae070170a3ce070178a3ee070184a40e070190a42e07019ca42e0701aca44e0701b8a44e0701c4a46e0701d4a46e0701e4a46e0701f0a5f2a954964b1b8dc1e0ee070201a71229143218e0702112772492462310d86b81c08859fcce672793c6e370f87b81c08d6a1cba5d198a381c0914a3cc6631b87381c0964a54ce671d85381c09b4a6c7a0ae070280e9f1d80b81c0a63a9471fae0702b0ea9197cb81c0b33aac59e8e0702e8eaf1377b81c0c33ac43dd2e07033ceb10b1acc186b3011acbe86b0f21ac3b06b0e61abb886aee070378aace07036caace070360aaae070354aa8e070348aa6e070340aa4e070338aa2e07032caa0e070324a9ee07031ca9ce070318a98e070310a96e070308a92e070304a90e0702fca8ce0702f8a88e0702f4a86e0702f0a80e0702eca7ce0702e8a76e0702e8a72e0702e8a6ce0702e8a66e0702e4a60e0702e8a5ae0702e8a54e0702e8a4ee0702e8a48e0702eca42e0702f0a3ae0702f0a34e0702f4a2ce0702f8a26e0702fca1ee070308a16e07031ca0ce070334a04e0703489fce0703589f2e0703609e8e0703689dee0703689d2e070370800000000000000000000000000000000000000000000000000001d2e0703709eae0703589fce07034ca0ae07033ca18e07032ca24e070314a30e0703198cab38f381c0c26128ce46e070301809f394381c0be5f270e5ae0702f57a9a398b81c0bd5ea64e6ce0702f1789839d381c09829f381c0982a1381c0982a3381c0982a4b81c0992a6b81c0992a8381c09a2a9b81c09a2ab381c09b2acb81c09c2adb81c09e2aeb81c0a02afb81c0a22b0b81c0a42b1b81c0a72b2381c0a92b3381c0ac2b3b81c0af2b4381c0b12b4b81c0b42b5381c0b72b5b81c0ba2b5b81c0bd2b6381c0c02b6381c0c42b6381c0c72b6381c0cb2b6381c0ce2b6381c0d22b6381c0d62b5b81c0da2b5381c0de2b53906d2ea1b43c46cef91b2c006c9071b1435c6e070370ebf1475381c0cf3aec65dee07031ceb51e79b81c0c13ab48dece0702f0ea5287d381c0b83a6cb5fae0702d0e8d357fb81c0b0381381c0ad282381c0aa283381c0a8284381c0a5285381c0a3286381c0a1286b81c09f286b81c09e286b81c09d287381c09c287381c09b287381c09a286b81c09a286b81c099286b81c099286b81c098286381c097285b81c092285381c09d4a22ce12e0702a4a0ee0702bca0ce0702d0a0ae07033198b7381b81c0cd66b1188ba481381c0bd280381c0be27fb81c0c027eb81c0c32a2cc9f8e070314e9b297d381c0c73a9489f0e070324eaf1d7bb81c0cb3ad461eae070334ebd1379b81c0cf3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨80,96,416,448,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 28442 :=
  Segment.checked (readColumns 256 0x2a31977b81c0d14e9e529f1876b81c0d3521d129d1875b81c0d5559bd2991874b81c0d6581b12971874381c0d85a9a52931873381c0da5d99928f1772381c0dc5fa4522635a2c5dc4e07037988614a1c5d925f29fc69a25d29dc79ae5b299c95ba5a271381c058272b81c057274381c056275381c056276381c055277381c055278381c054279b81c05427ab81c05427bb81c05427cb81c05527e381c05527f381c056280381c056281b81c057282b81c058283b81c059285381c05a286381c05c287381c05d288381c05f289b81c06128ab81c06328bb81c06628c381c06928cb81c06b28d381c06e28db81c07228db81c07528e381c07828e381c07b28e381c07f28eb81c08228eb81c086299ca2512391c7a3d0984b81c08a69c48a451c8e45e2f0c86381c08e69e4e673369b4c2612592c66330e87381c09289fcce672793c6e37158ac3e1ee070259e872c964561ce07026928d2e9745e12e07027d2953198c6208e0702912991980381c0a93a7c61f8e0702bcea3177c381c0b53a9c51e8e0702f0eab1177b81c0c53abc35d2e070340eb1091acc0c6b2fd1ad3d46b4ed1ad3986b6e11ad381c0dc2ad381c0d82ad381c0d52acb81c0d22ac381c0cf2ac381c0cc2abb81c0c92ab381c0c72aab81c0c42aa381c0c22a9b81c0c02a9381c0bd2a8381c0bb2a7b81c0ba2a7381c0b82a6381c0b62a5381c0b52a4b81c0b32a3b81c0b22a2b81c0b02a1381c0af2a0381c0af29eb81c0ae29db81c0ad29c381c0ad29ab81c0ad299381c0ad297b81c0ad296381c0ad294381c0ad292b81c0ad291381c0ad28f381c0ae28d381c0ae28bb81c0af289b81c0b0287b81c0c964ac8e14e07032994b4383381c0cc662e0e02e0703399cbc37e381c0d369b359ac647bb81c0d5278b81c0d9275b81c0dc20000000000000000000000000000000000000000000000000000074381c0dc279b81c0d727db81c0d4281381c0d0284b81c0cd287b81c0c828a381c0c128d381c0c562aa4e3ee07030984a3391b81c0c060280e50e0702fd7e9d396b81c0be5f26ce62e0702f57a9a39ab81c09a29cb81c09a29eb81c09a2a0b81c0992a2b81c09a2a4381c09a2a6381c09a2a7b81c09b2a9381c09b2aab81c09c2ac381c09d2ad381c09f2aeb81c0a02afb81c0a22b0b81c0a42b1b81c0a62b2381c0a82b3381c0aa2b3b81c0ad2b4b81c0b02b5381c0b22b5b81c0b52b5b81c0b82b6381c0bb2b6b81c0bf2b6b81c0c22b6b81c0c52b6b81c0c92b7381c0cc2b7381c0d02b6b81c0d42b6b81c0d82b6b81c0dd2b638c6d8ea1b5bcc6d4fb1b4c046cf0771b81c0dc3b3431d4e070338ec90f77b81c0c63b1449e6e070300ebf147bb81c0ba3aece673157db81c0b54adce271167fb81c0b14ac4de6f1781b81c0ad4aacda6d1883b81c0a94a950e87359ac6616e07029569f42a14d66b1b87381c0a25a5c7622e07027ce91218a381c09c3a1c9a2ce070264e772f8b381c09638b381c09428ab81c09228ab81c08f28a381c08d289b81c08b289381c088288b81c085288381c082287b81c07e287381c07b286381c077285381c075284381c074283381c072282381c0a9549c4e06e0702a15070380b81c0a8541bcdfee07029d4e6e37eb81c0a7539b8df8e0702d55e6d37d381c0bd549b4df0e0703094e6d37bb81c0c6539b4deae0703214c6d37a381c0ca539b4de4e0703354e6e39fcb5e0e07033d4e6f4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨80,96,416,448,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 28246 :=
  Segment.checked (readColumns 256 0xabc65e0e0703413e704ab461dce0703494a6c4aac61d8e07035156694aa45dd4e07035960654a9c5dd0e0703616a8c461896a51673381c0d95d1812a11472381c0db5fa391c5d5a7c4dc4e070379865b4a6c4992592a5c51a0572a4459ac562a2c61b8542a146dc05329ec81cae070148e6d2673b81c051375381c051276381c050277381c050278381c050279381c05027a381c05027b381c05027c381c05027db81c05127eb81c05127fb81c052280b81c053281b81c054283381c055284381c057285381c058286381c05a287381c05b288381c05d289381c060289b81c06228a381c06528ab81c06828b381c06b28b381c06f28b381c07228b381c07528b381c07928b381c07c28ab81c08028a381c084289381c088288b81c08c287381c090286381c094284b81c09929fcb60ce070274e892881b81c0a23a4c91fee0702a0e99217e381c0ad3a7c75f0e0702d0ea31a7a381c0bb3a9c59dee070310eab1174b81c0cf3abc306b1071ac4046b2fa1acbc86b4eb1ad3946b4e01ad381c0dc2acb81c0d92acb81c0d52ac381c0d22ac381c0cf2abb81c0cd2ab381c0ca2aab81c0c82aa381c0c52a9b81c0c32a9381c0c12a8b81c0bf2a7b81c0bd2a7381c0bb2a6b81c0b92a5b81c0b82a4b81c0b62a4381c0b52a3381c0b42a1b81c0b32a0b81c0b229f381c0b129db81c0b129cb81c0b029b381c0b0299b81c0b0298381c0b0296b81c0b0295381c0b0293381c0b0291b81c0b028fb81c0b028e381c0b128c381c0b228a381c0b3288381c0cb65ad4e16e07033198b8383b81c0ce672f0e04e070349a4c337eb81c0d027c381c0d6279381c0d9275b81c0dc20000000000000000000000000000000000000000000000000000074381c0dc27a381c0d727e381c0d3281b81c0d1285381c0ce288381c0ca28b381c0c528db81c0c0290381c0ca652cce4ae0703158aa9395381c0c261290e5ee07030582a1399b81c0c06027ce6ee070278a76e070278a7ee070274a86e070274a8ee070274a96e070274a9ce070274aa2e070274aa8e070278aaee07027cab4e070280abae070284abee07028cac2e070290ac6e070298acae0702a0acee0702a8ad0e0702b4ad4e0702bcad6e0702c8ad8e0702d4adae0702e0adae0702ecadce0702f8adee070304adee070310adee070320adee07032cadee07033cadee07034cadee07035cadee07036cadce01b73986daed1b63d86d6fd1b54106d30a71b81c0dc3b3c3dd6e070338ecb1377b81c0c53b1c5de8e0702fcec11a7bb81c0b93af475f6e0702d0eb71f7fb81c0b03ac4f2792181381c0ac4aacee772283381c0a84a8cea752484b81c0a44a6cea752786381c0a14a450281399ccae1ce0702796853088381c09b389381c098289b81c09528a381c09228a381c09028a381c08e289b81c08b289b81c089289381c086289381c083288b81c07f288381c07c287b81c078286b81c074285b81c072285381c070284381c06f283381c0a7539b4e08e0702994c6c381381c0a6531ace02e0702954a6a37fb81c0c361a954a6947eb81c0b5559a4df8e0702f14e6837d381c0c1531a0df0e0703114a6737bb81c0c75299cdeae0703254a673a0ccde6e07032d4c684a54a1e2e0703394e684) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨80,96,448,480,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 28402 :=
  Segment.checked (readColumns 256 0x9d3f5dee070358e730075381c0d839b405cee070368e690272b81c0db398411c8e070370e590671b81c0dd39342dc4e070378e35161000562a85809a164a4c5a48e16ba2c5c088171b81c085273381c083274b81c082275b81c080277381c07f278b81c07e279b81c07d27b381c07d27cb81c07c27e381c07c27fb81c07c281381c07c282b81c07d284381c07d286381c07e287b81c07e289b81c07f28bb81c08128d381c08328eb81c085290381c088291b81c08a293381c08c294b81c08f296b81c091298381c09329a381c09629bb81c09929db81c09b29f381c09e2a0c4220e070284e891289381c0a43a344e26e07029ce93148a381c0ab3a5c562ae0702b8e99168b381c0b23a745e2efb7db81c0b74a846230fc7e381c0bb4a8c6230fc7e381c0c04a9cda6d198cbf1f8f57abb9dce070319ea92592bd9d6e0703352ab26933ddcae0703552acf81abbd86b0f01ac3846b0e070368ab0e070354ab0e070344ab0e070330ab0e070324ab0e070314aaee070304aaee0702f8aace0702ecaace0702dcaaae0702d0aa8e0702c4aa6e0702bcaa2e0702b0aa0e0702a8a9ee0702a0a9ae070294a98e07028ca94e070284a90e07027ca8ce070278a88e070270a84e070268a80e070264a7ae070260a76e07025ca70e070258a6ae070254a64e070254a5ee070250a58e070250a52e07024ca4ae07024ca44e07024ca3ee07024ca36e07024ca2ee07024ca28e07024ca20e07024ca18e070250a10e070250a08e0702ed769537fb81c0bb5da58df6e0702f1789737b381c0bd5ea64de0e07033d9ebe5f26d1d4e070361b0d0682fd7e9e56ba805a6bb5da8c9aaa61702a45cce0702b09d0e0702c09d4e0702d09d6e0702e09d8e0702f09d8e0703009d8e0703109d4e0703289cee07034480000000000000000000000000000000000000001c8e07037972ad376381c0da612d56aa7479b81c0d5642d56aab55a994ca167c381c0d06832190bf5fa755fae07033d9ebd5ea69204e0702f17897383b81c0bb5da54e16e0702e97493388381c0b95ca48e28e0702e5729138c381c09028e381c090290b81c090292381c090294381c090296381c090298381c090299b81c09029bb81c09029d381c09129f381c0922a0b81c0922a2381c0932a3b81c0942a5381c0952a6b81c0972a7b81c0992a8b81c09a2a9b81c09c2aab81c09e2abb81c0a02acb81c0a22ad381c0a52ae381c0a72aeb81c0a92af381c0ac2b0381c0af2b0b81c0b12b1381c0b42b1b81c0b82b1b81c0bb2b2381c0bf2b2381c0c22b2381c0c62b2381c0ca2b2381c0cf2b2381c0d32b2381c0d92b23806c6ef1b1bcc6c52a953c9c0de3b0ca652f174381c0d24b050281209040200f078381c0ca6afcfe7f1f8fbfdfee0703116bb1e8f3fdfee0702fd2b91e8f3fdfee0702e92b51d8eb81c0b63acc7238e0702c8eaf1b8db81c0ae3aac6a34e0702acea4e07029caa0e070290a9ae070284a96e07027ca90e070270a8ae070268a84e07025ca7ee070254a76e07024ca70e070244a6ae070238a62e070230a5ce070228a56e070220a4ee070218a46e070210a3ce070208a34e070204a2ce070204a24e070200a1ce070200a16e0701fca0ee0701fca08e0701fca02e0701fc9fce0701fc9f6e0702009f0e0702009eae0702c56281379381c0b158a08de0e0702c96483376b81c0c964ac964844) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)

def b35 : Box := ⟨80,96,448,480,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b35c0 : Segment b35 0 256 27953 :=
  Segment.checked (readColumns 256 0x28f0477381c0d53a34964b0475b81c0d74a2c11d0e070360e870473b81c0da3a0c11cce07036ce7f0572381c0dc39e419c6e070374e750719bc1c6670957a50a5d0e5ca30a491760a1c990831679fc5aa7d16c9e85c078171b81c077272b81c075274381c074275381c073276381c073277b81c072278b81c07227a381c07227b381c07227cb81c07227db81c07227f381c073280381c073281b81c074283381c075284381c076285b81c077287381c079288381c07c289381c07e28a381c08128ab81c08328bb81c08628cb81c08928db81c08b28eb81c08e291381c091294b81c094298c72390884381c09749b482410b85b81c09a49d4361ae070274e7d0f87b81c0a03a044220e070290e871188b81c0a83a2c4a24e0702ace8f1389c1a0cf97cb81c0b05a4c52290783be9f4e0702d16972793c11f2e0702e529b2894411e8e0702f929f2a95415dee0703112a30575b81c0cb3a9c11cce070350ea9021aabf86acf71ab3b46aee21abb81c0dc2abb81c0d72abb81c0d32abb81c0cf2abb81c0cb2abb81c0c82abb81c0c42ab381c0c12ab381c0be2aab81c0bb2aa381c0b82a9b81c0b52a9381c0b32a8b81c0b02a8381c0ae2a7381c0ac2a6b81c0aa2a5b81c0a82a4b81c0a62a4381c0a52a3381c0a32a2381c0a12a1381c0a029fb81c09f29e381c09e29d381c09d29bb81c09c29a381c09c298b81c09b297381c09b295b81c09b294381c09a292381c09a290b81c09a28eb81c09a28d381c09a28b381c09a289381c09b287381c09b285381c0be5f270e0ae0702fd7e9d380b81c0bf5fa78df8e07030180a037bb81c0c26128cde2e070349a4c361a951d4e070369aaa9368afd7ead265ac059ab41692e45bcbe1703085c6e0703189c6e07032c9c4e070340800000000000000000000000000000000000000000001cae0703749dce0703689e8e07035c9f4e07034ca00e070338a0ae0703158ac2612f97cb75baa5a14e07030984a3387b81c0c06027ce26e0702f97c9c38c381c0bd5ea68e38e0702f57a99390381c0bc5e260e4ae07025ca52e07025ca5ae07025ca62e070258a68e070258a70e070258a78e07025ca7ee07025ca86e07025ca8ce070260a92e070264a98e070268a9ee07026caa2e070270aa8e070278aace070280ab0e070284ab4e07028cab6e070294abae0702a0abee0702a8ac0e0702b0ac2e0702b8ac6e0702c4ac8e0702d0acae0702d8acce0702e4acce0702f0acee070300acee07030cad0e07031cad0e07032cad0e07033cad0e07034cacee070360acee070378acee91b33d06ccf91b2bf1c4e070374ec72f97bf1d0e0703452c52f97bf1dae0703252c32e973ede8e07030d2bf1f8fbfdfee0702f52bd3e9f47e3eff7fb81c0b85ae47a3cff7fb81c0b44ad4763ae0702c0eb11c8e381c0ac3ab46e36e0702a4ea91a8d381c0a53a8c6230e070288e9d178bb81c09f3a5b81c09c2a4381c0992a2381c09729fb81c09429db81c09229b381c090298b81c08d296b81c08b294b81c088292b81c086291381c08328fb81c08128db81c07e28bb81c07c289b81c07b288381c07a286b81c079285381c079283b81c078282381c077281381c07727fb81c07627e381c07627d381c0ab559d8deee0702ad567637ab81c0ab559d8de4e0703198cab559d91e0e0703198cac561dd1dce0703317c783) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b35_ok : Covered b35 := finish b35c0 (by decide)

def b36 : Box := ⟨80,96,480,512,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b36c0 : Segment b36 0 256 28774 :=
  Segment.checked (readColumns 256 0xa6381c0c92a5b81c0cc2a54562ae07033ce93148a381c0d23a445228fa7d381c0d54a344e26f97cbb1d8e07036168aed72b81c0db3a1bb5c0de2a0c5e2eed29f3b0678e919cba066cec1993c065af5193bf86390b1071381c0de271b81c0dd272381c0dc5b27cdcae07036d7899372b81c0da60a54dcce0703658e91373b81c0b85c23cdd0e0702349d2e0702309d8e07022c9dee0702289e4e0702289e8e0702289eee0702289f4e0702289fae070228a00e070230a06e070238a0ce070240a10e070248a14e070250a1ae070258a1ee070260a24e070268a2ce070270a36e070278a46e070280a570582b81c0a2398472390884381c0a549a42a14e07029ce710c86381c0aa39dc361ae0702b4e7d0f87b81c0b03a0c4220e0702cce871188b81c0b63a2c4a24f97cb81c0ba4a3c4e26f97cb81c0be4a4cba5d148a3e9f4f67b3cde6ed76b81c0c38a5c8a44fa77b81c0c84a6c8e46fa75381c0ce4a749248fb72b81c0d64a83ec6a2f81a93c86a6e51a9b81c0dc2aa381c0d72aa381c0d32aa381c0ce2aa381c0cb2aa381c0c72aa381c0c32aa381c0c02aa381c0bd2a9b81c0b92a9b81c0b62a9381c0b32a9381c0b02a8b81c0ad2a8381c0aa2a7b81c0a72a7381c0a52a6b81c0a22a6381c09f2a5381c09d2a4381c09b2a3b81c0992a2b81c0972a1381c0962a0381c09529f381c09329db81c09229c381c09129ab81c090299381c08f297b81c08f296381c08e294b81c08d293381c08d291381c08c28fb81c08c28db81c08b28bb81c08b289b81c08b287b81c08b285b81c08c283b81c08c281381c0b65b230dfae0702dd6e8d37c381c0b75ba38de4e07033198b85c23d1d6e07035daecd66ae5729156d2485acb55aa509b296173381c098275381c09b276b81c09d278381c09f279b81c0a227ab81c0a427b381c0a727c381c0aa27cb81c0ac27cb81c0af27d381c0b227d381c0b627cb81c0b927cb81c0bd27bb81c0c227ab81c0c7279381c0cd275b81c0d720000000000000000000000000000000072381c0de275381c0db277b81c0d927a381c0d627cb81c0d127f381c0ca622c4e04e0703158aa9383381c0c361a94e16e07030582a1387b81c0c06027ce26e0702fd7e9d38bb81c0be5f270e36e07026ca3ee070268a46e070264a4ee070264a56e070260a5ce070260a64e070260a6ce070260a72e070260a7ae070264a80e070264a86e070268a8ce070268a92e070270a96e070274a9ce07027caa0e070284aa4e070288aa8e070290aace070298aaee0702a0ab2e0702a8ab6e0702b0ab8e0702bcabae0702c4abee0702d0ac0e0702d8ac2e0702e4ac4e0702f0ac6e0702fcac8e07030cac8e070318acae070328acce070338acce070348acce070360acce01b33b86ccf21b2cae56f170378ec8f074b81c0d13b1c864300803c1e0e0703256c52190c0200e07030d2c3209040200e0702f52c12090381c0b83afc7e3ee0702ccebd1f8fb81c0af3ae47a3ce0702aceb51d8eb81c0a73ac381c0a32ab381c0a02aa381c09d2a8b81c09a2a7b81c0972a6381c0942a5381c0912a3b81c08f2a2381c08c2a0b81c08a29fb81c08729e381c08529cb81c08229b381c08029a381c07e298381c07b296381c07a294381c079292381c077290381c07628eb81c07628cb81c07528b381c074289b81c074287b81c073286381c073284b81c073283381c072281b81c073280381c07327eb81c07327d381c0732) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b36_ok : Covered b36 := finish b36c0 (by decide)

def b37 : Box := ⟨80,96,480,512,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b37c0 : Segment b37 0 256 28111 :=
  Segment.checked (readColumns 256 0xab46e36e070328ead1b8db81c0cd3aac6a34fd7eb81c0d04aa46a34fd7eb81c0d34a9c6632fc7e3b9dce0703556a5229142a14fe7f3e1f0f274381c0d87a8bc9c8e07036ce9ef171381c0de3a73c0698ee1a53a8690e91a33a8686ed1a0bc067b198cbd4a731a8d3f15e9939a46e37035b248e5b0c71b81c0dd5d2351c8e0703717a8a372b81c0db5fa1cdcce0703658285373b81c0d862a0cdd0e07036db6d86c3559881574b81c080275381c07f276381c07f276b81c07f277b81c07e278b81c07f279b81c07f27ab81c07f27c381c08027d381c08127e381c08327f381c086280381c088280b81c08b281b81c08d282381c090282b81c092283381c094283381c097283b81c099283b81c09c283b81c09e283381c0a1283381c0a3282381c0a629448606e0702a4e631980b81c0ac39b455fce0702c0e73137db81c0b339ecc6632693441f0e0702dd6812793c3deae0702f12872894439e2e07030128d0d77381c0c63a4c31d4e070330e970973381c0d53a6c1469f001a83e86a2f11a93986a4e070378aa6e070364aa6e070354aa6e070344aa8e070334aa8e070328aa8e070318aa8e07030caa6e070300aa6e0702f4aa6e0702e8aa4e0702dcaa2e0702d0aa2e0702c4aa0e0702b8a9ee0702aca9ce0702a4a9ae070298a96e070290a94e070288a90e070280a8ce070278a88e070274a84e07026ca7ee070268a7ae070264a74e070260a6ee07025ca68e070258a62e070258a5ce070254a56e070250a50e070250a48e07024ca42e07024ca3ae07024ca32e070248a2ae07024ca22e07024ca1ae07024ca10e0702e97493382381c0ba5d250dfee0702ed769537cb81c0bb5da58de6e0703399cbc5e2611d8e070361b0cf67af57a9a56aae5729c268a785a6a117028c5cce0702989d4e0702a49d8e0702ac9dce0702b89e0e0702c49e2e0702d09e4e0702dc9e4e0702e89e4e0702f49e4e0703049e2e0703189dce07032c9d6e0703488000000000000000000000000000000000001c8e0703749d6e0703689e2e0703609ece0703589f6e070350a00e070344a0ae070334a14e070320a1ce0702fca26e07032190af38bb81c0c562aa8e36e07030d86a6390381c0c261290e48e070288a50e070284a58e070280a60e07027ca66e07027ca6ee070278a76e070278a7ce070278a84e070278a8ae07027ca90e07027ca96e070280a9ce070284aa0e07028caa6e070290aaae070298aaee0702a0ab2e0702a4ab4e0702acab8e0702b4abce0702bcabee0702c4ac0e0702ccac4e0702d8ac6e0702e0ac8e0702ecacae0702f8acce070304acee070310acee07031cad0e07032cad0e070338ad2e07034cad2e07035cad2e070374ad2e81b4bcc6d0f81b43e9c4e070374ecf30983e9d0e0703412cd2f97be5dce0703212cb229140602f87c3c1e0e070305ac72190c0200e0702ed2c52190c0200e0702d92c3209040200e0702c52bf1f8fb81c0ad3af47e3ee0702a4eb91e8f381c0a53ad4763ae070284eaf1b8db81c09e3aab81c09a2a9381c0972a7b81c0942a6381c0912a4b81c08e2a3381c08b2a1381c08829fb81c08629e381c08329cb81c08029ab81c07e299381c07b297b81c079295b81c076293b81c074291b81c073290381c07128e381c07028cb81c06f28b381c06e289b81c06d288381c06c286b81c06b285381c06b283b81c06a282381c06a280b81c06a27f381c06927db81c06a27cb81c06a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b37_ok : Covered b37 := finish b37c0 (by decide)

def b38 : Box := ⟨80,96,448,480,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b38c0 : Segment b38 0 256 27277 :=
  Segment.checked (readColumns 256 0xa9c25dee07034cea70876381c0d53a941dd4e07035cea30774381c0d93a8419cee070368e9d0572b81c0db3a6ca6530571b81c0dd4a5c11c4e07037952874a4c0d66802a3c09747c2a2c0d80782a14198c7529fc21987229dc31a27029b445ae6e296c69b46c2701ac5c4e0701a89cae0701a49cee0701a09d2e0701a09d6e0701a09dce07019c9e0e07019c9e4e07019c9e8e0701a09eee0701a09f2e0701a49f6e0701a89fae0701a89fee0701aca02e0701b4a08e0701b8a0ce0701bca10e0701c8a12e0701d4a14e0701dca16e0701e8a18e0701f4a1ae070200a1ae07020ca1ae070218a1ae070224a1ae070230a1ae07023ca18e07024ca16e070258a12e070264a0ee070274a0ae070284a06e070290a6b30984b2592480381c0a859dcb65b207eb81c0ad4a0479f4e0702c4e891c7b381c0b63a4469e6e0702f0e971777b81c0c23a6c4dd8e070328e9f0f73b81c0d33a8c2c6a7061aa3fc6a8f71aabb46ace41ab381c0de2ab381c0da2ab381c0d62ab381c0d22ab381c0ce2ab381c0cb2ab381c0c82ab381c0c42aab81c0c12aab81c0bf2aa381c0bc2a9b81c0ba2a8b81c0b72a8381c0b52a7b81c0b32a7381c0b12a6381c0af2a5b81c0ad2a4b81c0ab2a3b81c0aa2a2b81c0a82a1b81c0a72a0b81c0a629f381c0a529e381c0a429cb81c0a329b381c0a3299b81c0a2298381c0a2296b81c0a1295381c0a1293381c0a1291b81c0a1290381c0a128e381c0a128c381c0a128a381c0a2288381c0a2286381c0c26128ce0ee07030d86a5381b81c0c46229cdfce0703158aa937c381c0d46a31d8ead479381c0d56ab49a4cf67b2592b1675b81c0db662e4c00000000000000000000000000000000000000000000000000001cce0703749dee0703649ece0703589f8e070350a04e070344a0ee070334a1ae070324a24e07030ca2ee07032592be5f2c9236e0703158aa9390381c0c361a94e48e07030582a2394b81c0c060280e5ae07027ca62e070278a6ae070274a72e070274a7ae070274a80e070274a88e070274a8ee070274a94e070274a9ce070278aa2e07027caa6e070280aace070284ab0e07028cab4e070294ab8e070298abce0702a0ac0e0702a8ac4e0702b0ac6e0702bcac8e0702c4acce0702ccacee0702d8ad0e0702e0ad2e0702ecad4e0702f8ad4e070304ad6e070314ad6e070320ad6e070330ad6e070340ad6e070350ad6e070360ad6e070378ad4e51b53c06d2f91b43fc6cf0371381c0dd3b341dd0e070340ec90876b81c0c83b14d66b0978b81c0c24b0cd66b097b381c0bc4afcd2690a7db81c0b74aed22913399c7a3d1389c3a1d0981381c0b28add2e973c9e4763b0d86bf9fce0702b9eb11c8e3f9fce0702a92ad1b8db81c0a73aa46a34e07028cea3188c381c0a03a745e2ee070274e952f97c562ae07026928b1289381c09739f43e1ee070250e670984b81c092393b81c08f291381c08d28fb81c08a28eb81c08728e381c08528d381c08228c381c07f28b381c07c28a381c079288b81c077287b81c076286381c074285381c073284381c072282b81c070281b81c06f280b81c06f27f381c0a7539b8df8e07029d4e6d37d381c0a7539b4deee0702994c6c37ab81c0c361a994c6c479b81c0c361a994c6c478b81c0c75d1b0ddee070335706c3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b38_ok : Covered b38 := finish b38c0 (by decide)

def b39 : Box := ⟨80,96,480,512,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b39c0 : Segment b39 0 256 27804 :=
  Segment.checked (readColumns 256 0xb048240e07032cebf1f8fbfdfee0703352bf1f8fbfdfee0703412bf1f8fbfdfef77bbbddee07034dabd2a95442210381bddd6e070355abaf773b81c0d83ae3d5c8e07036ceb6f471381c0de3ad3cc6b2ef1abbac6ace91aa3a93e962a93ad5c8b2a83b56c852a6bc9769e4f204e94f75f2793c7e3a3bf5c4e070379809e4f1f16870371b81c0dd609e927f0a72381c0db609e12751173381c0da619dd2651b73b81c0d8621d51d2e0703599074375381c0da6d34da6c562aa95474675b81c073276b81c073277381c073277b81c073278b81c074279381c07427a381c07527b381c07627c381c07727cb81c07827db81c07b27eb81c07d27f381c08027fb81c083280381c086280b81c089280b81c08c281381c08f281381c092281381c094281381c097281381c09a281381c09d280b81c0a0280381c0a327f381c0a627eb81c0a927db81c0ad27cb81c0b127bb81c0b527a381c0b929a4b1e4e0702f8e7b2277b81c0c43a1c6dd8e07032ce8d1573b81c0d43a4c3c697091a6c0c69cfb1a7bc46a0e81a8b846a4e070374aa4e070360aa6e070354aa6e070344aa6e070334aa6e070328aa6e07031caa6e07030caa6e070300aa4e0702f4aa4e0702e8aa2e0702dcaa2e0702d4aa0e0702c8a9ee0702bca9ce0702b4a98e0702aca96e0702a4a92e07029ca90e070294a8ce07028ca86e070288a82e070284a7ce070280a78e07027ca72e070278a6ce070274a66e070270a60e070270a5ae07026ca54e070268a4ee070268a46e070268a3ee070264a36e070264a2ee070264a26e070268a1ee0702f57a9a385381c0be5f26ce0ae0702f97c9c380381c0bf5fa74df4e070341a0c06027d1e8e070345a2c160a891d8e070365a8a5367aed76a72652a8598ad16a2c05c0b4172381c0b7273b81c0ba274381c0bd274b81c0c0275381c0c3274b81c0c6274381c0cb272b81c0d12000000000000000000000000000000000000000072b81c0dd276b81c0d9279b81c0d727c381c0d527f381c0d4281b81c0d2284381c0d0286b81c0cd289381c0c928bb81c0c528db81c0c0290381c0ba292381c0b3294381c0ae296381c0ab298381c0a829a381c0a729c381c0a629e381c0a52a0381c0a42a1b81c0a42a3b81c0a42a5381c0a42a6b81c0a42a8381c0a52a9b81c0a62aab81c0a82abb81c0a92acb81c0ab2adb81c0ac2aeb81c0ae2afb81c0b02b0381c0b22b1381c0b42b1b81c0b62b2b81c0b82b3381c0bb2b3b81c0bd2b4381c0c02b4b81c0c32b5381c0c62b5381c0c92b5b81c0cc2b5b81c0d02b6381c0d32b6381c0d82b6381c0dd2b63906d8ef1b63e06d6fe1b5409c4e070374ed30474381c0d03b44da6d0576b81c0c74b3cda6d0579b81c0c04b2cd66b057cb81c0ba4b250e872291446230984c0602e0702d5ec541a0c8643108840200e0702c1ac1209040200e0702ad2bd1f8fb81c0a73ae47a3ce07028ceb51d8eb81c09f3ac47238e07026ceab1a8d381c0983a946632e070250e9ee070244a96e070238a8ce07022ca84e070220a7ae070214a70e070208a68e0701fca60e0701f4a5ae0701e8a54e0701dca4ee0701d0a48e0701c4a40e0701bca3ae0701b4a34e0701aca2ee0701a8a2ae0701a0a24e07019ca1ee070198a1ae070194a14e070190a0ee07018ca0ae070188a04e070184a00e0701849fae070285426137d381c0a050180df0e07028140603) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b39_ok : Covered b39 := finish b39c0 (by decide)

def b40 : Box := ⟨80,96,448,480,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b40c0 : Segment b40 0 256 27118 :=
  Segment.checked (readColumns 256 0xaf435e0e070348ebd0c77381c0d43af429d6e070358ebb0974b81c0d73ae421d0e070364eb70773381c0db4f9f52b50572381c0dc549dd2b30371381c0de589c92b1015c1bcaaeff5f1b0aaaff621a4aa7006499caa30167194a9f026998ca99046c184a932994c25b6603a2ca6530e7017ce812a95455c4e0701792751d72381c05e373381c05d274b81c05d275b81c05d276b81c05d277b81c05d278b81c05e279b81c05e27ab81c05f27bb81c06027cb81c06127db81c06227eb81c06327fb81c065280b81c066281b81c068282381c06b283381c06d283b81c070283b81c074284381c077284381c07a284b81c07d284b81c081284b81c084284381c087284381c08b283b81c08e283381c092282b81c096282381c099281381c09d280381c0a127f381c0a627e381c0aa27cb81c0af27bb81c0b427a381c0ba2a14a1e2e070300e8f2176b81c0c83a546dd0e070348e9b151a7c386a1081a94046a6f81a9bbc6a8e81aab886aae070374aaae070364aaae070358aaae070348aaae07033caaae07032caaae070320aaae070314aa8e07030caa6e070300aa4e0702f8aa2e0702f0aa0e0702e4a9ee0702dca9ae0702d4a98e0702cca94e0702c8a92e0702c0a8ee0702b8a8ae0702b4a84e0702b0a80e0702aca7ae0702a8a76e0702a4a70e0702a4a6ae0702a0a64e0702a0a5ee07029ca58e07029ca52e07029ca4ae07029ca44e07029ca3ce07029ca34e07029ca2ce0702a0a24e0703158aa9387381c0c562aa8e12e0703198cac382381c0c8642bcdfee07032994b337cb81c0cd66ae4de6e07035c9d8e07036c800000000000000000000000000000000000000000000000000001cce0703709e0e0703609eee0703549fce07034ca08e070344a14e07033ca1ee070330a2ae070324a34e070314a3ee070304a48e0702eca50e0702d0a5ae0702b8a62e0702a8a6ae07029ca72e070294a7ae070290a82e07028ca8ae070288a90e070288a98e070288a9ee070288aa4e07028caaae070290ab0e070294ab6e070298abae0702a0abee0702a4ac2e0702acac6e0702b4ac8e0702bcacce0702c4acee0702ccad2e0702d4ad4e0702e0ad6e0702e8ad8e0702f4adae070300adce07030cadce070318adce070324adee070334adee070344adee070354adce070364adce070378adce41b6bb46d8f71b63fc6d7051b4c29c4e070370ed10f74b81c0cf3b344ddce07031cec91678b81c0c03b1461eae0702ecec13c9e465f2e0702d52bb3c9e46dfae0702c52b53b9dc7202e0702b12af3a9d47a0ae0702a12a92084381c0a53a8c8e18e070284e9b2687b81c09e3a4cae24e070268e85328a381c09738b381c09428b381c09228bb81c08f28bb81c08c28bb81c08a28b381c08728b381c08428ab81c08128a381c07e28a381c07b289381c078288b81c074287b81c072286b81c070285b81c06e284b81c06c283b81c06b282b81c069281b81c0a4521a0e02e070291486737fb81c0a351998dfae07028d466537d381c0a251190df0e07030582a25118d1ece07030582a1509891e8e0703056c62379381c0c85a188de0e07033166623) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b40_ok : Covered b40 := finish b40c0 (by decide)

def b41 : Box := ⟨80,96,480,512,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b41c0 : Segment b41 0 256 27687 :=
  Segment.checked (readColumns 256 0x2d3249240a04e07032d2d3249240a04e0703392d3249240a04f97cbc5e2e070341ad3329945e2efc77b81c0d35b44c663168b422110180bedd6e070355ed0fa73b81c0d83b3be1c8e070368eccf771381c0dd3b2bd46c8f04da24ac6ec53204ac4e9571ecac0e95a1dcabeea5d1d0abaeb5f9c4ab6f061265326f3ac3d586994c9b8eacfa71381c0de619b12a6ff72381c0dc619ad2a10572b81c0db621a92990b73b81c0d9629a52911174381c0d7639a12891875381c0da6d35daed4669a1a7b2076381c0d96cb45a2c2612914868776b81c068277b81c068278381c068279381c069279b81c06927ab81c06a27b381c06b27c381c06d27cb81c06e27db81c07027e381c07227f381c07527fb81c079280381c07c280381c07f280b81c083281381c086281381c089281381c08c281381c08f281381c092281381c095280b81c099280b81c09c280381c09f27fb81c0a227eb81c0a627e381c0aa27d381c0ae27c381c0b227b381c0b7279b81c0bc278b81c0c2276b81c0c929ec95d0e07034ce871c1a3c506930d1a5c18698fd1a73d069eec1a83986a2e01a8b81c0dc2a9381c0d82a9381c0d52a9b81c0d12a9b81c0ce2a9b81c0ca2a9b81c0c72a9381c0c42a9381c0c12a9381c0be2a8b81c0bb2a8381c0b92a8381c0b62a7b81c0b32a7381c0b12a6381c0af2a5b81c0ad2a4b81c0ab2a3b81c0aa2a2b81c0a82a1b81c0a72a0381c0a629f381c0a529db81c0a429c381c0a329ab81c0a2299381c0a2297b81c0a1296381c0a1294b81c0a0292b81c0a0290b81c09f28f381c09f28cb81c0a028ab81c0a0288b81c0c160a84e18e07030582a2383b81c0c26128ce02e07030d86a637e381c0d369b158aa947ab81c0d46a3399cc763ab55dae07036996bf5fae572b250000000000000000000000000000000000000000000000000000073381c0dc277381c0d827ab81c0d627d381c0d4280381c0d3283381c0d1285b81c0d0288381c0ce28ab81c0cc28d381c0ca28fb81c0c7292381c0c3294381c0bf296b81c0ba298b81c0b629ab81c0b229cb81c0af29eb81c0ad2a0b81c0ab2a2b81c0aa2a4381c0a92a5b81c0a92a7b81c0a92a9381c0a92aab81c0aa2abb81c0ab2ad381c0ad2ae381c0ae2af381c0af2b0381c0b12b1381c0b32b1b81c0b52b2b81c0b62b3381c0b82b4381c0bb2b4b81c0bd2b5381c0bf2b5b81c0c22b6381c0c52b6b81c0c72b6b81c0ca2b7381c0ce2b7381c0d12b7b81c0d52b7b81c0d92b7b81c0dd2b7b8c6deeb1b7bd46dcfe1b74106db0871381c0dc3b5c35d2e07033ced51077381c0c63b4449e4e0702fcecf3d9ec4dece0702e52cb3c9e44df6e0702cd2c73b9dc5200e0702b92c33a9d4520ae0702a52bd399cc9a4d1d8ec62311486381c0a57ae47a3d0e873fdfee0702856b31c8e3f9fce0702752af1b8db81c0993aa4de6f1a8d381c0954a8cd269188c381c0924a64c663168b381c08e4a2c4a24e07022ce730c86381c088396381c085294381c082293381c07f292381c07c291b81c079291381c076290381c07228fb81c06f28eb81c06c28db81c06a28c381c06828b381c06628a381c064288b81c062287b81c061286b81c05f285b81c05e284381c05c283381c05b281b81c09d4e968e02e0702753a5937fb81c09d4e964df8e070271385837d381c09c4e160deee07027138573) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b41_ok : Covered b41 := finish b41c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨80,96,256,512,32768,81920⟩ := (cutB 384 (cutB 320 (cutF 57344 (cutF 45056 (cutB 288 b0_ok b1_ok) (cutB 288 b2_ok b3_ok)) (cutF 69632 (cutB 288 (cutA 88 b4_ok b5_ok) b6_ok) (cutB 288 (cutA 88 (cutF 75776 b7_ok b8_ok) (cutF 75776 b9_ok b10_ok)) (cutA 88 b11_ok b12_ok)))) (cutF 57344 (cutB 352 (cutF 45056 b13_ok b14_ok) (cutF 45056 b15_ok b16_ok)) (cutF 69632 (cutB 352 b17_ok b18_ok) (cutB 352 (cutA 88 b19_ok b20_ok) (cutA 88 b21_ok b22_ok))))) (cutB 448 (cutF 57344 (cutB 416 (cutF 45056 b23_ok b24_ok) (cutF 45056 b25_ok b26_ok)) (cutF 69632 (cutB 416 (cutA 88 b27_ok b28_ok) b29_ok) (cutB 416 (cutF 75776 b30_ok b31_ok) (cutF 75776 b32_ok b33_ok)))) (cutF 57344 (cutB 480 (cutF 45056 b34_ok b35_ok) (cutF 45056 b36_ok b37_ok)) (cutF 69632 (cutB 480 b38_ok b39_ok) (cutB 480 b40_ok b41_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
