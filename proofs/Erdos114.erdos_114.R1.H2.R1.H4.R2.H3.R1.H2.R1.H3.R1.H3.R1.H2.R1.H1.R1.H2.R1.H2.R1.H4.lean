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
def b0 : Box := ⟨80,88,256,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 27745 :=
  Segment.checked (readColumns 256 0x214e0700e8a0ee0700e4a08e0700e0a00e07022d163637e381c08b458d4deee0702291434378b81c0b55aa291433474b81c0d66b32d96b55aa29143366d0c85cae0700c89d8e0700c49e4e0700c49eee0700c49f6e0700c4a00e0700c8a08e0700c8a10e0700cca16e0700cca1ee0700d0a24e0700d4a2ce0700d8a32e0700dca38e0700e4a3ee0700e8a44e0700f0a48e0700f4a4ce0700fca50e070104a52e07010ca56e070118a58e070120a5ce07012ca5ee070134a60e070140a62e07014ca64e070158a64e070168a64e070174a64e070184a64e070194a62e0701a4a62e0701b4a5ee0701c4a58e0701d8a46e0701e8a38e0701fca2ee070210a26e070224a1ee070238a18e07024ca12e070260a0ce070274a06e07028c9fee0702a49f8e0702bc9f0e0702d49e8e0702f0a6f2678381c0c439d479d4e07033ce771619dc406750d19cc286710819b41866b04199c0c6630219840465d0019640065300193c046490119140863d0418dc1862b0a100000000000000642ec5a6b516cac85bcb0171381c0b0273381c0b0274b81c0b0275b81c0b1276b81c0b3276b81c0b5277381c0b7277381c0b9276b81c0bc276b81c0bf276381c0c3275381c0c7274b81c0cd273381c0d32000007ab9c5f4e117e381c0dd27fb81c0d9280381c0d6281381c0d3281b81c0d0282381c0cd282b81c0ca283381c0c7283b81c0c4284381c0c2284381c0bf284b81c0bc284b81c0ba284b81c0b7284b81c0b5284b81c0b2284b81c0b0284b81c0ae284381c0ab284381c0a9283b81c0a7283381c0a5282b81c0a4282381c0a2281b81c0a0281381c09f280381c09d27fb81c09c27eb81c09b27db81c09a27d381c09927c381c09827b381c097279b81c096278b81c095277b81c095276381c094274b81c094273381c094271381c09526fa545b495169a54596961622585cae0703757a9737b381c0d55ba64dfee070345669c383b81c0cc57a78e1ce0703195ca238a381c0c2612cd66a448d381c0c2612cd66ac5629163ee07030984b359aad56a753a8da48e070288a50e070284a58e070280a60e070280a68e070280a6ee070284a76e070288a7ce07028ca82e070294a88e070298a8ee07029ca92e0702a4a98e0702aca9ce0702b4aa0e0702bcaa4e0702c4aa8e0702d0aaae0702d8aace0702e4aaee0702f4ab0e070300ab2e07030cab2e070318ab2e070324ab2e070330ab2e070340ab2e07034cab0e07035caaee07036caace01aab8c6a6e71a93b06a0f11a6bd8694fc1a3c086870919f44466d1b1000076399cce070365b2d24793a5d2e07035daecd47b3add6e070355aac947d3b5dae070351a8c747ebb9dce070349a4c44803c1e0e070345a2c2481bc5e2e070341a0c04833cde6e070341a0c8642fd612e07033d9ec6632f5218e0703399cc562aed21ee0703359ac361af97cb9589381c0b728ab81c0b528cb81c0b328e381c0b2290b81c0b0292b81c0af295b81c0ad298b81c0ac29c381c0ac29fb81c0ab2a3381c0ab2a6381c0aa2a9381c0a92abb81c0a92adb81c0a92afb81c0a82b1381c0a82b2b81c0a82b4381c0a82b5b81c0a82b7381c0a82b8b81c0a82b9b81c0a92bb381c0a92bc381c0aa2bd381c0ab2beb81c0ac2bfb81c0ae2c0b81c0af2c1381c0b12c2381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨80,88,256,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27186 :=
  Segment.checked (readColumns 256 0x214e0700e0a0ee0700d8a08e0700d4a00e070229143437e381c08a450ccdeee0702d56a89448c91e2e0702d56a89448c51d2e070355aaca652d16888440c19b430172b81c02f276381c02f278b81c02f27b381c02f27db81c02f27fb81c02f282381c030283b81c030285b81c031287b81c032289381c03328ab81c03428c381c03528db81c03628f381c038290b81c039291b81c03b292b81c03d293b81c03f294381c041294b81c044295b81c046296381c049296b81c04b297381c04e297b81c051297b81c054297b81c058297381c05b296b81c05f296381c063295381c067293b81c06b291b81c07028fb81c07428e381c07928c381c07d28ab81c082289381c087287b81c08c286381c091284b81c097283381c09c281b81c0a2280381c0a827e381c0ae27cb81c0b427ab81c0bb278bb1d8e874381c0c449ac95d4e070338e711b19cc546711219b43c66b0d19a42c66509198c2065f07196c1865705194c1464f05192c186450718fc206370a18b438400000000000000192b8169acc5b2b016f2bc5c4e0702b89cae0702bc9d0e0702bc9d6e0702c09d8e0702c89d8e0702d09dae0702d89dae0702e09dae0702ec9d8e0702fc9d6e0703089d4e07031c9d2e0703309cce07034c8000001e0e817b3885f2e0703749f6e0703689fae0703589fce07034ca00e070340a02e070334a04e070328a06e070320a06e070314a08e070308a08e070300a0ae0702f4a0ae0702e8a0ae0702e0a0ae0702d8a0ae0702cca0ae0702c4a0ae0702bca08e0702b0a06e0702a8a06e0702a4a04e07029ca02e0702949fee0702909fce0702889fae0702849f6e07027c9f4e0702789f0e0702749ece0702709e8e07026c9e4e0702689e0e0702689dce0702649d8e0702609d2e0702609cce0702609c6e0702609c09816da605ac99167a6458e9a1602685cce070375729c37b381c0d55927ce00e070344a10e070330a1ee070320a2ae070308a34e0702dca40e0702b4a4ae0702a4a52e070298a5ae070294a62e070290a6ae070290a72e070290a78e070294a7ee070298a84e07029ca8ae0702a0a90e0702a4a96e0702aca9ae0702b0a9ee0702b8aa4e0702c0aa6e0702ccaaae0702d4aaee0702e0ab0e0702ecab2e0702f8ab4e070304ab4e070310ab6e07031cab6e070328ab6e070338ab6e070344ab4e070354ab4e070360ab2e070370ab0e01abb906aae91a9bb86a2f31a7be0698fd1a4c1068b0a19fc486711d1000076b99cce070365b2d2479ba5d2e070359accc47bbadd6e070351a8c847dbb5dae07034da6c547f3bddee070349a4c34813c5e2e070345a2c1482bc9e4e070341a0bf4843d1e8e07033d9ebd485b81c0ce673158abb486b81c0cd66b1188ba488381c0cc6630984b848a381c0b628bb81c0b428db81c0b228f381c0b0291381c0af293b81c0ad296381c0ac299b81c0ab29d381c0aa2a0b81c0aa2a4381c0aa2a7381c0a92aa381c0a92acb81c0a82aeb81c0a82b0b81c0a82b2381c0a82b3b81c0a82b5381c0a82b6b81c0a92b8381c0a92b9b81c0a92bb381c0a92bc381c0aa2bd381c0ab2beb81c0ac2bfb81c0ad2c0b81c0ae2c1b81c0af2c2b81c0b12c3381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨88,96,256,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27838 :=
  Segment.checked (readColumns 256 0x218e0700f4a12e0700eca0ee0700e8a06e0702311838380381c08c460dcdf6e07022d163637b381c0b65b22d1635478381c0cb65ad56a8a450d15cce07036db6d66b32d96b55aa29143376d0cc5cce0700c89dae0700c89e4e0700c89eee0700c89f8e0700c8a00e0700c8a08e0700cca10e0700cca16e0700d0a1ee0700d4a24e0700d8a2ae0700dca32e0700e0a38e0700e4a3ce0700e8a42e0700f0a48e0700f8a4ce070100a50e070108a54e070110a56e070118a5ae070120a5ce07012ca5ee070138a62e070140a64e07014ca64e07015ca64e070168a66e070178a66e070184a64e070194a64e0701a4a64e0701b4a62e0701c8a5f0783b81c076393b81c07a28eb81c07f28bb81c084289b81c089287b81c08e286381c093284381c099282b81c09e281381c0a427fb81c0a927db81c0b027c381c0b629acade8f178bbddeea75381c0bd69cc89dee070318e771b74381c0d239e44c6790f19dc2c6750819c41866f0419ac08669001993fc660fe1973f8658fd1953f4650fe1933f8646ff19040063b0118d40c62b0710000000000000064afc5a8b816d2d45beb4171b81c0b3273381c0b3274b81c0b4275b81c0b5276381c0b7276381c0b9276381c0bb276381c0be276381c0c1275b81c0c5274b81c0c9274381c0ce272b81c0d52000007939c5eee117d381c0dd27e381c0d927f381c0d6280381c0d3280b81c0d0281381c0cd281b81c0ca282381c0c7282b81c0c4283381c0c1283381c0bf283b81c0bc283b81c0ba283b81c0b7283b81c0b4283b81c0b2283b81c0b0283b81c0ad283b81c0ab283381c0a9283381c0a7282b81c0a5282381c0a3281b81c0a2281381c0a0280381c09e27fb81c09d27eb81c09c27e381c09b27d381c09927c381c09827b381c09727a381c097279381c096278381c095276b81c094275b81c094274381c093272b81c0932702505ba9416c2505a294164a5458495175381c0db5e258df0e0703516c98380b81c0cf59268e12e07032d5e9d388381c0c557280e2ce07030582b259289236e07030582b2592a954a2590381c0c160ac964aa552994ca2692b81c0a1295381c0a0297381c09f299381c09f29ab81c09f29cb81c0a029e381c0a12a0381c0a22a1b81c0a32a3381c0a52a4381c0a62a5b81c0a82a6b81c0aa2a8381c0ab2a9381c0ad2aa381c0b02ab381c0b22abb81c0b52ac381c0b82acb81c0bb2ad381c0be2adb81c0c12adb81c0c42adb81c0c82adb81c0cb2adb81c0ce2adb81c0d22ad381c0d52ad381c0d92acb81c0dd2ac3846ace51aaba86a6ee1a8bcc69cf91a5bf8691051a243067d1419b47c401c6e07036c9dae673381c0d96cb451e4e974b81c0d66b3311eceb75b81c0d46a3211f4ed76b81c0d369b191faee77381c0d269311200f078381c0d168b09206f178b81c0d06830120af279381c0cf67af9210f47a381c0ce673158abc585b81c0ce673158abb487381c0cd66b0d86b9488b81c0b728a381c0b528bb81c0b328db81c0b128f381c0b0291b81c0ae294381c0ad297381c0ac29ab81c0ac29eb81c0ab2a2381c0ab2a5b81c0aa2a8b81c0aa2ab381c0a92ad381c0a92af381c0a92b0b81c0a92b2381c0a92b3b81c0a92b5381c0a92b6b81c0a92b8381c0a92b9381c0aa2bab81c0aa2bbb81c0ab2bd381c0ac2be381c0ad2bf381c0ae2c0381c0b02c1381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨88,96,256,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27252 :=
  Segment.checked (readColumns 256 0x218e0700e8a12e0700e4a0ee0700dca06e07022d1636380381c08b458d4df6e070229143337b381c0b55aa25125e2f0c95e0e07032d96b55aa251232573381c0db6db59accb65ad56a89448c5db230173381c030276381c030279381c03027bb81c02f27db81c030280381c030281b81c030283b81c031285b81c031287381c032289381c03328ab81c03428c381c03528db81c03728f381c038290381c03a291b81c03b292b81c03d293b81c03f294381c042295381c044295b81c046296381c049296b81c04c297381c04e297b81c051297b81c055297b81c058297381c05c296b81c05f296381c063295381c067293b81c06b292381c070290381c07428e381c07928c381c07e28ab81c083288b81c088287381c08d285b81c092284381c097282b81c09d281381c0a227fb81c0a827e381c0af27c381c0b527a381c0bd298cb5dee070314e6f2174b99cce472381c0d159d4606731319c44066f0d19b42c66909199c1c6630519841065d0319640c6550219440864d0319240c6430418f4146350718b428400000000000000196bb16a2d85b4b316fac85c6e0702c89cce0702c89d2e0702cc9d4e0702d09d6e0702d89d6e0702e09d8e0702e89d8e0702f49d6e0703049d4e0703109d2e0703249d0e0703389cae07035480000001e6e217b381c0dd27cb81c0da27d381c0d627e381c0d327eb81c0d027fb81c0cd280381c0ca280381c0c7280b81c0c5281381c0c2281381c0bf281b81c0bd281b81c0ba281b81c0b8281b81c0b5281b81c0b3281b81c0b0281b81c0ae281381c0ac281381c0aa280b81c0a8280381c0a727fb81c0a527f381c0a327eb81c0a227db81c0a027d381c09f27c381c09e27bb81c09d27ab81c09c279b81c09b278b81c09a277b81c099276b81c098275381c098274381c097272b81c097271381c09726f25c5b49716aa6059a98162a6457e99175b81c0db5c26cdf0e070351629e381381c0cf54294e14e07032ca20e07031ca2ee070304a38e0702d4a42e0702b0a4ce07029ca56e070294a5ee070290a66e07028ca6ee07028ca74e07028ca7ce070290a82e070294a88e070298a8ee07029ca94e0702a0a98e0702a8a9ee0702acaa2e0702b4aa6e0702bcaaae0702c4aaee0702d0ab2e0702d8ab4e0702e4ab6e0702f0ab8e0702fcab8e07030cabae070318abae070324abae070330abae07033cabae07034cab8e070358ab6e070368ab6e070378ab2e21ac39c6aceb1aabc06a4f51a83e869b001a541868b0d1a045466f2010072389c4e07036cddce773b81c0d86c3411e6e974b81c0d66b32d1eeeb75b81c0d46a31d1f6ed76b81c0d369b151fcef77b81c0d168b09202f078381c0d068301208f279381c0cf67af920ef379b81c0cf67af5214f57ab81c0ce673158abb586b81c0cd66b0d86b9487b81c0b8289381c0b628b381c0b428cb81c0b228e381c0b0290381c0af292381c0ad294b81c0ac298381c0ab29bb81c0aa29fb81c0aa2a3381c0aa2a6b81c0a92a9b81c0a92ac381c0a92ae381c0a92b0381c0a92b1b81c0a92b3381c0a92b4b81c0a92b6381c0a92b7b81c0a92b9381c0aa2bab81c0aa2bbb81c0ab2bd381c0ab2be381c0ac2bf381c0ad2c0381c0af2c1381c0b02c2381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨80,88,256,272,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26189 :=
  Segment.checked (readColumns 256 0x86381c034284b81c033283381c089448c4e04e070221103037eb81c088440bcdf0e0702d16887438b91e4e0702d16887438b51d2e070355aaca652cd6686430b19b22c172b81c02c276381c02b279381c02b27bb81c02b27e381c02c280381c02c282381c02c284381c02d285b81c02e287b81c02f289381c03028ab81c03128bb81c03228d381c03428e381c03528f381c037290381c039290b81c03b291381c03d292381c03f292381c042292b81c044292b81c047293381c04a293381c04d292b81c050292381c053291b81c057291381c05a290381c05e28f381c06228e381c06628d381c06a28bb81c06f28ab81c073289b81c078288b81c07d287381c082286381c087285381c08c284381c091283381c097281b81c09d280b81c0a227f381c0a827db81c0ae27c381c0b527abbddeea75381c0bc478381c0c5275381c0cf2000000000000000000000000000000602d859aad16a2a45b4a716fa985c6e0702949cee0702949d4e0702989dae07029c9e0e0702a09e4e0702a49e6e0702ac9e6e0702b89e4e0702c09e4e0702cc9e0e0702dc9dee0702ec9dae0702fc9d6e0703109d2e0703289cce0703488000001e6e517bb805f4e0703749f8e0703649fae0703589fce07034c9fee070344a00e070338a02e07032ca02e070324a04e070318a04e07030ca04e070304a04e0702fca04e0702f0a04e0702e8a04e0702e0a02e0702d8a02e0702d0a02e0702c8a00e0702c09fee0702b89fce0702b49fae0702ac9f8e0702a89f6e0702a09f2e07029c9f0e0702989ece0702949e8e0702909e6e07028c9e2e07028c9dee0702889dae0702889d4e0702849d0e0702849cae0702849c6e0702889c0a216e28c5b0a4169a94596a7160aa8401cae0703749eae070358a00e070344a10e070338a1ee07032ca2ae07031ca36e07030ca40e070300a4ae0702eca54e0702dca5ee0702c8a66e0702bca6ee0702b4a74e0702b0a7ce0702aca82e0702aca88e0702aca8ee0702b0a94e0702b4a9ae0702b8a9ee0702bcaa2e0702c4aa6e0702ccaaae0702d4aaee0702dcab0e0702e8ab4e0702f4ab6e070300ab6e07030cab8e070318ab8e070324ab8e070330ab8e070340ab8e07034cab8e07035cab6e07036cab4e070378ab2e31ac39c6acec1aa3c46a4f71a7bf4697031a3c2c6851319cc7c400001dce773b81c0d96cb491e8ea75381c0d66b3311f2ec76381c0d56ab251fae07034da6c6380381c0d26930ce08e070345a2c1383b81c0d0682fce14e07033d9ebd387381c0ce672ece22e0703359ac4622e9228e07033198c2612e1230e07032d96c160af178b658db81c0b528fb81c0b3291b81c0b2294381c0b0296381c0af299381c0ae29c381c0ad29f381c0ad2a2381c0ac2a5b81c0ab2a8381c0ab2ab381c0aa2adb81c0a92afb81c0a92b1b81c0a82b3b81c0a82b5381c0a72b6b81c0a72b8381c0a72b9b81c0a72bb381c0a72bcb81c0a72be381c0a82bf381c0a82c0b81c0a92c1b81c0aa2c2b81c0ac2c3b81c0ad2c4b81c0af2c5381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨80,88,272,288,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26750 :=
  Segment.checked (readColumns 256 0x85381c036283b81c034282381c08a450cce02e070225123237e381c088440c0deee0702d16888440bd1e2e07032994b45a221102f574b81c0d56ab2994b45a21d0e2e66ca0d062d272b81c02d276381c02d278b81c02c27b381c02c27db81c02c27fb81c02d281b81c02d283b81c02e285381c02e287381c02f288b81c03028a381c03128bb81c03328cb81c03428e381c03528f381c037290381c039291381c03b291b81c03d292b81c03f293381c041293381c044293b81c046293b81c049294381c04c294381c04f293b81c052293381c056292b81c059291b81c05d290b81c06128fb81c06528eb81c06928d381c06e28c381c07228ab81c077289b81c07c288381c080287381c085285b81c08b284b81c090283b81c095282381c09b280b81c0a127f381c0a727db81c0ad27c381c0b427abc9e4ef77ba9d4e0702ed5e0e0703109d4e07033c82672319a4786691919a4546691119a4346670a19941c6630519840c65f0219740065aff195bfc654fe1943f464efd192bf4646fd1913f4640fd18ebf4636fe18cbf862cff189c0461d0410000065acc5a6af16cab45bcab171381c0ab272b81c0ab274381c0ac275381c0ad275b81c0af276381c0b1276381c0b3276381c0b6276381c0b9275b81c0bd275b81c0c1275381c0c6274381c0cb273381c0d32000000000076b8c5e2e0703749e6e0703649eae0703589eee07034c9f0e0703409f2e0703349f4e0703289f6e07031c9f6e0703109f8e0703089f8e0702fc9f8e0702f49f8e0702e89f8e0702e09f8e0702d89f8e0702d09f6e0702c89f4e0702c09f4e0702b89f2e0702b49f0e0702ac9eee0702a89eae0702a49e8e0702a09e4e0702989e2e0702989dee0702949dae0702909d8e07028c9d4e07028c9cee0702889cae0702889c6e0702849c0a116ea845b2a216a28c59aa4162298572a81072b81c0dd27b381c0d6280381c0d1284381c0ce287b81c0ca28b381c0c628e381c0c2290b81c0bc293381c0b5295b81c0ae298381c0aa29a381c0a829c381c0a629e381c0a629fb81c0a62a1b81c0a62a3381c0a72a4b81c0a72a6381c0a92a7381c0aa2a8b81c0ab2a9b81c0ad2aab81c0af2abb81c0b12acb81c0b32adb81c0b62ae381c0b82aeb81c0bb2af381c0be2afb81c0c12afb81c0c42b0381c0c82b0381c0cb2b0381c0ce2b0381c0d22afb81c0d52afb81c0d92af381c0dd2aeb846b6e51ad3a86b0ef1ab3d06a6fa1a8c0069b071a4c3c6871819d4904001dae673381c0d1379ba5d2e07032cdeeeb75b81c0c737dbb5dae070349a4c447f3bddee070345a2c1480bc1e0e070341a0bf482bc9e4e07033d9ebd4843d1e8e0703399cbc485381c0cd66ae8e1ae0703359ab9388381c0cc662dce26e07032d96c160ad922ce07032d96c0602d5234e07032994bf5facd23ae07032592be5f2e170b2590381c0b1292381c0b0294b81c0af297b81c0ae29ab81c0ae29eb81c0ad2a2381c0ad2a5b81c0ad2a8b81c0ad2abb81c0ac2ae381c0ac2b0381c0ac2b1b81c0ac2b3b81c0ac2b5381c0ac2b7381c0ab2b8b81c0ab2ba381c0ab2bbb81c0ab2bcb81c0ac2be381c0ac2bf381c0ad2c0b81c0ae2c1b81c0af2c2b81c0b02c3b81c0b22c4b81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨88,96,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26729 :=
  Segment.checked (readColumns 256 0x86381c038284b81c036283381c08b458d4e06e070229143337fb81c089448c8df6e070225123137b381c0b45a2211030478381c0ca652d16888440bd5cce070371b484420b91b22e173381c02e276381c02d279381c02d27b381c02d27db81c02d27fb81c02d281b81c02e283b81c02e285b81c02f287381c030288b81c03128a381c03228bb81c03328d381c03428eb81c036290381c037291381c039292381c03b292b81c03d293b81c03f294381c042294b81c044295381c047295b81c04a296381c04c296381c04f296381c053295b81c056295381c05a294381c05e293b81c061292381c066291381c06a28fb81c06e28e381c07328cb81c07728b381c07c289b81c081288b81c086287381c08b285b81c091284b81c096283381c09c281b81c0a127fb81c0a727e381c0ae27cbd5eaf2793b1d8e0702d15eaf2793bddeea75381c0bc5783b1d8e874381c0c5474b81c0d129b47866d1919ac5866913199c406630e19843065f0b196c2865709194c2065108192c206470819042463b0a18d43040000000000000000198b916a2d05b4b216fac45c4e0702c49cce0702c49d0e0702c89d4e0702cc9d4e0702d49d6e0702dc9d6e0702e89d6e0702f49d6e0703009d4e0703109d2e0703209d0e0703389cae070354800000001d6e7178b805e8e07036c9ece0703609f0e0703509f2e0703449f4e0703389f6e07032c9f8e0703209fae0703189fae07030c9fce0703009fce0702f89fce0702ec9fee0702e49fee0702d89fee0702d09fce0702c89fce0702c09fae0702b89fae0702b09f8e0702a89f6e0702a09f4e07029c9f2e0702949f0e0702909ece07028c9eae0702849e6e0702809e2e07027c9dee0702789dce0702749d8e0702749d2e0702709cee07026c9cae07026c9c4e07026c9be9b16da6c5ac9c168a705929d160a785749f175b81c0db59288df2e070350a04e07033ca14e07032ca22e070320a2ee07030ca3ae0702f8a44e0702dca4ee0702c0a58e0702b0a60e0702a4a68e07029ca70e07029ca78e070298a7ee07029ca84e07029ca8ce0702a0a92e0702a4a96e0702a8a9ce0702acaa0e0702b4aa6e0702bcaaae0702c0aaee0702ccab2e0702d4ab4e0702e0ab8e0702ecabae0702f8abae070304abce070310abce07031cabee070328abee070334abee070344abce070350abce070360abae070370ab8e01adb906b4e81ac3b46acf11aa3d86a4fc1a7c08697081a3c3c6851719cc88401c8e271381c0db377b9dcee070361b0d047a3a9d4e070355aaca47c3b1d8e070351a8c747e3b9dce070349a4c447fbbddee070345a2c14813c5e2e070341a0bf482bc9e4e07033d9ebd4843d1e8e0703399cbb485bd5eae0703359aba487381c0cc6630984b8488b81c0cb65b0582b648a381c0ca652fd7eb448bb81c0b328db81c0b128f381c0af291381c0ad293381c0ac295b81c0ab298b81c0aa29cb81c0a92a0b81c0a82a4381c0a82a7b81c0a82aab81c0a82ad381c0a82af381c0a82b1381c0a92b2b81c0a92b4b81c0a92b6381c0a92b7b81c0aa2b9381c0aa2ba381c0aa2bbb81c0ab2bd381c0ab2be381c0ac2bf381c0ad2c0b81c0ae2c1b81c0af2c2b81c0b12c3381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨88,96,256,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26201 :=
  Segment.checked (readColumns 256 0x216e0700d4a12e0700d0a0ce0702251232381b81c089448c4dfee070221103037db81c088440bcdece0702d16887438b91e0e07032994b45a21d0e2d573381c0dc6c8b0db22c172b81c02b276381c02b278b81c02b27b381c02b27db81c02b27fb81c02b281b81c02c283b81c02c285381c02d286b81c02e288b81c02f28a381c03028bb81c03128cb81c03228e381c03428fb81c035290b81c037291b81c039292381c03b292b81c03d293381c040293b81c042294381c045294b81c047294b81c04a294b81c04e294381c051293b81c054293381c058292381c05c291b81c060290b81c06428f381c06828e381c06c28d381c07128bb81c07628ab81c07b289b81c080288381c085287381c08a286381c08f284b81c095283381c09a281b81c0a0280381c0a627ebe5f2f57abb9dce0702b55f2e0702d09ecf0783add6e0702ed1e2ec763a1d0e0703111d2e07034082612119847465f1a19746065b1519644c65512194c4464f10192c3c6470f190c3c63d1018d4484000000000000000000198b616a2c85b4b016fabc5c4e0702bc9cae0702c09d0e0702c49d2e0702c89d4e0702d09d4e0702d89d6e0702e49d6e0702f09d6e0702fc9d4e07030c9d4e0703209d0e0703349cae070354800000000001dae0178381c0db279381c0d727a381c0d327ab81c0d027b381c0cd27bb81c0ca27c381c0c827c381c0c527cb81c0c227cb81c0c027cb81c0bd27d381c0bb27d381c0b827d381c0b627cb81c0b327cb81c0b227c381c0b027bb81c0ae27bb81c0ac27b381c0ab27ab81c0a9279b81c0a8279381c0a7278381c0a5277b81c0a4276b81c0a3276381c0a2275381c0a1274381c0a1273381c0a0271b81c09f27027c5bc9f16da7c5aea0169280598a1162288578a4159a9c5d6e0703689f2e070350a06e07033ca16e070330a24e070320a30e070314a3ce070304a46e0702f4a50e0702e0a5ae0702cca62e0702bca6ae0702b4a72e0702aca7ae0702a8a80e0702a8a88e0702a8a8ee0702aca94e0702aca9ae0702b0a9ee0702b4aa4e0702b8aa8e0702c0aaee0702c8ab2e0702d0ab4e0702d8ab8e0702e4abae0702f0abce0702fcabee070308ac0e070314ac0e070320ac0e07032cac2e070338ac0e070348ac0e070354ac0e070364abee070374abce11aeb946b8e91ad3b86b0f31ab3e06a6fd1a8c0c69b091a4c406871919dc90401c8e271381c0db377b9dcee070361b0cf47aba9d4e070355aac947cbb1d8e07034da6c647ebb9dce070349a4c34803c1e0e070341a0c04823c9e4e07033d9ebe483bcde6e0703399cbc4853d5eae0703359aba486bd9ece07033198b8488381c0cb65ad8e26e07032d96c0602d522ce07032994bf5facd232e07032592bd5eac5238e07032190bc5e2d96caf590381c0ae291b81c0ac294381c0ab296b81c0a9299b81c0a829db81c0a82a1b81c0a72a5381c0a72a8b81c0a72abb81c0a72ae381c0a72b0381c0a82b2381c0a82b3b81c0a92b5b81c0a92b7381c0a92b8b81c0aa2ba381c0aa2bbb81c0aa2bcb81c0ab2be381c0ab2bf381c0ac2c0b81c0ad2c1b81c0ae2c2b81c0af2c3b81c0b12c4b81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨80,88,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26947 :=
  Segment.checked (readColumns 256 0x208e0700fca04e07023d1e3e380381c08e470f0dfae0702391c3b37cb81c08d468e8deae0702d96c8c460e11dee07032d96b65b2311837574381c0d66b32d96b65b22d163666c8d85c8e0700d49d6e0700d49e0e0700d09eae0700d09f2e0700d09fae0700d0a02e0700d4a0ae0700d4a10e0700d4a16e0700d8a1ee0700dca24e0700e0a2ae0700e4a2ee0700e8a34e0700eca3ae0700f4a3ee0700f8a42e070100a48e070108a4ce070110a50e070118a52e070120a56e07012ca5ae070134a5ce070140a5ce07014ca5ce070158a5ce070164a5ce070174a5ce070180a5ae070190a56e0701a0a52e0701b0a4ce0701c0a44e0701d4a3ce0701e4a32e0701f8a2ae07020ca22e070220a1ce070234a14e070248a0ee070260a08e070274a02e07028c9fce0702a49f6e0702bc9eee0702d8a7d2b79b81c0bd3a0c91dee070314e871d74b81c0d03a2458689101a242c687061a1c08684fd1a0be8680f719fbd467cf219ebc4678ef19dbb8672ec19c3ac66ceb19aba8666e91993a4660e91973a0658e81953a0650e91933a4648e91913a863eeb18e3ac630ec18abb4624ef1873c0612f21823d4400001a8c316d3045c8e070375bad96cb45a2c1572b81c0c1273b81c0c2274381c0c4274381c0c6274b81c0c9274381c0cc273b81c0d0272b81c0d62000000000000000073381c0de276381c0d6277b81c0d1278b81c0cd279b81c0ca27ab81c0c627b381c0c327bb81c0c027c381c0bd27cb81c0ba27cb81c0b727cb81c0b527cb81c0b327cb81c0b027c381c0ae27c381c0ac27bb81c0ab27b381c0a927ab81c0a727a381c0a6279b81c0a4279381c0a3278381c0a2277b81c0a1276b81c0a0275b81c09f274b81c09e273b81c09d272b81c09c271381c09c26fa6c5b69b16b26c59e9a16326857c9a172b81c0dd5ca6cdeae070359649c37fb81c0d25727ce0ee07033554a2387381c0c828a381c0bd5cad168af57a91634e07030582b2592a954a2590381c0c0602c160a85428164ae070278a52e070274a5ce070270a64e07026ca6ce07026ca72e070270a7ae0702fd7e9d3a0381c09e2a2381c09f2a3b81c0a02a5381c0a22a6381c0a32a7b81c0a52a8b81c0a62aa381c0a82ab381c0aa2ac381c0ad2ad381c0af2adb81c0b22ae381c0b52aeb81c0b82af381c0bb2afb81c0be2afb81c0c12b0381c0c42b0381c0c72b0381c0cb2afb81c0ce2afb81c0d12afb81c0d52af381c0d92aeb81c0dd2ae3846b4e51acba86aeef1aa3d46a4fb1a7c04697091a3c406851919c49441d4e572b81c0d2377b9dcee070330de6e974b81c0c837b3add6e070314df0f2793b1d8e07030d1f6f47a3b5dae0703011faf57abb9dce070341a0bf57fbbddee07033d9ebd4813c5e2e0703399cbc4823c9e4e0703399cbb4833cde6e0703359aba4843d1e8e0703359ab9484bd1e8e07033198b8485bd5eae07033198c2612dd61af67b381c0cb65b0582b6587bddeee07032d96c0602ed76b5688b81c0b4289b81c0b328b381c0b328c381c0b228e381c0b1290b81c0b1294b81c0b129c381c0b12a2b81c0b22a6b81c0b32a9381c0b32ab381c0b42adb81c0b42af381c0b52b1381c0b52b2b81c0b52b4b81c0b52b6381c0b52b7b81c0b52b8b81c0b62ba381c0b62bb381c0b62bcb81c0b72bdb81c0b82beb81c0b92bfb81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨88,96,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26952 :=
  Segment.checked (readColumns 256 0x82b81c042281b81c09048100e02e070241203f37fb81c08f478f4df8e0702391c3c37c381c08d468e8de8e0702dd6e8d468e51dce07032d96b65b2311838573381c0dc6ca21103746c8d85cae0700d89d6e0700d49e0e0700d49eae0700d49f2e0700d49fae0700d4a02e0700d4a08e0700d8a10e0700d8a16e0700dca1ce0700e0a22e0700e0a28e0700e8a2ee0700eca34e0700f0a38e0700f4a3ee0700fca42e070104a46e07010ca4ae070114a4ee07011ca52e070124a54e07012ca58e070138a5ae070140a5ce07014ca5ce070158a5ce070168a5ce070174a5ce070184a5ae070190a56e0701a0a52e0701b0a4ce0701c4a44e0701d4a3ce0701e8a32e0701f8a2ae07020ca22e070220a1ae070234a14e07024ca0ee070260a08e070278a02e07028c9fae0702a89f4e0702c0a75317bb81c0b739fca5e6e0702f8e832277381c0c73a1c6dd0e070348e89141a2438689091a1c10685001a13f0682f81a03d467ef319f3c467aef19e3b4674ec19cbac670ea19b3a466ae8199b9c664e719839c65ce6196398656e6194b9864ee719239c644e818fba0638e918cba862ceb1893b061eed185bb860ef0180bcc400001a6c8171b81c0de6cb14dcae070375bada6d34da6c5573381c0c5273b81c0c7274381c0c9274381c0cb274381c0ce273b81c0d2272b81c0d820000000000000000073381c0da275b81c0d3276b81c0cf278381c0cb279381c0c7279b81c0c427a381c0c027ab81c0bd27b381c0ba27bb81c0b827bb81c0b527bb81c0b327b381c0b127b381c0af27b381c0ad27ab81c0ab27a381c0a927a381c0a8279381c0a6278b81c0a5278381c0a3277b81c0a2276b81c0a1276381c0a0275381c09f274381c09e273381c09d271b81c09d2702705ba9b16ca6c5a89b1662685869a15e2685d4e07036d6e9a37bb81c0d558a70e02e070345589e384b81c0cc54288e20e07031ca2ce0702f160a338e381c0c160ac562a954a85642e07030180b0582a150a45227da4ce0702fd7eae572994ca251275a56e070270a5ee07026ca66e07026ca6ee07026ca76e07026ca7ee070270a84e070274a8ae070278a90e07027ca96e070284a9ce070288aa2e070290aa6e070294aaae07029cab0e0702a4ab4e0702b0ab6e0702b8abae0702c4abce0702d0abee0702dcac0e0702e8ac2e0702f4ac2e070300ac4e07030cac4e070318ac4e070324ac4e070334ac2e070340ac2e070350ac0e07035cabee07036cabce01aeb8c6b6e81ad3b46b0f21aabe06a6ff1a84186990d1a3c546831e171b81c0db275ba1d0e572b81c0d14783a1d0e07032cde6ee773a5d2e07031d1ecf0783add6e0703111f2f2793b1d8e0703091f6f47a3b5dae0703011faf57abb9dce0702f91fef77bbbddee07033d9ebd580be1f0f078381c0ce672ed606f178b81c0cd66ae920af279381c0cd66ae520ef379b81c0cc662e1212f47a381c0cc662e1216f57ab81c0cc6630984b75863d9ece07032d96c160ad961cf77bb81c0b53883e1f0e0702d0e24e0702cca28e0702c8a2ce0702c8a32e0702c4a3ae0702c4a44e0702c4a5ee0702c4a831088381c0b23a54562ae0702ccea1188c381c0b43aab81c0b42acb81c0b52aeb81c0b52b0b81c0b52b2381c0b62b3b81c0b62b5b81c0b62b6b81c0b62b8381c0b62b9b81c0b72bab81c0b72bc381c0b82bd381c0b82be381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨80,88,288,320,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26020 :=
  Segment.checked (readColumns 256 0x82381c08d468e8e04e0702351a3937fb81c08c460dcdfae07022d163637cb81c08a450d0deae0702d56a8a450cd1dee07032d96b55aa251232574381c0db6db59accb65ad56a89448c5db031172381c030275381c030278381c02f27a381c02f27cb81c02f27eb81c02f280381c030282381c030283b81c031285381c031287381c032288381c033289b81c03428b381c03528c381c03728db81c03828eb81c03a28fb81c03c290b81c03e291b81c040292381c042293381c044293b81c047294381c049294b81c04c294b81c04f294381c052294381c055293381c059292b81c05d291b81c061290b81c06528fb81c06928eb81c06d28d381c07228bb81c07628ab81c07b289381c080287b81c085286381c08a285381c090283b81c095282b81c09b281381c0a127fb81c0a727e381c0ad27c381c0b427a381c0bb278381c0c429dca5d4e07033ce7f1f19fc6067f1419fc3c67f0a19fc1867d0319ebfc67afd19e3e8676f819d3d8672f519c3cc66ef219abc4668f0199bbc662ef1983b865cee196bb4656ed194bb464eed192bb4646ed1903b863aee18d3b862eef18a3c0622f1186bc8612f31823d84001a0c116baf85b4bd172381c0de6f371b8d86c33d9ebd673381c0be273b81c0c0274381c0c2274b81c0c4274b81c0c7274b81c0cb274381c0d0273381c0d52000000000000000000000071b81c0d4273b81c0ce274b81c0ca275b81c0c6276381c0c2276b81c0c0276b81c0bd277381c0bb277381c0b8277381c0b6276b81c0b4276b81c0b2276381c0b1275b81c0af275381c0ad274b81c0ac274381c0ab273b81c0aa272b81c0a9272381c0a8271381c0a72702985baa616da945aea5169a94598a5162298574a7157aac5cae0703749ece070358a00e070344a10e070338a20e070328a2ce070314a38e070300a42e0702e0a4ce0702b4a56e0702a0a60e070294a68e07028ca70e070288a78e070288a80e070288a86e070288a8ce07028ca92e070290a98e070294a9ee070298aa4e0702a0aa8e0702a4aaee0702acab2e0702b4ab6e0702c0abae0702c8abce0702d4abee0702e0ac0e0702ecac2e0702f8ac4e070304ac4e070310ac6e07031cac6e070328ac6e070334ac6e070344ac4e070350ac4e070360ac2e070370ac0e01afb906bae91ae3b46b4f31abbe06aaff1a941469d0d1a54546871e19c4b441d6e572b81c0d13783a1d0e07032cde8ea75381c0c637c3b1d8e07030cdf6ed76b81c0c037ebb9dce0702f8e00f078381c0ce672f1204f178b81c0ce672ed208f279381c0cd66ae520ef379b81c0cc662e1212f47a381c0cc662dd216f57ab81c0cb65ad921af67b381c0cb65ad521ef77bb81c0ca652d1222f87c381c0ca652fd7eb3589be5f2e07032592be5f2c962ae07032592bd5eadd6eb158bb81c0b128cb81c0b028e381c0af290381c0af292b81c0ae296b81c0ae29e381c0ae2a4c5228e0702bcea3188c381c0b03ab381c0b12adb81c0b22afb81c0b32b1b81c0b32b3b81c0b42b5381c0b42b6b81c0b52b8b81c0b52b9b81c0b52bb381c0b62bcb81c0b62bdb81c0b72bf381c0b72c0381c0b82c1381c0b92c2381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨88,96,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27906 :=
  Segment.checked (readColumns 256 0x20ce0700f4a08e0702391c3b381381c08d468e4dfee070231183837e381c08b458d8df2e0702d96c8b458d51e8e0702d56a8a450d11dee07032d96b55aa291433573381c0dc6c8c8db231172b81c031275b81c030278381c03027ab81c03027cb81c03027eb81c030280b81c030282381c031284381c031285b81c032287381c033288b81c03428a381c03528bb81c03628d381c03728e381c03928fb81c03a290b81c03c291b81c03e293381c040294381c042295381c044295b81c046296b81c049297b81c04c297b81c04e298381c052298381c055298381c058298381c05c297b81c060297381c063296b81c068295381c06c293b81c070291381c07528eb81c07928cb81c07e28ab81c083289381c088287381c08e285b81c093284381c099282381c09f280b81c0a529fcc1fae0702b0e85297cb81c0b33a2491eae0702e8e8d1e78381c0c43a3c5dd2e070340e8f101a3c2c68f071a340c68aff1a2bf0688f91a1bdc684f51a0bcc680f119fbc067aee19e3b4676ec19cbac670eb19b3a866ae9199ba4662e91983a065ce81963a0654e81943a464ae91913a4640ea18eba8634eb18bbb0626ed1883b8618ef1843c0606f31000683105acc1171b81c0dd6d304dcae070375bad96cb45a2c1573b81c0c2274381c0c4274b81c0c6274b81c0c9274381c0cc273b81c0d1272b81c0d620000000000000000000072b81c0d4274381c0cf275b81c0ca276b81c0c6277b81c0c3278381c0bf278b81c0bc278b81c0ba278b81c0b7278b81c0b5278b81c0b3278b81c0b0278381c0ae278381c0ac277b81c0ab277381c0a9276b81c0a7276381c0a6275b81c0a5274b81c0a3274381c0a2273381c0a1272381c0a0271381c09f2702785ba9d16d2745ac9c168a705949b161a6c57a9a175b81c0da5ba6cdf2e070351629d381b81c0cf5627ce16e07032ca24e070318a32e0702fca3ee07032190bc5e2d96cb359ac562af792381c0c361ad168ad56aa552a5694b81c0c160ac964aa552994ca2697381c0a0299381c09f29b381c09e29d381c09e29f381c09e2a1381c09e2a2b81c09f2a4381c0a02a5b81c0a12a7381c0a22a8b81c0a42aa381c0a52ab381c0a72acb81c0a92adb81c0ab2aeb81c0ad2afb81c0b02b0381c0b22b0b81c0b52b1381c0b82b1b81c0bb2b2381c0be2b2b81c0c12b2b81c0c42b2b81c0c72b2b81c0cb2b2b81c0ce2b2b81c0d22b2b81c0d52b2381c0d92b1b81c0dd2b13846c2e51b03a46bcee1ae3cc6b4f81ac3f46ab031a942469f101a5c5c6872371b81c0db376b99cce070338de4e974b81c0c837b3add6e07030cdf2ec76381c0c037e3b9dce0702f4dfeef77b81c0bb3813c5e2e0702e4e08f279381c0cc662dd20ef379b81c0cb65ad9212f47a381c0ca652d1216f57ab81c0ca652cd21cf77bb81c0c964ac9220f87c381c0c964ac5224f97cb81c0c8642c1228fa7d381c0c8642bd22cfb7db81c0c763aed76ae58c3f1f8e07031d8eba5d2b5636e0702b4a3ce0702b0a42e0702aca4ee0702a8a5ee0702a8a7ce0702a4a93148a381c0a93a8c6230e0702a8ead1b8db81c0ab3ad381c0ad2af381c0ae2b1381c0af2b2b81c0b02b4381c0b12b5b81c0b22b749e4ee0702ccee32894381c0b33ba4aa54e0702d0eed2b95b81c0b43bccb258e0702d4ef72d96b81c0b63beb81c0b62c0381c0b72c1381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨88,96,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 27455 :=
  Segment.checked (readColumns 256 0x83381c08d468e8e08e0702311838381381c08c460dcdfee07022d163537e381c08a450d0df2e0702d56a8a450cd1e8e0702d56a89448c91dee07032d96b55aa251231573381c0dc6c0c0db02f172b81c02e275b81c02e278381c02e27a381c02e27cb81c02e27eb81c02e280381c02e282381c02e283b81c02f285b81c030287381c030288b81c031289b81c03228b381c03428cb81c03528db81c03628f381c038290381c03a291381c03c292381c03e293381c040294381c042294b81c044295b81c047296381c04a296b81c04c296b81c050296381c053296381c056295b81c05a294b81c05e294381c062293381c066291b81c06a290381c06f28eb81c07328d381c07828bb81c07d28a381c082288b81c087287381c08c285b81c092284381c098282381c09e280b81c0a427eb81c0ab29e4c5f4f67b3cde6ed76b81c0b26a0ca5ecf379bc1e0eb75b81c0ba6a1c89e0e07030ce8b1b74b81c0d03a345068d0f1a2c2c68b071a240c687001a1bf4684fb1a0be0680f619fbd467cf319ebc8676f119d3bc672ee19bbb866ced19abb0666ec198bac660eb1973ac658ea1953a8650ea1933a8646eb1903ac63cec18dbb0630ed18abb4622ee1873bc614f01833c85fef6100693045aebf171b81c0dd6dafcdcae070371b8d86c341a0c0573b81c0c1274381c0c3274b81c0c5274b81c0c8274b81c0cc274381c0d0272b81c0d620000000000000000000000071381c0d1272b81c0cb274381c0c7274b81c0c3275381c0c0275b81c0bd275b81c0bb275b81c0b8275b81c0b6275b81c0b3275381c0b1275381c0b0274b81c0ae274381c0ac273b81c0ab273381c0a9272b81c0a8271b81c0a7271381c0a62702905bca416e28c5b2a216b2845a4a116628458aa015f280570a0175b81c0da58a88df4e070350a08e07033ca18e07032ca26e07031ca34e070308a3ee0702f0a4ae0702c8a54e0702a8a5ee070298a66e070290a6ee070288a78e070284a7ee070284a86e070284a8ce070288a94e070288a9ae07028caa0e070290aa6e070298aaae07029cab0e0702a0ab4e0702a8ab8e0702b0abce0702b8ac0e0702c4ac4e0702d0ac6e0702dcac8e0702e8acae0702f0acce0702fcacce070308acee070318acee070324acee070330acee07033cacee07034cacce07035cacce070368acae070378ac8e21b1b986c2eb1b03bc6bcf41ae3e86b4ff1abc146a90b1a8448699191a2495c6e070368ddce773b81c0ce379ba5d2e07031cdeeeb75b81c0c337d3b5dae0702fcdfcef77b81c0bc3803c1e0e0702e4e06f178b81c0b73833cde6e07032d96b64843d1e8e07032994b4485bd5eae07032994b3486bd9ece07032592b1487bddeee07032190b0488be1f0e07032190af48a3e9f4e07031d8eae48b3edf6e07031d8ead48c3f1f8e07031d8eba5d2b5634fd7eb81c0c6632e572ac58eb81c0c6632e572ab490381c0c562ae170b158aa9648e0702a8a52e0702a4a64e0702a0a80e0702a0a97158ab81c0a83a9c6632e0702a0eb11c8e381c0aa3aeb81c0ab2b0381c0ad2b2381c0ae2b3b81c0b02b5c964ae0702c0edd2793b81c0b13b8ca250e0702c8ee92a95381c0b33bb4ae56e0702d0ef32c96381c0b43bdcb65ae0702d4efd2f97b81c0b63c04c260e0702dcf053198b81c0b83c2381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨80,88,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 27653 :=
  Segment.checked (readColumns 256 0x1fce07024d264537eb81c09249110df6e070245224237cb81c09048100dece0702e17090480fd1e4e0702e1708f478f91dce07033198b75ba391c3c573b81c0da6ca29143b46c0e85c6e0700e89d2e0700e49dce0700e49e6e0700e09eee0700e09f4e0700e09fce0700e0a02e0700e0a0ae0700e4a10e0700e4a16e0700e8a1ce0700eca20e0700f0a26e0700f4a2ce0700f8a30e0700fca36e070100a3ae070108a3ee070110a42e070118a48e070120a4ce070128a4ee070130a52e070138a56e070144a58e07014ca5ae070158a5ce070164a5ee070170a5ee070180a60e07018ca62e07019ca62e0701a8a62e0701bca64e0701cca6b2a9547e3f0a85381c07759b4ae5728944964b209042e16e0701f1e692c8eb81c08138bb81c085289381c08a287381c09029fcd214e070254e853183381c09b3a2cba04e070284e8f2b7fb81c0a73a4ca1f8e0702b4e97247c381c0b43a6481e8e0702ece9b1b77b81c0c43a7455d2e07033ce9d0f1a7c2469d031a73f469cf81a6bcc69aef1a63b0696e91a539c692e41a438868ee01a338068ae070374a88e070370a86e07036ca82e070368a80e070364a7ce070360a7ae07035ca76e070358a72e070358a6ee070354a6ce070354a68e070354a62e070354a5ee070354a58e070354a52e070358a4ee070358a48e070358a42e07035ca3ce070360a36e070364a30e070368a2ae07036ca22e070370a1ce070374a14e070378a0ce018138c5f8e671b81c0dd379bb9cae07036cdcce0703689cee0703649d0e0703649d0e0703609d0e07036db6d6373b81c0dc6e35cdcae0703648000000000000000000000000001c0cd172381c0c7273b81c0c3274381c0bf274b81c0bc275381c0b9275381c0b6275381c0b4275381c0b2275381c0b0274b81c0ae274b81c0ac274381c0aa273b81c0a9273381c0a7272381c0a6271b81c0a52702905bca316e2885b0a1169a80596a0161a7c5789e172b81c0dd5b278deae070359609f37fb81c0d256280e0ee07033558a0387b81c0c757a78e2ae0702f97cad56a71236e0702f57aac56269242e0702f57aab55a894499593381c0bc5e2a954a150a61656e070260a5ee07025ca66e070258a70e0702ed769639db81c0bc5e25ce7ee070260a86e070264a8ce070268a92e07026ca98e070270a9ee070278aa4e07027caa8e070284aaee07028cab2e070294ab6e07029cabae0702a4abee0702b0ac0e0702bcac2e0702c4ac6e0702d0ac8e0702dcac8e0702e8acae0702f4acae070300acce07030cacce070318acce070328acce070334acae070344acae070350ac8e070360ac6e070370ac4e01b0b906bee91af3b86b8f41ad3e86af011aac206a50f1a6c6068f2475381c0d1377381c0ca279381c0c527ab81c0c227c381c0be27d381c0bc27eb81c0ba27fb81c0b8280b81c0b6281b81c0b5282381c0b4283381c0b3283b81c0b2284c0e06fe7f3d1e8e0702c961504823fdfef57ab81c0c964ac9a1700803d5eae07032592b258640602f67b381c0c964ac961b0180bd9ece07032592b2586c0602f67b381c0c964ac961cf77bb81c0c964af97cb2587bddeee07032592be5f2c9620f87c381c0b23893e5f2e0702c8e26f97cb81c0b238b381c0b228cb81c0b228eb81c0b42a3cb65b1389b81c0b54a745e2ee0702d8ea91a8d381c0b83ac47238e0702e4eb91e8f381c0bb3b048240e0702f0ec92291381c0bd3b3c8e46e0702f4ed52592b81c0be3b6c9a4ce0702f8edf2793b81c0bf3b94a652e0702fcee92a95381c0c03bbcae56e070300ef32c96381c0c13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨88,96,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 27582 :=
  Segment.checked (readColumns 256 0x7f381c0944a120dfae07024d264637e381c09349914df4e070249244337c381c0b95ca45224147ab81c0b85c2412040478b81c0cc662e17090480fd5dae07033198b85c23d1e3d572b81c0dd6ba29143c46c0ec5c8e0700ec9d4e0700e89dce0700e49e4e0700e49ece0700e49f4e0700e49fce0700e4a02e0700e4a08e0700e4a0ee0700e8a14e0700eca1ae0700eca20e0700f0a24e0700f4a2ae0700f8a30e070100a34e070104a38e07010ca3ee070110a42e070118a46e070120a4ae070128a4ee070130a50e07013ca54e070144a56e070150a58e07015ca5ae070168a5ce070174a5ce070180a5ee070190a5ee07019ca60e0701aca62e0701bca64e0701cca6b2a9547e3f0a85381c07859acaa552793c92491f8fc2a14e0701f1e632d8e381c08138b381c086288b81c08b286b81c09029fcce12e070258e853082b81c09b3a2cba04e070284e8f2a7f381c0a73a4c9df6e0702b8e95237bb81c0b53a647de6e0702f4e9b1a77381c0c63a6c51d0e070348e9d0d1a741c69d011a73ec69af61a6bc8698ee1a5bac696e81a5394692e31a438468ee01a3381c0de2a2b81c0dc2a1b81c0db2a1381c0da2a0b81c0d829fb81c0d729f381c0d729e381c0d629db81c0d529cb81c0d429bb81c0d429ab81c0d4299b81c0d3298b81c0d3297381c0d3296381c0d4294b81c0d4293381c0d4291b81c0d5290b81c0d528f381c0d628db81c0d728c381c0d828a381c0d9288b81c0da287381c0db285381c0dc283b81c0de281b805fcef77b9dcee3703751f0e672381c0db372b81c0da273381c0d9273b81c0d9273b81c0d9273b81c0dc6e360dcce070371b8d8372381c0dd6eb68c0000000000000000000000000001bccc171381c0c6272381c0c2273381c0be273b81c0bb273b81c0b8273b81c0b5274381c0b3273b81c0b1273b81c0af273381c0ad273381c0ab272b81c0aa272381c0a8271381c0a72702945bea416e28c5b2a216aa8859ea1163a8057ea015ca7c5d4e07036d64a037bb81c0d555a88e02e070344a12e070330a20e07031d54a138b381c0bf5fabd5e9e48eb81c0be5f2b55a9b491381c0bd5eaad56a25126564ee0702f178aa552854298596381c097298b81c09629ab81c09629cb81c09629eb81c0bb5da58e82e07025ca88e070260a8ee070264a96e070268a9ce070270aa0e070274aa6e070278aace070280ab0e070288ab6e070290abae070298abee0702a0ac0e0702acac4e0702b8ac6e0702c0ac8e0702ccacae0702d8acce0702e4acee0702f0acee0702fcacee070308ad0e070314ad0e070324acee070330acee070340acee07034cacce07035cacae070368ac8e070378ac6e31b139c6c0ed1afbc86baf91ad4006b1071aac346a31771b81c0db3a5c89d6e07033ce852f77b81c0c9379b81c0c427b381c0c127c381c0bd27db81c0bb27eb81c0b927fb81c0b7280b81c0b5281b81c0b4282b81c0b3283381c0b2284381c0b2284b81c0b1285381c0b1285b81c0c964ac4e18e07032592b1386c0602f67b381c0c964ac561ae07032592b138740a04f77bb81c0c964ac961f0381bddeee0702c9220f87c381c0b2388be1f0e0702c4e24f97cb81c0b1389be5f2e0702c4e2ae0702c8a2ce0702cca7d358cb81c0b53a5cc261158ab81c0b64a8c6230e0702e0ead1b8db81c0b93adc763ae0702ecebd1f8fb81c0bc3b148642e0702f4ecb2291381c0be3b449248e0702f8ed72592b81c0bf3b749e4ee0702fcee32894381c0c03b9ca652e070300eeb2a95381c0c13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨80,88,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 27688 :=
  Segment.checked (readColumns 256 0x7bb81c0bc5e25d2e4d47b381c0bb5da592c4b47ab81c0bb5da552a49479b81c0ba5d2512847479381c0ba5d24d2645477b81c0cd66ae57292491115d6e07035daecd66ae572924910d9cce070371ac8c461051ae401700fc5cee0700fc9d8e0700f89e0e0700f49e6e0700f49eee0700f49f4e0700f49fae0700f4a00e0700f4a06e0700f4a0ae0700f8a10e0700f8a16e0700fca1ae070100a20e070104a24e070108a2ae07010ca2ee070114a32e070118a36e070120a3ae070128a3ee070130a42e070138a46e070140a4ae070148a4ee070154a4ee070160a50e07016ca52e070178a52e070184a54e070194a54e0701a0a54e0701b0a56e0701c0a56e0701cca652c9649e4f1d8ec2612e0701dda712d96c9e4f229143218e0701f1a77359acbe5f24924361ae070201a813198c8e38e070211289359ac9a2ce07022528f2888381c08e3a4ca218e07024ce972884381c0993a6c9a08e07027ce9d2480381c0a53a8489f8e0702b0ea31f7c381c0b33a946de8e0702e8ea71777b81c0c33aa445d2e07033ceab0b1aac146aafe1aabe06aaf21aa3b46a8e91a9b946a6e21a93806a2e070374aa2e07036caa0e070364a9ee07035ca9ce070354a9ae07034ca96e070344a94e070340a92e070338a8ee070334a8ce070330a88e07032ca86e070328a82e070324a7ee070320a7ae07031ca76e07031ca70e07031ca6ce070318a66e070318a62e070318a5ce07031ca56e07031ca50e07031ca4ae070320a44e070324a3ee070328a38e07032ca30e070330a2ae070334a24e07033ca1ce070348a14e070354a0ce070360a04e0703649fae0703609f2e0703609e8e0703609dee0703609d6e572b81c0d9373b8dc6e07036cc00000000000000000000000000000000000001aac416bafc5b0bb16cae05b2b616c2d05aeb216aac05a6af167ab8592ad160ab4570ad1072b81c0dd27a381c0d627f381c0d2283381c0ce286b81c0c928a381c0c228d381c0c2612cd66ac56291640e0702fd7eaf57a9d4e9e592b81c0be5f2b55aa452281409b695381c099297b81c09729a381c09629c381c0bb5da54e78e0702ed76953a0381c0952a2381c0962a3b81c0972a5b81c0982a7381c0992a8b81c09a2aa381c09c2ab381c09d2acb81c09f2adb81c0a12aeb81c0a32afb81c0a52b0b81c0a72b1b81c0aa2b2381c0ac2b3381c0af2b3b81c0b22b4381c0b52b4b81c0b82b4b81c0bb2b5381c0be2b5381c0c12b5b81c0c42b5b81c0c72b5b81c0cb2b5b81c0ce2b5381c0d22b5381c0d52b4b81c0d92b4381c0dd2b3b846cce61b2bac6c8f11b13e06c0ff1af4186b70e1ac45dd4e070340ea91f77b81c0c93a7ca1e4e07030ce8f327b381c0be37cb81c0ba27db81c0b727f381c0b4280381c0b1281381c0af282381c0ad283381c0ab284381c0aa284b81c0a9285381c0a8285b81c0a8286381c0a7286b81c0a8286b81c0a8287381c0a9287381c0aa287381c0ab287381c0ac287381c0c763ab4e1ce07031d8eae387381c0c8642bce1ce07032592bd5eac521ae07032592be5f2c921b0783c0602f67b381c0b4586381c0b5285b81c0b62a1ce616f57ab81c0b84a74b616f57ab81c0ba4aa49216e0702f0eb11d86381c0be3aec521ce070300ec12090442210080381c0c25b248a450180b81c0c34b3c8e470180b81c0c54b4c92490281381c0c64b649a4d0381b81c0c74b7c9e4f0381b81c0c84b8ca2510482381c0c94) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨88,96,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27464 :=
  Segment.checked (readColumns 256 0x1eee0702f178984c1411ece0702f178974b9391eae0702ed76964b1311e8e0702ed76954a9291e6e0703359aba5d2512848578b81c0cd66ae974944a11d5dce0703359aba5d24d2645575381c0d769910dc8e070375a84336b9045c4e0701009cee0701009d6e0700fc9dee0700f89e6e0700f89ece0700f89f2e0700f89f8e0700f89fee0700f8a04e0700f8a0ae0700fca0ee0700fca14e070100a18e070104a1ee070108a22e07010ca28e070110a2ce070118a30e07011ca34e070124a38e07012ca3ce070134a40e07013ca44e070144a48e07014ca4ae070158a4ce070164a4ee070170a4ee07017ca50e070188a50e070198a50e0701a4a50e0701b4a50e0701c0a4ee0701d0a4ce0701e0a632b91b81c07c39b4ca652f97ca23ce07020567932994a630e0702152832a8a381c08a3a2caa1ee07023ce912985b81c0943a54a20ee070268e992681b81c0a03a7491fee070298e9f217db81c0ad3a8479eee0702d0ea51a79b81c0bc3a9c59dce070314ea71074381c0d23aa4286a9041aa3f46a8f61aa3c46a6ec1a9ba06a6e41a93846a2e01a8b81c0dc2a8381c0da2a7b81c0d82a7381c0d62a6b81c0d42a6381c0d22a5b81c0d02a5381c0cf2a4381c0cd2a3b81c0cc2a2b81c0cb2a2381c0ca2a1381c0c92a0381c0c829f381c0c729eb81c0c629d381c0c629c381c0c529ab81c0c5299b81c0c5298381c0c5296b81c0c5295381c0c6294381c0c6292b81c0c7290b81c0c728f381c0c828db81c0c928c381c0ca28ab81c0cb288b81c0cc286b81c0cf285381c0d3283381c0d6281381c0d827eb81c0d827cb81c0d827a381c0d8277b81c0d9275b81c0da273381c0dc2000000000000000000000000000000000000000673185a4c016a2f05a8b916a2dc5a6b5168acc59cb21652c4584b1100074b81c0db27b381c0d5280381c0d1284381c0cd287b81c0c928ab81c0c228db81c0c4622d96caf57ab158a8690b81c0c0602c160a85429148a0693381c0be5f2b55aa552a85429c695b81c09a298381c09829ab81c09629cb81c09629eb81c0bb5da54e82e070258a8ae070258a92e07025ca98e070260a9ee070264aa4e070268aaae07026cab0e070274ab4e070278abae070280abee070288ac2e070290ac6e07029cac8e0702a4acce0702b0acee0702bcad0e0702c4ad2e0702d0ad4e0702dcad6e0702e8ad8e0702f4ad8e070300ad8e07030cad8e07031cad8e070328ad8e070334ad8e070344ad8e070350ad6e070360ad4e070370ad2e01b43946ceea1b33c06c8f71b13fc6c3051af439c6e07036ceb71675b81c0ce3abc79dee07031cea72679b81c0c23a6cb9ece0702f4df2e0702e49f8e0702d89fee0702cca02e0702c0a06e0702b8a0ae0702b0a0ee0702a8a10e0702a4a14e0702a0a16e07029ca18e070298a1ae070298a1ae070298a1ce07029ca1ce07029ca1ce0702a0a1ee0702a4a1ee0702a8a1ee0702b0a1ee07031d8ead387b81c0c763ab8e1ce07032190b0386b81c0c964af97cb2486381c0ca652fd7eb95cacd616e0702d4a16e0702d8a14e0702e0a933584bd1e8e0702e52a32b84bd1e8e0702ed2ad2484381c0bd3ad47a10e0702fcebd1784381c0c13b143e14e07030cecb2291446230180b81c0c55b4492490281381c0c64b5c964b0281381c0c74b6c9a4d0381b81c0c84) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨80,88,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 26670 :=
  Segment.checked (readColumns 256 0x1fce070241204037e381c08f478f8df6e07023d1e3d37c381c08e470ecdece0702dd6e8d468e91e4e0702d96c8c460e11dce07032d96b65b2311837573b81c0db6b8d8dae35171b81c034274b81c034277381c033279381c03327b381c03327d381c03327eb81c033280b81c033282381c034283b81c034285381c035286381c036287b81c037289381c03828a381c03928b381c03a28cb81c03c28db81c03d28eb81c03f28f381c041290381c043291381c045291b81c048292b81c04a293381c04d293b81c04f293b81c052293b81c056293b81c059293b81c05c293381c060292b81c063291b81c067290b81c06b28f381c07028db81c07428c381c07928ab81c07e289381c083287b81c088286381c08d284b81c093283381c099281b81c09f280381c0a529e4e5f8e0702ace892f7cb81c0b23a3ca5eae0702e8e932378381c0c33a5471d4e07033ce99151a643c6990a1a6410698ff1a5be8696f61a53cc694f01a4bb4690ea1a43a068ee61a339068ae31a2384684e01a0b80680e070374a7ce070370a7ae070370a76e07036ca74e070368a70e070364a6ce070364a6ae070364a64e070360a60e070360a5ce070360a56e070360a50e070364a4ce070364a46e070364a40e070368a3ae070368a34e07036ca2ee070370a28e070370a22e070374a1ae018538060ae2180395c6e070370df4ea72b81c0db373381c0d9273b81c0d9274381c0d8274381c0db6db58dd0e07036db6d5373b81c0db6db54dcae0703608000000000000000000000000000000001aacb16cb145b6c116e2f85babb16eae45bab716e2d45b6b316d2c45b2b016babc5a8ae168ab8598ae162ab8572b210072b81c0dd27b381c0d6280381c0d1284381c0cd288381c0c928bb81c0c428eb81c0bd291b81c0ab294381c0c2612cd66ac562a150a4696b81c0a1298b81c09f29b381c09d29d381c09c29f381c09c2a1381c09c2a2b81c09d2a4b81c09e2a6381c09f2a7b81c0a02a9381c0a12aa381c0a22abb81c0a42ad381c0a62ae381c0a82af381c0aa2b0381c0ac2b1381c0af2b1b81c0b12b2381c0b42b3381c0b72b3b81c0ba2b3b81c0bd2b4381c0c02b4381c0c32b4b81c0c62b4b81c0c92b4b81c0cd2b4381c0d02b4381c0d42b4381c0d72b3b81c0db2b33806cae31b23a06c4ed1b03c86bcf81ae3f86b5051abc306a9131a7c7468f2a75ba1d0e572b81c0d05783b1d8e874381c0c9479b81c0c427bbc5e2eb75b81c0c047d3cde6ed76b81c0bd47e381c0ba27fbddeeef77b81c0b7480b81c0b5281b81c0b4282b81c0b2283bf5faf379b81c0b1484bf9fcf47a381c0b0485381c0af28640602f67b381c0ae486c0602f67b381c0c763ab961d02813ddeee07031d8eae587c0e06f77bb81c0c763ab962104823e1f0e07031d8eae588be1f0e07031d8eae4893e5f2e07032190af489be5f2e07032190bc5e2bd628fa7d381c0af38b3edf6e0702bce2efb7db81c0af38d381c0af28eb81c0af2a04d646e0702c0e9b168b381c0b23aa46a34e0702cceb31c8e381c0b53af47e3ee0702dcec52190b81c0b83b2c8a44e0702e8ed32492381c0bb3b649a4ce0702f0edf2793b81c0bd3b94a652e0702f8eeb2a95381c0be3bbcae56e0702fcef52d96b81c0c03be4ba5ce070300efd2f97b81c0c13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨88,96,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 26591 :=
  Segment.checked (readColumns 256 0x1fce070249244337eb81c09148904df8e0702e17090480fd1f4e0702e1708f478f91f0e0702dd6e8e470f11eae0702dd6e8e470ed1e2e07033198b75ba351a39576b81c0d66b32d96b65b2311838672b81c0dd6b0dcdb036171b81c035274b81c035277381c034279381c03427b381c03427d381c03427eb81c034280381c034281b81c034283381c035284b81c036286381c036287381c037288b81c039289b81c03a28b381c03b28c381c03d28d381c03e28e381c04028f381c04228fb81c044290b81c046291381c048292381c04b292b81c04d293381c050293381c053293381c056293381c05a292b81c05d292b81c060292381c064291381c068290381c06c28eb81c07028db81c07528bb81c07928a381c07e288b81c083287381c089285b81c08e284381c094282b81c099281381c09f27fb81c0a629ecddf8e0702b0e872e7c381c0b43a349de8e0702f0e912177b81c0c53a5469d0e070344e97131a5c38697081a5c0c696fd1a5be4694f51a53c4692ee1a43b0690e91a3b9c68ce51a2b8c688e21a1b80684e01a0b81c0dd29fb81c0dc29f381c0db29e381c0da29db81c0da29cb81c0d929c381c0d829b381c0d829a381c0d7299381c0d7297b81c0d7296b81c0d7295381c0d7294381c0d7292b81c0d7291381c0d8290381c0d828eb81c0d928d381c0d928bb81c0da28a381c0db288381c0dc286b81c0dd285381c0de283380602f0783a1d0e472389c4e0703759f8ee7739dcee571b81c0db57a3a9cce070368dcee0703649cee0703609d0e0703609d0e070371b8d7373b81c0dc6e35cdcae070375bada3000000000000000000000000000000000006ab185aec116c2f85b2bb16cae45b2b716c2d45aeb316aac85a6b1168ac059ab0163ac457ab3100075381c0db27c381c0d5281381c0d0285381c0cd288b81c0c928c381c0c428f381c0bd292381c0ad294b81c0a5297381c0a1299b81c09f29bb81c09d29db81c09c29fb81c09c2a1b81c09c2a3b81c09d2a5381c09d2a6b81c09e2a8381c09f2a9b81c0a02ab381c0a22acb81c0a32adb81c0a52aeb81c0a72b0381c0a92b1381c0ab2b1b81c0ae2b2b81c0b02b3381c0b32b3b81c0b62b4381c0b92b4b81c0bc2b5381c0bf2b5381c0c22b5381c0c52b5b81c0c82b5b81c0cc2b5381c0cf2b5381c0d22b5381c0d62b4b81c0da2b4381c0de2b3b886cce61b2bac6c6f11b0bd86befd1aec106b50b1abc446a71b71b81c0db3a6c9dd8e974b99cce07033d67f3978381c0c837a381c0c327bb81c0bf27d381c0bc27ebe5f2f57abb9dce0702e55fee0702d8a02e0702d0a06e0702cca0ae0702c4a0ee0702c0a12e0702bca14e0702b8a19068340602f67b381c0ae586b81c0ad28740a04f77bb81c0c763ab561f0381bddeee07031d8ead58841208f87c381c0c763ab962304823e1f0e07031d8eae5893e5f2e07031d8eae4893e5f2e07031d8ebb5dab9626f97cb81c0c763aed76ae58a3e9f4e0702b8e2cfb7db81c0ae38bbedf6e0702b8e32e0702bca34e0702c0a8f338f381c0b23a8cd269188c381c0b34abc6e36e0702d4eb91e8f381c0b63b048240e0702e0ec92291381c0ba3b3c8e46e0702eced72592b81c0bc3b749e4ee0702f4ee32894381c0be3b9ca652e0702fceed2b95b81c0bf3bc4b258e070300ef72d96b81c0c13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨80,88,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27048 :=
  Segment.checked (readColumns 256 0x7bb81c0ba5d251284747b381c0ba5d24d264547ab81c0b95ca492443479b81c0b95ca452241478b81c0cc662e17090481015dee07033198b85c23d1e3e576381c0d66b345a2cc662e1708f478f5dcce070371a83c36b0ec5c03a173b81c039275b81c038277b81c038279b81c03827b381c03727cb81c03727e381c03827fb81c038281381c038282381c039283b81c039284b81c03a286381c03b287381c03c288381c03d289381c03f28a381c04028b381c04228c381c04428d381c04528e381c04728eb81c04a28fb81c04c290381c04e290b81c051291381c054291381c057291381c05a291381c05e290b81c061290b81c065290381c06928f381c06c28eb81c07028db81c07428cb81c07928b381c07d289b81c082288381c086286b81c08c285381c091283b81c0972a2cd208e070274e913080381c0a33a5cadfae0702a8e9b277cb81c0b13a7c89eae0702e4ea11d78381c0c23a8c5dd4e070338ea5101a9c286a7041a9bf86a6f81a9bcc6a6ef1a93ac6a4e81a8b946a2e21a838069ee070378a9ee070370a9ce070368a9ae070360a98e070358a94e070350a92e07034ca90e070348a8ce070340a8ae07033ca86e070338a84e070334a80e070330a7ce07032ca78e07032ca74e070328a6ee070328a6ae070328a64e070328a5ee070328a5ae070328a54e070328a4ee07032ca48e07032ca42e070330a3ce070334a34e070334a2ee07033ca28e070340a20e07034ca18e070358a10e070360a08e0703609fee0703609f6e07035c9ece07035c9e2e0703609d8e673381c0d9373b8dc6e07036cc0000000000000000000000000000000000000000000000000001cae0703749eae0703589fee070344a0ee070338a1ee070328a2ce070318a38e070304a44e0702d8a4ee0702a4a58e07028ca62e07027ca6ce070274a74e07026ca7ee070268a86e070268a8ee070268a94e07026ca9ae070270aa0e070274aa6e070278aace07027cab2e070280ab8e070288abce070290ac0e070298ac4e0702a0ac8e0702a8acce0702b4acee0702bcad2e0702c8ad4e0702d4ad6e0702e0ad8e0702e8ad8e0702f4adae070304adae070310adae07031cadce070328adae070338adae070344adae070354ad8e070360ad8e070370ad6e01b53946d2ea1b3bbc6ccf51b23f06c5031b04286bb121acc6dd4e07033ceab2477b81c0c73a7cb9e6e070304deee0702f49f4e0702e49fae0702d49fee0702c8a04e0702bca08e0702b4a0ce0702aca10e0702a4a14e07029ca16e070298a1ae070294a1ce070294a1ee070290a1ee070290a20e070294a20e070294a22e070298a22e07029ca22e0702a0a22e0703158aa9388b81c0c562aa8e22e0703198cab388b81c0c763ab4e20e07032190bc5e2bd22104823e1f0e0702c521f0381bddeee0702c921ef77bb81c0b43a6cda1cf77bb81c0b54aacb61cf77bb81c0b74ad4961ce0702e4ebf1e87b81c0bb3b1c5226e0702f4ecd2391c4a250180b81c0bf5b54964b0281381c0c14b6c9a4d0381b81c0c34b7c9e4f0381b81c0c54b94a6530482381c0c64ba4aa550582b81c0c74bbcae570582b81c0c84) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨88,96,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27018 :=
  Segment.checked (readColumns 256 0x7c381c0bb5da592c4b47b381c0ba5d251284847ab81c0ba5d24d264647a381c0cd66ae57292491115e6e0703359ab95ca492443578b81c0cd66ae57291489055dce070359acd168b3198b85c2412040775b81c0d8688f8dc8e070375a63d36b0f05c03b173b81c03a275b81c039277b81c039279381c03927b381c03827cb81c03827db81c03827f381c039280b81c039281b81c03a283381c03a284381c03b285b81c03c286b81c03d287b81c03e288b81c03f289b81c04128ab81c04328bb81c04428cb81c04628db81c04828e381c04a28f381c04d28fb81c04f290381c052290381c055290b81c058290b81c05b290381c05f290381c06228fb81c06628f381c06928eb81c06d28db81c07128cb81c07528bb81c07a28ab81c07e289381c083287b81c087286381c08c284b81c092283381c0982a24d206e070278e8f2f80381c0a43a54adf8e0702ace99267c381c0b23a7485e8e0702ecea11c77b81c0c43a8c59d0e070344ea50f1a94246a5031a93f46a4f71a93c86a4ee1a8ba86a2e71a83906a0e21a7b8069ce070374a9ce07036ca9ae070364a98e07035ca96e070354a94e070350a90e070348a8ee070344a8ce07033ca88e070338a86e070334a82e070330a7ee07032ca7ae070328a76e070328a72e070324a6ce070324a68e070324a62e070320a5ee070320a58e070324a52e070324a4ce070324a46e070328a40e070328a3ae07032ca34e070330a2ce070334a26e070338a1ee070344a18e070350a10e07035ca06e0703649fee0703609f4e0703609eae0703609e0e0703609d8e0703649cee07036c80000000000000000000000000000000000000000000000000001d4e07036c9eee070354a02e070344a12e070334a20e070328a2ee070318a3ae070304a46e0702e4a50e0702aca5ae070290a64e070280a6ee070274a78e070270a80e07026ca88e070268a90e070268a96e07026ca9ee07026caa4e070270aaae070274ab0e07027cab4e070280abae070284abee07028cac4e070294ac8e07029cacce0702a8acee0702b0ad2e0702bcad4e0702c4ad6e0702d0ad8e0702dcadae0702e8adce0702f4adee070300adee07030cadee070318adee070324adee070334adee070340adee070350adce070360adce07036cadae01b63906d6e91b53b86d0f41b33ec6cb021b1c246c11271b81c0db3ae46dd6e070338eb12378381c0c63a9cade8e070300e99367bb81c0bc37db81c0b827eb81c0b4280381c0b1281381c0ae282b81c0ac283b81c0aa284b81c0a8285381c0a6286381c0a5286b81c0a4287381c0a3287b81c0a3288381c0a3288381c0a3288b81c0a4288b81c0a4289381c0a5289381c0a6289381c0a8289381c0c562aa4e24e0703158aaa388b81c0c6632b0e20e07031d8eae387b81c0c8642f178b0487c26130381bddeee0702c961d02813ddeee0702cd21b0180bd9ece0702d52a334863d9ece0702dd2b12c863d9ece0702e52bb2585b81c0bb3b0c7e16e0702f4ec91985381c0bf3b444a18e070304ed72592c4e270281381c0c35b749e4f0381b81c0c54b8ca2510482381c0c64b9ca6530482381c0c74) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨80,88,384,416,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 28191 :=
  Segment.checked (readColumns 256 0xa5ca9e2e07032d72564a54a9e0e0703357a544a4ca5dee07033d82b45a2994c8a45149e8f2977381c0d16214128b2976381c0d3641392872875b81c0d6659312832974381c0d967231184a59f4a9cae070375a24949c4bdaa4826f1185c8e0701149d0e0701109d8e0701109dee07010c9e4e07010c9e8e0701089eee0701089f2e0701089f8e07010c9fce07010ca02e07010ca06e070110a0ce070114a10e070114a14e070118a1ae07011ca1ee070124a22e070128a26e070130a2ae070134a2ee07013ca32e070144a36e07014ca38e070154a3ce070160a3ee07016ca3ee070178a40e070184a40e070190a40e07019ca40e0701aca40e0701b8a3ee0701c8a3ce0701d8a38e0701e8a34e0701f8a30e070208a2ae070218a24e07022ca7d3387381c08f3a2cba16e070250e932a83b81c09a3a649e06e07027ce9f2480381c0a53a8c81f8e0702acea71d7c381c0b23aac65e8e0702e8ead1477b81c0c33abc3dd2e07033ceb1091ac40c6b2fc1acbd46b2ee1acba46b0e51ac3846b0e070378aaee07036caaee070364aace070358aaae070350aaae070344aa8e07033caa6e070334aa4e07032caa0e070324a9ee07031ca9ce070318a98e070310a96e07030ca92e070304a90e070300a8ce0702fca88e0702f8a84e0702f4a7ee0702f0a7ae0702f0a74e0702eca70e0702eca6ae0702eca64e0702eca5ee0702eca58e0702eca52e0702eca4ce0702f0a46e0702f0a3ee0702f4a38e0702f8a30e0702fca2ae070304a22e070349a4c4386b81c0c9284b81c0ce282381c0d2280381c0d527db81c0d727b381c0d7278381c0d9275381c0db2000000000000000000000000000000000000000000000000000072b81c0dd27a381c0d627eb81c0d2282b81c0cf286381c0cb289381c0c628c381c0c028f381c0ad291b81c0a4294b81c0a0296b81c09d299381c09b29b381c09929db81c0bc5e260e7ee070260a86e070260a8ee070264a94e070264a9ce070264aa2e070268aa8e07026caaee070270ab4e070274ab8e07027cabee070284ac2e070288ac6e070294acae07029cacce0702a4ad0e0702b0ad2e0702bcad4e0702c4ad6e0702d0ad8e0702dcadae0702e8adce0702f4adce070300adee07030cadee070318adee070328adee070334adee070344adce070350adce070360adae070370ad8e01b63946d4eb1b4bc86d0f91b34046cb081b1441d4e07033cec11777b81c0c73aec75e6e070300eb3237bb81c0bb3aaca5f4e0702d8ea1307eb81c0b23a44e600e0702bce04e0702aca08e0702a0a0ce070294a10e07028ca14e070284a16e070278a1ae070270a1ce07026ca1ce070264a1ee070260a1ee07025ca1ee070258a1ee070254a1ee070250a1ee07024ca1ee070244a1ee070238a1ce0702d16888386b81c0b158a08e18e0702c160984c201216e07028d287e385381c0aa481ece12e0702bd1e79384381c0ca652cd1e77483381c0cc662dd1e76482b81c0b9479d0e08e0702ed20733a54d204e0702f522724a8cae02e07030124724ab495fee07030926714adc7dfce07031128714af469f8e07031928714b1455f4e0703212a724b2c41f0e07032d2a724b3c31eee0703352a734) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨88,96,384,416,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 28265 :=
  Segment.checked (readColumns 256 0x29d2979b81c0ca5896929b2978b81c0cc5a9612992878381c0ce5d1552972777381c0d05f14d2952676b81c0d2611452912576381c0d56293d28f2575381c0d764a2d164d5a2c91d0e070369984c4a1c91c6e0703799e4a49fc9daa4929ccb5bc48272381c047274381c046275b81c045277381c044278b81c04427a381c04427b381c04327cb81c04327db81c04427eb81c044280381c044281381c045282b81c045283b81c046284b81c047285b81c048286b81c04a288381c04b289381c04c28a381c04e28b381c05028bb81c05228cb81c05428db81c05628e381c05928eb81c05c28f381c05f28f381c06228f381c06528f381c06828f381c06c28f381c06f28eb81c07328e381c07728d381c07b28c381c07f28b381c083289b81c087288381c08c286b81c0912a0cc612e070258e8d2c83381c09b3a54a204e070280e9b257fb81c0a63a8485f6e0702b0ea51d7c381c0b33aa461e6e0702eceab1477381c0c53ab439d0e070348eaf081abc086b0fb1ac3cc6b0ed1ac3a46aee41abb846aee070378aace07036caace070360aaae070354aa8e07034caa8e070344aa6e070338aa4e070330aa2e070328aa0e070320a9ce07031ca9ae070314a98e07030ca94e070308a92e070300a8ee0702fca8ae0702f8a86e0702f4a82e0702f0a7ee0702eca78e0702eca74e0702e8a6ee0702e8a68e0702e8a62e0702e4a5ee0702e4a58e0702e8a50e0702e8a4ae0702e8a44e0702eca3ee0702f0a36e0702f0a30e0702f4a28e0702fca20e070345a2c1386381c0d369b14e10e07032ca08e0703449fee0703509f4e07035c9eae0703609dee0703649d2e07036c80000000000000000000000000000000000000000000000000001d2e07036c9ece0703549fee070348a0ce070338a1ae07032ca28e070318a34e070304a3ee0702c8a48e07029ca54e070284a5ce070278a66e07026ca6ee070268a78e070264a80e070264a88e070264a90e070264a96e070264a9ee070268aa4e070268aaae07026cab0e070270ab6e070274abce070278ac0e070280ac4e070288ac8e070290acce07029cad0e0702a4ad2e0702b0ad4e0702b8ad8e0702c4adae0702d0adce0702d8adce0702e4adee0702f0ae0e070300ae0e07030cae0e070318ae0e070324ae0e070334ae0e070340ae0e070350ae0e070360adee070370adce01b6b946d8eb1b5bc86d4fa1b44046cf0971b81c0db3b2441d6e070334ec51778381c0c53afc71e8e0702fceb9227bb81c0ba3ac49df6e0702d4ea92d7f381c0b13a74ce00e0702b8e06e0702a8a0ae07029ca0ee070290a12e070288a16e070280a18e070274a1ce07026ca1ce070268a1ee070260a1ee07025ca20e070254a20e070250a20e07024ca20e070248a20e070240a1ee070238a1ee070228a1ce0702c96484386b81c0b0581fce18e0702bd5e7d385b81c0ae572552a7b485381c0a84a1e4e12e0702b92477384381c0b2489d4e0ce07032d96b6489d120ae0702e52272381b81c0bb489c4e04e0702f524713a6cc200e0702fd26704a9ca5fee07030528704ac48dfae0703112a6f4ae475f8e0703192c6f4afc61f4e0703212c704b1c51f0e0703292e714) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨80,96,384,416,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 26174 :=
  Segment.checked (readColumns 256 0xa8cc1e2e0703395a544a8cbddee07034162524a84b9dae0703496a4f4a84b1d8e070351744d4a7ca9d4e0703597c4b4a74a1d2e07036184494a6c9dcee07036d8c874391d6992572381c0dd649192972566910a93266990ca8d296d908a852c71381c04139d4c9cee070100dd4e0700fc9dae0700fc9e0e0700fc9e4e0700fc9e8e0700fc9ece0700fc9f2e0700fc9f6e0701009fae0701009fee070104a02e070108a06e07010ca0ae070110a0ee070114a12e07011ca16e070120a18e070128a1ce070130a20e070138a22e070140a26e070148a28e070154a2ae070160a2ae07016ca2ae070178a2ae070188a2ae070194a2ae0701a4a2ae0701b0a28e0701c0a26e0701d0a24e0701e0a22e0701f0a1ee070204a1ae070214a16e070228a12e070238a0ee07024ca0ae070260a04e0702789fee070290a7d3b7e381c0aa3a44bdf2e0702c4e99287ab81c0b93a8489e0e070308ea31d75381c0ce3a94606a7131aa4346a9071aa4006a8fa1aa3d06a8ef1aa3a86a6e61a9b8c6a6e01a9381c0dd2a8b81c0da2a8b81c0d82a8381c0d52a7b81c0d32a7381c0d12a6b81c0cf2a6381c0cd2a5b81c0cb2a4b81c0ca2a4381c0c82a3b81c0c72a2b81c0c52a1b81c0c42a0b81c0c329fb81c0c229eb81c0c229d381c0c129c381c0c129ab81c0c1299381c0c1297b81c0c1296381c0c1294b81c0c1293381c0c1291b81c0c2290381c0c228eb81c0c328cb81c0c328ab81c0c5288b81c0c8286b81c0cd284b81c0d1282b81c0d5280381c0d727db81c0d927ab81c0d9278381c0da274b81c0dc20000000000000000000000000000000000000000000000000000074b81c0db27b381c0d627fb81c0d3283b81c0d0287381c0cd28a381c0ca28db81c0c7290381c0c3293381c0be295b81c0b9298381c0b329ab81c0ac29d381c0a829f381c0a52a1381c0a32a3381c0a22a5381c0a12a7381c0a12a8b81c0a02aab81c0a12ac381c0a12adb81c0a22af381c0a22b0381c0a42b1381c0a62b2381c0a82b3381c0aa2b4381c0ad2b4b81c0af2b5b81c0b22b6381c0b42b6b81c0b72b7381c0ba2b7b81c0bd2b7b81c0c02b8381c0c32b8381c0c62b8381c0ca2b8381c0cd2b8381c0d12b8381c0d52b8381c0d92b7b81c0dd2b7b846dce61b6bb06d8f31b5bec6d3021b44246cd101b1c5dc6e070370ec11f75b81c0ce3aec99e0e070318eb12d7a381c0c03a94d5eee0702ecdf6e0702d89fae0702cca00e0702bca06e0702b0a0ae0702a4a0ee070298a12e070290a16e070284a1ae07027ca1ce070278a1ee070270a20e07026ca20e07026ca20e070268a20e070268a20e070268a20e070268a20e07026ca20e070270a1ee070274a1ce07027ca1ae070290a18e0702a4a16e0702b4a12e0702c4a10e07032994b4383381c0cc662dce0ae0702e8a06e0702f10077381381c0be419d0e8d4380381c0c0429c92a7357f381c0c2441c12b543a1cb5f8e070311146f5af49df4e07031d166e4b1489f2e0703251a6e4b3475eee07032d1c6e4b4c61eae0703351e6e4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨80,96,416,448,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 27676 :=
  Segment.checked (readColumns 256 0xaec6de2e0703413c6a4ae469dce07034948664adc65d8e07035152634ad461d4e0703555c604ad45dd0e07035d665d4acc55cce0703657089449696b11372381c0db5e9612af1171381c0de611592ad1064150aa91067948aa5116a944aa1136d93ca9b1470138a971672381c04d3a4465cee070130e871e74b81c04c39e499d6e07012cddae07012c9dee07012c9e2e07012c9e6e07012c9eae0701309eee0701309f2e0701349f6e0701349fae0701389fee07013ca02e070140a06e070148a0ae07014ca0ee070154a12e070158a16e070160a18e070168a1ce070174a1ee070180a20e07018ca20e070198a22e0701a4a22e0701b4a22e0701c0a22e0701d0a22e0701dca20e0701eca1ee0701fca1ce07020ca1ae07021ca16e07022ca14e07023ca10e07024ca0ce070260a06e070274a02e0702889fce07029ca81337db81c0ad3a3ca9f0e0702d0e99247a381c0bb3a7c7ddee070310ea31974b81c0cf3a9c4c6a90e1aac206ad011abbe46aef21ac3ac6b0e61ac3846aee070378aaee070368aaee07035caace070350aace070344aaae07033caa8e070330aa6e070328aa4e070320aa2e070314aa0e07030ca9ee070304a9ce0702fca98e0702f8a96e0702f0a92e0702eca90e0702e4a8ce0702e0a86e0702dca82e0702d8a7ee0702d4a78e0702d4a72e0702d0a6ce0702d0a68e0702cca62e0702cca5ce0702cca54e0702cca4ee0702cca48e0702d0a40e0702d0a3ae0702d0a32e0702d4a2ae0702dca22e0703359ab9386381c0ce672f0e10e070345a2c2381b81c0cd27f381c0d327c381c0d7279381c0da275b81c0dc20000000000000000000000000000000000000000000000000000074381c0dc27a381c0d727e381c0d3282381c0d1285381c0cf288b81c0cc28b381c0c928e381c0c5290b81c0c0293381c0bb295b81c0b4298381c0ad29ab81c0a829cb81c0a529eb81c0a32a0b81c0a22a2b81c0a12a4b81c0a12a6381c0a02a8381c0a02a9b81c0a12ab381c0a12acb81c0a22ae381c0a32afb81c0a42b0b81c0a62b1b81c0a72b2b81c0a92b3b81c0ab2b4b81c0ad2b5381c0b02b6381c0b22b6b81c0b52b7381c0b82b7b81c0bb2b7b81c0be2b8381c0c12b8381c0c42b8b81c0c72b8b81c0cb2b8b81c0ce2b8b81c0d22b8b81c0d62b8381c0da2b83806dee41b7bac6dcf21b6bec6d9021b5c246d30f71b81c0dc3b3c55d6e070338ec91a77b81c0c63b147de6e0702fcebf237bb81c0b93ae49df4e0702d0eb12b7f381c0b03aa4c202e0702b0e9d3581b81c0a83a1d020ce070294e12e070284a16e070278a1ae07026ca1ee070260a20e070258a22e07024ca22e070244a22e07023ca22e070234a22e070228a22e070220a20e070214a20e070204a1ee0701f8a1ce0701e4a1ae0701d4a16e0701c8a14e0702a15070384381c0a7539b8e0ce0702994c6c382b81c0a6531ace06e0702954a69380b81c0a4521a0e00e0702c14c6737f381c0b851198df8e0702f5426537db81c0c150190df2e070311406337bb81c0c65098cdece07032544633a54c9e8e07032d46634a8ca5e4e07033548634) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨80,96,416,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 28075 :=
  Segment.checked (readColumns 256 0xb2471e4e07033d3c614b2469dee070345485e4b24fa7d1976b81c0d35496d6c71875b81c0d5571612c51674b81c0d759a1108555b1451cee0703656e534b0c49cae07036d78514b043dc4e070379824f4b04358e4d2af4359c4b2aec35aa4a2adc39b6492acc39c0482ac43dc8e07011ceab1173b81c0463a9cce671474b81c0464a7cd2691975381c0454a5cd2691e76381c0454a3495dce070114e7b2f78381c045379381c04627a381c04627b381c04727c381c04727d381c04827e381c04927f381c04a280381c04b281381c04d282381c04e283381c050283b81c052284b81c054285b81c056286381c059286b81c05c287381c05f287381c062287b81c065287b81c069287b81c06c287b81c070287b81c074287b81c078287381c07c286b81c080286381c084285b81c088284b81c08d284381c091283381c096282381c09b280b81c0a027fb81c0a627e381c0ac27c381c0b22a2cbdeae0702e8e952778381c0c33a7481d4e070338ea11a1a94506a70e1aa41c6ab001ab3e06acf21abbb06aee71abb8c6ace01ab381c0dc2ab381c0d92aab81c0d62aab81c0d42aa381c0d12a9b81c0cf2a9b81c0cc2a9381c0ca2a8b81c0c82a7b81c0c62a7381c0c42a6b81c0c22a6381c0c02a5381c0bf2a4381c0bd2a3b81c0bc2a2381c0bb2a1381c0ba2a0381c0b929eb81c0b829d381c0b829c381c0b729ab81c0b7299381c0b7297b81c0b7296381c0b7294b81c0b7292b81c0b7291381c0b728f381c0b728d381c0b828b381c0cd66ae8e24e07033d9ebd387381c0d168b04e12e070328a08e0703409fee0703509f2e07035c9e6e0703689d6e07036c800000000000000000000000000000000000000000000000000001d0e07036c9eae0703589fae07034ca0ae070340a18e070338a24e070330a30e070328a3ce07031ca46e070310a52e070300a5ce0702f0a64e0702dca6ee0702c8a78e0702b4a80e0702a8a88e0702a0a90e070298a98e070294a9ee070290aa6e070290aace070290ab2e070290ab8e070294abee070298ac4e07029cac8e0702a4acce0702a8ad0e0702b0ad4e0702b8ad8e0702c0adae0702ccadce0702d4adee0702e0ae0e0702ecae2e0702f8ae4e070304ae4e070310ae6e07031cae6e070328ae6e070338ae6e070348ae6e070354ae6e070364ae6e070378ae4e21b93a06e2ef1b83dc6defe1b74146d90c1b544dc6e07036ced11975b81c0cd3b347de0e070314ec7247a381c0be3b04a5f0e0702e0eb92f7db81c0b33abcd1fee0702bcea33b81381c0aa382381c0a7283b81c0a3284b81c0a0286381c09c287381c099288381c096288b81c094289381c091289381c08f289381c08d289b81c08b289381c088289381c086289381c082288b81c07f288b81c07b288381c076287b81c071286b81c0a7539b8e18e0702994c6c385381c0a5529a8e12e0702914868383b81c0a351998e0ae0702894464382381c0c160a854262481381c0af51184e00e0702d93e6037f381c0bb4f17cdfae0702fd3c5e37db81c0c24f174df2e0703153e5c3a74e1eee07031d405c4aacbdeae070329445c4ad4a1e6e070331465c4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨80,96,448,480,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 26307 :=
  Segment.checked (readColumns 256 0x2cf1378b81c0d13b3c45dce07034cecf0f76381c0d53b3c39d4e07035d22794b3c31d0e07036138714b3429cce070369486c4b3421c8e07037156674b2c15c4e07037964644b240574612b1bfd7e5e2b13f9885c2b0bf5945a2afbf59e592af3f9a8572ae3f9b0562accb65b026d954eaf2f97c1dc0543aa4c2610c71381c0544a84c6631272381c0534a6461cce07014ce8f1f74381c05339fca5d4e070150dd8e0701509dce0701509e0e0701549e4e0701589e8e07015c9ece0701609f0e0701649f4e07016c9f6e0701709fae0701789fee070180a00e070188a02e070194a04e0701a0a06e0701b0a08e0701bca0ae0701cca0ae0701dca0ae0701e8a0ae0701f8a0ae070208a0ae070218a0ae070224a08e070234a06e070244a04e070254a02e070264a00e0702749fee0702849fae0702949f6e0702a89f2e0702bc9eee0702d09e8e0702e89e2e0703009dce0703209d0e0703488283251a2c74691151a5430699021a6be469ef11a83a86a0e51a8b806a4e070370aa4e070360aa4e070354aa4e070348aa4e07033caa4e070330aa2e070324aa0e07031caa0e070310a9ee070308a9ce070300a9ae0702f8a96e0702f0a94e0702e8a92e0702e0a8ee0702d8a8ae0702d4a86e0702d0a82e0702cca7ce0702c8a78e0702c4a72e0702c0a6ce0702c0a68e0702bca62e0702bca5ae0702bca54e0702b8a4ee0702b8a46e0702b8a40e0702b8a38e0702b8a30e0702bca28e07032190b0387b81c0ca652cce16e07032d96b6382b81c0ce672f0e00e0703309f4e0703509e8e0703609d8e070370800000000000000000000000000000000000000000000000000001cce0703709e0e0703609f0e0703549fee07034ca0ae070348a16e070340a22e070338a2ee070330a38e070328a42e07031ca4ce070310a56e070304a60e0702f4a68e0702e4a72e0702d4a7ae0702c4a82e0702b8a8ae0702b0a92e0702a8a9ae0702a4aa0e0702a4aa6e0702a4aaee0702a4ab2e0702a8ab8e0702acabee0702b0ac2e0702b4ac6e0702bcacae0702c4acee0702ccad0e0702d4ad4e0702dcad6e0702e4ad8e0702ecadce0702f8adee070300adee07030cae0e070318ae2e070324ae2e070330ae2e070340ae2e07034cae2e07035cae2e070370ae0e01b83986deee1b73e06db011b64206d70f1b4c55c4e070370ecf1b75381c0cf3b2c85dce07031cec52678b81c0c13af4adeae0702eceb7307c381c0b63ab4d5f6e0702c4e9f3d7f381c0ad380381c0a9281b81c0a6283381c0a2284381c09f285381c09c286381c099286b81c096287381c093287b81c091288381c08f288381c08c288381c08a288381c087288381c085288381c081287b81c07e287381c07a286b81c076286381c072285381c070284b81c06d283b81c06b283381c0a5529a4e08e07028d4666381381c0a251190e00e070285426237f381c0a050180dfae070281405f37db81c0c0602c1609f4f9755f2e0702e5585c37bb81c0c05516cdeae070315545a379b81c0c955168de2e07033156593) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨80,96,480,512,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 26747 :=
  Segment.checked (readColumns 256 0x2e3289441208f279381c0cc5b8c0deee070338ee33a9d411e4e0703452e30376b81c0d33b8c05d4e070354ee2ff73b81c0d83b8cde6efd72381c0da4b83edc4e070375327b4b7be146742b7bc954702b73b9606c2b6bad6c692b63a976672b53a980642b4ba988622b3bb98c944a184ecaf363180ac6f871381c0de6297d2c0fe72381c0dc629792bb0373381c0da629792b50973b81c0d8631752af0e74b81c0d6641752a71475b81c0d86c341a0c06027d3e5d7a7c6ddae070361b0d068301809f4f975e932277381c05e3a0cb1e0e070178de4e07017c9e6e0701809eae0701849eee0701889f0e0701909f4e0701989f6e07019c9f8e0701a49fce0701b49fee0701c09fee0701d0a00e0701e0a02e0701f0a02e070200a04e07020ca04e07021ca04e07022ca04e070238a04e070244a04e070254a02e070260a02e07026ca00e07027c9fee0702889fce0702989f8e0702a49f6e0702b89f2e0702c89eee0702dc9e8e0702f09e2e0703089dae0703249d0e0703488002791f1a0c506890a1a3c00692f71a53bc698e91a6b8c69ce01a7b81c0db2a7b81c0d72a8381c0d42a8381c0d12a8381c0cd2a8381c0ca2a8381c0c72a8381c0c42a7b81c0c12a7b81c0bf2a7381c0bc2a6b81c0b92a6381c0b72a5b81c0b52a4b81c0b32a3b81c0b22a2b81c0b02a1b81c0af2a0b81c0ae29fb81c0ad29e381c0ac29cb81c0ab29bb81c0aa29a381c0a9298b81c0a9296b81c0a8295381c0a8293b81c0a7291b81c0a728fb81c0a728db81c0a728bb81c0c4622a0e24e0703158aa9386b81c0c6632ace10e07031d8eae381381c0c964ac8df8e0703359ab937ab81c0d6276b81c0db20000000000000000000000000000000000000000000000000000073381c0dc277381c0d827ab81c0d527db81c0d3280b81c0d2283b81c0d1286b81c0d0289381c0cf28c381c0ce28eb81c0cd291381c0cb293b81c0c8296381c0c6298381c0c329ab81c0c029cb81c0bc29eb81c0b92a0b81c0b52a2b81c0b32a4b81c0b12a6381c0b02a8381c0af2a9b81c0af2ab381c0af2acb81c0b02ae381c0b12af381c0b22b0381c0b42b1381c0b52b2381c0b72b3381c0b82b3b81c0ba2b4b81c0bc2b5381c0be2b5b81c0c12b6381c0c32b6b81c0c52b7381c0c82b7b81c0cb2b8381c0ce2b8381c0d12b8b81c0d42b8b81c0d82b8b81c0db2b8b806e2e51b8bb06e2f61b83fc6df071b74346db1271381c0dc3b5c61d4e07033ced31d77381c0c63b3c85e4e0702fcec9257ab81c0b93b14a5f2e0702d0ebd2c7e381c0af3adcc1fee0702a8ead3481b81c0a63a8ce20ce070288e8b4384b81c09e386381c09a287b81c096288b81c093289b81c09028a381c08c28ab81c08928b381c08628bb81c08328bb81c08028bb81c07d28bb81c07a28bb81c07628bb81c07328b381c06f28ab81c06b28a381c068289381c066288b81c063287b81c061286b81c05f286381c05d285381c05b284381c059283381c09c4e15ce08e07026d3656381381c09a4d150dfee070269345337eb81c0994c948df6e070265325137cb81c0bc5e261305047b381c0bc5e26130504) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨80,96,256,512,81920,98304⟩ := (cutB 384 (cutB 320 (cutB 288 (cutF 90112 (cutA 88 (cutF 86016 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutA 88 (cutB 272 b4_ok b5_ok) (cutF 94208 b6_ok b7_ok))) (cutF 90112 (cutA 88 b8_ok b9_ok) (cutA 88 b10_ok (cutF 94208 b11_ok b12_ok)))) (cutF 90112 (cutB 352 (cutA 88 b13_ok b14_ok) (cutA 88 b15_ok b16_ok)) (cutB 352 (cutA 88 b17_ok b18_ok) (cutA 88 b19_ok b20_ok)))) (cutB 448 (cutB 416 (cutF 90112 (cutA 88 b21_ok b22_ok) b23_ok) (cutF 90112 b24_ok b25_ok)) (cutB 480 b26_ok b27_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
