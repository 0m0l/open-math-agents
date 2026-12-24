import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
def b0 : Box := ⟨192,208,192,224,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26833 :=
  Segment.checked (readColumns 256 0x234e070204a32e0701f8a30e0701e8a2ee0701dca2ce0701d0a2ae0701c4a28e0701bca24e0701b0a20e0701a4a1ce07019ca16e070194a12e070188a0ce070180a06e07027d3e5e37fb81c09f4f974df6e0702793c5b37b381c0bf5fa753a5a478381c0cf67af97c9c4e1615d2e070361b0d46a33d9ebe5f271385776ba5d2e5626b1585c4e0701549d4e0701549dee0701509e8e0701509f0e0701509fae070150a02e070150a08e070154a10e070154a18e070158a1ee070158a24e07015ca2ce070160a32e070164a38e070168a3ee07016ca44e070174a48e070178a4ce070180a50e070188a54e070190a58e070198a5ce0701a0a60e0701aca64e0701b4a66e0701c0a68e0701cca6ae0701d8a6ce0701e8a6ee0701f4a70e070204a72e070210a74e070220a76e070230a78e070240a7ae070250a7ce070260a7f0f87b81c09d3a044220e070284e811088381c0a63a044220e0702a8e7f0f87b81c0af39fc3e1ee0702d0e7b0e8740a04f77bb81c0b959dc05f0e0702f8e730378b81c0c339bc7a3d0676381c0c949ac7e3f0974381c0cf49a431cae070358e650b19842465d06195c0c652fe1933d8646ed18fba0638e518cb9062ce318938c61ce418539860ae817ebb840000000000000000000000001c6e0703489d2e07033c9dce0703389e6e0703349eee0703389f8e070338a00e070340a0af279381c0d23843d1e8e070350e14f57aba9d4e070361218e2187394620e5189381c0d928a381c0d528ab81c0d128bb81c0cd28cb81c0ca28d381c0c628db81c0c328e381c0c028eb81c0bc28f381c0b928fb81c0b628fb81c0b3290381c0b0290381c0ad290b81c0aa290b81c0a7290b81c0a4290b81c0a2290b81c09f290b81c09c290b81c09a290381c097290381c09528fb81c09228f381c09028e381c08e28db81c08c28d381c08b28c381c08928b381c08828ab81c086289b81c085288b81c084287b81c082286b81c081285381c080284381c07f282b81c07e281b81c07d280381c07c27eb81c07b27cb81c07b27b381c07a279381c07a277381c07a274b81c07a271b81c07926b1e4596791639e45c4e064a89447a377381c0d965a8d467a47b381c0d1662914890481ed5fae07031d8eae572552a88441eda06e07031d8eae571f1210e07032190af579f521ae0702bd5e7d388b81c0af579f8e2ae0702c1608038cb81c0b158a04e3ae0702c96483390b81c0b259210e48e070218a4ee070220a54e07022ca5ae070234a60e07023ca66e070244a6ce07024ca70e070258a76e070260a7ae07026ca7ee070274a82e070280a86e070288a8ae070298a8ce0702a4a8ee0702b4a90e0702c0a90e0702cca90e0702d8a92e0702e8a92e0702f4a90e070300a90e07030ca8ee070318a8ee070324a8ce070330a88e07033ca86e070348a82e070358a7ee070364a7ae070374a74e319b3b0664f7196408645101000072381c0dd272b81c0db273b81c0d9274381c0d8274b81c0d7275381c0d6275b81c0d5275b81c0d4276381c0d3276b81c0d2277381c0d1278381c0d0278b81c0d027a381c0cf27b381c0cd27cb81c0cb27e381c0c827fb81c0c5281b81c0c2283b81c0be286381c0b9288b81c0b528b381c0b028e381c0ac291b81c0aa295381c0a8297b81c0a7299b81c0a729bb81c0a629db81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨192,208,224,256,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27212 :=
  Segment.checked (readColumns 256 0x212e070258a14e070240a16e070228a16e070214a16e070204a16e0701f4a14e0701e4a12e0701d8a10e0701cca0ee0701c0a0ae0701b4a06e0701a8a02e070291486837f381c0a351998df6e070289446437c381c0a150988de8e07030180a0501811dee070341a0c060281405f574381c0da6b174daa5c16a96c5c05a174381c059276b81c059279381c05827b381c05827d381c05827f381c058281381c058283381c058284b81c059286381c059288381c059289b81c05a28b381c05b28cb81c05c28e381c05d28fb81c05e291381c060292b81c061293b81c063295381c064296b81c066297b81c068298b81c06a29a381c06c29ab81c06e29bb81c07129c381c07429d381c07729db81c07a29e381c07e29eb81c08129fb81c0852a0381c0892a0b81c08d2a1b81c0912a2381c0952a2b81c0992a344e26e070278e8f1389b81c0a23a3c4e26e07029ce91148a381c0ab3a3c4e26e0702c0e8f1389be5f2e0702d528d1389be5f2e0702ed28b12894160aff7fbe5f2e070301a89329948240fd77b81c0c75a1c8642ff75381c0cd4a1486430172b81c0d54a0c086810119f3f4678f719dbac672e119bb81c0de29ab81c0db299b81c0d9298b81c0d7297b81c0d5296b81c0d4295b81c0d3294b81c0d2293381c0d1292381c0d1291381c0d128fb81c0d128eb81c0d128d381c0d228c381c0d228ab81c0d4288b81c0d5287381c0d7285381c0d9283381c0dc280b805f2e5100000000000000000007036c5cce0703649d4e572b81c0da376399cce07036cddce71007b381c0de27d381c0da27f381c0d6280b81c0d3282381c0d0283381c0cd284381c0ca285b81c0c7286381c0c4287381c0c1288381c0be288b81c0bb289b81c0b828a381c0b528ab81c0b228b381c0af28b381c0ac28bb81c0a928bb81c0a628c381c0a328c381c0a128c381c09e28c381c09b28c381c09928bb81c09628b381c09428ab81c09228a381c090289b81c08f288b81c08d288381c08b287381c08a286b81c088285b81c087284b81c085283b81c084282b81c083281b81c082280381c08127f381c08027db81c07e27c381c07e27ab81c07d278b81c07c276b81c07b274b81c07a271b81c07926b9e0596781641dc5c4e0652854277377b81c0d866289447747bb81c0d369b359ac6632b15892491dddfce0703198cac562492485429dda08e0703198cac561e1214e0702b15878387b81c0ad569e4e28e0702b55a7a38c381c0ae571ece38e0702b95c7c390381c0af579f4e48e0701fca4ee070204a56e070208a5ce070210a62e070218a6ae070220a70e070228a74e070230a7ae070238a7ee070244a84e07024ca88e070254a8ce070260a90e070268a94e070274a98e070280a9ae07028ca9ce070298a9ee0702a8aa0e0702b4aa0e0702c0aa2e0702ccaa2e0702d8aa2e0702e4aa2e0702f0aa2e0702fcaa0e070308aa0e070314a9ee070324a9ce070330a9ae07033ca98e070348a94e070358a90e070364a8ee070378a88e41a13bc67ef919dc0066d08197c4c5c8e07036c9cae0703649cee0703609d0e07035c9d2e0703589d4e0703589d6e07036db6d5376381c0d5276b81c0d4277381c0d3277381c0d2277b81c0d1278381c0d0278381c0d0278b81c0cf278b81c0ce279381c0ce279381c0cd279b81c0cc27a381c0cc27b381c0cb27c381c0ca27db81c0c927f381c0c6281381c0c4283381c0c1285381c0bf288381c0bd28bb81c0ba290b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨192,208,192,224,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27686 :=
  Segment.checked (readColumns 256 0x23ae0701d0a38e0701c4a36e0701b8a34e0701aca32e0701a0a30e070194a2ce07018ca28e070180a24e070178a20e070170a1ce070168a16e070160a10e07026d3656382b81c09a4d150e02e070265325237eb81c0bd5ea65325147c381c0bc5e2613050479381c0ce672f178974b9cce64e675381c0d96aa45224d46a241204c26a1305be4b174381c04b277381c04b279b81c04a27bb81c04a27db81c04a27fb81c04b281b81c04b283b81c04b285b81c04c287381c04d289381c04d28ab81c04e28c381c04f28db81c05128f381c052290b81c053291b81c055293381c057294381c059295381c05b295b81c05d296b81c05f297b81c062298b81c064299381c067299b81c06a29a381c06d29ab81c07129b381c07429bb81c07829c381c07b29cb81c07f29cb81c08329d381c08729db81c08c29e43a1ce070240e790e87381c09539e43a1ce070264e770d86b81c09e39d4361ae07028ce730c86381c0a839bc2e1700803d5eae0702b566d2a9547e3f087eb81c0b259a486430e7bb81c0b8499455e6e0702f4e611877b81c0c3397c61d6e070328e5f1574381c0d2397c4465f0c19741c65903194bf864ef9192bd4644f318fbc4638f018c3c0628f11883cc612f71000000000000000000000000000703445cce0703349d6e0703309dee0703309e6e0703309f0e0703349f8e07033ca00f078381c0d1381bc5e2e070350e0af2793a5d2e07035d20ee370378a12e6185398618e070368a1ce070358a1ee070348a22e070338a24e07032ca26e07031ca2ae070310a2ce070304a2ee0702f4a30e0702e8a30e0702dca32e0702d0a34e0702c4a34e0702b8a36e0702aca36e0702a0a36e070294a36e070288a36e070280a36e070274a36e070268a34e070260a34e070254a32e07024ca30e070244a2ee07023ca2ce070234a28e07022ca26e070228a22e070220a1ee07021ca1ce070214a18e070210a14e07020ca10e070208a0ae070204a06e070200a02e0701fc9fce0701f89f6e0701f49f0e0701f09eae0701f09e2e0701ec9dae0701ec9d2e0701ec9c8e0701ec9bc7b1691f05927c1621f05c8e070379827d379381c0d861281407e47db81c0d262a89447f481381c0c8642c160984c201610e07032592b158a653281587381c0c964ac5629a4d2391c82689b81c0b25926d368f47a0d62ee0702c9648438e381c0b359a14e40e0702cd6686392381c0b45a220e50e0702d56a89395b81c0b65b22ce5ee0702dd6e8d399381c08f29ab81c09129c381c09429db81c09629f381c0982a0b81c09a2a1b81c09c2a3381c09f2a4381c0a12a5381c0a32a6381c0a52a7381c0a92a7b81c0ac2a8381c0af2a8b81c0b22a9381c0b62a9381c0b92a9b81c0bc2a9b81c0bf2a9b81c0c22a9b81c0c52a9381c0c82a9381c0cb2a8b81c0ce2a8381c0d12a7b81c0d52a7381c0d82a6381c0dc2a5380690e61a33b0686f31a03e86790119bc2465f1310073381c0dd6eb68dd0e0703609d4e0703589d8e0703509dce0703489dee0703409e2e07033c9e4e0703349e8ea75381c0cb37ab81c0ca27bb81c0c827cb81c0c627db81c0c527eb81c0c327fb81c0c2281381c0c0282b81c0be284381c0bc286381c0b9288381c0b528ab81c0b128d381c0ad290b81c0a9294b81c0a5299381c0a429cb81c0a329eb81c0a32a0b81c0a22a2b81c0a22a4b81c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨192,208,192,224,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26470 :=
  Segment.checked (readColumns 256 0x236e0701c4a36e0701b4a34e0701a8a32e07019ca30e070190a2ee070184a2ce07017ca28e070170a24e070168a20e07015ca1ce070154a16e0702693453384381c0994c944e0ae0702613050380b81c0974b938dfae0702f178974b9351f0e0702ed76964b12d1e4e0703399cbb5da552a4a575381c0da69124da28d469209a44716e11c5cee0701189d8e0701189e2e0701189ece0701189f4e0701189fce070118a04e070118a0ce07011ca12e07011ca1ae070120a20e070124a26e070128a2ce07012ca32e070130a38e070134a3ee07013ca42e070140a46e070148a4ae070150a4ee070158a52e070164a56e07016ca58e070174a5ce070180a5ee07018ca60e070198a60e0701a4a62e0701b4a64e0701c0a64e0701d0a66e0701e0a66e0701f0a68e070200a68e070210a6b0a85381c08839ac2a14e070234e690a85381c092399c2612e070258e630884381c09b39744216e070280e511a81b81c0a537f381c0ab27cb81c0b027b381c0b6279b81c0bc278381c0c2276381c0c9274381c0d12000008ac44400000000000000000000000000000000001b6d2171b81c0cd274381c0cc276381c0cb278381c0cc27a381c0cc27c381c0ce27ebb9dce070340dfeef77b81c0d3380bc1e0e874381c0d7481391c0de281b9c60ae9183381c0db283b81c0d7284b81c0d3285381c0cf286381c0cc286b81c0c8287381c0c5287b81c0c2288381c0bf288b81c0bc289381c0b9289b81c0b6289b81c0b328a381c0b028a381c0ad28ab81c0aa28ab81c0a728ab81c0a528ab81c0a228ab81c09f28ab81c09d28a381c09a28a381c098289b81c096289381c093288b81c092288381c090287b81c08e286b81c08d286381c08b285381c08a284381c089283381c087282381c086281381c085280381c08427f381c08327e381c08227cb81c08227b381c081279b81c081278381c080276381c080274381c080272381c08026fa005ac81165a045868115f2085c8e0703797483379b81c0d75c210df8e07034d6e86381b81c0ce5d2854287485381c0c75f2914889487b81c0cb65ad56aa05022962ae0702d96ca150a592c8b58d381c0b65b28542974ba49248c68f381c0b75ba34e46e0702dd6e8e393b81c0b85c23ce56e0702e17090397381c0b95ca48e64e0702e9749339ab81c0bb5da54e72e070260a78e070268a7ee070270a84e070278a8ae070280a8ee070288a94e07028ca98e070294a9ce07029caa0e0702a4aa4e0702b0aa8e0702bcaaae0702c8aace0702d4aaee0702e0aaee0702ecab0e0702f8ab0e070304ab0e070310ab0e07031caaee070328aaee070334aace070340aace070350aa8e07035caa6e07036caa4e01a839069ce91a63bc692f51a33f06850319f42c6711310073381c0dd6eb64dd2e07035c9d8e070369b4d76bb511dce0703489e0e0703409e2e0703389e6e0703349eaef77ba9d4e07032d1ece0703249f0ec76381c0c737d381c0c527e381c0c427f381c0c2280381c0c0281381c0bf282b81c0bd283b81c0bc285381c0ba287381c0b7288b81c0b528b381c0b228d381c0af290381c0ac294381c0a9299381c0a729d381c0a629fb81c0a52a1b81c0a52a4381c0a52a5b81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨192,208,224,256,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 28189 :=
  Segment.checked (readColumns 256 0x21ae070208a1ae0701f4a1ce0701e4a1ce0701d4a1ce0701c8a1ae07029d4e6e386b81c0a6531ace18e0702914868385b81c0a351998e12e0702894463384381c0a150984e0ce07027d3e5e381b81c09e4f170e02e0702753a5a37eb81c09d4e964df4e0702f97c9c4e15d1ece0702f97c9b4d9e0f055578381c0cf67af57a9a4d1515d2e070369a6533699485a65116e9405cee07013c9d8e07013c9e2e0701389eae0701389f2e0701389fae070138a02e070138a08e070138a10e07013ca16e07013ca1ee070140a24e070140a2ae070144a30e070148a36e070150a3ce070154a42e070158a48e070160a4ee070164a52e07016ca58e070174a5ce07017ca62e070184a66e07018ca68e070198a6ce0701a0a6ee0701aca70e0701b8a74e0701c8a76e0701d4a78e0701e4a7ae0701f4a7ce070200a80e070210a82e070224a851188b81c08d3a1c4622e070244e871188b81c0963a244a24e07026ce871188b81c09f3a1c4622e070290e87369b4aa551188b81c0aa5a14a6531188be1f0e0702bd6852994c462304823f9fcf87c381c0b57a0c8a45047b381c0bb4a0492490878381c0c14a042dd8e070324e7f0a74381c0d139fc1c67f0319f3f8678f819dbc0672ea19c39466ce219a380664e070378a62e070370a5ee07036ca5ae070368a56e070364a50e070364a4ce070364a48e070364a42e070364a3ee070364a38e070368a32e07036ca2ce070370a26e070378a1ee0185b8c60ce717fbb4400000000000000000001c0d9172381c0d8272b81c0d9272381c0db2000078b81c0db27b381c0d827d381c0d427e381c0d127fb81c0ce280b81c0cb281b81c0c8282b81c0c5283b81c0c2284b81c0bf285381c0bc286381c0b9286b81c0b6287381c0b3287b81c0b0288381c0ad288381c0aa288b81c0a7288b81c0a4288b81c0a2289381c09f289381c09c288b81c09a288b81c097288381c095287b81c093287381c091286b81c08f286381c08e285381c08c284b81c08a283b81c089283381c088282381c086281381c085280381c08427f381c08227db81c08127cb81c08027b381c07f279b81c07f278381c07e276b81c07d274b81c07c272381c07c26f1ec5a47b1649e858a7a172381c0de619e8de4e07035d889f4f9e91f6e07034590a2511ed206e07031d8eae572552a7c584b81c0c763ab95c954a9f161ee07032190af57a592c7d58ab81c0af579f8e34e0702c1607f38f381c0b0581fce46e0702c16080393b81c0b158a04e56e0702c96483397b81c0b259210e64e070218a6ce070220a72e070228a78e070230a7ee070238a84e070240a8ae070248a90e070250a94e070258a98e070260a9ee070268aa2e070274aa6e070280aaae07028caace070298aaee0702a4ab0e0702b0ab2e0702bcab2e0702c8ab4e0702d4ab4e0702e0ab6e0702ecab6e0702f8ab6e070304ab4e070314ab4e070320ab2e07032cab2e070338ab0e070344aaee070354aace070364aa8e070374aa6e11a8b9c69eef1a63d8694fc1a3c106850d19e459cce070360e652374b81c0d5375b81c0d3276b81c0d1277b81c0d0278381c0cf279381c0d76bb38de6e07035daecd37ab81c0cc27b381c0cb27bb81c0ca27c381c0c827cb81c0c727d381c0c527db81c0c427e381c0c327eb81c0c227f381c0c027fb81c0bf280b81c0be281381c0be282381c0bd283b81c0bc285381c0bb286b81c0ba289381c0b928c381c0b8291b81c0b7298c2210e0702d4e710c86381c0b43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨192,208,224,256,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27315 :=
  Segment.checked (readColumns 256 0x86381c0b0581fce1ae0702b55a7a386b81c0ab559d4e1ae0702a55271386b81c0a7539b8e1ae0702954a6a386381c0a45219ce16e0702894464385381c0a150984e12e070281405f383b81c09e4f170e0ce0702753a5a381b81c09c4e160e02e0702f97c9b4d9591fce0702f57a9a4d1511f4e0702f57a994c9491ece07033d9ebd5ea653251578b81c0d26833198c86430180b058241204f874b81c0db67a3d1e4e46823d1e4d2689305b44b172b81c04a275b81c04a277b81c04927a381c04927c381c04927e381c04927fb81c049281b81c049283b81c04a285381c04a286b81c04b288b81c04c28a381c04d28bb81c04e28d381c04f28e381c05028fb81c052291381c053292381c055293b81c057294b81c058296381c05a297381c05d298381c05f298b81c061299b81c06429a381c06729ab81c06b29b381c06e29bb81c07229c381c07529cb81c07929d381c07d29db81c08129e43a1ce070214e7b0e87381c08a39f43e1ee070238e7d0f87b81c09339ec3a1ce070260e7b379bcc6632592c3a1ce070275a7930984964b0e87381c0a259dcbe5f24924361b0783c0602f67b381c0a789d48e470d7f381c0ad49d49e4f147cb81c0b349cc61e8e0702e4e731978381c0c039c45ddae07031ce731474381c0d039cc406730b19c41466f0019b3e8668f4199bbc662eb197ba065ae6196394654e319438864ce2191b84642e118fb88638e218cb8c62ce4189b98620e81863a860eee17fbd440000000000000000000001c0d9172381c0d7272381c0d8271b81c0da2000072b805dce0703689e4e0703589eae07034c9f0e0703409f4e0703349fae0703289fce07031ca00e070310a04e070304a06e0702f8a0ae0702eca0ce0702e0a0ee0702d4a10e0702c8a12e0702c0a12e0702b4a14e0702a8a14e07029ca16e070294a16e070288a16e07027ca16e070274a14e070268a14e070260a12e070258a10e070254a0ee07024ca0ce070244a0ae070240a06e070238a04e070234a00e07022c9fee0702289fae0702249f6e07021c9f2e0702189ece0702149e8e0702149e2e0702109dce07020c9d6e0702089cee0702089c6e0702049bc8116b200598801621fc57e7f172381c0de5e9fcde6e07035d748037eb81c0d25da04e08e0703317ea150a09216e07032592b158a693482588b81c0c964ac9649b4da0d62ee0702c9649b4da41208458e381c0b359a14e42e0702cd6686392b81c0b359a18e52e0702d16887397381c0b45a220e62e0702d56a8a39ab81c0b65b22ce72e070234a78e07023ca80e070244a86e07024ca8ce070254a92e07025ca96e070260a9ce070268aa0e070270aa6e070278aaae070280aaee07028cab2e070298ab4e0702a4ab6e0702b0ab8e0702bcabae0702c8abce0702d4abce0702e0abee0702ecabee0702f8abee070304abee070310abee07031cabee070328abce070334abce070340abae070350ab8e070360ab4e070370ab2e01ac3946aceb1aa3c86a2f91a7c00699081a3c446851a73381c0d839c49dd4e070350dd8e0703489dce0703409e0e0703389e4e0703349e8e070359accc37ab81c0d66b32cdeee0703289f0e070351a8ce6732d96c857d381c0c727db81c0c527e381c0c427eb81c0c227f381c0c127fb81c0bf280381c0be2813c5e2e0702f4e06e0702f0a0ae0702eca0ce0702e8a10e0702e4a14e0702e4a18e0702e0a1ee0702e0a24e0702dca2ce0702dca34e0702d8a54e0702d4a730c86381c0b43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨192,200,192,224,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27565 :=
  Segment.checked (readColumns 256 0x90381c068290381c06428fb81c06128f381c05e28eb81c05c28db81c05928d381c05628c381c05428b381c05228a381c0984c140e22e07025d2e4e387381c0964b130e16e0702552a4a384381c0944a120e08e0702e974944a11d1fee0702e97493499191f4e0703359ab95ca49244457a381c0cd66ae572924910d5d8e070365a48a451091a44116d9045cae0701009d6e0701009e0e0701009eae0701009f2e0701009fae070100a02e070100a0ae070100a10e070104a18e070104a1ee070108a24e07010ca2ae070110a30e070114a36e07011ca3ce070120a40e070128a46e07012ca4ae070134a4ce07013ca50e070148a54e070150a56e070158a5ae070164a5ce070170a5ee07017ca60e070188a62e070194a62e0701a0a64e0701b0a64e0701c0a64e0701d0a66e0701e0a670984b81c07c399c2612e070200e650984b81c08439842210e070224e5b0683381c08e393c562b0381b81c093485b81c098282b81c09d280b81c0a227eb81c0a727d381c0ad27bb81c0b327a381c0b9278b81c0c0277381c0c7274b81c0d020000000000000000000000000000000000000006c33c5c0c9173b81c0c7275b81c0c6277b81c0c6279b81c0c627b381c0c727cb81c0c927eb81c0cb27fbbddee070338e02f078381c0d13813c5e2e874381c0d6481b91c0de282b9860ee07036ca10e07035ca12e07034ca16e07033ca18e070330a1ae070324a1ce070314a1ee070308a20e0702fca22e0702f0a22e0702e4a24e0702d8a24e0702cca24e0702c4a26e0702b8a26e0702aca26e0702a4a26e070298a26e070290a24e070284a24e07027ca22e070270a22e070268a20e070260a1ee070258a1ce070250a1ae070248a18e070244a14e07023ca12e070238a0ee070230a0ce07022ca08e070228a04e070224a00e0702209fce07021c9f8e0702189f4e0702149eee0702109eae0702109e4e07020c9dee07020c9d8e07020c9d2e07020c9cae07020c9c08316ea0c5ac841662105888515f2185e4e07035d708737e381c0d25a224e08e070339628b385b81c0c958230e22e07031166a150a3922ce07033198b85c291489058e381c0b95ca994c9c4e249640e0702e974a753a753a93592b81c0ba5d29d4e9d4ea613093694b81c0ba5d24ce5ce0702e97494398b81c0ba5d250e6ae0702ed769539cb81c0bb5da58e78e0702f178983a0381c09a2a1b81c09b2a3381c09d2a4b81c09f2a5b81c0a12a7381c0a32a8381c0a52a9381c0a72aab81c0a92abb81c0ab2ac381c0ae2ad381c0b12adb81c0b42ae381c0b72ae381c0ba2aeb81c0bd2aeb81c0c02af381c0c32af381c0c62af381c0c82aeb81c0cc2aeb81c0cf2ae381c0d22adb81c0d52ad381c0d92acb81c0dd2ac3846ace51aa3a86a4f01a83d869afc1a4c0c68b0a1a04486711e173b95cae371b81c0dc6e3615d6e874395cae070369b4d4576b81c0d96cb48de0e874381c0d86c3411e4e974b81c0ce37a3a9d4e070330deeeb75b81c0ca37cbb1d8e070320df6ed76b81c0c637eb81c0c427fb81c0c2280b81c0c0281b81c0be282b81c0bd284381c0bb285381c0b9286b81c0b8288381c0b6289b81c0b428bb81c0b128db81c0af290381c0ac293381c0a9297381c0a629bb81c0a329fb81c0a22a2381c0a12a4b81c0a02a6b81c0a02a8b81c0a02aab81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨200,208,192,224,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 27540 :=
  Segment.checked (readColumns 256 0x23ee0701b4a3ee0701a4a3ce070198a3ce07018ca3ae070180a38e070174a34e0702753a5a38cb81c09c4e160e2ee07026d365538ab81c09a4d14ce26e0702653251388381c0984c13ce1ae07025d2e4d385381c0964b12ce0ee0702552a49381b81c0ba5d251284847f381c0ba5d251284747cb81c0cd66ae97493499155e4e07035daecd66ae57292491119d2e07036da28a4510d1a44216f1085cce0701049d8e0701049e0e0701049eae0701009f2e0701009fae070104a02e070104a08e070104a10e070108a18e070108a1ee07010ca24e070110a2ae070114a30e070118a36e07011ca3ce070124a40e070128a46e070130a4ae070138a4ee070140a50e070148a54e070150a58e07015ca5ae070164a5ee070170a60e07017ca60e070188a62e070194a64e0701a4a64e0701b0a66e0701c0a66e0701d0a68e0701e0a690a85381c07c39a42a14e070200e670984b81c08539942612e070224e5f0783b81c08e395c160ae07024ce18e070260a0ce070274a02e07028c9fae0702a09f4e0702b89eee0702d09e8e0702e89e2e0703049dae0703209d0e07034880000000000000000000000000000000000000001b4d0171381c0cb273b81c0c9276381c0c9278381c0c9279b81c0ca27bb81c0cb27d381c0cd27ebb9dce070340dfeef77b81c0d33803c1e0e874381c0d84813e9f4f379b90e06e4182b81c0da283381c0d6284381c0d2284b81c0cf285381c0cb285b81c0c8286381c0c5286b81c0c2287381c0bf287b81c0bc288381c0b9288381c0b6288b81c0b3288b81c0b0288b81c0ad288b81c0ab288b81c0a8288b81c0a6288b81c0a3288b81c0a1288b81c09e288381c09c288381c09a287b81c097287381c095286b81c093286381c092285b81c090284b81c08f284381c08d283381c08c282b81c08a281b81c089280b81c08827fb81c08727eb81c08627db81c08527cb81c08427b381c08427a381c083278b81c082277381c082275b81c082274381c081272381c0822702085b68216a20c59683161a105cae070375788437a381c0d65ba18dfce0703456687382b81c0cd58a24e18e070321628b389381c0c25b285428c48c381c0b75ba8d468e48eb81c0b85c291489a4d23d644e0702e572a552a6d3691593381c0b95ca954a9b4da592c91695b81c0b95ca48e5ee0702e57292399b81c0ba5d24ce6ee0702e9749339d381c0bb5da54e7ce0702ed76963a0b81c0982a2381c09a2a3b81c09c2a5381c09e2a6b81c0a02a7b81c0a22a9381c0a42aa381c0a62ab381c0a82ac381c0aa2ad381c0ad2adb81c0b02ae381c0b32aeb81c0b62af381c0b82afb81c0bb2afb81c0be2afb81c0c12afb81c0c42afb81c0c72afb81c0ca2afb81c0cd2af381c0d02aeb81c0d42aeb81c0d72adb81c0db2ad3806b2e31abba06aaed1a9bcc6a0f91a6c00695061a2c3867f19173b81c0d7275b81c0da6d350ddcea7539dcee070365b2d1578381c0d86c33cde4e0703389e8e0703309ece0703289f0ec76381c0c837d3b5dae070318df8ee77381c0c437f381c0c2280381c0c0281381c0be282381c0bd283b81c0bb284b81c0ba285b81c0b8287381c0b6288b81c0b428a381c0b228c381c0b028e381c0ad291381c0aa294b81c0a8299b81c0a529e381c0a42a0b81c0a32a3b81c0a22a5b81c0a12a7b81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨192,200,192,224,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26826 :=
  Segment.checked (readColumns 256 0x8fb81c06428fb81c06128f381c05e28eb81c05b28e381c09c4e160e36e07026d365538cb81c0994c948e30e070261305038b381c0974b938e28e0702592c4b388b81c0954a924e1ce0702512847385b81c09349918e10e0702e5729249111208e0702e572924910d200e0702e57291489051f4e07033198b85c241204057a381c0d66b33198b85c241203f676381c0d967a1d0e3e4688f45b43c172381c03c275381c03b277b81c03b279b81c03b27c381c03b27e381c03b27fb81c03b281b81c03c283b81c03c285381c03d287381c03e288b81c03f28a381c04028bb81c04128d381c04228e381c04428fb81c045290b81c047291381c049292381c04b293381c04d293b81c050294381c052295381c055295b81c058295b81c05b296381c05e296381c061296381c065295b81c068295381c06c294b81c070293b81c074292381c07828f381c07d28c381c081289381c086287381c08b285381c090283381c095281b81c09a280381c0a027eb81c0a527db81c0ab27c381c0b127ab81c0b7279381c0be277381c0c6275381c0cf200000000000000000000000000000000000000006f3245c8e0703189d2e0703149dae0703149e0e0703189e6e07031c9eee0703209f4e07032c9f8ee77381c0cd37f3bddee070344dfeef77b9dcee0703591fee570378a02e7181381c0dc281b81c0d8282b81c0d4283381c0d0283b81c0cd284381c0ca284b81c0c7285381c0c4285381c0c1285b81c0be285b81c0bb286381c0b8286381c0b5286381c0b3286b81c0b0286b81c0ae286b81c0ab286b81c0a9286381c0a6286381c0a4286381c0a2285b81c09f285381c09d285381c09b284b81c099284381c097283b81c096282b81c094282381c093281b81c091280b81c090280381c08f27f381c08e27e381c08d27d381c08c27c381c08b27b381c08a27a381c089279381c089277b81c088276381c088275381c088273b81c088271b81c0882702205b68916b22459c8a162a2c57a8c15ba345e4e07035d5e9037eb81c0d25424ce0ae070339409a386381c0ca289381c0c728c381c0c328f381c0be291b81c0ba293b81c0b4296381c0c4622a0e60e07030984a439a381c0a329c381c0a229e381c0a22a0381c0a32a1b81c0a32a3381c0a42a4b81c0a52a6381c0a62a7b81c0a72a9381c0a82aa381c0aa2ab381c0ab2acb81c0ad2adb81c0af2ae381c0b12af381c0b42afb81c0b72b0381c0b92b0b81c0bc2b0b81c0bf2b1381c0c22b1381c0c52b1381c0c72b1381c0ca2b1381c0cd2b1381c0d12b0b81c0d42b0381c0d72afb81c0db2af3806bae31adba06b4ed1ac3c86aaf81a9bf869f051a643068f131a04785cee070371b8d7376399cce070369b4d3477b9dcee070361b0d04793a5d2e07035daece47a3a9d4e070359accc47bbadd6e070355aad0683295f2ec76381c0c837dbb5dae070318dfaee77381c0c437fb81c0c2281381c0c0282381c0be283381c0bc284381c0ba285b81c0b8286b81c0b6288381c0b5289381c0b328ab81c0b228cb81c0b028e381c0ad290b81c0ab293381c0a9296b81c0a729bb81c0a52a0381c0a42a3381c0a32a5b81c0a22a8381c0a12aa381c0a12ac381c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨200,208,192,224,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26842 :=
  Segment.checked (readColumns 256 0x23ce0701a8a3ce070198a3ae070188a3ae070281405f38e381c09e4f170e36e0702753a5938d381c09b4d958e30e070269345438bb81c0994c944e2ae070261304f389b81c0964b130e20e0702552a4a387381c0944a120e16e0702512847383b81c0ba5d24d2645481b81c0b95ca49244447fb81c0b95ca45224247cb81c0cd66ae57291489055e6e07034d9c87439011d4e07036d9c87438fd1a23e16e0f45cae0700f49d4e0700f09dee0700f09e6e0700f09f0e0700f09f8e0700f09fee0700f0a06e0700f4a0ee0700f4a14e0700f8a1ae0700f8a22e0700fca28e070100a2ee070108a32e07010ca38e070110a3ee070118a42e070120a46e070128a48e070130a4ce070138a4ee070140a52e07014ca54e070154a56e070160a58e07016ca58e070178a58e070188a58e070194a58e0701a4a56e0701b0a56e0701c0a52e0701d4a4ee0701e4a44e0701f4a34e070208a26e070218a1ce07022ca14e070240a0ce070254a06e07026ca00e0702809fae0702989f4e0702b09f0e0702c89eae0702e09e2e0702fc9dce07031c9d2e070344800000000000000000000000000000000000000001c0cb172b81c0c9275381c0c8276b81c0c8278b81c0c927a381c0ca27bb81c0cc27d3b5dae07033cdf8ee77381c0d337ebb9dce773b81c0d747eb945fee5180381c0db281381c0d7281b81c0d3282381c0cf282b81c0cc283381c0c9283b81c0c6284381c0c3284b81c0c0284b81c0bd285381c0ba285381c0b8285b81c0b5285b81c0b2285b81c0b0285b81c0ad285b81c0aa285b81c0a8285b81c0a6285b81c0a3285381c0a1285381c09f284b81c09d284b81c09a284381c098283b81c097283381c095282381c094281b81c092281381c091280381c08f27f381c08e27eb81c08d27db81c08c27cb81c08b27bb81c08a27ab81c089279b81c089278b81c088277381c087276381c087274b81c087273381c087271b81c08726fa1c5b48716a220598891622245788a172b81c0dd5aa30deae0703555c8e37fb81c0d154244e0ee0703354296387381c0c928a381c0c628d381c0c228fb81c0bd292381c0b8294b81c0ad296b81c0c261290e64e07030582a139b381c0a029d381c0a029eb81c0a02a0b81c0a12a2381c0a12a4381c0a22a5b81c0a32a7381c0a52a8381c0a62a9b81c0a72ab381c0a82ac381c0aa2ad381c0ab2ae381c0ad2af381c0b02afb81c0b32b0381c0b62b1381c0b82b1381c0bb2b1b81c0be2b2381c0c02b2381c0c32b2381c0c62b2381c0c92b2381c0cc2b2381c0cf2b1b81c0d22b1b81c0d62b1381c0d92b0b81c0dd2afb846bce61ae3a86b4f01ac3d46acfb1a9c086a1081a643c68d1a19e4a5d0e070358dd8e673381c0d96cb491deeb75b9dcee070361b0d05793a5d2e07035daece47a3a9d4e070359accc47b3add6e070355aaca47cbb1d8e070320df6ed76b81c0c637ebb9dce070310dfeef77b81c0c2380b81c0c0281b81c0be282b81c0bc283b81c0ba284b81c0b8286381c0b7287381c0b5288b81c0b4289b81c0b228b381c0b028d381c0ae28eb81c0ac291381c0aa294381c0a8298b81c0a629e381c0a52a1b81c0a42a4381c0a32a7381c0a22a9381c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨192,200,224,256,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 28304 :=
  Segment.checked (readColumns 256 0x224e0702a95473389381c0a7539b8e26e0702954a6a389381c0a45219ce24e0702894464389381c0a150984e22e07027d3e5e388381c09e4f16ce1ee0702713858386b81c09b4d958e16e0702693454384b81c0994c948e0ee0702613050382381c0bc5e25d2e4e480b81c0bb5da592c4c47eb81c0bb5da592c4b47c381c0ce672ed76954a9255e4e07035daecd66ae974944a1219d6e070369a08c4611d1a24616d1145c8e0701109d4e0701109dce07010c9e6e07010c9eee07010c9f6e07010c9fee07010ca04e07010ca0ce07010ca12e070110a1ae070110a20e070114a26e070118a2ce07011ca32e070120a38e070124a3ce07012ca42e070130a48e070138a4ce070140a50e070144a56e070150a5ae070158a5ee070160a62e070168a64e070174a66e070180a68e07018ca6ae07019ca6ce0701a8a6ee0701b8a70e0701c4a72e0701d4a74e0701e4a770d86b81c07d39dc361ae070208e770d86b81c08639dc361ae07022ce750d86b81c09039ccb65b229143218e0702556712d96c8a450c86381c09a59bc92491284b81c09f49b47a04e070294e6b217eb81c0aa39a489f2e0702c0e69217ab81c0b739ac79e4e0702f8e6d1a77381c0c639b455d2e07033ce6f0e19bc2066d0319a3f4666f71993cc662f0197bb465aeb1963a8654e91943a064ce719239c644e719039c63ae818d3a0630ea18a3ac622ed186bbc610f31803e84000000000000000000001c0d4172381c0d2273b81c0d2275381c0d3275b95cae070354dcae0703649c0de1075b945e2e0703709e8e0703649eee0703589f2e0703489f6e07033c9f8e0703349fce0703289fee07031ca02e070310a04e070304a06e0702f8a08e0702f0a0ae0702e4a0ce0702d8a0ce0702cca0ee0702c4a0ee0702b8a10e0702aca10e0702a4a10e070298a10e070290a10e070284a10e07027ca0ee070274a0ee07026ca0ce070264a0ae07025ca08e070254a06e070250a04e070248a02e0702409fee07023c9fce0702389f8e0702309f4e07022c9f2e0702289eee0702249eae0702209e4e07021c9e0e0702189dce0702189d6e0702149d0e0702109cae0702109c08316ea0c5ae8316720858a8215fa085e4e07035d748337e381c0d25ba10e0ae0703356a85386381c0c85ba18e24e07032994b45a2793c8758c381c0b45a2793c8848eb81c0b55aa7d3e89491381c0b55aa7d3e944a22564ee0702d56aa0502552a8a596381c0b65b22ce60e0702d96c8b39a381c0b65b230e70e070230a78e070238a7ee07023ca86e070244a8ce070248a92e070250a98e070258a9ee070260aa4e070268aa8e070270aaee070278ab2e070280ab6e070288abae070294abce0702a0ac0e0702acac2e0702b8ac4e0702c0ac6e0702ccac6e0702d8ac8e0702e4ac8e0702f0acae0702fcacae070308acae070314acae070320ac8e070330ac8e07033cac6e070348ac4e070358ac2e070368ac0e070374abee21aeb9c6b6ec1acbcc6aef91aa4006a3081a6c45cce07035ce911b75381c0d23a0c95dae07033cde0e0703349e4e07032c9e8e0703249ece0703209f0e070351a8c737d381c0d369b18df6e07034da6c537eb81c0d26932d96c347f381c0c22803f1f8f87c3c1e0e070301602e0702fca04e0702f4a08f279381c0bc382bc9e4e0702e8e0ee0702e4a10e0702e0a14e0702dca18e0702d8a1ce0702d4a20e0702d0a26e0702d0a2ce0702cca34e0702c8a3ee0702c4a52e0702c4a750d86b81c0b03a144622e0702bce93148a381c0ae3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨200,208,224,256,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 28376 :=
  Segment.checked (readColumns 256 0x220e0702b95c7b388b81c0ab559d4e22e0702a55271388b81c0a7539b4e22e0702954a69388b81c0a351994e20e0702854262388381c0a05017ce1ee0702793c5c387381c09d4e968e18e0702713857385381c09b4d954e10e0702693453383381c0bd5ea653251481b81c0bc5e261304f480381c0bc5e25d2e4e47e381c0bb5da592c4c47bb81c0ce672ed76954a9295e2e0703519e8c461251d2e07036d9c8b459211a24716e1185c8e0701149d4e0701149dce0701109e6e0701109eee0701109f6e0701109fce070110a04e070110a0ae070110a12e070114a18e070114a1ee070118a26e07011ca2ce070120a32e070124a36e070128a3ce07012ca42e070134a46e07013ca4ce070140a50e070148a54e070150a5ae070158a5ee070164a60e07016ca64e070178a66e070184a68e070190a6ae07019ca6ce0701aca6ee0701b8a72e0701c8a74e0701d8a770d86b81c07a39dc361ae0701f8e790e87381c08239e43a1ce07021ce770d86b81c08b39d4361ae070240e752e9748e470d86b81c09559ccb65b229143218e0702696712391c3e12e07028126f1b81381c0a539b47df8e0702ace6d207c381c0b139b47deae0702e0e6d1c78b81c0bf39bc61dae07031ce6f1374381c0d139c43066f0619b40066afa19a3d4666f0198bb4660eb1973a465ae8195b98652e6193b9464ae4191b90642e418f394638e518cb9862ee718a3a0620ea1863b4610f0180bd44000000000000000000001c0d6172381c0d5274381c0d5274391c8e07035cdc6e070368801d2e1177b81c0db279381c0d827a381c0d527b381c0d227c381c0cf27d381c0cc27e381c0ca27eb81c0c727f381c0c4280381c0c1280b81c0be281381c0bb281b81c0b9282381c0b6282381c0b3282b81c0b0282b81c0ae283381c0ab283381c0a9283381c0a6283381c0a4283381c0a1283381c09f283381c09c282b81c09a282381c099281b81c097281b81c095281381c093280381c09227fb81c09027f381c08f27e381c08d27db81c08c27cb81c08b27bb81c08a27b381c08927a381c088278b81c087277b81c086276381c085275381c085273b81c084272381c08327020c5b68316a20859682161a085cae0703757c8237a381c0d65ca08dfce0703456c83383381c0cc5aa10e1ae070319708538a381c0ca652cd669d4ea19632e0702cd669d4ea1923ee0702d1689e4f21d248e0702d1689e4f24d2688594b81c0b55aa24e5ae0702d56a89398b81c0b55aa28e6ae0702d56a8a39cb81c0b65b22ce7ae070230a82e070238a88e070240a8ee070244a94e07024ca9ae070254aa0e07025caa6e070264aaae07026cab0e070274ab4e07027cab8e070284abce070290ac0e07029cac2e0702a8ac4e0702b4ac6e0702bcac8e0702c8acae0702d4acce0702e0acce0702ecacce0702f8acce070304acce070310acce07031cacce07032cacae070338acae070344ac8e070354ac6e070360ac4e070370ac2e01afb946bceb1ae3c46b4f81abbfc6a9071a8c41cee070358e991875b81c0d13a3485dce070338e7b2d78381c0cc379b81c0ca27ab81c0c927bb81c0c727cb81c0c627d381c0d369b14df8e070349a4c437eb81c0d26930cdfee070308a00e070300a02e0702fca04e0702f4a06e0702f0a0af279381c0ba3833cde6e0702e4e0ee0702e0a12e0702dca16e0702d8a18e0702d4a1ce0702d4a20e0702d0a26e0702cca2ce0702cca30e0702c8a38e0702c8a4ce0702c4a7b0e87381c0b03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨192,200,224,256,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26995 :=
  Segment.checked (readColumns 256 0x224e0702a1506f389b81c0a6531ace26e0702914867389381c0a25118ce24e0702814060389381c09e4f170e22e0702753a59388381c09c4e15ce1ee0702693454386b81c0994c948e16e070261304f384b81c0974b934e0ee0702ed76964b12d208e0702ed76954a9bcde49580b81c0ba5d251284847eb81c0cd66ae97493499195f0e0703359aba5d24d2645579b81c0d366a211043475b81c0da66a2110424679045b040171b81c040274381c03f276b81c03f278b81c03e27b381c03e27cb81c03e27eb81c03e280b81c03e282381c03f284381c03f285b81c040287381c040288b81c04128a381c04228bb81c04328d381c04528eb81c04628fb81c048290b81c049292381c04b293381c04d294381c04f295381c052296381c054296b81c056297381c059297b81c05c298381c05f298381c063298b81c066298b81c06a299381c06e299381c07229942612e0701d8e650984b81c07a398c2210e0701fce5f0783b81c083395c160ae070220e28e070234a1ae070248a10e07025ca06e070274a00e0702889f8e0702a09f2e0702bc9ece0702d49e6e0702f09dee0703109d4e070338a591b196c4c65b0e196424657041953fc652fc193be464cf71923d8644f41903d063cf318e3cc634f418bbd0628f5188bdc618fa18240040000000000000000000000001bed3171b81c0d2273b81c0d2274b81c0d3273b81c0d5272381c0d8270378401d6e0177b81c0db278b81c0d7279b81c0d427ab81c0d127bb81c0cf27c381c0cc27cb81c0c927d381c0c627db81c0c427e381c0c127eb81c0be27f381c0bc27fb81c0b927fb81c0b6280381c0b4280381c0b1280b81c0af280b81c0ac280b81c0aa280b81c0a7280b81c0a5280b81c0a3280381c0a0280381c09f27fb81c09d27f381c09b27eb81c09927e381c09827db81c09627d381c09527cb81c09327bb81c09227b381c09127a381c090279381c08f278b81c08e277b81c08d276381c08c275381c08b274381c08b272b81c08a271381c08a26fa285b68916b22459e89163a2457e8915ca245e6e07035d668a37eb81c0d257230e0ce070339568d386b81c0c95423ce28e0703154e9138d381c0bf5424ce3ee0702ed76a85425524ae0702ed76a85427d3e95595381c0bb5daa1509f4fa693495697381c0bb5da54e66e0702e9749439bb81c0ba5d250e76e0702e9749439fb81c0bb5da54e84e0702ed76953a3381c0972a4b81c0982a6b81c0992a8381c09b2a9b81c09d2aab81c09e2ac381c0a02ad381c0a22aeb81c0a32afb81c0a52b0b81c0a82b1381c0ab2b2381c0ad2b2b81c0b02b3381c0b32b3b81c0b62b4381c0b92b4381c0bb2b4b81c0be2b4b81c0c12b4b81c0c42b4b81c0c72b4b81c0cb2b4b81c0ce2b4381c0d12b4381c0d52b3b81c0d82b3381c0dc2b2b806c6e51b13a86c0ef1af3d86b8fc1acc0c6ad0b1a9451cee070358e9b1d75b81c0d13a34a1dce070338de2e07032c9e8e0703249ece07031c9f0e0703189f4e070349a4c437e381c0d26930cdfcfa7d3d9ecef77b81c0d168b099fee070304a02e070341a0c8642fd204e0702f8a08fb7dbc9e4e0702f120ae0702e8a0ef379b81c0b93843d1e8e0702dce14e0702d8a18e0702d0a1ae0702cca1ee0702c8a22e0702c8a26e0702c4a2ae0702c4a30e0702c0a36e0702c0a3ce0702bca46e0702bca6d0b85b81c0af3a244a24e0702b8e99168b381c0ae3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨200,208,224,256,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 27089 :=
  Segment.checked (readColumns 256 0x222e0702b55a79388b81c0a9549c8e24e07029d4e6d389381c0a5529a4e22e07028d4665388b81c0a150984e22e07027d3e5e388381c09e4f16ce1ee0702713858387381c09b4d954e18e0702693453385b81c0994c944e10e0702f178984c13d20ce0702f178974b935206e0702ed76964b12d200e0702ed76954a9251f8e0703359aba5d251284757bb81c0cd66b2592c4622e9749349919de2e0703559488441151d2e07036d96433681085b441171b81c041274381c040276b81c040278b81c03f27ab81c03f27cb81c03f27eb81c03f280b81c03f282381c040283b81c040285b81c041287381c041288b81c04228a381c04328bb81c04428d381c04628e381c04728fb81c049290b81c04a291b81c04c293381c04e294381c050295381c052296381c055296b81c057297381c05a297b81c05d298381c060298b81c063298b81c067299381c06a299381c06e299b81c072299c2612e0701d8e670984b81c07b39942612e0701fce630884381c084396c1a0ce070224e49198b381c08d386b81c093283b81c098281b81c09d27fb81c0a327e381c0a927cb81c0b027ab81c0b6279381c0be277381c0c6274b81c0d029745c65d1119742c65b06196400656fc1953e4652f6193bd064af31923c4644f11903c063cf018e3c0632f018bbc4628f21883d0618f6183be840000000000000000000000001c0d5172381c0d4273b81c0d5273381c0d7271b81c0da200074b81c0de276b81c0da277b81c0d7278b81c0d4279b81c0d127a381c0ce27b381c0cc27bb81c0c927c381c0c627cb81c0c327d381c0c127db81c0be27e381c0bb27eb81c0b927f381c0b627f381c0b427f381c0b127fb81c0ae27fb81c0ac27fb81c0a927fb81c0a727fb81c0a527fb81c0a227fb81c0a027f381c09e27eb81c09c27eb81c09b27e381c09927db81c09727d381c09627cb81c09427bb81c09327b381c09227a381c091279b81c08f278b81c08e277b81c08d276b81c08c275b81c08c274b81c08b273b81c08a272381c08a2702245bc8916ca245a888166a205888815ea205cae070375708837ab81c0d559224dfee0703455c8a384381c0cd55230e1ee070321508e38ab81c0c453a40e36e0702f95291390b81c0ba5d29d4e93493381c0ba5d29d4e9d4ea4d656e0702e974a753a793c994ca51a60e0702e974a753a753a984c24da68e0702e9749339c381c0ba5d24ce78e0702e974933a0381c0ba5d24ce88e0702e974943a3b81c0bb5da54e96e07025ca9ce070260aa2e070268aa8e070270aaee070274ab2e07027cab8e070284abce070288ac0e070290ac4e07029cac8e0702a8acae0702b0acce0702bcad0e0702c8ad0e0702d4ad2e0702e0ad4e0702e8ad4e0702f4ad6e070300ad6e07030cad6e070318ad6e070324ad4e070334ad4e070340ad2e07034cad2e07035cad0e07036cacee01b2b8c6c8e81b13b86c0f41af3ec6b9011acc286ab1374381c0d53a8c6dd8e070340e992477b81c0cd3a1cbde4e070328de8e0703209ece07031c9f0e0703149f4e0703109f8e070349a4c337f381c0d168b08e00e070341a0c0380b81c0d06832190bf481bf9fcfa7d3c5e2e0702f9608e0702f0a0ae0702e8a0ef379b81c0b93843d1e8e0702dce14f57ab81c0b6385b81c0b4286b81c0b3287381c0b2288381c0b1288b81c0b1289b81c0b128ab81c0b028bb81c0b028cb81c0b028e381c0b0290381c0af29e4964b0e87381c0af4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨192,200,192,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26384 :=
  Segment.checked (readColumns 256 0x8f381c06128f381c09f4f974e3ae0702753a5a38eb81c09c4e15ce38e070269345438db81c0994c944e32e07025d2e4e38c381c0964b130e2ce0702552a4938a381c0944a11ce22e07024d2645387b81c0924910ce18e0702e57291489a4d2552a905a10e0702e1709048101208e0702e1708f4799cce3e580381c0b85c23d1e3d47db81c0cc662dd6e8e470f15eae0703499a84420ed1d8e0703659883418e519e3916c0e05c6e0700dc9d2e0700dc9dce0700dc9e4e0700dc9ece0700dc9f4e0700dc9fce0700dca04e0700dca0ae0700e0a12e0700e0a18e0700e4a1ee0700e8a24e0700eca2ae0700f0a30e0700f8a36e0700fca3ae070104a3ee07010ca40e070114a44e07011ca46e070124a48e070130a4ae070138a4ce070144a4ee070150a4ee07015ca4ce070168a4ae070174a48e070184a44e070190a40e0701a0a3ae0701b0a34e0701c4a2ee0701d4a26e0701e4a20e0701f8a1ae07020ca14e070220a0ee070234a0ae070248a06e070260a00e0702749fce07028c9f8e0702a49f2e0702bc9ece0702d89e6e0702f49dee0703109d4e07033880000000000000000000000000000000000000001b6ca171381c0c6273b81c0c5275b81c0c5277381c0c5278b81c0c627a381c0c827c381c0ca27d3b5dae070334df6ed76b81c0d137dbb5dae673381c0d647db99c0de27eba45fce0703749fee070364a00e070354a02e070344a04e070338a06e07032ca08e070320a08e070314a0ae070308a0ae070300a0ce0702f4a0ce0702e8a0ce0702e0a0ee0702d4a0ee0702cca0ee0702c0a0ce0702b8a0ce0702aca0ce0702a4a0ce07029ca0ae070294a0ae07028ca08e070284a06e07027ca04e070274a02e07026ca00e0702689fee0702609fce07025c9f8e0702589f6e0702509f2e07024c9eee0702489ece0702449e8e0702409e4e0702409e0e07023c9dce0702389d6e0702389d2e0702389cce0702349c8e0702349c08d16ea385b28f169a4059a91162a485789415a2585569a179b81c0d627f381c0d1283381c0cd287381c0ca28a381c0c728d381c0c4290381c0c1292b81c0be295381c0bc297b81c0b9299b81c0b629bb81c0b429db81c0b229fb81c0b02a1b81c0af2a3381c0ae2a5381c0ad2a6b81c0ad2a8381c0ad2a9b81c0ad2aab81c0ae2ac381c0af2ad381c0b02aeb81c0b12afb81c0b22b0b81c0b52b1381c0b72b1b81c0b92b2381c0bc2b2b81c0be2b3381c0c12b3381c0c42b3b81c0c62b3b81c0c92b3b81c0cc2b3b81c0cf2b3381c0d22b3381c0d62b2b81c0d92b2381c0dd2b1b846c4e51b0ba86beef1aebd06b6fa1ac4006ab061a943469d141a3c786713374391c8e070371b8d7576b99cce070365b2d24783a1d0e070361b0cf479ba5d2e070359accc47b3add6e070355aaca47cbb1d8e070351a8c847dbb5dae07034da6cd66b195faee77381c0c43803c1e0e070308e04e070300a08e0702f8a0ce0702f0a12e0702e4a16e0702dca1ae0702d8a20e0702d0a24e0702c8a2ae0702c4a30e0702bca36e0702b4a3ce0702aca44e0702a8a4ce0702a0a58e070298a6ae070294a82e070290a8ee07028ca9b168b381c0a33a9c6632e070288eaf1b8db81c0a23adb81c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨200,208,192,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 26360 :=
  Segment.checked (readColumns 256 0x8eb81c0a45219ce3ae070289446338eb81c0a05017ce38e0702793c5c38e381c09c4e160e36e07026d365538d381c0994c948e30e070261305038bb81c0974b934e2ae0702592c4b389b81c0944a120e20e07024d2646387381c09249110e16e0702e572924910d20ee0702e5729148905206e0702e17090480fd1fee07033198b85c23d1e3e57d381c0cc662e1708f478f55e6e0703519483418ed1d4e07036d963a3678e85b439171b81c038274b81c038277381c038279381c03727b381c03727d381c03827f381c038281381c038282b81c039284b81c039286381c03a287b81c03b289381c03c28ab81c03d28c381c03e28d381c04028eb81c04228fb81c043290381c045291381c047291b81c04a292381c04c293381c04f293381c051293b81c054293b81c057293b81c05a293381c05e292b81c061291b81c065290b81c06928f381c06d28db81c07128bb81c07528a381c07a288381c07f286b81c083285381c088283b81c08d282b81c093281381c098280381c09e27f381c0a427db81c0aa27cb81c0b027b381c0b7279381c0be277381c0c6274b81c0d02000000000000000000000000000000000000000006eb305c6e0703249d0e0703209d6e0703209dee0703249e4e0703289eae0703309f0ec76381c0cf37cbb1d8e070348df4ed76b99cce07035d1f4f57abc1e0e637db9c5f8e0703709fae07035c9fce0703509fee070344a00e070334a02e070328a04e07031ca06e070310a06e070308a08e0702fca08e0702f0a0ae0702e8a0ae0702dca0ae0702d0a0ae0702c8a0ae0702bca0ae0702b4a0ae0702aca0ae0702a0a08e070298a08e070290a06e070288a06e070280a04e070278a02e070270a00e0702689fee0702649fce07025c9f8e0702589f6e0702549f2e0702509f0e07024c9ece0702449e8e0702449e6e0702409e2e07023c9dee0702389dae0702349d4e0702349d0e0702349cae0702309c6e0702309c08c16e2345b08d1692385988f161a4057692159a505cae070375549837b381c0d5280381c0d0284381c0cd287b81c0c928b381c0c628e381c0c3290b81c0c0293381c0bd295b81c0ba298381c0b829a381c0b529cb81c0b329eb81c0b02a0b81c0af2a2381c0ad2a4381c0ac2a5b81c0ac2a7381c0ac2a8b81c0ac2aa381c0ac2abb81c0ad2acb81c0ad2ae381c0ae2af381c0af2b0381c0b12b1381c0b32b1b81c0b62b2b81c0b82b3381c0ba2b3b81c0bd2b4381c0bf2b4381c0c22b4b81c0c52b4b81c0c82b4b81c0cb2b4b81c0ce2b4381c0d12b4381c0d42b3b81c0d82b3b81c0db2b33806c8e31b1ba06c4ed1b03c86bcf71adbf46b3041aac286a5111a6c6c6892874b91c8e0703551dae673381c0d96cb451e0e874381c0d76bb391e6e974b81c0d66b3311eceb75b81c0d56ab291f0ec76381c0d46a3211f6ed76b81c0d369b359ac657ebb9dce070310dfeef77b81c0c2380bc1e0e070300e08e0702f8a0ce0702f0a10e0702e4a14e0702dca18e0702d8a1ce0702d0a22e0702c8a26e0702c4a2ce0702bca30e0702b8a36e0702b0a3ee0702a8a44e0702a0a4ee07029ca5ee070294a74e070294a86e070290a95158ab81c0a33a846230e07028ceab1a8d381c0a33) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨192,200,224,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27841 :=
  Segment.checked (readColumns 256 0x8bb81c0a351994e2ee070285426238bb81c09f4f978e2ce0702793c5b38b381c09c4e160e2ae07026d365638a381c09a4d14ce26e0702613050388b81c0974b938e20e0702592c4c387381c0954a928e16e0702512848384b81c0ba5d24d2646483381c0b95ca492444481b81c0b95ca49244347fb81c0cd66ae57291489055f4e07033198b85c241204057a381c0d2662150a3e476381c0d9658f4d9e3c16c0ec5c4e0700ec9d0e0700e89d8e0700e89e2e0700e49eae0700e49f2e0700e49fae0700e4a00e0700e8a08e0700e8a0ee0700e8a16e0700eca1ce0700f0a22e0700f4a28e0700f8a2ee0700fca34e070100a38e070108a3ee07010ca42e070114a48e07011ca4ce070124a50e07012ca54e070134a58e070140a5ae070148a5ce070154a5ee070160a5ee07016ca60e070178a60e070188a62e070198a62e0701a4a62e0701b4a630884381c07139842210e0701d8e5d0783b81c07a3954160ae0701fce42e070210a2ae070220a1ee070238a14e07024ca0ee070260a06e070278a00e0702909f8e0702ac9f2e0702c49eae0702e49e0e070304a592175b81c0cc3984586630f19842c65f0719740c65aff195bf4654fb1943e864cf91923e0644f81903e063af818d3e462efa18a3ec620fe18440c400000000000000000000000001bed2171b81c0d1273381c0d1274381c0d2273b81c0d4272381c0d8270378401cee1176381c0dc277b81c0d9278b81c0d6279381c0d327a381c0d027ab81c0cd27b381c0ca27bb81c0c827c381c0c527cb81c0c227d381c0bf27db81c0bd27db81c0ba27e381c0b827e381c0b527eb81c0b227eb81c0b027eb81c0ad27eb81c0ab27eb81c0a927eb81c0a627eb81c0a427eb81c0a227e381c0a027db81c09e27db81c09c27d381c09a27cb81c09927c381c09727b381c09627ab81c09427a381c093279381c092278b81c090277b81c08f276b81c08e275b81c08d274b81c08c273b81c08c272b81c08b271381c08b26fa285b88a16c2245a68916722458e891602245748917ab81c0d55a228e00e0703415e8b384b81c0cb55a34e20e07031d508f38bb81c0c352a48e3ae0702f94496391b81c0b750268e50e0702fd7eae572994c9d596b81c0be5f2b55aa552a71664e0702f97cad56a9148a05026da6ce070268a76e070264a7ee070260a84e070260a8ce070264a94e070268a9ae07026caa0e070270aa6e070274aace07027cab2e070280ab8e070288abce07028cac2e070294ac6e07029cacae0702a4acce0702b0ad0e0702b8ad2e0702c4ad4e0702d0ad6e0702dcad8e0702e8adae0702f0adae0702fcadae070308adce070314adce070320adce070330adae07033cadae070348ad8e070358ad8e070364ad6e070374ad4e11b4b986ceea1b33bc6c8f51b13e86c1001aec206b51174381c0d43ab465dae974b99cce07033d6a32178381c0cb3a5cade6e070320dece0703149f2e07030c9f6e0703089fcf67b3bddee070341a0c05803e1f0f078381c0d0682fd604f97cbc5e2e07033d9ebd5823edf6f279381c0ce672f160cfc7e3cde6e0703359aba5843d1e8e07033198c2612e1614f57ab81c0b7385bd5eae0702d4e1af67b381c0b3387bddeee0702c4e22e0702bca26e0702b4a2ae0702aca30e0702a8a34e0702a4a3ae0702a0a40e0702a0a4ae07029ca68e0702a0a831088381c0a83a4c5228e0702a0e9d178bb81c0a83a9c6632e0702a0eaf1b8db81c0a83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨192,200,224,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27167 :=
  Segment.checked (readColumns 256 0x8c381c0a25118ce2ee070281406038bb81c09e4f170e2ce0702753a5938b381c09b4d958e2ae070269345338a381c0994c944e26e07025d2e4e388b81c0964b130e20e0702552a4a387381c0944a11ce18e0702e9749349915212e0702e572924911120ce0702e5729148909206e0702e17090481011fee07033198b85c241203f57d381c0cc662e1708f478f55e8e07034d9483418f11d8e070365943b3678e85ae391700e05cee0700e09d8e0700dc9e0e0700dc9e8e0700dc9f0e0700dc9f8e0700dca00e0700dca06e0700e0a0ee0700e0a14e0700e4a1ae0700e8a20e0700eca26e0700f0a2ce0700f4a32e0700f8a36e070100a3ce070104a40e07010ca44e070114a48e07011ca4ce070124a50e07012ca54e070138a56e070140a58e07014ca58e070158a5ae070164a5ae070174a5ae070180a58e070190a58e0701a0a54e0701b0a52e0701c0a4ae0701d0a40e0701e4a34e0701f4a2ae070208a20e07021ca18e070230a12e070248a0ce07025ca06e070274a00e07028c9f8e0702a89f2e0702c09eae0702e09e2e0703049d6e07032c8257161954486550d194c286510619341064b03191c046430018f4006390018cc0462d021894104000000000000000000000000000001bcd2171b81c0d0273381c0d0274381c0d2273381c0d4272381c0d82703784001d2e0703789d8e0703689dce07035c9dee0703509e2e0703449e4e0703389e6e0703309e8e0703249eae0703189ece0703109eee0703049eee0702fc9f0e0702f09f0e0702e49f2e0702dc9f2e0702d09f2e0702c89f2e0702bc9f2e0702b49f2e0702ac9f2e0702a09f2e0702989f2e0702909f0e0702889f0e0702809eee0702789ece0702749eae07026c9e8e0702689e6e0702609e2e07025c9e0e0702549dee0702509dae07024c9d8e0702489d4e0702449d0e0702409cce07023c9c6e07023c9c08e16f2385b88d16c2345a88d1682305948c161a305788c15ba345eae070355608e380b81c0d055240e14e07032d4893388b81c0c728c381c0c428f381c0c0292381c0bb294b81c0b7297381c0b0299b81c0a829c381c0a329e381c0a02a0381c09f2a2381c09e2a4381c09e2a5b81c09e2a7b81c09f2a9381c0a02aab81c0a12ac381c0a12adb81c0a32af381c0a42b0381c0a52b1381c0a72b2b81c0a82b3b81c0ab2b4381c0ad2b5381c0b02b5b81c0b22b6381c0b52b6b81c0b82b7381c0bb2b7b81c0bd2b7b81c0c02b8381c0c32b8381c0c62b8381c0c92b8381c0cd2b8381c0d02b7b81c0d32b7b81c0d72b7381c0db2b6b81c0de2b638c6d6e71b4bb06d0f11b33d86c8fc1b14046bf091ae449d0e070350eb11a76b81c0ce3aa48de2ec763a1d0e07032969d2c7a381c0c73a04f1eee070310df4f379bb5dae0703091f8e0703049fef77bbbddee070341a0bf580be1f0f078381c0cf67af5606fa7d3c5e2e0703399cbc582bedf6f279381c0cd66ae960efd7ebcde6e0703359ab9584bd1e8e07033198c2612dd616f57ab81c0cb65b0180b5586bd9ece0702cce1ef77bb81c0b1388be1f0e0702bce26e0702b4a2ae0702aca2ee0702a8a32e0702a0a38e07029ca3ce07029ca42e070298a4ce070298a64e070298a851188b81c0a73a54562ae07029cea1188c381c0a73aac6a34e0702a0eb31c8e381c0a83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨200,208,224,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27930 :=
  Segment.checked (readColumns 256 0x22ee0702994c6b38b381c0a45219ce2ce070289446438b381c0a050180e2ae07027d3e5d38ab81c09d4e968e28e0702713857389b81c09a4d150e24e0702653252388381c0984c13ce1ee07025d2e4d386b81c0964b12ce16e0702ed76954a925210e0702e974944a11d20ae0702e97493499b0d845581381c0b95ca49244447f381c0cd66ae57291489095f2e0703359ab95ca452241579b81c0d4652150a3f475381c0da658f8da03d16c8f05c4e0700f09d0e0700ec9d8e0700ec9e2e0700e89eae0700e89f2e0700e89f8e0700e8a00e0700eca08e0700eca0ee0700eca14e0700f0a1ce0700f4a22e0700f8a28e0700fca2ce070100a32e070104a38e07010ca3ce070110a42e070118a46e070120a4ae070128a4ee070130a52e070138a56e070140a5ae07014ca5ce070158a5ee070164a60e070170a60e07017ca62e07018ca62e070198a62e0701a8a650984b81c06e39942612e0701c8e630884381c076397c1e0ee0701ece570582b81c07f392381c08428b381c089287b81c08e285381c094283381c099281381c09f27fb81c0a527e381c0ac27c381c0b327a381c0ba277b81c0c3297471d4e070338e6313198c346630919841065f001973f4658fb195be4652f7193bd864af6191bd4642f518fbd4638f518cbd862ef7189be061efa184bf8400000000000000000000000001c0d4171b81c0d4273381c0d4272b81c0d6271b81c0da2000733805d4e07036c9dae0703609dee0703549e0e0703489e4e07033c9e6e0703349e8e0703289eae07031c9ece0703149eee0703089f0e0702fc9f2e0702f49f2e0702e89f4e0702dc9f4e0702d49f6e0702c89f6e0702c09f6e0702b49f8e0702ac9f8e0702a09f8e0702989f6e07028c9f6e0702849f4e07027c9f4e0702749f2e0702709f0e0702689eee0702609ece07025c9eae0702549e8e0702509e4e0702489e2e0702449dee0702409dce07023c9d8e0702389d4e0702349d0e0702309cce07022c9c6e07022c9c08a16f2245b48916b2245a48816622058a8815f2205cce070375728837c381c0d459a24e04e07033d5c8a385b81c0ca55a30e24e0703194e8e38cb81c0c252a40e3ee0702f54693392381c0b551a58e54e0702f57aab55a9d4ea251265a5ee0702f57aab55a894499599b81c0bd5eaad56a2512793c9969c381c09829e381c0972a0381c0972a2381c0972a4381c0972a5b81c0982a7381c09a2a9381c09b2aab81c09c2ac381c09e2ad381c09f2aeb81c0a02b0381c0a22b1381c0a42b2381c0a62b3381c0a82b4381c0ab2b4b81c0ad2b5381c0b02b6381c0b32b6b81c0b62b6b81c0b82b7381c0bb2b7b81c0be2b7b81c0c12b7b81c0c42b7b81c0c72b7b81c0ca2b7b81c0ce2b7b81c0d12b7381c0d52b7381c0d82b6b81c0dc2b63806d6e41b4ba46d0ee1b33cc6c8f91b13fc6c1071aec41d2e07034ceb31876b81c0ce3aac7de2e070328ea1277a381c0c73a4cc5eee070314df2e07030c9f8e0703049fce070300a00e07033d9ebe381381c0cf67af4e08e0703399cbb383381c0cd66ae8e10fe7f3d1e8e07033198c2612e1a14ff7fbd5eae07032d96c160ad9a16f57ab81c0b5386bd9ece0702cce1ef77bb81c0b13883e1f0e0702bce24e0702b4a28e0702aca2ce0702a8a32e0702a0a36e0702a0a3ae0702a0a42e0702a0a4ce0702a0a64e0702a4a891289381c0a93a5c562ae0702a4ea1188c381c0a93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨200,208,224,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27246 :=
  Segment.checked (readColumns 256 0x8bb81c0a5529a4e2ee07028d466538bb81c0a150988e2ce07027d3e5e38b381c09e4f16ce2ae070271385838a381c09b4d954e26e0702653252389381c0984c140e22e07025d2e4d387b81c0bb5da592c4b486b81c0bb5da552a49485b81c0ba5d2512847484381c0ba5d24d2645482b81c0b95ca49246b3590d604e0702e57291489091fce07033198b85c241204057cb81c0cd64211083f479b81c0d46420d063d475381c0da648f0d9e3b16c0e85c039173b81c039276381c038278381c03827a381c03827c381c03827e381c03827fb81c038281b81c039283381c039285381c03a286b81c03b288381c03b289b81c03d28b381c03e28c381c03f28db81c04028eb81c042290381c044291381c046292381c048293381c04a294381c04c295381c04e295b81c051296381c054296381c057296b81c05a296b81c05d296b81c061296b81c064296381c068295b81c06c2954160ae0701c0e4ee0701d4a44e0701e4a34e0701f8a2ae07020ca20e070220a18e070234a12e070248a0ce070260a04e0702789fee0702909f8e0702ac9f0e0702c89e8e0702e49e0e0703089d4e070338a551b1964506570f195c2c65507194c1064f011933fc648fe1913f4640fd18f3f0636fc18cbf462cfe189400619031000000000000000000000000000006fb505c6e07034c9cce0703509cae0703589c6e07036480001cee0703749d4e0703649d8e0703589dae0703509dee0703449e0e0703389e2e07032c9e4e0703249e6e0703189e8e07030c9eae0703049eae0702f89ece0702f09ece0702e49eee0702dc9eee0702d09eee0702c89f0e0702bc9f0e0702b49f0e0702a89f0e0702a09f0e0702989eee07028c9eee0702889ece0702809eae0702789e8e0702709e6e07026c9e4e0702649e2e0702609e0e0702589dee0702549dae0702509d8e07024c9d4e0702449d2e0702409cee07023c9cae07023c9c4e0702389c08d16ea345b48d16ba305a68c1672305908c160a2c5768b173381c0dd5aa30df0e0703515e8d381b81c0cf5523ce16e0703294892389b81c0c64ea5ce34e07030ca40e0702fca4ae0702e8a56e0702d4a60e0702b8a6ae070298a72e070284a7ae07027ca82e070274a8ae070274a92e070274a9ae070274aa0e070278aa6e07027caace07027cab2e070280ab8e070288abee07028cac2e070290ac8e070294acce07029cad0e0702a8ad4e0702b0ad6e0702bcadae0702c4adce0702d0adee0702dcae0e0702e4ae0e0702f0ae2e0702fcae2e070308ae4e070314ae4e070320ae4e07032cae2e07033cae2e070348ae2e070358ae0e070364adee070374adce11b6b986d8ea1b53bc6d2f51b3be86cb001b14206bf1174b81c0d33ae465dcea7539dcee0703356b12078b81c0c93a9ca1e8e070318e97327bb81c0c437d381c0c227ebe5f2f57abb9dce0703015fee0702f8a02e07033d9ebd381b81c0ce672ece0ae0703359aba383b81c0cc662e0e12e07033198c2612dd21700803d5eae07032d96c0602d5a1af67b381c0b3387bddeee0702c4e20f87c381c0af3893e5f2e0702b4e28e0702aca2ce0702a8a30e0702a0a34e07029ca38e070298a3ee070298a44e070298a4ee07029ca5ce07029ca8b1289381c0a83a645a2ce0702a0ea5198cb81c0a83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨192,200,192,224,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 26034 :=
  Segment.checked (readColumns 256 0x8f381c09f4f978e3ce0702753a5a38eb81c09b4d958e38e070269345338db81c0984c140e34e07025d2e4d38cb81c0954a928e2ee070251284838b381c09349914e28e0702492443388b81c09148904e1ee070241203f386381c0b85c23d1e3d484381c0b75ba391c3c482b81c0b75ba351a3a480381c0cc662dd6e8d468e55f6e07032d96b65b231183757ab81c0d364a010036476381c0d9648d4d9c3416b0d05c033173b81c033276381c032278b81c03227ab81c03227cb81c03227eb81c032280b81c033282381c033284381c034285b81c035287381c036288b81c03728a381c03828b381c03928cb81c03b28db81c03d28e381c03f28f381c04128fb81c043290381c045290b81c047291381c04a291381c04d291381c050290b81c053290381c05628fb81c05928eb81c05d28db81c06128cb81c06528b381c06928a381c06d289381c072287b81c076286b81c07b285b81c080284b81c085283b81c08a282b81c090281b81c095280b81c09b27fb81c0a127eb81c0a727d381c0ad27bb81c0b427a381c0bb278381c0c3275b81c0cd200000000000000000000000000000000000000006c3285c0c6172b81c0c5274b81c0c4276381c0c5277b81c0c6279381c0c727b381c0c927c3b1d8e070330df0ec76381c0d037c3b1d8e673381c0d547b3a1c0de27c3ac5f2e017d381c0da27db81c0d627e381c0d327eb81c0d027f381c0cd27fb81c0ca27fb81c0c7280381c0c4280381c0c2280381c0bf280381c0bd280381c0ba280381c0b8280381c0b5280381c0b3280381c0b1280381c0af27fb81c0ad27fb81c0aa27f381c0a827f381c0a627eb81c0a427e381c0a327db81c0a127d381c09f27cb81c09e27c381c09d27b381c09b27ab81c09a279b81c099279381c098278381c097277381c097276381c096275b81c095274b81c095273381c094272381c094271381c09426fa505b89416c2545a896167a5c59299160a6c56c9f10007a381c0d627fb81c0d1284381c0cd287b81c0ca28b381c0c728e381c0c4291381c0c2293b81c0c0296381c0be298b81c0bc29b381c0ba29d381c0b829f381c0b72a1381c0b62a3381c0b52a4b81c0b42a6b81c0b32a8381c0b32a9b81c0b32ab381c0b32acb81c0b32ae381c0b32af381c0b42b0b81c0b52b1b81c0b62b2b81c0b72b3381c0b92b3b81c0bc2b4b81c0be2b4b81c0c02b5381c0c32b5b81c0c52b5b81c0c82b5b81c0cb2b6381c0ce2b5b81c0d12b5b81c0d42b5b81c0d82b5381c0db2b4b806d0e31b3b9c6ccec1b23c46c4f61b03f06bb021adc206af0e1a9c5469d1f1a24b9d2e472381c0db6db595dce773b81c0d96cb451e4e974b81c0d76bb351eaea75381c0d66b32d1f0ec76381c0d46a3211f6ed76b81c0d369b191faee77381c0d269311200f078381c0d168b2994c25813c5e2e070300e08e0702f8a0ee0702f0a12e0702e4a16e0702dca1ce0702d4a20e0702cca24e0702c4a2ae0702bca2ee0702b8a34e0702b0a3ae0702aca40e0702a4a46e0702a0a4ee070298a58e070294a68e070290a80e07028ca91148a381c0a33a7c5e2ee070288eab1a8d381c0a23ad4763ae070288ebd1f8fb81c0a23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨200,208,192,224,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26026 :=
  Segment.checked (readColumns 256 0x23ae070289446438eb81c0a05017ce3ae0702793c5c38e381c09c4e160e38e07026d365538db81c0994c944e34e070261304f38c381c0964b130e2ee0702552a4938ab81c0944a11ce26e0702492444388b81c09148908e1ce0702e1709048101216e0702e1708f4799cce3e584381c0b85c23d1e3d482381c0b75ba391c3b47fb81c0cc662dd6e8d468e95f4e0703358e80400e11e6e0703518e7f3f8dd1d4e07036992363670d45b034171381c034273b81c034276381c033278b81c03327ab81c03327cb81c03327eb81c033280381c034282381c034283b81c035285b81c036287381c037288b81c038289b81c03928b381c03a28cb81c03c28db81c03d28eb81c03f28f381c04128fb81c043290381c046290b81c048291381c04b291381c04d291381c050291381c053290b81c05728fb81c05a28f381c05e28e381c06128cb81c06528bb81c06928a381c06e289381c072287b81c077286b81c07b285b81c080284b81c085283b81c08b282b81c090281b81c096280b81c09b27fb81c0a127e381c0a827d381c0ae27bb81c0b5279b81c0bc277b81c0c527539dcee572b81c0cf4000000000000000000000000000000000000000006d3345c0c9173381c0c7275381c0c7276b81c0c8278381c0c9279b81c0cc27b3add6e070338deeeb75b81c0d237bbadd6e572b81c0d747aba05eee917c381c0dd27cb81c0d827d381c0d527db81c0d227e381c0cf27eb81c0cc27eb81c0c927f381c0c627f381c0c427fb81c0c127fb81c0be27fb81c0bc27fb81c0b927fb81c0b727fb81c0b527fb81c0b227fb81c0b027f381c0ae27f381c0ac27f381c0aa27eb81c0a827eb81c0a627e381c0a427db81c0a227d381c0a027cb81c09f27c381c09d27bb81c09c27ab81c09b27a381c09a279381c098278b81c097277b81c097276b81c096275b81c095275381c094274381c094272b81c093271b81c09327024c5bc9316da4c5b093169a5059c9616425c5809a15b274401cce0703749eee070350a02e070340a12e070330a22e070324a2ee070318a3ce070310a46e070304a52e0702fca5ce0702f4a66e0702eca6ee0702e4a76e0702dca80e0702d8a88e0702d4a8ee0702cca96e0702cca9ce0702c8aa4e0702c4aaae0702c4ab0e0702c4ab6e0702c8abae0702c8ac0e0702ccac4e0702ccac8e0702d0acce0702d8ad0e0702e0ad2e0702e8ad4e0702f4ad6e0702fcad8e070304adae070310adae07031cadae070324adae070330adae07033cadae07034cadae070358ad8e070364ad6e070374ad6e11b4b946d0ea1b3bbc6caf41b1be46c2ff1af4146b70c1ac4486a71c1a64a1d4e572b81c0d447739dcee070361b0d04793a5d2e07035daecd47aba9d4e070355aaca47c3b1d8e070351a8c847d3b5dae07034da6c647ebb9dce070349a4c447fbbddee070345a2ca65309604f178b81c0c03823c9e4e0702f8e0ce0702f0a10e0702e4a16e0702dca1ae0702d4a1ee0702cca22e0702c4a26e0702bca2ce0702b8a30e0702b0a36e0702aca3ae0702a4a42e0702a0a48e07029ca50e070294a5ae070290a6ee070290a84e07028ca97158ab81c0a33a946632e07028ceb11c8e381c0a23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨192,200,224,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 26552 :=
  Segment.checked (readColumns 256 0x230e070285426138c381c09f4f978e2ee0702753a5a38bb81c09c4e15ce2ce070269345438ab81c0994c944e28e070261304f389b81c0964b130e24e0702552a4a388381c0944a11ce1ce0702e9749349915218e0702e572924910d212e0702e57291489a4d241583381c0b85c2412040481b81c0b85c23d1e3e47fb81c0cc662e1708f478f55f4e07033198c763b0984b75ba391c3b77a381c0d364205023a476381c0d9648e4d9c3816b8dc5c036173381c036275b81c035278381c03527a381c03527c381c03527db81c03527fb81c035281b81c035283381c036284b81c037286b81c037288381c038289381c03928ab81c03b28c381c03c28d381c03d28eb81c03f28fb81c041290b81c043291b81c045292b81c047293b81c049294381c04c294b81c04e294b81c051295381c054294b81c057294b81c05b294381c05e293b81c062292b81c066291b81c06a290381c06e28e381c07328c381c07728ab81c07c288b81c081287381c086285b81c08b284b81c090283381c096281b81c09c280381c0a227eb81c0a927cb81c0b027b3cde6f0783add6e0702dd5e2e0703009d8e974b99cce07032d000023d1618fc4463b0f18dc386310e18ac3c400000000000000000000000000000000001bcd1171381c0d0272b81c0d0273b81c0d1273381c0d4271b81c0d827037840001d0e0703709d6e0703649d8e0703589dce07034c9dee0703409e0e0703349e2e07032c9e4e0703209e4e0703189e6e07030c9e8e0703049e8e0702f89e8e0702f09eae0702e49eae0702dc9eae0702d09eae0702c89eae0702bc9eae0702b49eae0702ac9eae0702a49eae0702989e8e0702909e8e07028c9e6e0702849e4e07027c9e2e0702789e0e0702709dee07026c9dce0702689d8e0702609d6e07025c9d2e0702589d0e0702549cce0702509c8e07024c9c4e0702489c09216ea445b69116c2445a89016824059690162a4057e9015c2405649117b381c0d555a50e02e0703414499385381c0cb289381c0c728cb81c0c428fb81c0c0292b81c0bd295381c0ba298381c0b629a381c0b229cb81c0ae29eb81c0ab2a0b81c0a82a2b81c0a62a4b81c0a52a6b81c0a42a8381c0a42aa381c0a42abb81c0a42ad381c0a42aeb81c0a52afb81c0a62b1381c0a72b2381c0a82b3b81c0aa2b4b81c0ac2b5381c0af2b6381c0b12b6b81c0b32b7381c0b62b7b81c0b92b8381c0bc2b8b81c0be2b8b81c0c12b9381c0c42b9381c0c72b9381c0ca2b9381c0ce2b9381c0d12b8b81c0d42b8b81c0d82b8381c0dc2b7b806dce41b6ba06d8ed1b53c86d0f71b33f46c9031b14286bd1374b99cce472381c0d45adc71dcea7539dcee0703356ad24793b5dae974b81c0c95a84b5eaef77ba9d4e07031968b3b7c3c9e4ec76381c0c457dbd1e8ed76b81c0c147eb81c0c02803e1f0f078381c0cf67af9604f97cbc5e2e0703399cbc5823edf6f279381c0ce672ed60cfc7e3cde6e0703359ab9584bd1e8e07033198b7485bd5eae07032d96c160ad961af67b381c0b4387bddeee0702c8e20f87c381c0b03893e5f2e0702b8e28e0702b0a2ce0702a8a32e0702a0a36e070298a3ae070294a40e070294a46e070294a4ee070294a62e070294a851188b81c0a63a5c562ae070298ea3188c381c0a63ab46e36e07029ceb71d8eb81c0a73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨192,200,224,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 26238 :=
  Segment.checked (readColumns 256 0x232e070281406038cb81c09e4f170e30e070271385838bb81c09b4d954e2ce070265325238ab81c0984c13ce28e07025d2e4d389b81c0954a928e24e0702512848388381c0ba5d24d2645487381c0b95ca492443486381c0b95ca452241484b81c0b85c241203f483381c0b85c23d1e3e481b81c0b75ba391c3c47fb81c0cc662dd6e8d468e95f4e0703318e80400e51eae07034d8c7f3f8e11d8e07036590363668d45ac3516f8d05cce0700cc9d4e0700cc9dee0700cc9e6e0700cc9eee0700c89f6e0700cc9fce0700cca04e0700cca0ae0700d0a12e0700d0a18e0700d4a1ee0700d8a24e0700dca28e0700e0a2ee0700e8a32e0700eca38e0700f4a3ce0700fca40e070104a44e07010ca46e070114a4ae07011ca4ce070128a4ee070130a4ee07013ca4ee070148a4ce070158a4ae070164a48e070174a44e070180a40e070190a3ce0701a0a36e0701b4a30e0701c4a2ae0701d8a26e0701e8a20e0701fca1ae070210a16e070228a10e07023ca0ce070254a06e07026ca00e0702849fae0702a09f4e0702bc9ece0702d89e4ed76ba5d2e0702fd1d8e0703288000000000000000000000000000000000000000000001bcd1171381c0cf272b81c0d0273b81c0d1272b81c0d4271b81c0d7270378400001cee07036c9d2e0703609d4e0703549d6e0703489d8e0703409dae0703349dce0703289dee0703209dee0703149e0e07030c9e0e0703009e0e0702f89e2e0702ec9e2e0702e49e2e0702dc9e2e0702d09e2e0702c89e2e0702c09e2e0702b49e2e0702ac9e2e0702a49e0e07029c9dee0702989dce0702909dce0702889dae0702849d8e07027c9d4e0702789d2e0702749d0e0702709cee0702689cae0702649c8e0702609c4e07025c9c09616f2585b89516ca545ac95169a505a094165a5058c9416025457495159a585589817b381c0d5281381c0cf285b81c0cb289b81c0c728d381c0c4290381c0c1293381c0be295b81c0bb298b81c0b829b381c0b529d381c0b229fb81c0b02a1b81c0ae2a3b81c0ac2a5b81c0aa2a7381c0a92a9381c0a82aab81c0a72ac381c0a72adb81c0a72af381c0a82b0b81c0a82b2381c0a92b3381c0aa2b4381c0ac2b5381c0ae2b6381c0b02b7381c0b22b7b81c0b52b8381c0b72b8b81c0ba2b9381c0bd2b9b81c0bf2b9b81c0c22ba381c0c52ba381c0c82ba381c0cb2ba381c0cf2ba381c0d22ba381c0d52b9b81c0d92b9381c0dd2b8b846e0e51b7ba46dcee1b63cc6d6f91b4bf86cf041b242c6c31474b99cce472381c0d35aec75dcea7539dcee0703356b325793b5dae974b81c0c95a9cb9ecf0783add6e0703156913b7cbc9e4ec76381c0c357db81c0c127f3d9ecef77b81c0be480be1f0f078381c0cf67af5606fa7d3c5e2e0703399cbb582bedf6f279381c0cd66ae5610f47a381c0cc662e1214f57ab81c0cb65ad9218f67b381c0ca652d121cf77bb81c0c964af97cb25883e1f0e0702c4e24f97cb81c0af38a3e9f4e0702b0e2ce0702a8a30e0702a0a34e07029ca3ae070294a3ee070290a42e07028ca48e07028ca50e07028ca60e070290a871188b81c0a43a6c5a2ce070294ea7198cb81c0a53ac47238e070298eb91e8f381c0a63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨200,208,224,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 26587 :=
  Segment.checked (readColumns 256 0x8c381c0a4521a0e30e070289446438bb81c0a050180e2ee0702793c5c38b381c09d4e964e2ae07026d365638a381c09a4d14ce26e0702613050389381c0974b934e22e0702ed76964b12d21ee0702ed76954a92521ae0702e974944a11d216e0702e9749349915210e0702e572924910d20ae0702e5729148905204e07033198b85c241203f57f381c0cc6630984b85c23d1e3e67cb81c0ce63205023c479b81c0d4630ecdd4e070369903a3670e45b0381700dc5cce0700dc9d6e0700d89dee0700d89e8e0700d89eee0700d89f6e0700d89fee0700d8a04e0700d8a0ce0700dca12e0700e0a18e0700e0a1ee0700e4a24e0700e8a2ae0700f0a2ee0700f4a34e0700f8a38e070100a3ee070108a42e070110a46e070118a48e070120a4ce070128a50e070130a52e07013ca52e070148a54e070154a54e070160a52e07016ca52e07017ca50e07018ca4ce07019ca48e0701aca40e0701bca3ae0701cca32e0701e0a2ae0701f0a22e070204a1ce070218a16e070230a10e070244a0ae07025ca04e0702749fee07028c9f8e0702a89f2e0702c49eae0702e49e0e0703089d4e070334800243161914446430d19042863d0918e4206350718bc2062709100000000000000000000000000000000006fb505c6e07034c9cae0703509cae0703589c6e070364800001cee07036c9d2e0703609d4e0703549d8e0703489dae0703409dce0703349dee0703289e0e0703209e0e0703149e2e07030c9e4e0703009e4e0702f89e6e0702ec9e6e0702e49e6e0702d89e8e0702d09e8e0702c49e8e0702bc9e8e0702b49e8e0702a89e8e0702a09e6e0702989e6e0702909e4e0702889e2e0702849e0e07027c9dee0702749dce0702709dae07026c9d8e0702649d6e0702609d2e07025c9d0e0702549cce0702509cae07024c9c6e0702489c09216f2445b89116ca405ac90169a4059e8f164a3c5868f15ea4056e90173381c0dd58a40df2e0703515492381b81c0cf5125ce18e070328a28e070318a34e07030ca42e070300a4ce0702f0a58e0702e0a62e0702d4a6ce0702c4a74e0702b4a7ee0702a4a86e070298a8ee070290a96e07028ca9ce07028caa4e070288aaae070288ab0e07028cab6e07028cabce070290ac2e070294ac6e070298acce07029cad0e0702a4ad4e0702acad8e0702b8adae0702c0adee0702c8ae0e0702d4ae2e0702e0ae4e0702e8ae4e0702f4ae6e070300ae6e07030cae8e070318ae8e070324ae8e070330ae8e070340ae6e07034cae6e07035cae4e070368ae2e070378ae0e21b7b9c6dceb1b63c46d6f61b4bf06cf011b24286c3127539dcee572b81c0d25af469dce070334eb52279381c0c93aaca9eae070318e9d337c381c0c337db81c0c127eb81c0bf280381c0bd281381c0ce672f0e08e0703359aba383381c0cd66ae4e12fe7f3d1e8e07033198b7585381c0cb65ad4e18f67b381c0b43873ddeee0702c8e20f87c381c0b03893e5f2e0702b8e28fa7d381c0ac38b381c0aa28c381c0a828d381c0a628e381c0a528f381c0a5290381c0a5291b81c0a5294381c0a5296381c0a62a2cae571289381c0a64a745e2ee07029cea91a8d381c0a73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨200,208,224,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26165 :=
  Segment.checked (readColumns 256 0x8cb81c0a351998e32e070285426238c381c09f4f978e2ee0702753a5a38bb81c09c4e15ce2ce070269345438ab81c0994c944e28e07025d2e4e389381c0964b12ce22e0702ed76954a92521ee0702e974944a11d21ae0702e9749349915216e0702e572924910d212e0702e572914890520ce0702e17090480fd204e07033198b85c23d1e3d57f381c0cc6631d8ec562b0984b75ba391c3c87cb81c0ce619fcfe3a479b81c0d4620e4dd4e0703698e383670dc5ae361700d45cce0700d09d4e0700d09dee0700d09e6e0700d09eee0700d09f4e0700d09fce0700d0a04e0700d0a0ae0700d4a10e0700d4a16e0700d8a1ce0700dca22e0700e0a28e0700e4a2ce0700eca32e0700f0a36e0700f8a3ae070100a3ee070108a42e070110a46e070118a48e070120a4ce070128a4ee070134a4ee070140a4ee07014ca4ce070158a4ce070168a48e070174a46e070184a40e070194a3ce0701a4a36e0701b4a30e0701c8a2ae0701d8a24e0701eca20e070200a1ae070214a14e070228a10e070240a0ae070258a04e070270a00e0702889f8e0702a49f2e0702c09eae0702e09e2ee773b1d8e874381c0c1575ba1d0e572b81c0cd400000000000000000000000000000000000000000000006fb4c5c6e0703489cae07034c9c8e0703589c4e0703648000001cae07036c9cee07035c9d0e0703549d2e0703489d4e07033c9d6e0703349d8e0703289dae07031c9dae0703149dce0703089dce0703009dee0702f49dee0702ec9dee0702e49dee0702d89e0e0702d09e0e0702c89e0e0702bc9dee0702b49dee0702ac9dee0702a49dce07029c9dce0702949dae0702909d8e0702889d6e0702809d4e07027c9d2e0702789d0e0702709cee07026c9cae0702689c8e0702649c4e0702609c09716fa585ba9516d2545b09416aa505a4941672505949416225057c9415c25056295173b81c0dd55a5cdf2e070369b4d76bb55aad3582381c0ce286b81c0ca28a381c0c628db81c0c3291381c0c0294381c0bd296b81c0ba299381c0b729bb81c0b429e381c0b12a0381c0af2a2381c0ac2a4381c0aa2a6381c0a92a8381c0a82a9b81c0a72abb81c0a62ad381c0a62aeb81c0a62b0381c0a72b1b81c0a72b2b81c0a82b4381c0a92b5381c0ab2b6381c0ad2b7381c0af2b7b81c0b12b8b81c0b42b9381c0b62b9b81c0b92ba381c0bb2ba381c0be2bab81c0c12bab81c0c42bb381c0c72bb381c0ca2bb381c0cd2bb381c0d12bab81c0d42bab81c0d82ba381c0db2b9b806e6e41b8ba06e0ed1b7bc86daf71b5bf46d3031b3c2c6c9137539dcee572b81c0d25b046ddeeb75b9dcee0703316b92379381c0c83abcadecf0783add6e0703156a3347cbc9e4ec76381c0c257e3d5eaee77381c0c047f381c0be280be1f0f078381c0bc481b81c0ce672ece0ae0703359ab93843f9fcf47a381c0cc662dd614ff7fbd5eae07032d96b658640602f67b381c0ca652d161cf77bb81c0c964af97cb25883e1f0e07032190bc5e2c1624f97cb81c0af38a3e9f4e0702b0e2afa7d381c0aa38bb81c0a828cb81c0a728db81c0a528f381c0a428fb81c0a3291381c0a3292b81c0a3294381c0a4296381c0a52a34b2591389b81c0a54a7c5e2ee070298eab1a8d381c0a63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨192,208,192,256,32768,98304⟩ := (cutF 65536 (cutF 49152 (cutB 224 b0_ok b1_ok) (cutB 224 (cutF 57344 b2_ok b3_ok) (cutF 57344 b4_ok b5_ok))) (cutF 81920 (cutB 224 (cutF 73728 (cutA 200 b6_ok b7_ok) (cutA 200 b8_ok b9_ok)) (cutF 73728 (cutA 200 b10_ok b11_ok) (cutA 200 b12_ok b13_ok))) (cutF 90112 (cutB 224 (cutA 200 b14_ok b15_ok) (cutA 200 (cutF 86016 b16_ok b17_ok) (cutF 86016 b18_ok b19_ok))) (cutB 224 (cutA 200 b20_ok b21_ok) (cutA 200 (cutF 94208 b22_ok b23_ok) (cutF 94208 b24_ok b25_ok))))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
