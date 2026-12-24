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
def b0 : Box := ⟨192,208,256,288,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 28420 :=
  Segment.checked (readColumns 256 0x7c381c0c527cb81c0c227db81c0bf27e381c0ba27eb81c0ba5d24cdfce0702d96c8b37fb81c0b359a18dfee0702c5628237fb81c0af579f8dfee0702b55a7a37f381c0ac561dcdfae0702a9547437e381c0a9549c4df4e0702a1506f37c381c0a6531b0deae07030d86a5529a91e4e07030984a4521a11dae070345a2c26128d4685429d8ec66773b81c0db6a994daa9c4e18c9a86216f9845cee0701809d8e07017c9e0e0701789e8e0701789f0e0701749f8e0701749fee070174a06e070174a0ce070174a14e070174a1ae070174a20e070178a28e07017ca2ee07017ca34e070180a3ae070184a40e070188a46e07018ca4ce070194a52e070198a56e0701a0a5ce0701a4a62e0701aca66e0701b4a6ce0701bca70e0701c8a74e0701d0a78e0701dca7ce0701e8a7ee0701f4a82e070200a86e07020ca8ae070218a8ce070228a90e070238a92e070248a94e070258a98e070268a9b168b381c09e3a745e2ee07028ce9d178bb81c0a83a7c5e2ee0702b4e9f178bb81c0b23a7d229141a0cce67178bbedf6e0702dde9d178bbedf6e0702f529d329945e2efb7db81c0c45a6c8240f476b81c0cb4a6c8a44f773381c0d34a63e4698f81a5bd0692e91a4381c0de2a3b81c0da2a3381c0d62a2381c0d32a1b81c0d02a0b81c0ce29fb81c0cb29f381c0c929e381c0c829d381c0c629cb81c0c429bb81c0c329ab81c0c2299b81c0c1298b81c0c0297b81c0c0296b81c0bf295381c0bf294381c0bf293381c0bf292381c0bf290b81c0bf28f381c0c028db81c0c128bb81c0c228a381c0c4288381c0c5286b81c0c7284b81c0ca282b81c0cd280b81c0cf27f381c0d327cb81c0d627ab81c0da278380400000000000000000001cce0703689d8e0703589e2e0703489eae07033c9f2e07032c9f8e0703209fee070314a04e070308a08e0702f8a0ce0702eca10e0702e0a14e0702d4a16e0702c8a1ae0702bca1ce0702b0a1ee0702a0a1ee070294a20e070288a20e07027ca20e070274a20e070268a1ee070260a1ce070258a1ce070250a1ae070248a18e070240a16e070238a12e070230a10e07022ca0ee070224a0ae07021ca06e070218a02e0702109fee07020c9fae0702089f4e0702009eee0701fc9e8e0701f89e2e0701f49dce0701f09d2e0701e89c8e0701e49b6781671dc59677171b819aa2511d8ddee070361a0a3519d91f0e07034da6c6632ad5690481d59fee0703198cab559d520ae0703198cab559d5216e0702ad5675388b81c0ab559d4e2ce0702ad567538d381c0ab559d8e3ee0702b15877391b81c078293b81c07a295381c07b297381c07d298b81c07e29ab81c08029c381c08229db81c08429f381c0852a0b81c0872a1b81c08a2a3381c08c2a4381c08e2a5381c0902a6b81c0922a7b81c0952a8381c0982a9381c09b2a9b81c09e2aa381c0a12aab81c0a42ab381c0a72abb81c0aa2abb81c0ad2ac381c0b12ac381c0b42ac381c0b72ac381c0ba2ac381c0bd2ac381c0c02ac381c0c42abb81c0c72ab381c0ca2ab381c0ce2aab81c0d12aa381c0d52a9381c0d92a8b81c0de2a7b9c69cf11a63e0692fc1a348a44ff72381c0d94a1c8a450273b81c0d549fc15d2e070348e770a75b81c0d039b43dd8e070338e611677381c0cd377381c0cc277b81c0cc278381c0cc278381c0cd278b81c0cd278b81c0ce279381c0ce279b81c0cf279b81c0ce27a381c0cd27a381c0cd27ab81c0cc27ab81c0cb27ab81c0cb27b381c0ca27b381c0ca27b381c0ca27b381c0ca27b381c0ca27b381c0ca27b381c0cb27b381c0cb27bb81c0cb27cb81c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨192,208,256,288,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27414 :=
  Segment.checked (readColumns 256 0x1f6e0703089f6e0703049f8e0703009fae0702fc9fce0702f49fce0702ed4a8637fb81c0b5589fcdfee07031d8ead569e91fee0703198cab559d91fee0703158aa9549c91fce07031188a8541bd1fae07030d86a6531b11f8e07030d86a5529a51f4e07030984a45219d1f0e07030984a3519951eae070345a2c160a894463579381c0d168b2592c160a854261677381c0d66717cdd0e0703719e964b1751a0964b16c9a25a16d1645cae0701609d4e07015c9dce07015c9e4e0701589ece0701589f4e0701549fae070154a02e070154a08e070154a0ee070158a16e070158a1ce070158a22e07015ca28e070160a2ee070164a34e070168a3ae07016ca40e070170a44e070178a4ae07017ca50e070184a54e07018ca5ae070194a5ee07019ca64e0701a4a66e0701b0a6ae0701b8a6ee0701c4a72e0701d0a76e0701dca78e0701e8a7ce0701f4a80e070204a84e070214a86e070224a8ae070234a8d1389b81c0913a3c4e26e070258e91148a381c09b3a445228e07027ce93148a381c0a43a4d0a853b9dcba5d148a381c0aa6a445228fa7d381c0af4a44ba5d148a3e9f4e0702d56912391bfdf0e0702ed28f2492409e0e07030928f2693415d6e07032528f0673b81c0d23a341068d011a2bf0688f51a1bac684e31a0381c0de29fb81c0db29f381c0d829e381c0d629db81c0d429cb81c0d229c381c0d029b381c0ce29a381c0cd299b81c0cc298b81c0cb297b81c0ca296b81c0ca295b81c0c9294b81c0c9293b81c0c9292b81c0c8291b81c0c9290b81c0c928f381c0c928e381c0ca28c381c0cb28ab81c0cc289381c0ce287381c0d0285b81c0d2283b81c0d4281b81c0d627fb81c0d927db81c0dc27bb805e2e41000000000000000000000006fb745cee0703549d8e0703449dee0703349e4e0703289eae0703189f0e07030c9f4e0703009f8e0702f49fce0702e4a00e0702d8a02e0702cca04e0702c0a06e0702b4a08e0702a8a0ae07029ca0ce070290a0ce070288a0ce07027ca0ae070274a0ae07026ca08e070264a08e07025ca06e070258a04e070250a02e070248a00e0702409fce07023c9fae0702349f6e0702309f4e0702289f0e0702249eae0702209e6e07021c9e0e0702189dae0702149d4e0702109cee07020c9c4e0702089b68116720058c7f1611f85c6e070379827e378b81c0d861281407d47cb81c0d263289447d480b81c0c8642bd5e964b1f5610e07032190af57a592c7d587381c0c763ab95c954aa25127c68a381c0ae571f0e32e0702b95c7c38f381c0ae571f0e44e0702bd5e7d393b81c0af579f8e56e0702c1607f397b81c081299b81c08229b381c08429d381c08629eb81c0872a0381c0892a1b81c08b2a3381c08d2a4b81c08f2a5b81c0912a7381c0932a8381c0952a9b81c0972aab81c09a2ab381c09c2ac381c09f2acb81c0a22ad381c0a52ae381c0a82ae381c0ab2aeb81c0ae2af381c0b12af381c0b42afb81c0b72afb81c0ba2afb81c0be2afb81c0c12afb81c0c42af381c0c72af381c0cb2aeb81c0ce2ae381c0d22adb81c0d52ad381c0d92acb81c0de2ac3946acef1aa3dc6a4fe1a7c106990972b81c0d83a4439d0e070350e891375381c0d039fc65d8e070338e712177381c0cd377b81c0cb278b81c0ca279381c0ca279b81c0ca27a381c0c927ab81c0c927b381c0c927bb81c0c927c381c0c927cb81c0c927cb81c0c827d381c0c727db81c0c627db81c0c527e381c0c427e381c0c427e381c0c327eb81c0c327eb81c0c327eb81c0c327eb81c0c427e381c0c527e381c0c527eb81c0c627eb81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨192,208,288,320,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28402 :=
  Segment.checked (readColumns 256 0x1e6e0703309e4e0703349e4e0703349e2e0703389e0e0703389e0e07033c9e0e07033c9e2e07033c9e2e0703389e4e0703395491379b81c0cd59228de6e0703357085379b81c0cd5f2dd6eaf57a7d3e80679381c0cd612e974b158a81407d678b81c0cf632f57ab359a81407a678381c0d1649dcddae07035598ca6531d8ec160ad96ca0501d21d4e0703619c72373381c0dd681c0da26e1691b05b46a172381c069274b81c068276b81c066278b81c06627a381c06527c381c06427db81c06427f381c063280b81c063282b81c063284381c063285b81c063287381c064288b81c06428a381c06528c381c06528db81c06628f381c067290b81c068292381c06a293b81c06b295381c06c296b81c06e297b81c070299381c07229a381c07429b381c07729c381c07929db81c07c29eb81c07f29fb81c0822a0b81c0852a1b81c0882a2b81c08b2a3b81c08e2a4b81c0922a5b81c0952a6b81c0992a745e2ee070274ea1188c381c0a13a8c6230e070298ea5198cb81c0ab3a946632e0702c0ea5198cbf1f8e0702d92a5198cbf1f8e0702f12a5359ac6632fc7e381c0c25a946632fc7e3d5eaf379bc5e2ee77381c0ca8a948e46f473b81c0d34a8c8e46f62a8bdc6a0f21a7b9469ce070370a9ae07035ca98e07034ca96e070340a94e070330a90e070328a8ee07031ca8ce070310a88e070308a86e070300a82e0702f8a80e0702f0a7ce0702eca78e0702e4a76e0702e0a72e0702dca6ee0702d4a6ae0702d0a66e0702cca62e0702cca5ee0702c8a5ae0702c4a54e0702c4a4ee0702c4a48e0702c4a42e0702c8a3ce0702c8a36e0702cca30e0702d0a2ae0702d4a24e0702dca1ce0702e0a16e0702e8a10e0702f0a0ae0702f8a02e0703009fce07030c9f6e0703149f0e0703209eae0703309e2e07033c9dce07034c9d6e0703589d0e0703689cae07037480000000000000000001bed7173b81c0ce276b81c0c9278b81c0c427ab81c0c027c381c0bc27d381c0b827eb81c0b527fb81c0b1280381c0ad280b81c0aa281381c0a7281381c0a5281381c0a2281b81c0a0281381c09d281381c09b281381c099280b81c097280381c09527fb81c09327f381c09127eb81c08f27e381c08d27d381c08b27c381c08a27b381c08827a381c087278b81c085277381c084275b81c082273b81c081271381c08026b9f859a7d1649f05c4e065a8d467b377b81c0d867291487a47bb81c0d46a3399cc763ab55a7a67f381c0c763ab55a79482381c0c763ab55a79485381c0ac561e0e1ee0702b1587838a381c0ac561e0e32e0702b1587838f381c0ac561e0e44e0701e4a4ee0701e8a56e0701eca5ee0701f0a66e0701f4a6ee0701f8a74e0701fca7ae070204a80e07020ca86e070214a8ce070218a90e070220a96e070228a9ae070230a9ee070238aa2e070244aa6e070250aaae070258aace070264ab0e070270ab2e07027cab4e070288ab6e070294ab8e0702a0abae0702acabae0702b8abce0702c8abce0702d4abce0702e0abce0702ecabce0702fcabce070308abce070318abce070324abae070334ab8e070344ab8e070354ab6e070368ab4e01ac3b46aef31aac9248f42a9bd5cae07035cea2f774b81c0d23a7be1dce070334e9afa79b81c0ca3a54562b0783c0200fa7d3b5dae07031de91148a41e0efa7d381c0c55a244a24f97cb81c0c34a0c422104823e1f0e07030967b2291452290780b81c0c159c48e47188c439fee07030166524924763b167f381c0c057f381c0bf27eb81c0c027e381c0c027db81c0c127cb81c0c327c381c0c427bb81c0c627bb81c0c727b381c0c927b381c0ca27bb81c0ca27b381c0ca27b381c0ca27b381c0ca27b381c0ca27ab81c0ca27ab81c0cb27ab81c0cc27a381c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨192,208,288,320,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27236 :=
  Segment.checked (readColumns 256 0x7cb81c0c727c381c0c727bb81c0c827b381c0c927ab81c0c927a381c0ca27a381c0cb27a381c0cc27a381c0cc27a381c0cd50220de8e070335508137a381c0ce571f0de6e07033d6678379b81c0d05c1d0de4e0703497871378381c0d4601b8ddce070359866c375b81c0d9632613069473381c0dc64a61306746599459e6316b1885c060173381c05f275b81c05e277b81c05d279381c05c27ab81c05c27cb81c05b27e381c05b27fb81c05b281381c05b283381c05b284b81c05b286381c05c287b81c05c289381c05d28a381c05e28bb81c05f28d381c06028eb81c061290381c062291b81c064293381c066294381c067295b81c069297381c06c297b81c06e298b81c071299b81c07329ab81c07629bb81c07929cb81c07c29e381c07f29f381c0832a0381c0862a1381c08a2a2381c08d2a344e26e070244e91148a381c0953a54562ae070264e97158ab81c09e3a645a2ce07028ce99168b381c0a83a645a2cfb7db81c0ad4a64c663168b3edf6e0702cd6993198c5a2cfb7db81c0ba5a64964afe79381c0c04a649a4d0176381c0c84a640dcee070348e99021a63fc696fa1a53c4694e51a4b81c0de2a4381c0da2a3b81c0d72a3381c0d42a2381c0d12a1b81c0ce2a1381c0cc2a0b81c0ca29fb81c0c829f381c0c629eb81c0c429db81c0c329d381c0c129c381c0c029b381c0bf29ab81c0be299b81c0bd298b81c0bc297b81c0bb296b81c0bb295b81c0ba294b81c0ba293381c0ba291b81c0ba290381c0bb28eb81c0bc28d381c0bc28bb81c0bd28a381c0bf288b81c0c0287381c0c1285b81c0c3284381c0c4282b81c0c6281381c0c827fb81c0ca27db81c0cd27c381c0cf27ab81c0d2279381c0d4277b81c0d7276381c0da274b81c0dc273381c0de20000000000000000000000071381c0cd273b81c0c6275b81c0c2277381c0bd278381c0b9279381c0b527a381c0b227ab81c0af27b381c0ac27bb81c0a927bb81c0a727c381c0a527c381c0a227bb81c0a027bb81c09e27bb81c09c27b381c09a27ab81c09827a381c096279b81c095278b81c093278381c092277381c090276381c08f274b81c08d273381c08c271b81c08b26f2285ac8816521c5888615fa145c6e0703797c84378381c0d95f20cdf0e07034d84a351a0d200e0703318ca45220920ce07032592b158a653281586381c0c964ac56281489381c0b058200e2ee0702c1607f38e381c0b0581fce42e0702c1607f393381c0b0581fce56e0702c16080397b81c080299b81c08129bb81c08229db81c08429fb81c0852a1381c0862a2b81c0882a4381c08a2a5b81c08c2a7381c08d2a8381c08f2a9b81c0912aab81c0932abb81c0952acb81c0982adb81c09b2ae381c09d2af381c0a02afb81c0a32b0381c0a62b0b81c0a92b1381c0ac2b1b81c0af2b2381c0b22b2381c0b52b2381c0b82b2b81c0bc2b2b81c0bf2b2b81c0c22b2b81c0c62b2381c0c92b2381c0cd2b1b81c0d12b1b81c0d52b1381c0d92b0b81c0de2b03a06bcf21aebe46b6fd1acc01cae070358eaf2c96409d2e0703452a92c96411d8e0703352a30777b81c0c93a7429e4e070318e970d7a381c0c43a4445ece070308e89167c381c0c139fc6df2e070300e71237d381c0bf37db81c0be27db81c0be27e381c0be27e381c0bf27e381c0bf27e381c0c027e381c0c127e381c0c227e381c0c227eb81c0c327eb81c0c327eb81c0c427eb81c0c427eb81c0c327eb81c0c327e381c0c427e381c0c427db81c0c527db81c0c627d381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨192,208,320,352,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 28257 :=
  Segment.checked (readColumns 256 0x7a381c0cd279b81c0ce279381c0ce279381c0cf278b81c0d0278381c0d0277b81c0d1277381c0d2276b81c0d2276381c0d3275b81c0d4275381c0d5274b81c0d6274b81c0d7274b81c0d855a58dd2e070365688e374381c0da5da20dcee07036d8084372381c0dd62a8d46804641f459a7a16a1dc5bc75172381c073274381c071275b81c070277b81c06f279381c06e27ab81c06d27c381c06c27db81c06b27f381c06b280b81c06b282381c06a283b81c06a285381c06b286b81c06b288381c06b289b81c06c28b381c06d28d381c06d28eb81c06e290381c06f291b81c071293381c072294b81c074296381c076297b81c078298b81c07b299b81c07d29b381c08029c381c08229d381c08529e381c08829fb81c08b2a0b81c08e2a1b81c0912a2b81c0942a4381c0982a54562ae07026ce99168b381c09f3a6c5a2ce07028ce9f178bb81c0a83a846230e0702b0ea3188c381c0b13a946632fc7e381c0b64a946632fc7e381c0bc4a9cda6d198cbf1f8e0703096a7198cbf1f8f57abb9dce070325aa92391bcdcee0703492a924923d4aa8f61a9bc46a6e31a9381c0db2a8b81c0d52a8381c0d12a7b81c0cd2a7381c0ca2a6b81c0c72a6381c0c42a5b81c0c12a5381c0be2a4b81c0bc2a3b81c0ba2a3381c0b82a2381c0b52a1b81c0b42a0b81c0b22a0381c0b029f381c0af29e381c0ad29db81c0ac29cb81c0aa29bb81c0a929ab81c0a8299381c0a7298381c0a6296b81c0a6295381c0a6293b81c0a6292381c0a6290b81c0a628f381c0a728db81c0a728c381c0a828ab81c0a8289381c0a9287b81c0aa286381c0ac284381c0ad282b81c0ae281381c0b027f381c0b227db81c0b327c381c0b527ab81c0b8278b81c0ba277381c0ce672f0dd4e070341a0c0373381c0d96cb49a4c446e324400000000000000000000000001c0c9173b81c0c2275381c0bc276b81c0b8277b81c0b4278b81c0b0279381c0ad279b81c0aa27a381c0a727a381c0a427a381c0a227a381c09f27a381c09d279b81c09b279381c098278b81c096277b81c094277381c093276381c091274b81c08f273b81c08d271b81c08b26f2245a28716521858c841713818ea552a0cddce07036594a6532091ece0703499aa753a51288157e381c0c8642c16080481381c0c8642c1607f484381c0af579f8e1ae0702bd5e7d389381c0af579f4e2ee0702b95c7c38db81c0af579f4e40e0702bd5e7d392381c07d294381c07e296b81c07f298b81c08029a381c08029c381c08129e381c08229fb81c0842a1b81c0852a3381c0862a4b81c0882a6381c0892a7381c08b2a8b81c08c2a9b81c08e2aab81c0912abb81c0932ac381c0962ad381c0992adb81c09b2aeb81c09e2af381c0a12afb81c0a42b0381c0a72b0b81c0aa2b1381c0ae2b1381c0b12b1b81c0b42b1b81c0b82b1b81c0bb2b1b81c0bf2b1b81c0c22b1b81c0c62b1b81c0ca2b1b81c0ce2b1381c0d22b1381c0d72b0b81c0dd2b03ac6bef11af49e4ef02aec9a4cf073381c0d64adc763afe7f3d9ecf2793bddee07033deb31c8e3f9fcef77b81c0ca5ac47238fe7f381c0c64ab46e36fd7eb81c0c24aa46a34e0702fcea3188c381c0bc3a7c5e2ee0702e8e99168b381c0b83a4c5228e0702d8e8d1389b81c0b43a144622e0702cce7d0f87b81c0b239d381c0b129ab81c0b1297381c0b0292b81c0b028cb81c0b0288b81c0b1286b81c0b2284b81c0b3283381c0b5281b81c0b8280381c0bb27eb81c0be27d381c0c227bb81c0c527b381c0c827a381c0ca279b81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨192,208,352,384,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 28091 :=
  Segment.checked (readColumns 256 0x216e070304a06e0703149fae0703209f0e07032c9e8e0703349e4e07033c9e0e0703449dee0703489dce07034c9dae0703509d8e0703549d6e0703589d4e0703589d2e07035c9d0e0703609cce0703649cae0703689c8e0703709c4e0703749569f15e24858c8c166a205aa8516ea085c6e0701fc9cce0701f49d4e0701ec9d8e0701e49dee0701e09e4e0701d89eae0701d49f0e0701d09f6e0701d09fce0701cca00e0701cca06e0701cca0ce0701cca12e0701cca18e0701d0a20e0701d0a26e0701d4a2ce0701d8a34e0701dca3ae0701e0a42e0701e4a48e0701eca4ce0701f4a52e070200a56e070208a5ce070210a60e07021ca66e070224a6ce070230a70e07023ca76e070248a7ae070254a80e070260a84e07026ca8b1289381c09f3a3c4e26e070288e93148a381c0a63a54562ae0702a8e99168b381c0ae3a6c5a2ce0702cce9d178bbedf6e0702e129f178bbedf6e0702f52a1349a46230fc7e381c0c35a848642f377b81c0ca4a8c8e46f573b81c0d34a949248f62a93d86a4f11a938c6a4e070368aa4e070354aa4e070344aa2e070330aa2e070324aa0e070314a9ee070308a9ce0702fca9ae0702f0a98e0702e4a96e0702dca94e0702d0a92e0702c8a8ee0702c0a8ce0702b8a88e0702b0a86e0702a8a82e0702a0a80e070298a7ce070294a78e07028ca74e070288a70e070280a6ce07027ca66e070278a60e070278a5ce070274a56e070274a50e070274a4ae070274a44e070270a3ee070274a38e070274a32e070274a2ce070274a24e070278a1ee070278a18e07027ca10e070280a0ae070284a02e0702889fce07028c9f4e0702909ece0702949e4e07029c9dce0703158aa9374b81c0d369b198cab471381bedd6eb69b4d46a31d8eae66e2c45b6b5172b81c0b9274381c0be274b81c0c2275381c0c7275381c0cd274b81c0d3273381c0dc20000000000000000000000000006d3145c0be171381c0b8272381c0b4272381c0b0272b81c0ad272381c0aa272381c0a7271b81c0a42702845be9e16d2705a099164258588941602485c4e0602409dae07036986a954a391e8e0703558caa552351f4e070335948b380381c0cb65ad56a89482b81c0ca652d16887485381c0b359a18e1ee0702c9648438a381c0b259210e30e0702c9648338eb81c0b25920ce42e07020ca4ae07020ca52e070210a5ae070210a62e070214a6ae070214a72e070218a7ae07021ca80e070220a88e070224a8ee070228a94e07022ca9ae070234aa0e070238aa4e070240aa8e070248aaee070250ab2e070258ab6e070260ab8e070268abce070270ac0e07027cac2e070288ac4e070294ac6e0702a0ac8e0702acacae0702b8acce0702c4acce0702d4acee0702e0acee0702f0acee070300acee070310acee070320acee070330acee070340acee070354acce07036cacce91b2bbc6c8ee1b1bb9cee070354ec52190c0200f078381c0cd5b0c82410080381c0c84afc7e3eff7fb81c0c34af47e3ee0702fceb91e8f381c0bb3ad4763ae0702e0eb11c8e381c0b43aab81c0b22a9b81c0af2a8381c0ad2a7381c0aa2a5b81c0a82a4381c0a72a2b81c0a52a0b81c0a329f381c0a229d381c0a129b381c09f299381c09e297381c09d295381c09c292b81c09b290381c09a28d381c09928a381c098287b81c09a285381c09d283381c0a1281381c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨192,208,320,352,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27111 :=
  Segment.checked (readColumns 256 0x7d381c0c827cb81c0c827c381c0c927bb81c0ca27b381c0cb27ab81c0cc279b81c0cd279381c0cd278b81c0ce278381c0cf277381c0d1276b81c0d2276381c0d3276381c0d4275b81c0d552a24dd4e07035d5a82374b81c0d959a61307d473b81c0da5c9e4dcae0703757c753619c85926f1681b45b26b1701a45cae0701a09d2e07019c9dae0701949e0e0701909e6e0701909ece07018c9f2e0701889f8e0701889fee070188a04e070188a0ae070188a0ee070188a14e07018ca1ae07018ca20e070190a26e070194a2ce070198a30e07019ca36e0701a0a3ce0701a4a42e0701aca48e0701b4a4ee0701bca52e0701c8a56e0701d0a5ae0701dca5ee0701e8a64e0701f0a68e0701fca6ce070208a72e070218a76e070224a7ce070230a811088381c0903a1c4622e07024ce8b1289381c0973a344e26e07026ce91148a381c0a03a4c5228e070290e95158ab81c0a93a5c562afa7d381c0ae4a64c663168b3edf6e0702cd69b3198c5a2cfb7db81c0b95a74964afd79381c0c04a749a4cff76381c0c84a7c05cee070344e9f001a7bf869ef81a73bc69ce31a6b81c0dc2a6381c0d82a6381c0d42a5b81c0d12a5381c0ce2a4b81c0cb2a4381c0c82a3b81c0c62a3381c0c32a2381c0c12a1b81c0bf2a1381c0bd2a0b81c0bb29fb81c0b929f381c0b829e381c0b629db81c0b529cb81c0b429bb81c0b229ab81c0b1299b81c0b0298b81c0b0297b81c0af296381c0af294b81c0af293b81c0af292381c0af290b81c0af28f381c0af28db81c0b028c381c0b028ab81c0b1289381c0b2287b81c0b3286381c0b4284b81c0b6283381c0b7281381c0b827fb81c0ba27e381c0bc27cb81c0bd27ab81c0bf279381c0c1277381c0d26930cdd6e07034da6c6373b81c0db6db59accb46bb504000000000000000000000000000001aec916f3045c4e0702ec9c8e0702dc9cae0702cc9cee0702c09cee0702b49d0e0702a89d0e07029c9d0e0702949cee07028c9cce0702849cae07027c9c8e0702749c4e0702709be9a16da605aa96165a505869315f2445748f171b81c0de5c238ddee0703656e8e37bb81c0d55d28d468c47f381c0d05fa954a8b482381c0c66229d4e994ca29614e07032994b45a221220e0702d1688738ab81c0b359a14e34e0702c9648438fb81c0b259210e48e0702c96484394381c0b259210e5ae0702c96484398b81c08529ab81c08529cb81c08629eb81c0872a0b81c0882a2b81c0892a4381c08a2a5b81c08b2a7381c08d2a8b81c08e2aa381c08f2abb81c0912acb81c0932adb81c0952aeb81c0982af381c09a2b0381c09d2b1381c09f2b1b81c0a22b2381c0a52b2b81c0a82b3381c0ab2b3b81c0ae2b4381c0b12b4381c0b42b4b81c0b82b4b81c0bb2b4b81c0be2b4b81c0c22b4b81c0c62b4b81c0c92b4b81c0cd2b4b81c0d12b4381c0d62b4381c0db2b3b8c6ccef1b2bd86c6f81b14b65af973381c0d54b04b65afa75381c0cf4af3f1e0e070324eb92c9645229088440a04fc7b381c0c57ad4763b0d86c160afe7f381c0c26ac472390d86bf9fce0702f96ad1b8dbf5fae0702f12a7198cbf1f8e0702e52a1188c3f1f8e0702dd29b168b381c0b53a4c5228e0702d0e8b2b95c4a24e0702cd2811088381c0b239cc8a450c86381c0b1488381c0b1287381c0b0286381c0b0285381c0b1284b81c0b1284381c0b2283381c0b3282b81c0b5281b81c0b7280b81c0b9280381c0bc27f381c0be27e381c0c127db81c0c327d381c0c427cb81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨192,208,352,384,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26497 :=
  Segment.checked (readColumns 256 0x20ce070300a02e07030c9fce0703149f4e07031c9f0e0703249ece07032c9eae0703349e6e0703389e4e07033c9e2e0703409dee0703449dce07034c9dae0703509d6e0703549d4e0703589d0e07035c9cee0703649cae07036c9c6e0703754295358224576831621f85947b1691e05b27616f9cc5c8e0701c49cee0701c09d4e0701b89dae0701b49e0e0701b09e6e0701ac9ece0701ac9f0e0701a89f6e0701a89fce0701a8a00e0701a8a06e0701a8a0ce0701aca10e0701aca16e0701b0a1ce0701b4a22e0701b8a28e0701bca2ee0701c0a34e0701c8a3ae0701d0a3ee0701d8a42e0701e4a46e0701eca4ce0701f8a50e070204a56e070210a5ae070218a60e070228a66e070234a6f0b85b81c09039cc3218e07024ce790e87381c09739f43e1ee070268e811088381c09e3a144622e070288e891289381c0a73a2c4a24e0702ace8d1389be5f2e0702c128f2d96c4e2706833e5f2e0702d5a932391bf9f0e0702ed2952592c01e2e0703052972693409d8e0703252990373b81c0d23a6c0469afe1a73e469cef1a738c69ce070370a9ce07035ca9ce07034ca9ae07033ca9ae070330a98e070324a96e070318a94e07030ca92e070300a90e0702f8a8ee0702f0a8ce0702e4a8ae0702dca88e0702d4a86e0702cca82e0702c4a80e0702c0a7ce0702b8a7ae0702b0a76e0702aca72e0702a8a6ee0702a0a6ae07029ca64e07029ca60e070298a5ae070298a56e070294a50e070294a4ae070294a44e070294a3ee070294a38e070294a32e070294a2ce070298a26e070298a1ee07029ca18e0702a0a12e0702a0a0ae0702a4a04e0702a89fce0702ac9f6e0702b09eee0702b49e6e07032190af377381c0c964ac4dd2e070355aaca652cd1c4e06f2d89b4ba16c2fc5c6e0703109cce0703289cee07033c9cee0703509cae0703688000000000000000000000000000000000000000000001c6e0703789dce0703649eae0703589f8e070348a04e0703396aa854289449b583b81c0c75e258e1ae0702e97493389381c0b85c240e2ee0702dd6e8e38e381c0b65b230e42e0702d96c8b392b81c0b55aa28e54e0702d56a8a397381c08a299381c08b29b381c08b29d381c08b29f381c08c2a1381c08d2a3381c08d2a4b81c08e2a6381c08f2a7b81c0902a9381c0912aab81c0932ac381c0942ad381c0962aeb81c0982afb81c09a2b0b81c09c2b1381c09e2b2381c0a02b3381c0a32b3b81c0a52b4381c0a82b4b81c0ab2b5381c0ae2b5b81c0b22b5b81c0b52b6381c0b82b6381c0bc2b6b81c0bf2b6b81c0c32b6b81c0c72b6b81c0cb2b6b81c0cf2b6b81c0d42b6381c0d92b63806d6ed1b5bd06d32f97bd4ad12e973d5cce0703512cf2e973d9dae0703352cb229140602f87c3c1e0e07031dac9229140602e0703092c52190c0200e0702f92c1209040200e0702e92bd1f8fb81c0b73ae47a3ce0702d0eb51d8eb81c0b13abc6e36e0702b8ea91a8d381c0ac3a8c6230e0702a8e9d178bb81c0a83a5381c0a62a3381c0a42a1381c0a329f381c0a229c381c0a1299381c09f296381c09e293381c09e290381c09d28db81c09c28bb81c09c289b81c09c287b81c09c285b81c0a1284381c0a7282b81c0ae281381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨192,200,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28019 :=
  Segment.checked (readColumns 256 0x81381c0b9281381c0b9281b81c0b7281b81c0b64ba0ce08e0702d1467a382381c0c6632ad5675482381c0c4622a15070482381c0c361a994c6c482381c0c361a954a69481b81c0c26128d4665481381c0c160a854262480b81c0c060281406047fb81c0c06027d3e5d47eb81c0bf5fa793c5b47db81c0bf5fa753a5947c381c0cf67af97c9c4e1e8f45767a381c0cf67b359acb65b1d8ebe5f26d3655878381c0d6662412054474b81c0db6724120524681445b050171b81c04f274381c04e276b81c04d278b81c04d27ab81c04c27c381c04c27e381c04c27fb81c04c281b81c04c283381c04c284b81c04c286b81c04d288381c04d289b81c04e28b381c04f28c381c05028db81c05128f381c053290b81c054291b81c056293381c058294381c059295381c05b296b81c05d297b81c060298b81c062299381c06529a381c06829b381c06b29c381c06e29cb81c07129db81c07429eb81c07829f381c07c2a044220e070200e831088381c0843a144622e070220e871188b81c08d3a1c4622e070244e871188b81c0963a1cda6d2a9544622e07026d687369b4aa551188b81c0a15a1caa551188c1208f87c381c0a66a1c9e4f0b7fb81c0ac4a14a653117cb81c0b24a144de8e0702e0e851378381c0bf3a1445d8e07031ce850d74381c0d13a1420683021a0bf0680f319fbac67ce619eb88678e019d381c0dd29cb81c0db29c381c0d929bb81c0d829ab81c0d629a381c0d5299381c0d4298b81c0d3297b81c0d2296b81c0d1296381c0d1295381c0d1294381c0d0293381c0d0292381c0d0291381c0d028fb81c0d128eb81c0d128db81c0d228c381c0d328ab81c0d4289381c0d5287381c0d6285b81c0d8284381c0da282381c0db280b81c0dd27eb805f2e217a398400000000000000000000001cae07035c9d2e0703489d8e07033c9dce07032c9e2e0703209e6e0703149eae0703089ece0702fc9f0e0702f09f2e0702e49f4e0702d89f8e0702d09f8e0702c49fae0702b89fce0702ac9fce0702a49fee0702989fee0702909fee0702889fce0702809fce0702789fae0702709fae0702689f8e0702609f6e07025c9f4e0702549f2e07024c9f0e0702489ece0702409eae07023c9e6e0702389e2e0702349dee0702309dae07022c9d6e0702289d0e0702249cae0702209c4e0702209ba8716ba185988616221457c84178381c0d85d210df4e0703517084381381c0cf5c210e12e0703217ca150a11220e07032592b25926d368358b381c0c964ac9649b4da0d636e0702c9649b4da0d242e0702c96483392b81c0b25920ce54e0702c96483397381c0b259210e64e0702c9648439b381c0b359a14e74e0702d1688739f381c0882a0b81c08a2a2b81c08b2a4381c08d2a5b81c08f2a7381c0902a8b81c0922a9b81c0942ab381c0962ac381c0982ad381c09b2ae381c09d2af381c0a02afb81c0a32b0b81c0a62b1381c0a82b1b81c0ab2b2381c0ae2b2b81c0b12b2b81c0b42b3381c0b72b3381c0ba2b3b81c0bd2b3b81c0c02b3381c0c42b3381c0c72b3381c0ca2b2b81c0ce2b2b81c0d12b2381c0d52b1b81c0d92b1381c0dd2b03846bee81aebc46b6f91acc006ad0873381c0d73a9c3dd2e070348e9f1576381c0ce3a5c6ddce07032ce8b2378b81c0c939dcb9e4e07031cde8e0703189ece0703149eee0703109f2e0703109f4e07030c9f6e07030c9f8e07030c9fae07030c9fce0703089fee070345a2c2380381c0c1280381c0c0280b81c0bf281381c0bf281381c0be281381c0bd281b81c0bd281b81c0bd281b81c0bd282381c0bd282381c0be282381c0be282381c0be282b81c0bf283381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨200,208,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27956 :=
  Segment.checked (readColumns 256 0x202e0702f0a02e0702f0a02e0702f0a04e0702eca04e0702e8a04e0702e9327f381b81c0b9511e0e06e0702dd5473381b81c0c4622d96ca7539b9604e07030d86a6531ad204e07030984a45219d202e07030582a251191200e07030582a1509891fce07030180a05017d1f8e070301809f4f9751f4e070341a0bf5fa793c5b57bb81c0cc64b0984bb5dab55a9148965de6e07034992904815d1dce07035d9690481551cee07037198543681485b451171b81c050274381c04f276b81c04e278b81c04e27a381c04d27c381c04d27e381c04d27fb81c04d281381c04d283381c04d284b81c04d286381c04e287b81c04e289381c04f28ab81c05028c381c05128db81c05228eb81c054290381c055291b81c057292b81c058294381c05a295381c05c296381c05e297b81c061298381c063299381c06629a381c06929b381c06c29bb81c06f29cb81c07229db81c07529eb81c07829f381c07c2a044220e070200e831088381c0843a144622e070224e871188b81c08d3a1c4622e070248e871188b81c0973a1cda6d2a9544622e0702716872a9544622e0702852872a954462304823e1f0e07029da872793c2dfee0702b5285107cb81c0b33a1449e8e0702e8e851277b81c0c13a1441d8e070324e850c73b81c0d33a1418683011a03e4680f019fba467ce419eb84678e070378a76e070370a72e070368a70e070360a6ee070358a6ce070354a68e070350a66e070348a62e070344a5ee070344a5ce070340a58e07033ca54e07033ca50e070338a4ce070338a48e070338a44e070338a40e07033ca3ce07033ca36e070340a30e070340a2ae070344a24e070348a1ee070350a18e070354a12e07035ca0ce070360a04e0703689fee0703709f6e0703789eee1179b90400000000000000000000001c8e0703549d0e0703409d6e0703349dae0703249e0e0703189e4e07030c9e6e0703009eae0702f49eee0702e89f0e0702dc9f2e0702d09f4e0702c49f6e0702b89f8e0702b09f8e0702a49fae0702989fae0702909fae0702889f8e0702809f8e0702789f8e0702709f6e0702689f4e0702609f2e07025c9f2e0702549eee0702509ece0702489eae0702449e6e07023c9e4e0702389e0e0702349dce0702309d8e07022c9d2e0702289cee0702249c8e0702209c08816da1c5a886164a1458485172381c0de5e210de4e07035d708437db81c0d35b210e06e0703397084385381c0c75f2854284488b81c0c964ac9649b4da0d62ee07032592b25926d368358e381c0b25926d368f47a0d644e0702c5629a4d2391c82593b81c0b158a69348e472211082695b81c0b25920ce60e0702c9648339a381c0b259210e70e0702cd668539db81c0b359a18e7ee07021ca86e070224a8ce070228a92e070230a98e070238a9ee070240aa4e070248aa8e070250aaee070258ab2e070260ab6e070268abae070274abee07027cac2e070288ac4e070294ac6e0702a0ac8e0702acacae0702b8acce0702c0acee0702ccacee0702d8ad0e0702e8ad0e0702f4ad0e070300ad0e07030cad0e070318acee070328acee070334acce070340acae070350acae070360ac6e070370ac4e11b0b9c6bef01aebe06b7001ac41dcce070358eab0d75381c0d13a944ddae070334e9d1977b81c0ca3a4c7de2e070320e872679b81c0c637ab81c0c527b381c0c427c381c0c327cb81c0c327d381c0c227db81c0c227e381c0c227eb81c0c227f381c0c227fb81c0c1280381c0c1280b81c0c0280b81c0bf281381c0bf281381c0be281b81c0bd281b81c0bd281b81c0bd281b81c0bd281b81c0bd281b81c0be281b81c0be281b81c0bf281b81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨192,200,288,320,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27787 :=
  Segment.checked (readColumns 256 0x1fee0703009fce0703049f8e0703089f8e07030c9f6e07030c9f4e0703109f4e0703149f4e0703192e8037d381c0c6501e4df4e07031d4c7437cb81c0c8561c0df2e070325606c37c381c0cb5a9a4deee070335726637ab81c0cf5ea412063479b81c0d260184de2e070355865f376b81c0d863249245d474381c0db6416cd9a5916a95c5be56172b81c055274b81c054276b81c053278b81c05227a381c05227c381c05127db81c05127f381c051280b81c051282b81c051284381c051285b81c052286b81c052288381c053289b81c05428b381c05528cb81c05628db81c05728f381c059290b81c05a291b81c05c293381c05e294381c060295b81c062296b81c064297b81c067298b81c06a299381c06d29a381c07029b381c07329c381c07629d381c07929eb81c07d29fc3e1ee070200e831088381c0843a144622e070220e891289381c08c3a2c4a24e070240e8d3f9fce6732c9644e26e070255a8f3a9d4b65b1389b81c09a5a3cb65b1389b81c09f4a44ba5d148a3e9f4e0702916912e97452290783be9f4e0702a9a912994c29f6e0702c12910e7b381c0b73a4439e2e0702f8e910d76b81c0c63a4429d0e070340e91051a43fc68ef71a3bb468ce61a338468ae070374a88e070368a86e070360a84e070354a82e07034ca80e070344a7ee07033ca7ce070334a7ae070330a76e070328a74e070324a70e07031ca6ee070318a6ae070314a68e070310a64e07030ca60e07030ca5ce070308a58e070308a54e070304a50e070304a4ce070304a46e070304a40e070308a3ce070308a36e07030ca30e07030ca2ae070310a26e070314a20e070318a1ae07031ca14e070324a0ee070328a08e070330a02e0703349fce07033c9f6e0703449f0e07034c9eae0703549e4e07035c9dce0703649d6e07036c9d0e0703789c8e01000000000000000000000006f32c5c6e0703149cce0703009d0e0702f09d4e0702e09d8e0702d49dae0702c89dce0702bc9dee0702b49dee0702a89e0e0702a09e0e0702989e0e0702909e0e0702849dee07027c9dee0702789dce0702709dae0702689d8e0702609d6e07025c9d2e0702589cee0702509cce07024c9c6e0702489c09116f2405b28f168a3858e8d1602305768b177b81c0d85b22cdf2e070351668a380b81c0d059a28e10e07032970a150a2521ce07032994bf5fad1689e4f221a28e07032994b45a2793c8858d381c0b45a2793c9349a1d63ee0702cd6686392381c0b359a14e52e0702c96484397381c0b259210e66e0702c9648439bb81c0b259210e76e0702cd668539fb81c0862a1b81c0872a3381c0882a5381c08a2a6b81c08b2a8381c08d2a9b81c08f2aab81c0912ac381c0932ad381c0952aeb81c0972afb81c0992b0b81c09b2b1381c09e2b2381c0a12b2b81c0a32b3b81c0a62b4381c0a92b4b81c0ac2b5381c0af2b5381c0b22b5b81c0b52b5b81c0b82b6381c0bb2b6381c0bf2b6381c0c22b6381c0c52b6381c0c92b5b81c0cc2b5b81c0d02b5381c0d42b4b81c0d82b4381c0dc2b3b846ccea1b2bcc6c6fb1b0c09cce070358ebf0775381c0d03ae42ddae07032ceb50e78381c0c73abcd2691179381c0c44a9cd269157ab81c0c14a84d269197bb81c0bf4a64d2691d7cb81c0bd4a348df6e0702f0e7f2b7e381c0bb37eb81c0ba27f381c0b927fb81c0b9280381c0b9280381c0b9280b81c0ba280b81c0ba281381c0bb281381c0bb281b81c0bc281b81c0bc281b81c0bd281b81c0bd281b81c0bd281b81c0bd281b81c0bd281b81c0bd281381c0be281381c0bf280b81c0bf280381c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨200,208,288,320,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27748 :=
  Segment.checked (readColumns 256 0x80381c0c027fb81c0c127f381c0c127e381c0c227db81c0c327db81c0c427d381c0c527cb81c0c627cb81c0c727cb81c0c84d1f8df2e070325447737c381c0ca541ccdf0e07032d5a6f37bb81c0cd5923d1e7d3e9ad5ece0703396c8f479a11e8e0703417466379381c0d35ea412063478381c0d6602452261476381c0d961978dcce0703718e5c3669685ac5916f9605cae0701589d2e0701549dae0701509e0e0701509e8e07014c9eee07014c9f4e0701489fce070148a02e070148a08e070148a0ee070148a14e07014ca1ae07014ca20e070150a24e070154a2ae070158a30e07015ca36e070160a3ae070168a40e07016ca46e070174a4ae07017ca50e070184a54e07018ca58e070194a5ce0701a0a60e0701aca64e0701b8a68e0701c4a6ce0701d0a70e0701dca74e0701e8a78e0701f8a7d0f87b81c0813a044220e070214e851188b81c0893a1c4622e070234e891289381c0913a2c4a24e070258e8d399ccb2591389b81c09b5a3cb65b1389b81c0a04a3cb65b1389be5f2e07029568f2d96c4e2706833e5f2e0702ada8f2894429f4e0702c92910d7ab81c0b83a4439e0e070300e910c76381c0c83a4421cee070348e91031a43f468ef51a3bac68ce41a2b8068ae070370a88e070364a86e07035ca84e070350a82e070348a80e070340a7ee070338a7ce070330a78e070328a76e070324a74e07031ca70e070318a6ee070314a6ae070310a68e07030ca64e070308a60e070304a5ce070304a58e070300a54e070300a50e0702fca4ce0702fca46e070300a40e070300a3ce070300a36e070304a30e070304a2ce070308a26e07030ca20e070310a1ae070314a14e070318a0ee070320a08e070324a02e07032c9fce0703309f6e0703389f0e0703409eae0703489e4e0703509dee0703589d8e0703609d2e07036c9cae0703789c4e01000000000000000000000006e3285c0c3172381c0bf273b81c0ba274381c0b7275381c0b4275b81c0b1276381c0ae276b81c0ac276b81c0a9276b81c0a7276b81c0a5276b81c0a2276b81c0a0276b81c09e276381c09d275b81c09b275381c099274b81c098273b81c096273381c095272381c094271381c09326fa485b69016b23c59c8e16223457c8c172381c0de5ca30de2e07035d688b37d381c0d35922ce04e07033d648b384b81c0c95b281408a487b81c0cb65b0180be5f2ed76b55aa7d3e8988ab81c0ca652d1689e4f221636e0702d1689e4f24d2687590381c0b359a18e4ae0702cd6685395381c0b259210e5ee0702c96484399b81c0b259210e70e0702c9648439e381c0b359a14e80e070218a88e07021ca90e070220a96e070228a9ce07022caa2e070234aa8e07023caace070240ab2e070248ab6e070250abce070258ac0e070264ac4e07026cac6e070278acae070280acce07028cad0e070298ad2e0702a4ad4e0702acad6e0702b8ad8e0702c4ad8e0702d4adae0702e0adae0702ecadae0702f8adae070304adae070314adae070320adae070330ad8e07033cad8e07034cad6e07035cad4e070370ad2e11b43a86ccf41b2bec6c70173b81c0d53b0c15d4e070338ebd0977381c0ca3ae4ce670b78b81c0c64accce670e7a381c0c34ab4d269127b381c0c04a9cd269157c381c0be4a7c65f6e0702f0e971e7e381c0bb3a3491fce0702e4e7b2d7fb81c0b9380381c0b8280b81c0b8280b81c0b8281381c0b8281381c0b8281381c0b9281381c0b9281b81c0ba281b81c0bb281b81c0bb281b81c0bc282381c0bc282381c0bd281b81c0bd281b81c0bd281b81c0bd281381c0be280b81c0be280b81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨192,200,256,288,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26048 :=
  Segment.checked (readColumns 256 0x83381c0b6282b81c0b6282b81c0b6282b81c0b6451fce0ae0702d92c74382b81c0b64f1b8e0ae0702d94a69382b81c0b555a211065482381c0c160ac562a150985606e07030180b05827d3e5e581381c0bf5fa793c5b480b81c0bf5fa753a59480381c0be5f2b55a9b4d9595fce07033d9ec6632f57a9a4d1519f6e07031d82bb5dad168a653229145277c381c0cd61940deae0703498a8a451391e0e0703598c89449311d4e07036d924b3669245ac4817011c5cce0701189d6e0701189dee0701149e6e0701149ece0701109f4e0701109fae070110a02e070110a08e070114a0ee070114a14e070118a1ae070118a20e07011ca26e070120a2ce070124a30e07012ca36e070130a3ae070138a3ee07013ca44e070144a48e07014ca4ce070154a50e07015ca54e070168a56e070170a58e07017ca5ae070188a5ee070194a60e0701a0a62e0701b0a64e0701bca66e0701cca68e0701dca6b0a85381c07b39b42e16e0701fce6b0a85381c08439a42a14e070224e671e8f44e270984b81c08d597c721ee07024ce12e070260a08e0702749fee07028c9f6e0702a49f0e0702bc9e8e0702d89e2e0702f4a672477381c0c639b475d2e07033ce6f1519c43c66f0919bc0866cfa19b3d066aef19a3b0666e9199398662e419838865ee1197380658e070378a56e070378a54e070374a50e070370a4ce070370a4ae07036ca46e07036ca42e07036ca3ee07036ca3ae07036ca36e07036ca32e070370a2ee070370a28e070374a22e070378a1ce0185b80610e118238c602e517eb9c5f2ea100000000000000000000000000000703505c8e07033c9cce07032c9d0e0703209d4e0703109d8e0703049dae0702f89dce0702ec9dee0702e49e0e0702d89e2e0702cc9e4e0702c09e4e0702b89e6e0702ac9e6e0702a49e4e07029c9e4e0702989e4e0702909e2e0702889e2e0702809e0e07027c9dee0702749dce0702709dae0702689d8e0702649d6e0702609d2e07025c9cee0702589cce0702549c8e0702509c09416fa4c5b69316ba485a29216424857e9115c24456491178b81c0d755a48df6e07034d4c93382381c0cf51a54e16e07032d4495389381c0c751a50e30e070305509338f381c0b95cadd6eb45a2bd5ea552a45e48e0702e572a552a6d3691594b81c0b85c291489a4d24165ce0702e170a45226934954aa49248f799381c0b85c23ce6ee0702dd6e8e39db81c0b75ba38e7ee0702e1708f3a1b81c0b85c240e8ce070244a94e070248a9ae07024caa0e070254aa6e070258aace070260ab2e070268ab6e07026cabce070274ac0e07027cac4e070288ac8e070290acae07029cacee0702a4ad0e0702b0ad2e0702bcad4e0702c8ad6e0702d4ad8e0702e0ad8e0702ecadae0702f8adae070304adae070310adae07031cadae070328ad8e070338ad8e070344ad6e070354ad4e070364ad2e070374ad0e11b3b9c6caed1b1bd86c2fd1afc146b90d73381c0d63acc55d4e070340eab1c77381c0cc3a848de0e070324e952b79b81c0c737ab81c0c527bb81c0c327cb81c0c227d381c0c127e381c0c027f381c0c027fb81c0bf280381c0bf280b81c0be281381c0bd281b81c0cf67af4e08e0703399cbc382b81c0bb283381c0ba283b81c0b9283b81c0b8284381c0b8284381c0b7284381c0b7284b81c0b7284b81c0b8284b81c0b8284b81c0b9284b81c0ba284b81c0ba284b81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨200,208,256,288,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 29111 :=
  Segment.checked (readColumns 256 0x212e0702c4a12e0702c4a12e0702c11e7f384381c0b04d1dce10e0702b94472384381c0c46229d4e6d484381c0c361a954a69483b81c0c26128d4666483b81c0c160a894463483381c0c0602814060482b81c0c06027d3e5d482381c0bf5fa753a5a481b81c0be5f2713858480b81c0be5f26d365647fb81c0bd5ea69345447e381c0cf67af57a994c9495f2e0703399cca653158abc5e261305077ab81c0d16422d164e478381c0d664a2d164d474b81c0db6592cda04a16c9245c4e0701209cee07011c9d8e07011c9e0e0701189e6e0701189eee0701149f6e0701149fce070114a04e070114a0ae070118a10e070118a16e07011ca1ce07011ca22e070120a28e070124a2ee070128a34e07012ca3ae070134a3ee070138a44e070140a4ae070148a4ee070150a54e070158a58e070160a5ce070168a60e070174a64e07017ca66e070188a6ae070194a6ee0701a0a70e0701aca74e0701bca78e0701c8a7b0e87381c07639f43e1ee0701e8e7f0f87b81c07e3a04ea75349a4a2511088381c0836a04ea75349a4a2511088381c0876a04d269289444220e070231681349a4a2511088381c0915a0ca2511088381c0964a0ca2511088381c09c4a0ca25110883e1f0e0702856831480b81c0a73a0c59f8e0702b8e85167bb81c0b53a1451e6e0702f0e851077381c0c53a142dd2e070340e85051a13fc682f91a0bc8680ed19fba467ce619eb8c678e019db80674e070374a70e07036ca6ee070368a6ce070364a68e07035ca64e07035ca62e070358a5ee070354a5ae070350a56e070350a52e070350a50e070350a4ae07034ca46e070350a42e070350a3ee070350a38e070354a32e070354a2ce070358a26e07035ca20e070360a1ae070368a14e07036ca0ee070374a06e070378a00e017e3885f0e5179ba04000000000000000000000001bad8171b81c0d1273381c0cd274b81c0c9275b81c0c6276b81c0c3277b81c0c0278381c0bc279381c0b9279b81c0b627a381c0b327ab81c0b127b381c0ae27b381c0ab27bb81c0a827bb81c0a627bb81c0a427bb81c0a127b381c09f27b381c09d27b381c09b27ab81c09a27a381c098279b81c096279381c094278b81c093278381c091277b81c090276b81c08f275b81c08e274b81c08c273b81c08b272b81c08a271381c08a26fa245b88816ba1c5a287164a1858485172b81c0dd5e214deae0703556e8537fb81c0d05a218e0ee0703316686387b81c0c65a218e2ae07032994b359a19236e0702cd669d4ea19242e0702cd669d4ea1924ee0702cd669c4e215258e0702cd669d4ea492486598381c0b359a753a924921966ae07021ca72e070220a7ae070220a82e070224a8ae070228a90e070230a98e070234a9ee07023caa4e070244aaae070248aaee070250ab4e070258abae070260abee070268ac2e070270ac6e070278acae070284acee070290ad0e070298ad2e0702a4ad6e0702b0ad8e0702bcad8e0702c8adae0702d4adce0702e0adce0702ecadee0702f8adee070304adee070310adee070320adce07032cadce07033cadae070348adae070358ad8e070368ad6e070378ad4e31b43a46cef01b2bdc6c6ff1b0c19d0e07034cebf0c76381c0cd3ae449e0e070324eb31779b81c0c63aac71eae07030cea3217c381c0c13a649df4e070300e8b2f7e381c0be37f381c0bd280381c0bc281381c0bb281b81c0bb282b81c0ba283381c0ba283b81c0b9284381c0b8284b81c0cc662e0e14e07033198b7385b81c0b6286381c0b5286b81c0b3286b81c0b2287381c0b2287381c0b1287b81c0b1287b81c0b2287b81c0b3287b81c0b4287b81c0b5287b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨200,208,256,288,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 28308 :=
  Segment.checked (readColumns 256 0x86381c0af285b81c0af285381c0af459f0e14e0702bd2a74385381c0af4e1b8e12e0702b9466a384b81c0c2612cd66a351999610e07030582b158a854262583b81c0c060281405f483b81c0bf5fa793c5c483381c0bf5fa753a59482b81c0be5f2b55a9c4e15d606e0702f97c9b4d955202e0702f57a994c9d8ec5257fb81c0ce672f178984c1d0e85067eb81c0c56230582bd5ead96ca753a25124e87cb81c0cc61934deae0703458a884412d1e0e0703598c49374b81c0db64920d9e4616c1145c044173381c044275381c043277b81c042279381c04227b381c04227d381c04227eb81c042280b81c042282381c042283b81c043285381c043286b81c044288381c045289b81c04628b381c04728cb81c04828db81c04928f381c04b290381c04d291b81c04e292b81c050293b81c052294b81c055295b81c057296b81c05a297381c05c298381c05f298b81c062299b81c06529a381c06929b381c06c29c381c07029cc3218e0701cce750d86b81c07839d4361ae0701f0e75349a4ba5d2391c361ae070201a752e9748e470d86b81c08559d4ba5d2391c361ae0702296752391c361ae07023d2752391c361ae0702512751d85381c09a39d48208e070280e77217fb81c0a639dc81f6e0702b0e791e7bb81c0b339ec6de6e0702ece7b1677b81c0c439f445d2e07033ce7f0a19f41067cfe19ebe067af319e3bc676eb19d3a0672e619c39066ee219ab84668e0199b81c0de298b81c0dd298381c0dc297381c0db296b81c0da295b81c0da294b81c0d9293b81c0d9292b81c0d9291b81c0d9290b81c0d928fb81c0d928eb81c0d928d381c0da28bb81c0da28ab81c0db289381c0dc287b81c0dd286381c0de28438060ae118138c5fce517d39c5ecea100000000000000000000000000006fb445c4e0703309cae0703209cee0703109d2e0703049d4e0702f89d8e0702ec9dae0702e09dce0702d49dee0702c89e0e0702bc9e0e0702b09e0e0702a89e0e0702a09e0e0702989e0e0702909e0e0702889dee0702809dee0702789dce0702709dce0702689dae0702649d8e07025c9d4e0702589d2e0702509d0e07024c9cce0702489c8e0702449c4e0702409c08f16ea385b48d16b2345a28c165a2c5888b15ea285cae0703756e8a37b381c0d55922ce00e0703415c8b384381c0cc55a30e20e07031d548c38bb81c0c255a30e3ae0702d96ca150a31246e0702d96ca150a31250e0702d96ca150a2d25ce0702d96ca150a5d2e8c599381c0b65b28542974ba3166ee0702d96ca150a5d2e9249231a76e0702dd6e8d39fb81c08d2a1b81c08d2a3b81c08e2a5b81c08f2a7381c0912a8b81c0922aa381c0942abb81c0952ad381c0972aeb81c0992afb81c09a2b1381c09c2b2381c09e2b3381c0a12b4381c0a32b5381c0a62b5b81c0a82b6381c0ab2b7381c0ae2b7b81c0b12b8381c0b42b8381c0b72b8b81c0ba2b8b81c0bd2b9381c0c02b9381c0c32b9381c0c62b9381c0c92b9381c0cd2b8b81c0d02b8b81c0d42b8381c0d82b7b81c0dc2b73806dae51b63ac6d4f21b4be46cf011b2421d0e07034cec50f76b81c0cd3afc55e0e070320eb91a79b81c0c53ac47dece070308ea9257cb81c0c03a7cb1f6e0702f8e8f347f381c0bd380381c0bc281381c0bb281b81c0ba282b81c0b9283381c0b8284381c0b7284b81c0b7285381c0b6286381c0cb65ad4e1ae07032994b4387381c0ca652fd7eb3487b81c0b2287b81c0b1288381c0b0288b81c0af288b81c0ae288b81c0ae289381c0af288b81c0b0288b81c0b1288b81c0b3288b81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨192,200,288,320,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 28983 :=
  Segment.checked (readColumns 256 0x210e0702d8a0ce0702dca08e0702e0a06e0702e4a04e0702ed1681380b81c0bc4b1dce00e0702f5387237fb81c0be511b8dfee0702fd4e6a37f381c0c15599cdfae0703095e6437e381c0c459984df6e0703196e5e37d381c0c95d170df0e0703317a8b459651ece07033d7e8b4595d1e6e070349848c461551dee0703598853374b81c0da63948d9a5016a93c5bc4d172381c04c274381c04c276381c04b278381c04a279b81c04a27bb81c04927d381c04927eb81c049280b81c049282381c049283b81c04a285381c04a286b81c04b288381c04c289381c04d28ab81c04e28c381c04f28db81c05028eb81c052290381c053291b81c055292b81c057294381c059295381c05b296381c05e297381c060298381c063299381c06629a381c06929ab81c06c29bb81c06f29d381c07329e43a1ce0701d8e7b0e87381c07a39fc3e1ee0701f8e811088381c0823a0c4220e070218e87369b4aa551188b81c08a5a24ae571289381c08f4a2cae571289381c0944a34b2591389b81c0994a34b2591389b81c09f4a3c4e2706833e5f2e07029568f117f381c0ab3a4449f2e0702c8e91107a381c0ba3a4439e0e070308e930a75381c0cd3a4c10692fe1a43dc690f01a3ba868ee51a338868ae01a2b81c0dc2a2381c0da2a1b81c0d72a1381c0d52a0b81c0d329fb81c0d229f381c0d029eb81c0cf29db81c0cd29d381c0cc29c381c0cb29bb81c0ca29ab81c0c9299b81c0c8299381c0c7298381c0c7297381c0c6296381c0c6295381c0c5293b81c0c5292b81c0c6291381c0c628fb81c0c628eb81c0c728d381c0c728bb81c0c828a381c0c9288b81c0ca287381c0cb285b81c0cc284381c0cd282b81c0ce281381c0d027fb81c0d127e381c0d327cb81c0d427b381c0d6279b81c0d8278381c0da276b81c0db274b81c0de272b805c0de10000000000000000000000006bb285bac31702f85c6e0702e89c8e0702d89cce0702cc9cee0702c09d0e0702b49d0e0702ac9d2e0702a09d2e0702989d2e07028c9d2e0702849d0e07027c9d0e0702749cee07026c9cce0702689cae0702609c8e07025c9c4e0702549c09416f24c5b89116c2405a88f16723858e8d160a305768c179381c0d75aa30dfae070349628c382b81c0cd57a30e18e0703215e8c389b81c0c15aa85428c48cb81c0b65b285428b48fb81c0b55aa81408a492381c0b55aa81408a495381c0b55aa7d3e944a22565ee0702d56a89399b81c08829c381c08829e381c0882a0b81c0882a2b81c0892a4381c08a2a6381c08b2a7b81c08d2a9381c08e2aab81c0902ac381c0912adb81c0932aeb81c0952b0381c0962b1381c0982b2381c09b2b3381c09d2b4381c0a02b5381c0a22b5b81c0a52b6b81c0a82b7381c0ab2b7b81c0ad2b8381c0b02b8381c0b32b8b81c0b72b9381c0ba2b9381c0bd2b9381c0c02b9381c0c32b9381c0c72b9381c0ca2b9381c0ce2b8b81c0d22b8b81c0d52b8381c0da2b7b81c0de2b738c6daea1b63cc6d4fa1b4c05cee070350ecf0776381c0cd3b242de0e07031cec50f79b81c0c33b0449eee0702fcebb157cb81c0bd3ad4e673187e381c0ba4ab4e6731c7fb81c0b84a9ce6731f80b81c0b64a74e6732481b81c0b54a4ca60ae0702d0e833283381c0b3383b81c0b2284b81c0b2285381c0b1285b81c0b1285b81c0b1286381c0b1286b81c0b1287381c0b1287381c0b1287b81c0b1287b81c0b2287b81c0b2287b81c0c964af57ab1487381c0b1287381c0b2286b81c0b3286381c0b4285b81c0b5285381c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨192,200,288,320,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 28193 :=
  Segment.checked (readColumns 256 0x214e0702d0a10e0702d4a0ee0702d8a0ae0702dca08e0702e5127c381b81c0ba499cce04e0702ed326e380b81c0bd4f1a8e00e0702f9466637fb81c0c05418cdfce070309586037eb81c0c458174df8e070319665a37d381c0c95b160df0e0703317287439551ece07033d78884414d1e6e0703497e88441451dee070359844f375381c0da63138d984c16a12c5b84a171381c049273b81c048275b81c047277b81c046279381c04627b381c04627cb81c04527e381c045280381c045281b81c046283381c046284b81c047286381c047287381c048288b81c04928a381c04a28b381c04b28cb81c04d28db81c04e28f381c050290381c052291b81c054292b81c056293b81c058294b81c05b295b81c05d296381c060297381c063297b81c066298b81c069299b81c06d29ab81c07029bc2e16e0701d0e710c86381c07839cc3218e0701ece750d86b81c08039e4c2612592c3a1ce07021167b3198c964b0e87381c08859fc9e4f0f87b81c08d4a04a2511088381c0924a0ca2511088381c0974a146210e070274e851a81381c0a33a1c69fae0702a8e89197cb81c0b13a2459e8e0702e0e8b1378381c0c13a2c39d6e070330e8d081a340868afb1a2bd468aef1a23a8688e61a1b8c684e11a0b81c0de2a0381c0dc29fb81c0da29f381c0d829eb81c0d629e381c0d529db81c0d329d381c0d229c381c0d129bb81c0cf29ab81c0ce29a381c0cd299381c0cc298381c0cc297b81c0cb296b81c0cb295b81c0ca294b81c0ca293381c0ca292381c0ca290b81c0ca28fb81c0ca28e381c0cb28cb81c0cb28bb81c0cc28a381c0cc288b81c0cd287381c0ce285b81c0cf284381c0d0283381c0d1281b81c0d2280381c0d327eb81c0d527d381c0d627bb81c0d727a381c0d9278381c0da276b81c0dc275381c0de272b805c0de1000000000000000000000000000693205aec116d2f05bab816f2d45beb21702bc5c0ac1702a85c0a71702945c0a31702845c09f16fa785ba9c16e26c5b49916c2605aa9716925859a95163a505829315da4c56a92179b81c0d65724cdfae0703455295383381c0cd52a58e1ae070325449738a381c0c551258e34e0702fd4c95390381c0ba5d29d4e93493381c0b95ca994c9c4e249656e0702e170a4522693490598381c0b85c291489a4d23d66ae0702dd6e8e39d381c08d29fb81c08c2a1b81c08c2a3b81c08c2a5b81c08d2a7381c08e2a9381c0902aab81c0912ac381c0922adb81c0942af381c0952b0381c0972b1b81c0992b2b81c09b2b3b81c09d2b4b81c09f2b5b81c0a22b6b81c0a42b7381c0a72b7b81c0a92b8b81c0ac2b9381c0af2b9b81c0b22b9b81c0b52ba381c0b82bab81c0bb2bab81c0be2bab81c0c22bab81c0c52bab81c0c82bab81c0cc2bab81c0d02ba381c0d32ba381c0d72b9b81c0db2b93806e2e61b83b46def41b6bf06d70473b81c0d43b4c29d8e070330ecf0e78381c0c73b2c4de8e070308ec5167bb81c0bf3afc69f4e0702f0eb91e7eb81c0b93acc89fee0702dceab2681381c0b53a84ae08e0702d0e933283381c0b2383b81c0b1284b81c0b1285381c0b0286381c0b0286b81c0af287381c0af287b81c0af287b81c0af288381c0af288b81c0af288b81c0af288b81c0af288b81c0af289381c0af288b81c0af288381c0af288381c0b0287b81c0b1287381c0b3286b81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨200,208,288,320,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 28929 :=
  Segment.checked (readColumns 256 0x212e0702d8a10e0702dca0ce0702e0a08e0702e4a06e0702e8a04e0702eca02e0702f11c7e380381c0be4b9d8dfee0702fd3a7137f381c0c1511b4dfae0703094e6937e381c0c455998df6e0703195e6337d381c0c859a29146047cb81c0cb5b978deee070335748b4596d1eae0703417a8b459651e4e07034d7e57377381c0d761154dd0e07036d8e533671485ac5016f13c5c6e0701389d0e0701349d8e0701309dee0701309e6e07012c9ece07012c9f4e0701289fae070128a00e070128a06e07012ca0ce07012ca12e07012ca18e070130a1ee070134a24e070138a28e07013ca2ee070140a34e070144a3ae07014ca3ee070150a44e070158a4ae070160a4ee070168a54e070170a56e07017ca5ae070184a5ee070190a62e07019ca66e0701a8a6ae0701b4a6ee0701c0a72e0701d0a770d86b81c07739ec3a1ce0701ece7d0f87b81c07f39fc3e1ee07020ce811088381c0873a14d66b2994c4622e07022d6872a9544622e0702412892b95c4a24e07025528b2b95c4a24e07026928d2c9644e26e07028128d1389c321906833e5f2e070299a8f117eb81c0ac3a3c45f0e0702cce8f0f79b81c0bb3a4435dce070310e910874b81c0cf3a440c690fc1a43d468eee1a3ba068ce41a338068ae070378a88e07036ca86e070364a84e070358a82e070350a80e070348a7ee070344a7ce07033ca7ae070334a76e070330a74e07032ca70e070324a6ee070320a6ae07031ca66e070318a62e070318a60e070314a5ce070314a58e070310a52e070310a4ee070310a48e070310a44e070310a3ee070310a38e070314a34e070314a2ee070318a28e07031ca22e070320a1ce070324a16e070328a10e07032ca0ae070330a04e0703349fee07033c9f8e0703409f2e0703489ece0703509e6e0703549e0e07035c9dae0703649d4e07036c9cce017138040000000000000000000000001aac816db045bcbc1702e05c4e0702d49c8e0702c89cae0702bc9cce0702b09cce0702a49cce07029c9cee0702909cee0702889cce0702809cce0702789cae0702709c8e0702689c6e0702649c4e07025c9c09616fa505b89316d2485ac911692405988f162a3857e8d172b81c0dd5ca30deae070355668d37f381c0d157a34e0ce0703315a8d386b81c0c857234e28e070305648c38d381c0b65b285428c490381c0b65b285428b492b81c0b55aa8140954aa29656e0702d56a9f4fa512889598381c0b55aa24e68e070220a72e070220a7ae070220a84e070220a8ce070224a92e070228a9ae07022caa0e070230aa6e070238aace07023cab2e070244ab8e070248abee070250ac2e070258ac6e070260acce070268acee070274ad2e07027cad6e070288ad8e070290adce07029cadee0702a8ae0e0702b4ae2e0702c0ae4e0702ccae4e0702d8ae6e0702e4ae6e0702f0ae8e070300ae8e07030cae8e070318ae8e070328ae6e070334ae6e070344ae4e070354ae4e070364ae2e070378ae0e31b7bac6dcf31b63ec6d50174381c0d23b4419dae07032cecd0a78b81c0c63b2435e8e070308ec50f7bb81c0be3afce271127db81c0bc4ae4e271147eb81c0b94acce2711880381c0b74ab4e2711b81381c0b54a947e08e0702d0e9d2483381c0b33a4ca610e0702c8e833284b81c0b1385381c0b0285b81c0b0286381c0b0286381c0b0286b81c0b0286b81c0b0287381c0b0287b81c0b1287b81c0b1287b81c0b1287b81c0b1287b81c0b1287381c0b1286b81c0b2286b81c0b3286381c0b4285b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨200,208,288,320,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 28085 :=
  Segment.checked (readColumns 256 0x86381c0b3285381c0b4284381c0b5283b81c0b7282b81c0b8282381c0b9281381c0bb461e4e02e0702f12872380381c0be4d1b4dfee0702fd3e6937f381c0c152194dfae07030d506237e381c0c55617cdf6e0703216086431711f4e070329665a37c381c0cd5b21d0e5747ab81c0d05c954de4e07034d7853377381c0d760144dd0e07036d8a4f3661385a84c16e12c5c4e0701289cee0701249d6e0701209dce0701209e4e07011c9eae07011c9f2e07011c9f8e07011c9fee07011ca04e07011ca0ae07011ca10e070120a16e070120a1ae070124a20e070128a26e07012ca2ae070130a30e070138a36e07013ca3ae070144a40e07014ca44e070154a48e07015ca4ee070164a50e070170a54e070178a56e070184a5ae070190a5ce07019ca60e0701a8a64e0701b8a68e0701c4a6d0b85b81c07539bc2e16e0701e4e710c86381c07d39cc3218e070204e772f97c92490d86b81c08559e4c2612592c3a1ce07022567d269343e1ee07023927f2793c3e1ee07024d283289444220e0702612831883381c09e3a146a02e070290e85197e381c0ab3a1c61f0e0702c8e89157a381c0ba3a2449dee07030ce8b0d74b81c0cf3a2c1c68b011a2be868af31a23b4688e91a1b94684e21a1380682e070374a80e07036ca7ee070364a7ce07035ca7ae070354a78e07034ca76e070348a72e070344a70e07033ca6ce070338a6ae070334a66e070330a64e07032ca60e070328a5ce070328a58e070324a56e070324a50e070320a4ce070320a46e070320a42e070320a3ce070324a38e070324a32e070324a2ce070328a28e070328a22e07032ca1ce070330a16e070334a10e070338a0ae07033ca06e070340a00e0703449fae0703489f4e0703509eee0703549e8e07035c9e2e0703609dae0703689d4e0703709cce0171380400000000000000000000000000019aca16ab005b0bb16d2dc5b8b416eac45bcae16f2ac5bea816fa985bea416f2885baa016e2785b69d16d26c5b09a16b2645a698167a5c59496162a5457c9415ca4c5cae070375649337ab81c0d555a54dfee0703414a96383b81c0cc50264e1ee070320a2ae070310a38e0702f94298390b81c0bb5daa15095493b81c0ba5d29d4e9d4ea4d658e0702e572a552a6d3691598b81c0b85c291489a4d23d66ce0702dd6e8e39db81c0b75ba34e7ee070230a88e070230a90e070230a98e070234a9ee070238aa6e07023caace070244ab2e070248ab8e07024cabee070254ac2e07025cac8e070260acce070268ad0e070270ad4e07027cad8e070284adce070290adee070298ae2e0702a4ae4e0702b0ae6e0702bcae8e0702c8aeae0702d4aeae0702e0aece0702ecaece0702f8aeee070304aeee070310aeee070320aeee07032caece07033caece07034caeae07035caeae07036cae8e01b9b946e4ed1b8bd46defd1b6c11d2e070348ed70976b81c0cb3b4c35e2e070314ecf117ab81c0c13b2451f0e0702f8ec5177db81c0bb3afc69fce0702e0eb93d9ec7a00e0702d92b13c9e48606e0702d12a93d9ec9a0ae0702cd29f2b83b81c0b13a4cc612e0702c0e14e0702c0a16e0702bca18e0702bca1ae0702b8a1ce0702b8a1ee0702b8a20e0702b8a22e0702b8a22e0702b8a24e0702b8a24e0702b8a24e0702b8a24e07031d8eae388b81c0af288381c0af287b81c0b0287381c0b1287381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨192,200,320,352,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27404 :=
  Segment.checked (readColumns 256 0x80381c0c127fb81c0c227f381c0c327e381c0c427db81c0c527d381c0c627c381c0c727bb81c0c827ab81c0ca27a381c0cb279b81c0cc279381c0ce4b214de2e07033d408e471f11e0e0703454e77377b81c0d2569c8ddce070351646e376381c0d65b9acdd4e0703657868373381c0dc61198d90631681845b25f1701785c8e0701709d0e07016c9d8e0701689dee0701649e4e0701649eae0701609f0e0701609f6e07015c9fce07015ca02e07015ca08e07015ca0ee070160a12e070160a18e070164a1ee070168a22e070168a28e070170a2ee070174a32e070178a38e070180a3ee070184a44e07018ca48e070194a4ce07019ca50e0701a8a54e0701b4a58e0701bca5ce0701c8a60e0701d4a64e0701e0a6ae0701f0a6ee0701fca750d86b81c08339e43a1ce070218e7d0f87b81c08a3a044220e070238e831088381c0923a144622e07025ce871188b81c09b3a2cae571289381c0a04a34b2591389be5f2e07029568f2d96c4e2706833e5f2e0702a9a912894425f8e0702c12930d7b381c0b73a5435e2e0702f8e970b76b81c0c63a5c21d0e070340e99031a63f4696f51a5ba8696e31a5381c0de2a5381c0db2a4b81c0d82a4b81c0d52a4381c0d22a3b81c0cf2a3381c0cd2a2b81c0ca2a2381c0c82a1b81c0c62a1381c0c42a0b81c0c22a0381c0c129f381c0bf29eb81c0be29e381c0bc29d381c0bb29c381c0ba29bb81c0b929ab81c0b8299b81c0b7298b81c0b6297b81c0b5296381c0b5295381c0b5293b81c0b5292b81c0b5291381c0b528fb81c0b528e381c0b528d381c0b628bb81c0b628a381c0b7288b81c0b8287381c0b9285b81c0ba283b81c0bb282381c0bc280b81c0be27f381c0bf27d381c0c127bb81c0c327a381c0c4278381c0d46a31cdd8e070355aaca373b81c0d86c340c0000000000000000000000000000000001aac216caf05b8b716ead05bcb016fab85beab16faa45bca716ea945b8a316d2885b0a016a27c59c9d16327057c9a15c26456698177b81c0d856264df0e070355509937fb81c0d153a60e0ce0703355496386381c0c75928d4694489381c0cd66b0d86be5f2f178b95ca954a9188c381c0b85c291489a4d23d63ae0702dd6e8d391381c0b65b22ce4ee0702d56a8a396381c0b55aa24e62e0702d1688839ab81c0b45a220e74e0702d1688839f381c0882a1381c0892a3381c08a2a4b81c08b2a6b81c08c2a8381c08d2a9b81c08e2ab381c0902acb81c0912ae381c0932af381c0942b0381c0962b1381c0992b2381c09b2b3381c09d2b3b81c0a02b4b81c0a32b5381c0a52b5b81c0a82b6b81c0ab2b6b81c0ae2b7381c0b12b7b81c0b42b7b81c0b72b8381c0bb2b8381c0be2b8381c0c12b8381c0c52b8381c0c92b8381c0cc2b8381c0d02b7b81c0d42b7381c0d92b7381c0de2b6b946d8f01b53e06d2fd73381c0d53b3c05d4e070338ecb349a40ddce0703212c73399c11e6e07030d2c33399c19eee0702fd2bf3399c21f6e0702f12b90a7fb81c0b93ad4ce671f8fc562b0c81b81c0b66abcca65209045e2f0e83b81c0b46aa4ca652190c4612e0702c96a13399c92491685b81c0b05a64ce672793c6e18e0702bd68f349a4aa552186381c0ae5a04d66b2a86381c0ad486381c0ac286381c0ac286381c0ac285b81c0ac285b81c0ad285381c0ad284b81c0ae284b81c0af284381c0b1283b81c0b3283381c0b5282381c0b7281b81c0b9281381c0bb280b81c0bd280381c0be27fb81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨200,208,320,352,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27352 :=
  Segment.checked (readColumns 256 0x202e070304a00e0703089fee07030c9fce07030c9fae0703109f6e0703149f4e0703189f0e07031c9eee0703249eae0703289e8e07032c9e6e974b81c0cc378b81c0ce278381c0cf4c20cde0e070345447b377b81c0d3549d8ddae0703555e72376381c0d75a1b8dd2e070365746b372b81c0dc601a0d906516818c5b06116f9805c6e0701789cee0701749d6e0701709dce07016c9e2e0701689e8e0701649eee0701649f4e0701649fae070160a00e070160a06e070164a0ce070164a10e070164a16e070168a1ce07016ca20e070170a26e070174a2ce070178a30e07017ca36e070184a3ce070188a42e070190a46e070198a4ae0701a4a4ee0701aca52e0701b8a56e0701c0a5ae0701cca5ee0701d8a62e0701e8a68e0701f4a6ce070200a730c86381c08439dc361ae07021ce7b0e87381c08b39fc3e1ee07023ce811088381c0933a0c4220e070260e851188b81c09c3a24ae571289381c0a14a2cae5712893e5f2e07029968d269341a06e0702b128f2894429f4e0702c92910d7ab81c0b83a4c35e0e0702fce950b76381c0c83a541dcee070348e97021a5bf0696f21a53a0694e21a5381c0dd2a4b81c0da2a4b81c0d72a4381c0d42a3b81c0d12a3b81c0ce2a3381c0cc2a2b81c0ca2a2381c0c72a1b81c0c52a1381c0c32a0b81c0c129fb81c0c029f381c0be29eb81c0bd29db81c0bb29d381c0ba29c381c0b929b381c0b729ab81c0b6299b81c0b5298b81c0b5297381c0b4296381c0b4294b81c0b3293b81c0b3292381c0b3291381c0b328fb81c0b328e381c0b428cb81c0b428b381c0b5289b81c0b5288381c0b6286b81c0b7285381c0b8283b81c0b9282381c0ba280b81c0bc27f381c0bd27d381c0bf27bb81c0c0279b81c0c2277b81c0d269310dd6e070351a8c7373b81c0db6db59accb4000000000000000000000000000000000006830c5acbc16c2e05b4b416dac05b8ae16e2ac5b6a916d29c5b2a616ba905a8a21682845929f160a785749c15aa6c5c8e0703795e9b378b81c0d853a74df2e070350a02e070340a0ee0703314a9a386b81c0c757a8d4696489b81c0bf5d29d4e9d4ea4d632e0702e170a452269349058f381c0b75ba38e46e0702d96c8c394381c0b55aa28e5ae0702d56a89398b81c0b45a220e6ce0702d1688839d381c0b45a220e7ce070224a84e070224a8ce070228a94e07022ca9ae070230aa2e070234aa8e070238aaee070240ab4e070244ab8e07024cabee070250ac2e070258ac6e070264acae07026cacee070274ad0e070280ad4e070288ad6e070294ad8e0702a0adce0702acadce0702b8adee0702c4ae0e0702d0ae2e0702dcae2e0702e8ae2e0702f8ae2e070304ae4e070314ae2e070320ae2e070330ae2e070340ae0e070350ae0e070364adee070378adce61b6bc46d8f81b53f5cee07034ced3349a3fdd6e0703312cf349a405e0e07031d2cb3399c09e8e0703092c73399c6e370f87c2613068340df2e0702fa2c3329946a350e87422110380381c0bb7af47e3f0f87bfdfee0702e16b91e8f43a1cff7fb81c0b55acc7238fe7f381c0b34ab46e36fd7eb81c0b14a9c6632fc7e381c0af4a7cce67178bbedf6e0702b969730984562ae0702b528b3399c8624e0702b12752e88b81c0ab388381c0ab287b81c0aa287381c0aa286b81c0ab286b81c0ab286381c0ac285b81c0ad285381c0af284381c0b1283b81c0b3283381c0b5282381c0b8281b81c0ba281381c0bc280381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨192,200,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 27217 :=
  Segment.checked (readColumns 256 0x84b81c0bd282b81c0bf281381c0c127fb81c0c327eb81c0c527db81c0c627d381c0c827c381c0c927bb81c0cb27ab81c0cc279b81c0cd279381c0cf278381c0d0277381c0d2276381c0d3275b81c0d5274b81c0d752204dcee0703655a7a372b81c0dc5a9d8d7c721631bc59a6c16a1a85b46816f9985c8e0701909cee07018c9d4e0701889dae0701849e0e0701809e6e07017c9ece07017c9f0e07017c9f6e0701789fae07017ca00e07017ca06e07017ca0ae070180a10e070180a14e070184a1ae070188a1ee07018ca24e070190a28e070198a2ee07019ca34e0701a4a38e0701b0a3ae0701b8a3ee0701c4a42e0701cca46e0701d8a48e0701e4a4ee0701f0a52e0701fca5ae070208a610884381c086399c2612e070224e6d0b85b81c08d39c43218e070244e730c86381c09539dc361ae070264e790e87381c09d39f4ca65269343e1ee0702896812894442210a8541208f87c381c0a77a149e4f0d7fb81c0ac4a1ca6530f7d381c0b24a2c45eae0702e0e8d1078b81c0bf3a4435dae070318e930974381c0d03a5410696fe1a5bd4696ea1a6388698e070378a98e070368a98e070358a98e07034ca96e070340a96e070334a94e070328a92e070320a90e070314a90e07030ca8ee070304a8ce0702f8a8ae0702f0a86e0702e8a84e0702e4a82e0702dca7ee0702d4a7ce0702d0a78e0702c8a76e0702c4a72e0702bca6ee0702b8a6ae0702b4a64e0702b0a60e0702b0a5ce0702aca56e0702aca52e0702a8a4ce0702a8a46e0702a8a40e0702a8a3ae0702a8a34e0702a8a2ee0702aca28e0702aca22e0702b0a1ce0702b0a14e0702b4a0ee0702b8a06e0702bca00e0702c09f8e0702c49f0e0702cc9e8e07032994b4377b81c0cb65ad8dd4e07035daecd66ae51c4e06e2f49b2c0171b81c0c4273381c0c9273b81c0cd273b81c0d2273381c0d72000000000000000000000000000000000000000000000077381c0d927b381c0d527f381c0d2282381c0cf285381c0cb288381c0c728ab81c0c128db81c0be5f270e40e0702f17897392b81c0ba5d24ce52e0702e57291397381c0b85c23ce66e0702dd6e8e39bb81c0b75ba38e76e0702dd6e8d39fb81c08e2a1b81c08e2a3b81c08e2a5b81c08f2a7381c0902a9381c0912aab81c0922ac381c0932adb81c0942aeb81c0962b0381c0972b1381c0992b2381c09b2b3381c09d2b4381c09f2b5381c0a12b6381c0a32b6b81c0a62b7381c0a92b7b81c0ac2b8381c0af2b8b81c0b22b9381c0b52b9b81c0b82b9b81c0bb2b9b81c0bf2ba381c0c22ba381c0c62ba381c0ca2ba381c0ce2b9b81c0d22b9b81c0d62b9381c0db2b93886e2ee1b83d86defb73381c0d53b6cd268fc75b81c0cc4b64d268fd78b81c0c64b54ce67178bc261302813fdfefc7c381c0c18b4d1a8d249240a04e0702f16cf45a2c8e470180b81c0b85b2d52a943a1c8a450180b81c0b46b1c86430080381c0b14b048240e0702b8ebd1f8fb81c0ab3adc763ae0702a4eb11c8e381c0a73aac6a34e070294ea3188c381c0a33a6c5a2ce070284e91148a381c0a03a144622e070278e770d86b81c09d397381c09c292381c09b28fb81c09a28e381c09a28cb81c09928b381c09928a381c099288b81c099287b81c09d286381c0a3285381c0a9284381c0ae282b81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨200,208,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27301 :=
  Segment.checked (readColumns 256 0x87b81c0b9285b81c0bb283381c0bd281b81c0c0280381c0c227f381c0c427e381c0c527d381c0c727c381c0c927bb81c0cb27ab81c0cc279b81c0ce279381c0cf278381c0d0277381c0d2276381c0d4275b81c0d5274b81c0d74e220dcee371b81c0d9549fd1c8e070371667935e1d4588721651bc5a26c16c1a85ba68171381c067273381c065274b81c064276381c063277b81c062279381c06127a381c06127bb81c06027d381c06027e381c06027fb81c060280b81c060282381c061283381c062284b81c062285b81c063287381c064288381c066289b81c06728b381c06828c381c06b28d381c06d28e381c06f28eb81c07228fb81c074290b81c077291b81c07a292b81c07d293b81c080295b81c08429741e0ee07021ce630884381c08b39a42a14e070238e6d0b85b81c09239bc2e16e070258e730c86381c09a39d4361ae07027ce7930984964b0e873ddeee07028da7d249242e06e0702a12812793c39fae0702b5283117c381c0b33a1c49e8e0702e4e8b1078381c0c03a3435d8e070320e8f0973b81c0d23a440c692fc1a53cc694e81a5384696e070374a96e070364a96e070354a96e070348a94e07033ca94e070330a92e070324a90e07031ca90e070310a8ee070308a8ce070300a8ae0702f8a88e0702f0a86e0702e8a84e0702e0a80e0702d8a7ee0702d0a7ae0702cca78e0702c4a74e0702c0a70e0702b8a6ce0702b4a68e0702b0a64e0702b0a60e0702aca5ae0702a8a56e0702a8a50e0702a4a4ae0702a4a46e0702a4a40e0702a4a3ae0702a4a34e0702a4a2ee0702a4a28e0702a8a22e0702a8a1ae0702aca14e0702b0a0ce0702b0a06e0702b49fee0702b89f6e0702c09eee0702c49e6e07032592b2377381c0b4274b81c0d66b33198b746eae85babd172b81c0c1274381c0c5275381c0c8275381c0cd275381c0d1274381c0d820000000000000000000000000000000000000000000072381c0de278381c0d827c381c0d427fb81c0d1282b81c0ce285b81c0cb288b81c0c728b381c0c128db81c0c0602e170b45a2c1609f690381c0bd5ea64e4ae0702ed7695395381c0b95ca48e5ee0702e17090399b81c0b85c23ce70e0702dd6e8e39e381c0b75ba38e80e070238a88e070238a90e07023ca96e070240a9ee070240aa4e070244aaae070248ab0e07024cab6e070254abce070258ac0e070260ac6e070264acae07026cacee070274ad2e07027cad6e070284ad8e07028cadce070298adee0702a4ae0e0702b0ae2e0702bcae4e0702c8ae6e0702d4ae6e0702e0ae8e0702ecae8e0702fcaeae070308aeae070318aeae070328aeae070338ae8e070348ae8e07035cae6e070370ae6e31b93bc6e2f61b83e9cee07034cedf359abedd8e07032d2db349a3ede6e0703152d9269340e06f178b81c0bf5b551e8f2592c0a04e0702ed6d1249240a04e0702dd2cd2391c0602e0702cd2c92291381c0b03b148642e0702b4ec12090381c0aa3aec7a3ce0702a0eb51d8eb81c0a63abc6e36e07028cea7198cb81c0a23a7c5e2ee070280e97158ab81c09e3a344e26e070274e811088381c09c39c381c09a297b81c099293b81c098291381c09828f381c09728d381c09628c381c09628a381c096288b81c099287b81c09f286381c0a5285381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨192,208,320,352,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 26139 :=
  Segment.checked (readColumns 256 0x84381c0ba283b81c0bb282b81c0bd281b81c0be280b81c0bf27fb81c0c127f381c0c227e381c0c427d381c0c527c381c0c727b381c0c927a381c0cb471fcde6e0703313076378b81c0ce4f9c4de0e070341486c377381c0d3551a4ddae0703555e66375381c0d85a18cdcee07036d726036017858e5b1671685aa5816d95c5c055172b81c054274b81c053276b81c053278381c052279b81c05227b381c05127cb81c05127e381c05127fb81c051280b81c052282381c052283381c053284b81c054285b81c055287381c056288381c057289381c05828ab81c05a28bb81c05b28d381c05d28e381c05f28f381c062290381c064290b81c067291381c06a291b81c06d292381c070292b81c073293b81c076294b81c07a295b81c07d297c1e0ee070204e650984b81c08539a42a14e070224e6b0a85381c08d39bcc6632c96486430b85b81c09269ccb65b229143218e07025967724924361ae07026d27b2793c460ee0702812811780b81c0a63a1461f8e0702b0e89177bb81c0b23a2c55e6e0702e8e8f1377b81c0c23a443dd4e070334e930b1a4c18693011a4be8692f21a4ba8690e51a438068ee070374a8ee070368a8ce07035ca8ae070350a88e070348a86e07033ca84e070334a82e07032ca80e070324a7ee070320a7ce070318a78e070310a76e07030ca74e070304a70e070300a6ce0702fca6ae0702f8a66e0702f4a62e0702f0a5ee0702f0a58e0702eca54e0702eca4ee0702eca48e0702eca44e0702eca3ee0702f0a38e0702f0a32e0702f0a2ce0702f4a26e0702f8a20e0702fca1ae0702fca14e070300a0ee070308a08e07030ca02e0703109fce0703149f4e07031c9eee0703209e8e0703249e0e070355aaca376381c0d76bb34dd0e07036db0d53000000000000000000000000000000000000000000612f4588b8161ad8580b515d2d84000001c8e0703749e6e0703589f8e070348a08e07033ca16e07032ca22e07031ca2ee07030ca3ae0702f4a46e070301809f394381c0bd5ea64e5ae0702ed7696399381c0ba5d24ce6ce0702e5729239db81c0b95ca44e7ee0702e572913a2381c0912a4381c0922a5b81c0922a7b81c0922a9b81c0932ab381c0942acb81c0942ae381c0952afb81c0962b1381c0972b2381c0992b3381c09b2b4381c09d2b5381c09f2b6381c0a22b6b81c0a42b7b81c0a72b8381c0aa2b8b81c0ad2b9381c0b02b9b81c0b32ba381c0b62ba381c0b92bab81c0bd2bab81c0c02bb381c0c32bb381c0c72bb381c0cb2bb381c0ce2bab81c0d32bab81c0d72ba381c0dc2ba3886e6ea1b93cc6e2fb1b84006dd0474381c0d33b641dd8e07032ced5399cc25e0e0703192d1399cc2de8e0703052cd399cc31f0e0702f52c9399cc39f8e0702e92c31080381c0b73afd2e97389c44a08e0702d16b91483b81c0b23acc5e14e0702c0ead389c4a6532190c6a1ae0702b9aa7389c4ae57249247a1ce0702b5a9f2388381c0ab3a54a620e0702a8e853188b81c0a9389381c0a9289381c0a8289381c0a8289381c0a8289381c0a7289381c0a8288b81c0a8288381c0aa287b81c0ab287381c0ac286381c0ae285b81c0b1285381c0b3284381c0b5283b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨192,200,320,352,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 27731 :=
  Segment.checked (readColumns 256 0x86381c0b6285b81c0b7284b81c0b9283b81c0ba282b81c0bb281b81c0bd280b81c0be27fb81c0c027ebd5eaee77381c0c247dbb5dae070311227647cb81c0c54c1c0df0e07031d3c6b37b381c0c95199cdeae0703315064379b81c0ce56184de4e070345625e378381c0d35b16cddae0703597659374381c0da6095cd905516814c5ae5216e9405c4e07013c9cce0701389d4e0701349dae0701349e0e0701309e6e0701309ece07012c9f2e07012c9f8e07012c9fee07012ca04e070130a0ae070130a0ee070134a14e070134a18e070138a1ee07013ca22e070144a28e070148a2ce07014ca32e070154a36e07015ca3ae070164a40e07016ca42e070174a46e070180a48e07018ca4ae070198a4ee0701a4a50e0701b0a54e0701bca58e0701c8a5d0783b81c076398c2210e0701e8e650984b81c07d399c2612e070204e690a85381c08639b4ae57209042e16e0702296712d96c8a450c86381c08f59dc92490d86b81c09349eca6531687381c0984a046e0ce070278e851b80b81c0a33a2469fae0702a8e8b177cb81c0b03a3c51eae0702e0e911078381c0c13a4c31d6e070330e93061a4c00692f91a4bc8692ec1a4b9c692e31a4380690e070374a8ee070368a8ee07035ca8ce070354a8ae07034ca88e070344a86e07033ca84e070334a82e07032ca80e070324a7ee07031ca7ae070318a78e070314a74e07030ca72e070308a6ee070304a6ae070300a68e0702fca64e0702f8a5ee0702f4a5ae0702f4a56e0702f4a50e0702f0a4ce0702f0a46e0702f0a40e0702f0a3ce0702f4a36e0702f4a30e0702f4a2ae0702f8a24e0702f8a1ee0702fca18e070300a12e070304a0ce070308a06e07030c9fee0703109f8e0703189f2e07031c9eae0703209e2e070355aaca376b81c0d76bb38dd0e07036c9c4e0100000000000000000000000000000000000000000632e058eb4163ac458cae1622b0582ab15e2a856ea91582a4401e4e0703589f8e070348a0ae070338a18e070328a26e07031ca32e07030ca3ee0702f4a48e0702cca54e0702fd7eaf57a9d4ea351a85429e797b81c0bc5e2a954a150a753a9b4da61e68e0702ed769539c381c09329eb81c0912a0b81c0902a2b81c0902a4b81c0902a6b81c0902a8b81c0912aab81c0912ac381c0922adb81c0932af381c0942b0b81c0952b2381c0972b3381c0982b4b81c09a2b5b81c09c2b6b81c09e2b7381c0a12b8381c0a32b9381c0a62b9b81c0a92ba381c0ab2bab81c0ae2bb381c0b12bbb81c0b42bc381c0b72bc381c0bb2bcb81c0be2bcb81c0c12bcb81c0c52bcb81c0c82bcb81c0cc2bcb81c0d02bcb81c0d42bc381c0d82bc381c0dc2bbb886ece91babc86e8fa1b9c01d0e07034cee30576b81c0ca3b7c25e2e070310edb0b7ab81c0bf3b5cf2790d7d381c0bb4b4cee770e7f381c0b74b3cee770f81381c0b44b24ea751183381c0b14b0c4a14e0702b8ebf4ca64ea751587381c0ac5adc6220e0702a8eb11c89381c0a83aacea752d96c9a4d2089b81c0a76a8cee7730984aa55258a381c0a56a64b228e070290e89358ab81c0a338ab81c0a328ab81c0a228ab81c0a228ab81c0a228ab81c0a228ab81c0a228a381c0a3289b81c0a4289b81c0a6288b81c0a7288381c0aa287b81c0ac286b81c0af286381c0b0285b81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨200,208,320,352,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 27680 :=
  Segment.checked (readColumns 256 0x21ce0702d4a1ae0702d8a16e0702e0a12e0702e4a0ee0702e8a0ae0702f0a06e0702f4a02e0702fc9fee0703009fae0703089f6ed76b81c0c437cbb1d8e070319247547c381c0c84c9bcdece0703293e6a37ab81c0cc5299cde6e07033d5463378b81c0d157980ddee070351685e376381c0d75d16cdcee07036d805936415c59e5516b14c5b8521701445cae0701409d2e07013c9d8e0701389dee0701349e6e0701349ece0701349f0e0701349f6e0701309fce070134a02e070134a08e070134a0ce070138a12e07013ca16e070140a1ce070144a20e070148a26e07014ca2ae070150a2ee070158a34e070160a38e070168a3ee070170a40e070178a42e070184a46e070190a48e07019ca4ae0701a8a4ee0701b4a50e0701c0a54e0701d0a5b0683381c077397c1e0ee0701ece610884381c07f398c2210e07020ce652f97cb2592793c763b0984b81c087799ca2511e8f42612e07022d66d2b95c82410b85b81c09059c48a450c86381c09549dc6e16e070268e7d1d82b81c09f3a047200e070294e851a7e381c0ab3a245df0e0702c8e8b147a381c0ba3a3441dee07030ce910b74b81c0ce3a4414690ff1a4be0692f01a43a8690e61a438868ee01a3b81c0dc2a3381c0d92a3381c0d62a2b81c0d42a2381c0d22a1b81c0d02a1381c0ce2a0b81c0cc2a0381c0ca29fb81c0c829f381c0c629eb81c0c529db81c0c329d381c0c229c381c0c129bb81c0c029ab81c0bf299b81c0be298b81c0bd297b81c0bc296381c0bc295381c0bb294381c0bb292b81c0bb291381c0bb290381c0bb28eb81c0bb28d381c0bb28c381c0bc28ab81c0bc289381c0bd287b81c0be286381c0be284b81c0bf282b81c0c0281381c0c127fb81c0c327db81c0c427c381c0c527a381c0c6278b81c0d46a320dd8e070359accb373b81c0dc6e361b0d040000000000000000000000000000000000000000000005f2d4578b315bac840001cae0703749eae0703549fce070344a0ce070334a1ae070328a28e070318a34e070308a40e0702f4a4ae0702d8a54e07030582a1397b81c09a29a381c09629cb81c0ba5d24ce7ce070244a84e070240a8ce070240a94e070240a9ce070240aa4e070244aaae070248ab2e070248ab8e07024cabee070250ac4e070254acae070258acee070260ad4e070268ad8e070270adce070278adee070280ae2e07028cae6e070298ae8e0702a0aeae0702acaece0702b8aeee0702c4af0e0702d0af2e0702dcaf4e0702e8af4e0702f8af4e070304af6e070310af6e070320af6e070330af4e07033caf4e07034caf4e070360af2e070370af0e21bc3a46eef21babe86e90074b81c0d13b9411dce070324ee30779381c0c33b7cf279097bb81c0be4b6cee77097db81c0ba4b5cea750a80381c0b64b4ce6730a83381c0b34b3512892391c4a250180b81c0b06b250e872291446230180b81c0ad6b0c8241108840200e0702ad6bd1f8fbfdfee0702a52b71d8ebf9fce07029d2b11c8e3f9fce0702992a9379bca2511a8d381c0a45a84ea752f97c9236e07028d6953b9dcb232e07028927d3a8cb81c0a238c381c0a128c381c0a128bb81c0a028bb81c0a028bb81c0a128b381c0a128ab81c0a328a381c0a4289381c0a6288b81c0a9287b81c0ac287381c0ae286381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨192,208,352,384,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 26445 :=
  Segment.checked (readColumns 256 0x88b81c0b7286b81c0b9284b81c0bb283381c0bd282381c0bf281381c0c1280381c0c327f381c0c527db81c0c727cb81c0c827bb81c0ca27ab81c0cc279b81c0ce278b81c0cf277b81c0d1276381c0d346a1cdd4e070359387a374381c0d8529d0dcae07036d5c6f35b1ac57c68162998596631681845ac6016d9785c05d172381c05c273b81c05b275b81c05a277381c059278381c059279b81c05827b381c05827c381c05827d381c05827e381c05927fb81c059280b81c05a281b81c05b282b81c05c284381c05d285381c05e286381c060287381c061288b81c063289b81c06628a381c06828ab81c06b28ab81c06e28b381c07028bb81c07328bb81c07728bb81c07a28bb81c07d28bb81c08128b381c08428ab81c088289b81c08c288381c090286b81c094284b81c099283381c09d281381c0a229a495fce0702a0e73217d381c0ad39e479eee0702d0e7f1a79b81c0bb3a1459dee07030ce891275381c0cd3a343468f071a4404692fa1a4bc4694ea1a5390694e01a5381c0db2a5381c0d82a4b81c0d42a4b81c0d22a4381c0cf2a3b81c0cc2a3b81c0ca2a3381c0c72a2b81c0c52a2381c0c32a1b81c0c12a1381c0bf2a0381c0bd29fb81c0bb29f381c0ba29e381c0b829db81c0b729cb81c0b529bb81c0b429ab81c0b3299b81c0b3298381c0b2297381c0b1295b81c0b1294b81c0b1293381c0b1291b81c0b1290381c0b128eb81c0b128d381c0b128bb81c0b128a381c0b2288b81c0b2287381c0b3285381c0b4283b81c0b4281b81c0b5280381c0b627e381c0b627c381c0b727a381c0cc662e0ddee0703359aba375381c0d86c33d9ebd471381b6c126a3204000000000000000000000000000000000000000000000000001c8e0703749e4e0703589f6e07034ca04e07033ca12e070334a1ee070328a2ae07031ca34e07030ca40e0702fca4ae0702e8a54e0702cca5ee07030984a439a381c0bf5fa78e70e0702f97c9b39eb81c0bd5ea64e82e070260a8ae070260a92e07025ca9ae07025caa2e07025caa8e07025cab0e07025cab6e070260abce070264ac2e070264ac6e070268acce070270ad0e070278ad4e07027cad8e070284adce07028cae0e070294ae2e0702a0ae6e0702a8ae8e0702b4aeae0702c0aece0702ccaeee0702dcaeee0702e8af0e0702f4af0e070304af2e070310af2e070320af2e070330af2e070340af2e070350af0e070364af0e01bc3a06eef21bb3e46eafe1ba405d0e070348ee53a9d409dae0703292e33a9d40de4e07030d2df399cc0df0e0702f92db49a4c9a4d0381be9f4f178b81c0ba7b5c964b0281381c0b64b4c92490281381c0b24b3c8e470180b81c0af4b2c8a450180b81c0ac4b1c8642e0702a4ec12090381c0a63af47e3ee070290eb71d8eb81c0a23abc6e36e070280ea91a8d381c09e3a846230e070270e97158ab81c09b3a344e26e070264e7f0f87b81c09739a381c096294b81c094291b81c09228fb81c09128e381c08f28cb81c08c28ab81c089289381c08b288381c092286b81c0a2285b81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨192,208,352,384,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 26089 :=
  Segment.checked (readColumns 256 0x224e0702d8a1ce0702e0a16e0702e8a10e0702f0a0ce0702f8a06e0702fca02e0703049fee07030c9fae0703149f6e07031c9f0e0703249ece07032c9e8e0703349e4e07033c9dee0703449dae07034d267a375b81c0d54e9ccdd0e0703614a6d372b81c0db569a4d6a6615f18c5886016517859e5c16a96c5b45916f9605c6e07015c9cee0701589d4e0701549dae0701549e0e0701509e4e0701509eae0701509eee0701509f2e0701509f6e0701549fae0701549fee070158a02e07015ca08e070160a0ce070164a10e07016ca14e070170a16e070178a1ae070180a1ee070188a20e070194a20e0701a0a22e0701a8a22e0701b4a24e0701c4a24e0701d0a22e0701dca22e0701eca20e0701f8a1ee070208a1ce070218a18e070228a14e070238a10e070248a0ce07025ca06e070270a00e0702849fae0702989f4e0702b09eee0702c8a6f2579b81c0ba39e479dee070308e7f1875381c0cd3a14486890c1a2c1868cff1a3bdc68eef1a43a4690e41a4380690e070370a8ee070364a8ee070358a8ce07034ca8ce070340a8ae070338a88e07032ca86e070324a84e07031ca82e070314a80e07030ca7ee070304a7ce070300a7ae0702f8a76e0702f0a74e0702eca70e0702e4a6ce0702e0a68e0702dca64e0702dca60e0702d8a5ae0702d4a56e0702d4a50e0702d4a4ce0702d0a46e0702d0a40e0702d0a3ae0702d0a34e0702d4a2ee0702d4a28e0702d4a22e0702d8a1ce0702d8a16e0702dca0ee0702dca08e0702e0a00e0702e49f8e0702e49f2e0702e89e8e0703359aba378381c0cf67af4dd4e070361b0d0683011c4e06d31080000000000000000000000000000000000000000000000000001cae0703749e6e0703589f8e070348a06e07033ca14e070330a20e070328a2ce07031ca38e070314a44e070308a4ee0702f8a58e0702e8a62e0702d4a6ce0702c0a76e0702a8a7ee070290a86e070284a90e070278a98e070274aa0e070270aa6e07026caaee07026cab4e07026cabae07026cac2e07026cac6e070270acce070274ad2e070278ad6e070280adae070284adee07028cae2e070294ae6e07029cae8e0702a4aece0702b0aeee0702bcaf0e0702c8af2e0702d4af2e0702e0af4e0702f0af6e0702fcaf6e070308af6e070318af8e070328af8e070338af8e070348af6e070358af6e07036caf6e11bd3a86f4f41bcbec6f1001bb411d0e070344eeb0776b81c0c93b9cf67b0879381c0c34b8cf279087bb81c0be4b84f279097e381c0b94b74ee770981b81c0b54b5c964b1389c0a04e0702c56d3249244e270281381c0ae5b3c8e470180b81c0ab4b2c8a450180b81c0a84b148642e070298ebf1f8fb81c0a43ae47a3ce070284eb31c8e381c09f3aac6a34e070278ea1188c381c09c3a5c562ae070268e891289381c099398381c097293381c095291b81c093290381c09228f381c09128e381c08f28cb81c08d28b381c08b289b81c091288b81c09c287b81c0a4286b81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨192,208,384,416,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 27987 :=
  Segment.checked (readColumns 256 0x274e0702b4a74e0702c4a72e0702d4a72e0702e4a70e0702f0a710c86381c0c039bc2e16e07030ce6d0b85bd5eae07031926b0e7db81c0c939a445eae070330e651278b81c0cf398451dae070348e591675b81c0d439346dd2e070358dd0e0703609cee0703649cce07036c9c8e0703709c6e070374800000170a0162a5859e9116c2305c089172381c087273b81c084275381c082276b81c081278381c080279b81c07f27b381c07e27c381c07e27db81c07d27f381c07d280b81c07d282b81c07d284381c07e285b81c07e287b81c07f289b81c08028bb81c08228cb81c08428e381c08728fb81c089291381c08b292b81c08d294381c090295b81c092297381c095298b81c09729a381c09a29bb81c09d29d4361ae070280e7b0e87381c0a339fc3e1ee070298e831088381c0aa3a1c4622e0702b4e8b1289381c0b13a344e26e0702d4e91148a3e9f4e0702e92933b9dcba5d148a3e9f4e0702fda952f97c562afa7d3b5dae070315a9720903d9d8e07032d2992190bddcce07034d29af81a73e069cf21a7b9469ee070370a9ee070358a9ee070348a9ee070338a9ee070328a9ee070318a9ce07030ca9ce0702fca9ce0702f0a9ae0702e4a98e0702d8a98e0702cca96e0702c0a94e0702b4a92e0702aca8ee0702a4a8ce07029ca88e070294a86e07028ca82e070284a80e07027ca7ce070274a78e070270a74e070268a6ee070264a6ae070260a64e07025ca60e07025ca5ae070258a54e070254a4ee070254a48e070254a42e070250a3ce070250a36e070250a2ee070250a28e070250a22e070250a1ae070254a12e070254a0ce070258a04e0702589fce07025c9f2e07025c9eae0702609e0e0702f57a99375381c0be5f26cdc4e070379bcdc6e361b0d0682fd7e9d76ea7c5c0a1174381c0a4276381c0a7277b81c0aa278b81c0ad279b81c0b027ab81c0b327b381c0b727bb81c0bb27bb81c0bf27bb81c0c327b381c0c827a381c0ce278b81c0d4275b81c0de2000000000000000000000000000000000000713805d6e07036c9e2e0703609eee07035174a037e381c0cf60a68e02e0703399cc562aed7696583381c0ba5d24ce16e0702e57291387b81c0b85c23ce28e0702dd6e8d38c381c0b65b230e3ae0702d96c8c390b81c08b292b81c08b294b81c08b296b81c08b298b81c08c29ab81c08c29cb81c08c29eb81c08d2a0381c08e2a2381c08f2a3b81c0902a5381c0912a6b81c0922a8381c0932a9381c0952aab81c0972abb81c0992acb81c09a2adb81c09c2ae381c09f2af381c0a12b0381c0a32b0b81c0a62b1b81c0a82b2381c0ab2b2b81c0ad2b3b81c0b02b4381c0b32b4381c0b72b4b81c0ba2b5381c0be2b5381c0c22b5381c0c62b5381c0ca2b5381c0cf2b5381c0d42b5381c0da2b53a06d2ee1b4cae56ed2b44a6530a853e9f4f2793b9dcec74b81c0d48b3c8e470180bc1e0e0703316cd2391c0602e0703192cb229140602e0703052c72190b81c0bc3b148642e0702e0ec12090381c0b43af381c0b02ae381c0ad2ad381c0aa2ac381c0a72aab81c0a42a9b81c0a22a8381c09f2a7381c09d2a5b81c09b2a4381c0992a2b81c0962a1b81c0942a0381c09229eb81c09029cb81c08f29b381c08d299b81c08b297381c089294b81c087292b81c087290381c08628db81c08628bb81c0862) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨192,208,384,416,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 27182 :=
  Segment.checked (readColumns 256 0x27ae0702c0a7ae0702cca7b0e87381c0b739ec3a1ce0702e8e7b0e87381c0bd39ec3a1ce070300e7b1881381c0c339ec6df8e070318e7b1c7c381c0c839ec71eae07032ce771c79381c0cd39d475dee070340e6f1e77381c0d239a481d8e070350e5f2475381c0d6374b81c0d7273b81c0d9272b81c0db271b81c0dd2000054a6856e8f160a2459284168a045b07e16f1ec5c6e0701e89cce0701e09d2e0701d89d8e0701d49dce0701d49e2e0701d09e6e0701d09ece0701cc9f0e0701cc9f6e0701d09fae0701d0a00e0701d0a04e0701d4a0ae0701d8a10e0701dca16e0701e0a1ce0701eca20e0701f4a22e0701fca26e070208a2ae070210a2ee07021ca30e070224a36e070230a3ce07023ca44e070248a4ee070254a59198cc1a0ce0702612610884381c09b399c2612e07027ce6d0b85b81c0a239c43218e070298e750d86b81c0aa39e43a1d02813ddeee0702b967b0e874221102813ddeee0702cda7f309848643047d381c0b75a0c8e47057a381c0bd4a1c92490677b81c0c34a241dd6e070328e8d0773b81c0d23a3c10691001a4be8694f11a5394696e070378a96e070364a96e070350a96e070344a96e070334a96e070324a96e070318a96e07030ca94e070300a94e0702f4a92e0702e8a92e0702dca90e0702d4a8ee0702c8a8ce0702c0a88e0702b8a86e0702b0a84e0702a8a80e0702a0a7ee07029ca7ae070294a76e07028ca72e070288a6ee070284a68e070280a64e07027ca5ee07027ca5ae070278a54e070274a4ee070274a48e070274a42e070274a3ce070270a36e070270a30e070270a28e070270a22e070274a1ae070274a14e070274a0ce070278a04e0702789fce07027c9f4e07027c9ece0702809e2e07030582a1375b81c0d168b0984a3471381bad96cb49a4c361a955b6a716daa85cee0702b49d6e0702c09dce0702cc9e0e0702dc9e4e0702e89e6e0702f89e8e0703089e8e0703189e6e0703289e4e0703409e0e0703589d2e010000000000000000000000000000000000000071b81c0de276381c0d9279b81c0d727cb81c0d427fb81c0d1282381c0ce284b81c0ca287381c0c5289b81c0c160ae572b55aac562a168c381c0be5f270e38e0702f17898390b81c0bb5da58e4ce0702e97494395381c0ba5d24ce5ce07024ca66e07024ca6ee07024ca76e07024ca7ee07024ca84e07024ca8ce070250a92e070250a9ae070254aa0e070254aa6e070258aace070260ab0e070264ab6e07026cabae070274abee070278ac2e070280ac6e070288ac8e070294acce07029cacee0702a4ad2e0702b0ad4e0702b8ad6e0702c4ad8e0702d0adae0702dcadce0702e8adee0702f8adee070304ae0e070314ae0e070324ae0e070338ae0e070348ae0e07035cadee070378adeec1b73cc6dd30983ccadb30983cdcee07034d2d9269340e06fa7d3d5eaf178b81c0cb7b54964b0281381c0c54b4c92490281381c0c04b4492490281381c0bb4b348e46e0702dcec92291381c0b33b1c8642e0702bcec12090381c0ac3af381c0a92ae381c0a62acb81c0a32ab381c0a12aa381c09e2a8b81c09c2a6b81c09a2a5381c0972a3b81c0952a1b81c0932a0381c09129e381c08f29cb81c08d29ab81c08b298b81c089295b81c087292b81c085290381c08428e381c08428c381c08328a381c0832) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨192,208,416,448,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 28555 :=
  Segment.checked (readColumns 256 0x28ce07027ca8ee07028ca8ee07029ca8ee0702aca90e0702b8a90e0702c8a90e0702d4a90e0702e4a90e0702f0a91148a381c0c03a3c4e26e07030ce8f1389b81c0c63a344e26f97cb81c0c94a2c4a250582be5f2e070335688fd77b81c0d03a1bf5d4e07034ce82fd73b81c0d639fbf5cae070364e7afe71b81c0dc39e3f4674fa19bbdc668f7198bdc65afa194bf864505100000602845949a168a545ae92171381c08f272381c08d273b81c08c275381c08b276b81c08a278b81c08a27a381c08927bb81c08927d381c08927eb81c08b280b81c08c281b81c08e283381c090284381c092285b81c094286b81c096288381c098289b81c09a28c381c09c28eb81c09f291b81c0a129441208e07028ce590683381c0a639842210e0702a0e670984b81c0ab39b42e16e0702b8e710c86381c0b239d4361ae0702d4e790e8740a04f77bb81c0b959f43e1f0381bddeee0702f567f0f87c0e06fd7ebddeee070309a832f97c763afa78381c0c75a147a3cfb75381c0cd4a248240fc73381c0d44a33f068efa1a43d4690e91a4b81c0de2a5381c0d82a5381c0d42a5381c0d02a5381c0cc2a5b81c0c82a5b81c0c52a5b81c0c12a5381c0be2a5381c0bb2a5381c0b82a5381c0b52a4b81c0b22a4381c0af2a4381c0ac2a3b81c0a92a3381c0a62a2b81c0a42a2381c0a12a1b81c09f2a1381c09d2a0381c09b29f381c09929e381c09729d381c09629c381c09529ab81c094299b81c093298381c092297381c091295b81c090294381c08f292b81c08f291381c08e28f381c08e28db81c08d28c381c08d28a381c08d288b81c08d286b81c08d284b81c08d282b81c08d280b81c08d27e381c08e27bb81c08e279381c08f276381c090271381c0dc6e35daecd66ae5729166ea485c4e0702509d4e0702589dce0702609e4e0702689ece0702709f0e0702789f6e0702849fae0702909fee070298a00e0702a4a02e0702b0a04e0702bca06e0702c8a06e0702d4a06e0702e4a06e0702f4a04e070304a02e0703149fee0703289f8e0703409f0e07035c9dee2100000000000000000000000000000713805d2e07036c9dce0703649e6e07035c9f0e0703509f8e070344a02e070338a0ae070320a14e07030d86bc5e2d168a5587381c0c060280e26e0702f97c9c38bb81c0bd5ea68e36e0702f17898390381c0bc5e25ce48e070258a50e070254a58e070254a60e070254a68e070254a70e070254a78e070254a7ee070254a86e070258a8ce070258a92e07025ca98e070260a9ee070268aa2e070270aa6e070274aace07027cab0e070284ab4e070288ab6e070290abae070298abee0702a4ac0e0702acac4e0702b4ac6e0702c0acae0702c8acce0702d4acee0702e0ad0e0702ecad2e0702fcad4e070308ad4e070318ad6e070328ad8e070338ad8e07034cad8e070368ad8e71b63b86d6ec1b5c964b02813c5e2ec763a1d0e07034ded52592c0a04f178b81c0cb5b4c92490281381c0c54b449248e0702fcecf2391b81c0ba3b348e46e0702d4ec92291381c0b13b1381c0ad2b0b81c0aa2afb81c0a62aeb81c0a32adb81c0a02ac381c09d2ab381c09a2aa381c0972a9381c0952a7b81c0922a6b81c0902a5381c08d2a4381c08b2a2b81c0882a1381c0862a0381c08429eb81c08229cb81c08029ab81c07e298b81c07d296b81c07c294b81c07b292b81c07a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨192,208,416,448,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 27701 :=
  Segment.checked (readColumns 256 0xa5b81c0a12a5b81c0a52a6381c0a92a6b81c0ac2a6b81c0b02a7381c0b32a745e2ee0702d8e9f178bb81c0ba3a7c5e2ee0702f4e9f178bb81c0c03a7c5e2efb7db81c0c34a7c5e2f0984c0a04fb7db81c0c66a7c19ece070324e9d0678b81c0cc3a6c19dae07033ce990675381c0d23a5ca2510574381c0d54a549e4f0573381c0d84a4411c6e070370e8f021a33f4688fa1a13e0680f719f3e0676fa19c3f06690019840c6570955284a47105d2509868e1652285a08716aa145b483171381c081272381c080273381c07f274b81c07f276381c07f277381c07f278b81c07f279b81c07f27b381c08027c381c08127db81c08327e381c08627f381c08827fb81c08a280b81c08c281381c08f281b81c091282381c094282381c096282b81c099282b81c09c282381c09e282381c0a1281b81c0a4280b81c0a727fb81c0ab27eb81c0ae293465f4e0702c8e55167bb81c0b639748643157a381c0ba49948e471478b81c0bf49ac4ddce070314e731175381c0cb39e435cee07034ce7d091a0410684fe1a1bd8688ea1a2b8468ae07036ca8ce07035ca8ce07034ca8ee07033ca8ee070330a8ee070324a8ee070314a8ee070308a8ee0702fca8ee0702f0a8ee0702e4a8ce0702d8a8ce0702cca8ae0702c0a8ae0702b8a88e0702aca86e0702a4a84e070298a82e070290a7ee070288a7ae070280a78e07027ca72e070278a6ee070270a6ae07026ca66e070268a60e070264a5ae070264a56e070260a50e07025ca4ae07025ca44e070258a3ee070258a36e070254a30e070254a2ae070254a22e070254a1ae070254a12e070254a0ae070254a02e0702549fae0702549f0e0702589e4e0702ed7696376381c0bc5e25cdc4e070379bcdc6e361b0cf67af57a9976e2685bc9c174b81c09f277381c0a1278b81c0a327ab81c0a527bb81c0a827cb81c0ab27db81c0ad27eb81c0b027f381c0b327fb81c0b6280381c0ba280381c0bd280381c0c127fb81c0c527f381c0c927e381c0ce27cb81c0d427a381c0dc20000000000000000000000000000000071381c0de275381c0da278381c0d727ab81c0d527d381c0d427fb81c0d2282381c0d0284b81c0cd286b81c0ca289381c0c628bb81c0c228db81c0bc290381c0b2292b81c0a7294b81c0a3296b81c0a0299381c09e29b381c09d29d381c09c29f381c09c2a1381c09b2a2b81c09b2a4b81c09b2a6381c09c2a7b81c09c2a9381c09d2aab81c09f2abb81c0a02ad381c0a12ae381c0a32af381c0a52b0381c0a62b1381c0a82b1b81c0aa2b2b81c0ac2b3b81c0ae2b4381c0b12b4b81c0b32b5b81c0b62b6381c0b92b6b81c0bc2b7381c0bf2b7b81c0c22b7b81c0c52b8381c0c92b8381c0cd2b8b81c0d22b8b81c0d72b8b81c0de2b8bb06e2f21b84c662f22b7bc9cee07034cedf2793c0e06f178b81c0ca5b752a952793c0e06e0703116d9269340e06e0702f92d72592c0a04e0702e52d52592b81c0b43b4c9248e0702c0ecf2391b81c0ac3b2b81c0a82b1b81c0a52b0b81c0a12af381c09e2ae381c09b2ad381c0982abb81c0962aa381c0932a9381c0902a7b81c08e2a6381c08b2a4b81c0892a3381c0862a1b81c0842a0381c08229eb81c07f29cb81c07d29a381c07b298381c07a295b81c078293b81c077291b81c0762) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨192,208,384,416,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 26137 :=
  Segment.checked (readColumns 256 0x27f0f87b81c0b139fc3e1ee0702d0e811088381c0b73a0c762ce0702e8e852485b81c0bd3a1c9a0ae0702fce892680381c0c23a2c99f8e070310e8b257cb81c0c73a2c91ece070324e89247a381c0cb3a1c91e4e070334e852478381c0d03a0cce672577381c0d249fc95d8e070350e7d2475381c0d539ec8dd2e070360e792173381c0da39dc79c8e070370e751a19cc6066b1a198475568825aa0857a7d1621e4596761689cc5b07116e9bc5c06e172b81c06c274381c06b275381c06b276381c06a277b81c06a278b81c06a279b81c06a27ab81c06a27bb81c06a27d381c06b27e381c06c27f381c06d280381c06e281381c06f282381c071283381c073283b81c075284381c078284b81c07b285381c07d285b81c080285b81c083285b81c086285b81c089285b81c08d285381c090284b81c093283b81c097283381c09a282381c09e280b81c0a227fb81c0a727e381c0ab27cb81c0b027b381c0b5279381c0bb29a485dee070304e731b76381c0c839e459d0e070344e7f101a0c2c687041a23f4688f21a2ba068ce11a3381c0dc2a3b81c0d82a3b81c0d52a3b81c0d12a3b81c0ce2a3b81c0ca2a3b81c0c72a3b81c0c42a3b81c0c12a3381c0bf2a2b81c0bc2a2381c0ba2a1b81c0b82a1381c0b62a0b81c0b42a0381c0b229fb81c0b029eb81c0ae29e381c0ad29d381c0ab29c381c0aa29b381c0a929a381c0a8298b81c0a7297b81c0a6296381c0a6295381c0a5293b81c0a5292381c0a4290b81c0a428f381c0a428db81c0a428c381c0a428ab81c0a4288b81c0a4287381c0a5285381c0a5283b81c0a5281b81c0a627fb81c0a627db81c0a727b381c0c46229cde2e07031188a8375b81c0d369b158aaa471381bcac26d2bc5b2b2172b81c0b6274b81c0b9276381c0bd277381c0c1277b81c0c4278381c0c8278381c0cc278381c0d1276b81c0d727338840000000000000000000000000000000000000001c6e0703789dce0703609eae0703549f6e07034ca02e070344a0ee07033ca18e070330a22e070324a2ce070318a38e070308a40e0702f8a4ae0702e0a54e0702c0a5ee07029ca66e070288a70e07027ca78e070274a80e07026ca88e07026ca90e070268a98e070268a9ee070268aa4e070268aace07026cab2e07026cab8e070270abce070278ac0e07027cac6e070284acae070288acee070290ad2e070298ad4e0702a0ad8e0702a8adae0702b4adee0702bcae0e0702c8ae2e0702d0ae4e0702dcae6e0702e8ae8e0702f8ae8e070304aeae070314aeae070324aeae070334aeae070344aeae070358aeae07036caeae41ba3c06e6f71b9be86e3369b3edcee07034d2e1369b3f1d8e07032d2df359abf1e6e0703112db269340e06f178b81c0bf5b649a4d0381b81c0ba4b54964b0281381c0b64b449248e0702c8ecf2391b81c0ae3b248a44e0702acec52190b81c0a83afc7e3ee070294ebb1e8f381c0a23acc7238e070280ead1b8db81c09d3a9b81c09b2a7b81c0992a5b81c0972a3b81c0952a1381c09329f381c09129cb81c08f29a381c08d297b81c08b295381c088292b81c086290381c08428e381c08328c381c08328ab81c082289381c0822) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨192,208,416,448,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 27456 :=
  Segment.checked (readColumns 256 0x29ee07028caa0e07029caa2e0702a8aa4e0702b8aa7198cb81c0b13aa46a34e0702d0eab1a8d381c0b73aac6a34e0702e8ead1b8dbf5fae0702f52af1b8dc3218fd7eb81c0c05abcce672190c3dfce07030d6af3399c8643188c43df0e070319aad0f7a381c0c93ab439e2e070330eab0e77381c0ce3aacc6630d75b81c0d14aa4c2610c74b81c0d44aa42dcee07035cea70972381c0db3a94146a3001a83f069efa1a6be0696f81a53e068ef91a2bed52912a13f568892a03fd788429ec09868029cc15927d29ac219e7a298435a878293c61ae7726d9d85c6e0701d49c8e0701d09cce0701d09d0e0701d09d6e0701d09dae0701d49dee0701d49e2e0701d89e6e0701dc9ece0701e09eee0701ec9f2e0701f49f4e0702009f8e0702089fae0702149fce0702209fce07022c9fee0702349fee0702409fee07024c9fee0702589fee0702649fce0702749fae0702809f8e07028c9f6e07029c9f2e0702ac9f0e0702bc9ece0702cc9e6e0702e09e2e0702f49dce07030c9d8e0703249d0e070348a631a19b4446730a19dc0867af819f3b8680e61a0b80682e07036ca84e070360a86e070350a86e070340a88e070334a88e070328a88e07031ca88e070310a88e070304a88e0702f8a88e0702eca86e0702e0a86e0702d4a84e0702cca82e0702c0a80e0702b8a7ee0702b0a7ce0702a8a78e0702a0a76e07029ca72e070294a6ee070290a68e07028ca64e070288a60e070284a5ae070280a54e07027ca50e07027ca4ae070278a44e070278a3ee070274a38e070274a30e070274a2ae070270a22e070270a1ce070270a14e070270a0ce070270a04e0702709fae0702709f0e0702749e6e0702fd7e9d376381c0d068301809f471381c0de6f371b8d86c341a0c060281db6a216da905d0e07029c9dae0702a49e0e0702b09e6e0702bc9ece0702c49f0e0702d09f2e0702dc9f6e0702e89f6e0702f49f8e0703049f8e0703109f8e0703209f6e0703349f2e0703489eae0703609dce21000000000000000000000000000000000071b81c0de276381c0d9279381c0d627bb81c0d427eb81c0d2281381c0d0283b81c0cf286381c0ce288b81c0cc28b381c0ca28db81c0c7290381c0c4292b81c0c1295381c0bd297381c0b8299b81c0b429bb81c0af29e381c0aa2a0381c0a72a2381c0a52a3b81c0a32a5b81c0a22a7b81c0a22a9381c0a12aab81c0a12ac381c0a22adb81c0a32af381c0a42b0381c0a62b1381c0a72b2381c0a82b3381c0aa2b4381c0ac2b5381c0ae2b5b81c0b02b6b81c0b22b7381c0b42b7b81c0b72b8381c0b92b9381c0bc2b9b81c0bf2b9b81c0c22ba381c0c52bab81c0c92bab81c0cd2bb381c0d12bb381c0d52bb381c0db2bb38c6ecf01bb3d86eaf91ba4da6cf973b81c0d24b9cda6cf976b81c0ca4b94a65304823edf6f279381c0c36b8d3299289441208e0702f56e14ca64a2510482381c0b85b749e4f0381b81c0b34b6c9a4ce0702bced72592b81c0ab3b4c9248e07029cecf2391b81c0a43b248a44e070280ec52190b81c09d3afb81c09a2aeb81c0972ad381c0952abb81c0922aa381c08f2a8381c08d2a6b81c08a2a5381c0872a3381c0852a1b81c08229fb81c08029db81c07d29b381c07a298b81c078296381c077294381c075292381c074290381c0732) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨192,208,384,416,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 28152 :=
  Segment.checked (readColumns 256 0xa7c5e2ee0702b4ea1188c381c0b03a8c6230e0702ccea5198cb81c0b53a9c6632e0702e0ea91a87381c0bb3aa4e2711d83b81c0bd4aace6732b95c7a06e0703016ab1e7fb81c0c23aa479f8e070314ea91e7cb81c0c73a9c79eee070328ea7389c479e8e0703312a51f79381c0ce3a8c79dee070340ea31d76b81c0d33a846dd6e07036db6d54a7c61d0e070360e9d1572b81c0db3a744138862a6c35507e2a5c355e782a4c396c742a343d78712a2441846e2a0c49906b29f4519c6929d45da66729ac6db065297489ba6427018c5c8e0701889cee0701849d4e0701849d8e0701809dce0701809e0e0701809e4e0701849e8e0701849ece0701889f0e0701889f6e07018c9fae0701909fee070194a02e070198a06e0701a0a0ae0701aca0ce0701b4a0ee0701c0a10e0701cca12e0701d4a12e0701e0a14e0701eca14e0701fca14e070208a14e070214a12e070224a12e070230a10e070240a0ce070250a0ae070260a06e070270a02e0702809fce0702949f6e0702a89f2e0702c09ece0702d4a5d2a79381c0bc39c47ddee070310e791875381c0ce39fc446850a1a1c10688fd1a2bd068cec1a3b9868ee11a4381c0dd2a4381c0d92a4381c0d52a4381c0d22a4381c0ce2a4381c0cb2a4381c0c82a4381c0c52a3b81c0c32a3b81c0c02a3381c0be2a2b81c0bc2a2381c0ba2a1381c0b82a0b81c0b62a0381c0b429f381c0b229eb81c0b029db81c0af29cb81c0ae29bb81c0ad29ab81c0ac299381c0ab298381c0aa296b81c0aa295b81c0a9294381c0a9292b81c0a8291381c0a828fb81c0a828e381c0a828cb81c0a828b381c0a8289381c0a8287b81c0a8285b81c0a8284381c0a9282381c0a9280381c0a927db81c0aa27bb81c0c562aa8de4e0703198cac376381c0d46a31d8ead471381bab026cacc5aeb6172381c0ba274381c0be275b81c0c2276b81c0c5277381c0c9277b81c0cd277381c0d2276381c0d7200000000000000000000000000000000000000000072381c0dd278b81c0d727cb81c0d3280381c0d0283381c0ce286381c0cc289381c0ca28bb81c0c828e381c0c5290b81c0c2293381c0bf295b81c0bb298381c0b729ab81c0b129cb81c0ac29f381c0a72a1381c0a32a3381c0a12a5381c09f2a7381c09e2a8b81c09d2aab81c09d2ac381c09d2adb81c09d2afb81c09d2b0b81c09e2b2381c0a02b3381c0a12b4b81c0a22b5b81c0a42b6b81c0a62b7b81c0a82b8381c0aa2b9381c0ac2b9b81c0ae2bab81c0b12bb381c0b32bbb81c0b62bc381c0b92bcb81c0bc2bd381c0bf2bd381c0c32bdb81c0c62bdb81c0ca2bdb81c0ce2bdb81c0d32bdb81c0d82bdb81c0dd2bdb986f4f11bd3e06f2fc1bc3f9d0e070344eef3a9d3f9dce0703212eb399cbf9e8e0703092e92a954160af279381c0bc5b94a6530482381c0b74b8d3299289441208e0702c96df2793c0e06e0702b92db2693381c0aa3b5c964ae07029ced32492381c0a33b3c8e46e070280ecb2291381c09d3b148642e07026cebf1f8fb81c0983ae47a3ce070254eb2e07024caace070240aa4e070234a9ee07022ca96e070220a8ee070214a84e070208a7ae0701fca6ee0701f0a5ee0701e4a50e0701dca44e0701d4a3ce0701d0a34e0701cca2ee0702a552723) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)

def b35 : Box := ⟨192,208,384,416,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b35c0 : Segment b35 0 256 28229 :=
  Segment.checked (readColumns 256 0xa946632e0702b0ea7198cb81c0af3aa46a34e0702c8eab1a8d381c0b53ab4722ce0702dceaf2186b81c0ba3ac4f67b2283b81c0bc4ac48a06e0702fceb12280381c0c13ac489fae070310eb1227d381c0c63ac4f279217c381c0c84abc85eae07032ceaf2179b81c0cd3ab481e0e070340ead1e77381c0d23aac71d6e070369b4d44aac65d0e070371b8d74aa455cae07036cea910511ecaa70d551d4aa50c589c4aa10c5b9b4a9d0c5e9a8a990d619a0a950e64998a910f67190a8b1169988a85136c180a7f156e17ca791970178a6f1d72381c05d39848dcee070170dd2e0701709d6e0701709dae0701709dee0701709e2e0701709e6e0701749eae0701749eee0701789f2e07017c9f6e0701809fae0701849fee07018ca02e070194a06e07019ca08e0701a8a0ae0701b0a0ce0701bca0ce0701c8a0ee0701d4a0ee0701e0a10e0701f0a10e0701fca0ee070208a0ee070218a0ce070228a0ce070238a08e070248a06e070258a04e070268a00e07027c9fce07028c9f8e0702a49f2e0702b89ece0702d09e6e0702ec9dee07030ca692275381c0cd39d46067b1019fc24683021a13e8686f21a23ac68ae61a2b8468ce070374a8ce070368a8ce070358a8ee07034ca8ee070340a8ee070330a8ce070324a8ce07031ca8ae070310a88e070308a86e070300a84e0702f8a82e0702f0a80e0702e8a7ee0702e0a7ce0702d8a78e0702d0a76e0702cca72e0702c4a6ee0702c0a68e0702bca64e0702bca60e0702b8a5ae0702b4a56e0702b4a50e0702b0a4ae0702b0a44e0702b0a3ee0702aca38e0702aca32e0702aca2ce0702aca26e0702aca1ee0702b0a18e0702b0a10e0702b0a08e0702b0a00e0702b49f8e0702b49eee07031d8ead379381c0c763ab8dd8e070355aac964ac51c4e06eacc9b0b716b2e85c6e0702f89cee07030c9d4e07031c9d8e0703289d8e0703389d8e0703489d6e07036080000000000000000000000000000000000000000001c8e0703749e4e0703589f4e070348a02e07033ca0ee070334a1ae07032ca26e070324a32e07031ca3ce070318a46e07030ca52e070304a5ae0702f8a64e0702eca6ee0702dca78e0702cca80e0702bca88e0702aca92e07029ca9ae070294aa0e07028caa8e070284ab0e070280ab6e070280abce070280ac2e070280ac8e070284acee070288ad2e07028cad6e070290adce070298ae0e07029cae2e0702a4ae6e0702acaeae0702b8aece0702c0af0e0702c8af2e0702d4af4e0702e0af6e0702ecaf8e0702f8afae070304afae070310afce070320afce070330afce070340afce070354afce070368afce01beba06faf21be3e86f6fe1bd409d0e070344ef33e9f40ddce0703212f13d9ec0de6e0703052ed3c9e409f4e0702ed2eb2a954160ae0702d92e74ea74a6530482381c0b25b8ca2510482381c0ae4b7c9e4f0381b81c0aa4b6c9a4ce070298ed72592b81c0a33b4c9248e070280ecd2391b81c09d3b248a44e070268ec32090381c0973af47e3ee070254eb51d8eb81c0923abc6e36e07023cea7198cb81c08d3a7c5e2ee070228e97158ab81c0873a3381c0842a0b81c08129d381c07e299b81c07b296381c078293381c075290b81c07428eb81c07228d381c0a9549c4e2ee0702a1506f3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b35_ok : Covered b35 := finish b35c0 (by decide)

def b36 : Box := ⟨192,208,416,448,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b36c0 : Segment b36 0 256 27519 :=
  Segment.checked (readColumns 256 0xa9381c0a62aa381c0a92aac6a34e0702b0eaf1b8db81c0af3ac47238e0702c8eb51d8eb81c0b43adc763ae0702dceb91e8f43a1cff7fb81c0ba5aecea751883381c0bd4aecee772a9546600e0703016bd187e381c0c23af45df0e070314ebd167ab81c0c83af455e4e07032cebd399cc55dee0703352bd1476b81c0d03aec49d4e07034cebb1074381c0d63aec31cae070368eb9081ae4086b6fe1ad3ec6b2f91abbe06acf752218aa8f7571fcaa6f85b1e8aa2f95e1dca9efa611d0a98fc641c4a94fd669bca90ff691b4a8b026b1b0a83076c1aca7b0d6e1a8a711371b81c06a398471cae0701a8dcee0701a89d2e0701a89d6e0701ac9dae0701ac9dee0701b09e2e0701b49e6e0701b89eae0701c09ece0701cc9f0e0701d49f2e0701e09f4e0701ec9f6e0701f89f8e0702049fae0702109fae07021c9fce0702289fce0702389fce0702449fce0702509fae0702609fae0702709f8e07027c9f6e07028c9f4e07029c9f0e0702b09eee0702c09eae0702d49e6e0702ec9e0e0703049dae0703209d2e07034480025b1419942466afe19c3d0672ec19db98678e119eb81c0dd29f381c0d929fb81c0d62a0381c0d22a0381c0cf2a0b81c0cc2a0b81c0c92a0b81c0c62a0b81c0c32a0b81c0c02a0381c0bd2a0381c0bb29fb81c0b829fb81c0b629f381c0b329e381c0b129db81c0b029cb81c0ae29c381c0ad29b381c0ab29a381c0aa298b81c0a9297b81c0a8296b81c0a7295381c0a7293b81c0a6292b81c0a5291381c0a528fb81c0a428e381c0a428cb81c0a428ab81c0a4289381c0a3287381c0a3285381c0a3283381c0a3281381c0a327f381c0a327cb81c0c26128cde6e07030984a4376b81c0d26930d86a5471381bca726d2a45b0ac173b81c0af275b81c0b2277b81c0b5279381c0b727a381c0ba27b381c0bd27bb81c0c027c381c0c327c381c0c727c381c0cb27bb81c0cf27ab81c0d5278b81c0dc2000000000000000000000000000000000000071b81c0de277381c0d827a381c0d427d381c0d227fb81c0d0282b81c0ce285381c0cd288381c0cc28ab81c0cb28d381c0ca28fb81c0c8292b81c0c7295381c0c5297b81c0c2299b81c0c029c381c0bd29eb81c0b92a0b81c0b62a2b81c0b22a4b81c0af2a6b81c0ac2a8b81c0aa2aab81c0a82ac381c0a72adb81c0a72af381c0a72b0b81c0a82b2381c0a82b3381c0a92b4381c0ab2b5381c0ac2b6381c0ae2b7381c0af2b8381c0b12b8b81c0b32b9b81c0b52ba381c0b82bab81c0ba2bb381c0bd2bbb81c0bf2bc381c0c22bcb81c0c52bd381c0c92bd381c0cc2bdb81c0d02bdb81c0d42bdb81c0d92be3806f6e81bdbcc6f6fa1bd3f86f30173b81c0d23bc4f67b0276b81c0c94bbcf67b0379381c0c24bacf279037cb81c0bc4ba53e9f2a954160af279381c0b76b94a6530482381c0b24b84a2510482381c0ae4b7d9acd5daed2e972793c0e06e0702a9edb2693381c0a63b54964ae07028ced12492381c0a03b2c8a44e070270ec52190b81c09a3afc7e3ee07025ceb91e8f381c0943ac381c0912aab81c08e2a8b81c08c2a6b81c0892a4381c0862a2381c08429fb81c08129db81c07e29b381c07b298b81c078296381c076294381c074292381c073290b81c07128f381c06f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b36_ok : Covered b36 := finish b36c0 (by decide)

def b37 : Box := ⟨192,208,448,480,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b37c0 : Segment b37 0 256 28492 :=
  Segment.checked (readColumns 256 0x29ce070254a9ee070264aa0e070274aa2e070284aa2e070294aa4e0702a0aa4e0702b0aa6e0702c0aa6e0702ccaa6e0702dcaa6e0702e8aa6e0702f8aa7198cb81c0c23a9c6632e070314ea5198cbf1f8e0703252a5198cbf1f8e0703352a3188c3f1f8ee77381c0d15a83c5d0e070354e9f20903c5c6e07036929d1f8fbc4a98f01a5bac692e31a3b8068ae070374a86e070370a82e07036ca7ee07036ca78e070370a74e070374a6ee019a388660e8195bb864cf718f4045c4e0703789c6e0703749c8e0703709cae07036c9cce0703689cee07036174a4374381c0d761a7cdd2e070361b0d46a33d9ebe5f2719d4e0702689d6e0702709d8e0702789dae07027c9dee0702849e2e0702889e6e07028c9eae0702949ece0702989f0e07029c9f2e0702a09f4e0702a89f6e0702ac9f8e0702b49f8e0702b89f8e0702c09f8e0702cc9f6e0702d4a3b137cb81c0b7392435eee0702e8e510a7ab81c0bd395c21e4e070304e5d0777b81c0c5398c6e370676381c0c949a472390574b81c0cf49bc15cae070354e750219e3f867cf819fbc0680e31a0b81c0dc2a1381c0d72a1b81c0d32a2381c0d02a2381c0cc2a2b81c0c82a2b81c0c52a2b81c0c22a2b81c0be2a2b81c0bb2a2b81c0b82a2b81c0b52a2b81c0b22a2381c0af2a2381c0ac2a1b81c0a92a1b81c0a62a1381c0a42a0b81c0a12a0381c09f29fb81c09c29f381c09a29e381c09829d381c09629c381c09429bb81c09229ab81c091299381c08f298381c08e296b81c08d295381c08c293b81c08b292381c08a290b81c08a28f381c08928d381c08928bb81c088289b81c088287b81c087285b81c087283b81c087281b81c08727f381c08727cb81c087279b81c087276b81c087271381c0db6db55aaca652d1688866ea245c6e07022c9d6e0702309e0e0702389eae07023c9f2e0702449f8e07024c9fee070254a04e07025ca08e070264a0ce07026ca10e070274a14e070280a16e070288a1ae070290a1ce07029ca1ee0702a8a1ee0702b0a20e0702bca20e0702c8a20e0702d8a1ee0702e4a1ee0702f4a1ce070300a1ae070314a16e070324a10e070338a08e0703509fce07036c800000000000000000000001c4e0173b81c0db275381c0d9276b81c0d8278b81c0d727ab81c0d627cb81c0d527eb81c0d3280b81c0d0283381c0cd285381c0ca287b81c0c5289b81c0be28c381c0b428e381c0ab290381c0a7292b81c0a4294b81c0a2296b81c0a1298b81c0a029ab81c0a029cb81c09f29eb81c09f2a0381c09f2a2381c09f2a3b81c0a02a5381c0a12a6381c0a22a7b81c0a42a8b81c0a52a9b81c0a62aab81c0a82abb81c0a92acb81c0ab2adb81c0ad2aeb81c0af2af381c0b12b0381c0b32b0b81c0b52b1b81c0b82b2381c0bb2b2b81c0bd2b3381c0c12b3b81c0c42b4381c0c72b4b81c0cb2b4b81c0cf2b5381c0d42b5381c0da2b5ba06d6ee1b5cae56ec2b5c964b02813c5e2ec763a1d0e07034ded748a44964b02813c5e2e07032dad52592c0a04e0703112d52592b81c0be3b4c9248e0702e0ed12492381c0b43b3381c0af2b2b81c0ab2b1b81c0a72b1381c0a32b0381c0a02af381c09c2ae381c0992ad381c0962ac381c0932ab381c0902aa381c08d2a9381c08b2a7b81c0882a6b81c0862a5b81c0832a4381c0812a3381c07e2a1b81c07c2a0381c07a29eb81c07829cb81c07729ab81c075299381c074297381c0732) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b37_ok : Covered b37 := finish b37c0 (by decide)

def b38 : Box := ⟨192,208,448,480,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b38c0 : Segment b38 0 256 28108 :=
  Segment.checked (readColumns 256 0xa9b81c0962aa381c09a2aab81c09e2ab381c0a22abb81c0a52ac381c0a92ac381c0ad2acb81c0b02ad381c0b42ad4763ae0702dceb51d8eb81c0bb3adc763ae0702f8eb71d8eb81c0c23ad4763afe7f381c0c54ad4763afe7f381c0c94ad4a653108841208fe7f3e1e4e070335eb2f976381c0d13ac3e5cee070354eaef872381c0da3abbe06acf41aabbc6a6e91a938c6a0e01a7b8069ae070378a96e070378a92e070378a8ee01a2380684e319fb98678eb19c3c4668f71983fdc4e070378e530772381c0dc5827923d1472b81c0db5b2611cee0703657694374381c0d85fa48dd2e0703598890375381c0d566a38dd8e070359accc662dd6e8d576b81c08d277381c08e277b81c091278381c093278b81c095279381c098279b81c09a27a381c09c27ab81c09e27b381c0a027bb81c0a227bb81c0a327c381c0a527c381c0a827c381c0aa27c381c0ac27bb81c0ae27b381c0b127ab81c0b427a381c0b7279b81c0bb278b81c0be277b81c0c3276381c0c7275381c0cd273b81c0d4296c506650c19ac14670fd19d3c8676e719eb8067ce07036ca7ee07035ca80e070350a80e070340a82e070330a84e070324a84e070318a84e07030ca86e0702fca86e0702f0a86e0702e4a84e0702d8a84e0702d0a84e0702c4a82e0702b8a82e0702aca80e0702a4a7ee070298a7ce070290a7ae070284a76e07027ca74e070274a70e070270a6ce070268a68e070260a64e07025ca60e070258a5ae070254a54e070250a4ee07024ca48e070248a42e070244a3ce070244a36e070240a2ee070240a28e07023ca20e07023ca18e07023ca10e070238a06e0702389fee0702389f2e0702389e8e0702e1708f376b81c0b85c23cdc4e070379bcdb6db59accc662e1709076e2445c093175381c094278381c09627a381c09827c381c09a27db81c09c27f381c09e280381c0a0281b81c0a2282b81c0a4283381c0a7284381c0a9284b81c0ac285381c0ae285b81c0b1285b81c0b4286381c0b7286381c0ba285b81c0be285b81c0c1285381c0c5284381c0ca283381c0ce281b81c0d427fb81c0da27bb9040000000000000000000000001c4e0703789d2e0703689d8e07035c9e0e0703589e8e0703509f0e07034c9f8e070348a02e070344a0ae070340a14e07033ca1ee070334a28e07032ca30e070320a3ae070310a44e070300a4ce0702eca56e0702d8a5ee0702c4a68e0702b4a70e0702a8a78e0702a0a80e070298a86e070294a8ee070294a94e070294a9ce070294aa2e070298aa6e07029caaae0702a0ab0e0702a4ab4e0702a8ab8e0702b0abce0702b4ac0e0702bcac2e0702c4ac6e0702ccacae0702d4acce0702dcacee0702e4ad2e0702ecad4e0702f8ad6e070304ad8e070310adae07031cadce07032cadce070338adee07034cadee070360ae0e070378ae0ec1b83cc6e13198bc8ae13198bc9cee07034d2df2793c0e06f178b81c0ca5b7c9e4f0381b81c0c34b749e4f0381b81c0bd4b6c9a4ce0702dced92693381c0b23b5c964ae0702b8ed32492381c0aa3b4381c0a62b3381c0a22b2381c09e2b1381c09b2b0381c0972af381c0942adb81c0912acb81c08e2ab381c08b2aa381c0892a8b81c0862a7b81c0832a6381c0802a5381c07e2a3b81c07b2a2381c0792a0b81c07629eb81c07429cb81c07329ab81c071298b81c070297381c06f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b38_ok : Covered b38 := finish b38c0 (by decide)

def b39 : Box := ⟨192,208,480,512,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b39c0 : Segment b39 0 256 28502 :=
  Segment.checked (readColumns 256 0x2a8e07023caaae07024caace070258aaee070268ab0e070278ab2e070284ab2e070294ab4e0702a4ab6e0702b4ab6e0702c0ab8e0702d0ab8e0702e0ab8e0702f0ab91e8f381c0c03ae47a3ce070310eb91e8f381c0c93adc763afe7f381c0cd4adc763afe7f3bddee0703496b4eb72b81c0d93acbb06b0ed1abb946ace070370aaae070364aa6e070358aa2e070350aa0e070348a9ce070344a98e070340a94e07033ca90e07033ca8ce07033ca86e070340a82e070344a7ce070348a76e070350a70e070358a6ae070364a64e070370a5ce07036ca52ed73b81c0da391bedd0e070364e310b74b81c0d8374b81c0d7275381c0d6275b81c0d5276381c0d4276381c0d4276b81c0d4276b81c0d3277381c0d3277381c0d96cb44ddce07032c9dee0703189dee0703089dee0702fc9dee0702f89e0e0702f49e0e0702f49e0e0702f49e0e0702f89e0e0702fc9e0e0703009dee0703089dce0703109dae0703189d6e0703249d4e0703349d0e0703449cae07035ca4313194c2465d011983e8666ee19ab8c66ce070374a70e070364a72e070354a76e070344a78e070338a78e070328a7ae07031ca7ce07030ca7ce070300a7ee0702f4a7ee0702e8a7ee0702dca7ee0702d0a7ee0702c4a7ee0702b8a7ce0702aca7ce0702a0a7ae070294a7ae070288a78e070280a76e070274a72e07026ca70e070264a6ce07025ca68e070254a66e07024ca62e070244a5ce070240a58e070238a54e070230a4ee07022ca4ae070228a44e070220a3ee07021ca38e070218a32e070214a2ae070210a22e070210a1ae07020ca12e07020ca08e0702089fee0702089f4e0702089e8e0702089dae0702089c4e07036db6d56ab2592b158a099ba83171b81c084276381c085279381c08627bb81c08827db81c08927fb81c08b281381c08c282b81c08e284381c090285b81c091286b81c093287b81c095288b81c097289b81c09928ab81c09b28b381c09d28c381c0a028cb81c0a228d381c0a428db81c0a728db81c0a928e381c0ac28e381c0af28e381c0b228e381c0b528e381c0b828db81c0bc28cb81c0c028c381c0c428ab81c0c8289b81c0cc287b81c0d0285b81c0d5283381c0db27eb8c400000000000000001cae07036c9cce0703689d0e673391c8e0703611d2e472381c0d7375395cae070358dd8e0703589dee0703549e6e0703549eee0703509f8e070350a02e07034ca0ce070348a16e07033ca20e070330a2ae070324a34e070310a3ee0702fca48e0702e4a50e0702d0a5ae0702c4a62e0702b8a6ae0702b4a72e0702aca7ae0702a8a80e0702aca86e0702b0a8ce0702b0a92e0702b4a96e0702b4a9ae0702b8a9ee0702bcaa2e0702c0aa6e0702c8aaae0702ccaaee0702d0ab2e0702d8ab6e0702e0ab8e0702e8abce0702f0abee0702f8ac0e070304ac4e07030cac6e070318ac8e070324acae070334acce070344acce070354acee07036cad0e81b43bc6d0ed1b44a6530a853e9f4f2793b9dceb74b81c0d48b44924902813c5e2e0703316d1249240a04e0703152d1249240a04e0702fd2cf2391b81c0ba3b3c8e46e0702d4ecd2391b81c0b03b2b81c0ab2b2381c0a72b1381c0a22b0b81c09e2b0381c09a2af381c0972ae381c0932adb81c0902acb81c08d2abb81c08a2aab81c0872a9381c0852a8381c0822a7381c07f2a6381c07d2a5381c07a2a3b81c0782a2381c0762a0b81c07429f381c07229db81c07029c381c06f29a381c06e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b39_ok : Covered b39 := finish b39c0 (by decide)

def b40 : Box := ⟨192,208,480,512,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b40c0 : Segment b40 0 256 28181 :=
  Segment.checked (readColumns 256 0xac381c08f2ad381c0932adb81c0962ae381c09a2aeb81c09e2af381c0a22afb81c0a52b0381c0a92b0b81c0ad2b1381c0b02b1381c0b42b1b81c0b82b1c8642e0702f0ec72190b81c0c03b1c86430080381c0c44b1c86430080381c0c84b1c864300803c1e0e0703356c4f275381c0d23b14a652f172381c0d94b0ca652f22b0bc06c0ea1afb806bae07036cab8e070360ab6e070358ab2e070350ab0e07034caace070348aa8e070344aa4e070344aa2e070344a9ce070348a98e07034ca94e070350a8ee070358a8ae070360a84e070368a7ee07036ca76e070368a710c863d9eceb75b95cae070361a66f275381c0d73973f5d6e070354e510876381c0d4376b81c0d3277381c0d2277b81c0d1278381c0d0278381c0d0278b81c0d86c351a8d26933d5e4e07035daecd379381c0d369b18de4e0703009e6e0702f09e6e0702e49e6e0702e09e6e0702dc9e6e0702dc9e6e0702e09e6e0702e09e6e0702e49e4e0702ec9e4e0702f09e2e0702f89e0e0703049dee0703109dae07031c9d8e07032c9d2e07033c9cce07035480023f1119340c656f61973ac662e3199b81c0de29ab81c0da29b381c0d629c381c0d329cb81c0cf29d381c0cc29db81c0c829e381c0c529e381c0c229eb81c0bf29eb81c0bc29eb81c0b929eb81c0b629eb81c0b329e381c0b029e381c0ad29db81c0aa29db81c0a829d381c0a529cb81c0a329bb81c0a029b381c09e29a381c09d299381c09b298381c099297381c097296381c096295381c094294381c093292b81c091291381c090290381c08f28e381c08e28cb81c08d28ab81c08c289381c08b287381c08b284b81c08a282b81c08a280381c08a27db81c08927ab81c0b55aa24ddce0702289c6e070379bcdb6db59accb65ad56a8a76ea2c5c4e0702309d6e0702349e2e07023c9ece0702409f4e0702489fce07024ca02e070254a08e070258a0ee070260a12e070268a16e070270a1ce070278a1ee070280a22e070288a24e070290a28e07029ca2ae0702a4a2ce0702b0a2ce0702b8a2ee0702c4a2ee0702d0a2ee0702dca2ee0702e8a2ee0702f4a2ce070300a2ce070310a28e070320a22e070334a1ee070344a16e070358a0ce0703709fce51000000000000000000071381c0de273381c0da274b91c8e070360dd6e572b81c0d6376399cce070354ddce773b81c0d4378b81c0d327a381c0d227c381c0d227e381c0d1280b81c0d1283b81c0d0286381c0d0289381c0d028bb81c0cf28e381c0cd290b81c0ca293381c0c7295b81c0c4298381c0c029a381c0bc29c381c0b829e381c0b52a0381c0b22a2381c0b12a4381c0b12a5b81c0b12a6b81c0b12a8381c0b12a9381c0b22aa381c0b22ab381c0b32ac381c0b42ad381c0b52ae381c0b72af381c0b82b0381c0ba2b0b81c0bb2b1b81c0bd2b2381c0bf2b2b81c0c22b3b81c0c42b4381c0c72b4b81c0ca2b5381c0cd2b5381c0d02b5b81c0d42b6381c0d92b63806daed1b6bcc6db30983ccadb30983cdcee07034d2db269340e06fa7d3d5eaf178b81c0cb7b6d2693269340e06e0703116d9269340e06e0702f92d9269340e06e0702e52d72592b81c0b33b54964ae0702bced32492381c0aa3b4381c0a52b3b81c0a12b2b81c09d2b2381c0992b1381c0952b0381c0912af381c08e2ae381c08b2acb81c0882abb81c0852aab81c0822a9b81c07f2a8381c07c2a7381c07a2a5b81c0772a4b81c0752a3381c0722a1381c07029fb81c06e29e381c06c29c381c06b29ab81c0692) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b40_ok : Covered b40 := finish b40c0 (by decide)

def b41 : Box := ⟨192,208,448,480,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b41c0 : Segment b41 0 256 28133 :=
  Segment.checked (readColumns 256 0xabb81c0982ac381c09c2ad381c0a02adb81c0a32ae381c0a72aeb81c0aa2af47e3ee0702b8ebf1f8fb81c0b13b048240e0702d0ec32090381c0b83b0c8240e0702ecec52190c0200e0702f92c52190c0200e0703092c52190c422100803c1e0e070315ac555aad26933198c66330d86c1e0f017a381c0c99b0c05dee070330ec33098401d6e0703412c33098401cee0703512c0ff72381c0da3b03f06bef81af3c86baed1ae3a06b4e41acb886aee11ab3806a8e01a93806a2e11a7b8c698e51a53a552982a3bb564902a23cd6e8c2a03e5c6e070375748949e3fdcae07036d7a8749c415cce0703697e85499c35d0e0703618483495c59d4e0703598c82475b81c0d465a08ddae070355aac964ac56281577381c0d56ab2592b158a055e0e0702049e2e07020c9e4e0702189e6e0702209e8e07022c9eae0702389ece0702409ece07024c9eee0702589eee0702609f0e07026c9f0e0702749f0e0702809f0e0702889f0e0702949f0e07029c9f0e0702a89eee0702b49ece0702c09eae0702d09e8e0702e09e4e0702f09e0e0703009dce0703149d6e07032c9d0e07034c8002550f197c10664f819abb866ee719cb84674e070374a76e070364a7ae070354a7ae070348a7ce070338a7ee07032ca7ee070320a80e070310a80e070304a80e0702f8a80e0702eca80e0702e4a7ee0702d8a7ee0702cca7ce0702c0a7ce0702b8a7ae0702aca78e0702a4a74e07029ca72e070294a6ee07028ca6ce070284a68e070280a64e070278a5ee070274a5ae070270a54e07026ca4ee070268a48e070268a42e070264a3ce070260a36e070260a30e07025ca28e07025ca20e070258a18e070258a10e070258a08e0702549fee0702549f4e0702549e8e0702ed7696376b81c0ce672ed7696471b81c0de6f371b8d76bb399cbc5e25ddb69916ea685d2e0702709dee0702789e6e0702809eee0702889f4e0702909f8e07029c9fee0702a4a02e0702aca06e0702b8a08e0702c0a0ae0702cca0ce0702d4a0ee0702e0a0ee0702eca0ee0702fca0ee070308a0ee070318a0ae070328a08e07033ca02e0703509fce0703689eee31000000000000000000000000000071b81c0de275381c0d9277b81c0d6279b81c0d427bb81c0d227db81c0d1280381c0d0282b81c0cf285381c0ce287b81c0cd28a381c0cd28cb81c0cc28f381c0ca291b81c0c8294381c0c6296381c0c3298b81c0c029b381c0bc29d381c0b929f381c0b52a1381c0b22a3381c0af2a5381c0ad2a6b81c0ab2a8b81c0aa2aa381c0aa2abb81c0ab2acb81c0ac2ae381c0ac2af381c0ad2b0381c0ae2b1381c0b02b2381c0b12b3381c0b32b4381c0b42b4b81c0b62b5b81c0b82b6381c0ba2b6b81c0bc2b7b81c0bf2b8381c0c12b8b81c0c42b9381c0c72b9381c0ca2b9b81c0ce2ba381c0d22ba381c0d62bab81c0db2bab906eaf01babdc6eaf91ba4da6cf973b81c0d24ba4da6cf977381c0c94b9ca65304823edf6f279381c0c26b9d3a9d2994c1208e0702f16e54da6ca6530482381c0b65b84a250e0702c4edf2793b81c0ad3b6c9a4ce0702a0ed92693381c0a43b54964ae070284ed12492381c09d3b2b81c0992b1b81c0962b0b81c0932af381c0902adb81c08d2acb81c08a2ab381c0872a9b81c0842a8381c0812a6b81c07e2a5381c07b2a3b81c0792a2381c0762a0381c07329e381c07129c381c06f29a381c06e298381c06c296381c06a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b41_ok : Covered b41 := finish b41c0 (by decide)

def b42 : Box := ⟨192,208,448,480,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b42c0 : Segment b42 0 256 28241 :=
  Segment.checked (readColumns 256 0xadb81c09b2aeb81c09e2af381c0a12b0381c0a52b0c8240e0702a0ec72190b81c0ab3b248a44e0702b8ecb2291381c0b23b348e46e0702d4ecf2391c0602e0702e12d1249240a04e0702ed2d1249240a04e0702f92d3399cc8643158ac25fae070309ad30a7bb81c0c53b4c25e4e070320ed3389c421dce0703312d3389c41dd6e0703412d30674381c0d43b4411cae070364ed1001b43ec6cef51b33c06caeb1b239c6c6e51b138c6c0e21afb886bae21ae38942902ad38d5a872ac39568822ab39d747e2a9bad7a7c2a83c17e7a2a73d5c6e07037580794a53e9cae07036d84784a3c01cee07036588774a1c19d2e0703598e7649fc31d6e070351967649d44ddae07034da6c6632ad5676699c6ddee07034da6c6632ad5676678381c0d369b198cab559d95e4e0701dc9e6e0701e49eae0701f09ece0701f89eee0702049f0e0702109f0e07021c9f2e07022c9f4e0702389f4e0702449f6e0702509f6e07025c9f6e0702689f6e0702749f6e0702809f4e07028c9f4e0702989f2e0702a49f0e0702b49eee0702c49ece0702d49e8e0702e49e4e0702f89e0e07030c9dae0703249d2e0703448000023b1519440c65af81983bc666e919ab8c66ee019c381c0db29cb81c0d729d381c0d429db81c0d029e381c0cd29eb81c0ca29eb81c0c729eb81c0c429eb81c0c129eb81c0be29eb81c0bb29e381c0b829e381c0b629db81c0b329d381c0b129cb81c0ae29c381c0ac29b381c0ab29ab81c0a9299b81c0a7298b81c0a6297b81c0a5296381c0a3295381c0a2293b81c0a2292381c0a1290b81c0a028f381c09f28db81c09f28c381c09e28a381c09e288b81c09d286b81c09d284b81c09c282381c09c280381c09c27d381c09c27ab81c0be5f270ddce070341a0bf5fa751c6e070379bcdc6e361b0d0682fd7e9e76d2805b4a2174381c0a4277381c0a6279381c0a827ab81c0ab27c381c0ad27db81c0af27eb81c0b227fb81c0b4280381c0b7280b81c0b9281381c0bc281b81c0bf281b81c0c2281b81c0c6281381c0ca280b81c0ce27fb81c0d327e381c0d927b38440000000000000000000000000000001c6e0703789d8e0703609e2e0703549ece0703489f4e0703449fee07033ca08e070338a12e070334a1ce070330a26e07032ca30e07032ca3ce070328a46e070328a50e070324a5ae070320a64e070318a6ee070310a78e070308a80e0702fca88e0702f0a90e0702e8a98e0702dcaa0e0702d0aa8e0702c8aaee0702c0ab4e0702c0abae0702c0ac0e0702c0ac4e0702c0ac8e0702c4acee0702c8ad2e0702ccad4e0702d0ad8e0702d8adce0702dcadee0702e4ae2e0702ecae4e0702f4ae6e070300aeae070308aece070314aece070320aeee07032caf0e070338af2e070348af2e070358af4e070368af4e01bd3a46f4f41bd3ec6f4fe1bcc05cee070348ef33d9ec09dae0703252f13d9ec09e6e0703092ef3b9dc763b0e8741e0f007e381c0bb7bb542a12b95c160ae0702d96e92a954160ae0702c52e72994c1208e0702b12e32894381c0a83b7c9e4ee070290edb2693381c0a03b5c964ae070270ed32492381c0993b348e46e070254ec72190b81c0923b0b81c08f2af381c08c2ad381c0892abb81c0862aa381c0832a8b81c0802a6b81c07c2a5381c07a2a3381c0772a1381c07429f381c07129cb81c06e29ab81c06c298b81c06b296b81c069294b81c0672) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b42_ok : Covered b42 := finish b42c0 (by decide)

def b43 : Box := ⟨192,208,480,512,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b43c0 : Segment b43 0 256 27965 :=
  Segment.checked (readColumns 256 0x2bae070240abce070250ac0e07025cac2e07026cac4e07027cac8e070288acae070298acce0702a8acee0702b4ad12492381c0b13b4c9248e0702d0ed32492381c0b83b54964ae0702f0ed52592c0a04e0703012d52592c0a04e0703112d52592c0a04f178b81c0c85b53e5dee070334ed53198be1d2e0703492d53198be1c8e0703612d2f71b4bd06d0ed1b3b906cce070378acae07036cac8e070360ac4e07035cac2e070354ac0e070350abce07034cab8e07034cab6e07034cab2e07034caaee070350aa8e070354aa4e07035caa0e070364a9ae07036ca94e070368a8ee070360a8912893e5f2ec76399cce07035da8110883e1f0ec76381c0d559e3d5dae07034ce70ff77b81c0d2399c21e0e070340e571378b81c0cf379381c0ce279b81c0cd27a381c0d66b345a2cc47a381c0d46a31cdeae07033d9ebd37ab81c0d56ab2994b447b381c0b127b381c0b027bb81c0b027bb81c0b027bb81c0b027bb81c0b127bb81c0b227b381c0b327b381c0b527ab81c0b627ab81c0b827a381c0bb279b81c0bd278b81c0c1278381c0c4277381c0c8275b81c0cd274381c0d420000008f41064af71953b465ae6198384664e070370a68e070364a6ae070354a6ee070344a70e070338a72e070328a72e07031ca74e070310a74e070304a76e0702f8a76e0702eca76e0702e0a74e0702d4a74e0702c8a72e0702bca72e0702b4a70e0702a8a6ce0702a0a6ae070298a66e070290a64e070288a60e070284a5ce07027ca58e070274a54e070270a50e070268a4ae070264a46e07025ca40e070258a3ae070254a32e070250a2ce07024ca24e07024ca1ce070248a14e070248a0ae070244a00e0702449f6e0702409eae0702e17090377381c0b95ca44dc6e070379bcdc6e35daecd66ae5729176e2485be94175b81c095278381c09727ab81c09827cb81c09a27eb81c09b280381c09d281b81c09f282b81c0a1283b81c0a3285381c0a5285b81c0a7286b81c0a9287381c0ab288381c0ae288b81c0b0288b81c0b3289381c0b5289381c0b8289b81c0bb289381c0be289381c0c2288b81c0c5288381c0c9287b81c0cd286b81c0d2284b81c0d7282b81c0dd27eb9c40000000000000000000001c4e0703789d0e472381c0d9375b95cae070358ddce773b81c0d43783a1d0e07034cde6e974b81c0d237b381c0d127cb81c0d027eb81c0cf281381c0cf283b81c0ce286b81c0ce289b81c0ce28c381c0ce28f381c0ce291b81c0cd294b81c0cc297381c0ca299381c0c829bb81c0c629db81c0c32a0381c0c02a2381c0bd2a3b81c0ba2a5b81c0b72a7b81c0b62a9381c0b62aa381c0b62abb81c0b52acb81c0b62adb81c0b62aeb81c0b72afb81c0b82b0b81c0b92b1b81c0ba2b2b81c0bc2b3381c0bd2b4381c0bf2b4b81c0c12b5381c0c32b6381c0c52b6b81c0c72b7381c0ca2b7b81c0cd2b7b81c0d02b8381c0d42b8b81c0d82b8b81c0dd2b93986e4f11b93e06e4fa1b94da6cfb73b81c0d34b94da6cfb76b81c0ca4b8ca25104823edf6f87c3d9ecf279381c0c38b8d3299289441208e0702f56e1289441208e0702e12df2793b81c0b23b749e4ee0702b4edb2693381c0a93b649a4ce070290ed72592b81c0a03b4b81c09b2b3b81c0972b2b81c0932b1b81c0902b0b81c08d2af381c0892ae381c0862acb81c0832abb81c0802aa381c07d2a9381c07a2a7b81c0772a6381c0742a4b81c0722a3381c06f2a1381c06d29fb81c06b29db81c06929bb81c06729a381c0652) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b43_ok : Covered b43 := finish b43c0 (by decide)

def b44 : Box := ⟨192,208,480,512,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b44c0 : Segment b44 0 256 28158 :=
  Segment.checked (readColumns 256 0xb0b81c0922b1b81c0952b2381c0992b3381c09d2b4381c0a02b4b81c0a32b5c964ae07029ced92693381c0aa3b6c9a4ce0702b8edd2793b81c0b13b7c9e4ee0702d4ee12894381c0b83b84a2510482381c0bc4b8ca2510482381c0c04b8ca25104823edf6f279381c0c46b8c01e6e070320ee30076b81c0cd3b8ce270ff74b81c0d24b8bf9cae070360ee2fb1b83dc6e0f01b7ba06dce21b6b81c0de2b6381c0db2b5b81c0d92b5381c0d72b4b81c0d62b3b81c0d52b3381c0d42b2381c0d42b1381c0d52b0b81c0d52af381c0d62ae381c0d82ad381c0da2abb81c0db2aab81c0d94fa4cea4e07035d488e3a7c5e2efb7dbb5dae673381c0d553a2de99168b3edf6ed76b81c0d354229a91148a3e9f4ed76b81c0d155221a8912893e5f2f2793bddeec76381c0d056222280ff79381c0ce57a21277087a381c0cc59221263157ab81c0cb59a2d1eae070351a8ce673216c8f57b381c0cd66ae9749447bb81c0cf67af57a9947c381c0d0682fd7e9d47c381c0d06830180a047cb81c0a227cb81c0a427d381c0a627d381c0a727d381c0a927d381c0aa27d381c0ac27cb81c0ae27cb81c0b027c381c0b227bb81c0b427b381c0b727ab81c0ba279b81c0bd279381c0c1277b81c0c6276381c0cb274381c0d220000000008fbec64af1194ba8658e4197b80662e07036ca66e070360a68e070350a6ae070340a6ce070334a6ee070328a70e070318a70e07030ca70e070300a70e0702f4a70e0702e8a70e0702dca6ee0702d4a6ce0702c8a6ae0702c0a68e0702b8a66e0702b0a62e0702a8a5ee0702a0a5ce070298a58e070290a54e07028ca4ee070284a4ae070280a46e070278a40e070274a3ae070270a34e07026ca2ce070268a24e070268a1ce070264a14e070260a0ce070260a02e07025c9f8e07025c9ece0702f17897377381c0ce672f17897471b81c0de6f371b8d76bb399cbc5e261db69916da6c5d4e0702709dee0702789e8e0702809f0e0702889f6e0702909fce070294a02e07029ca06e0702a4a0ae0702aca0ee0702b8a12e0702c0a14e0702c8a16e0702d4a18e0702dca1ae0702e8a1ae0702f4a1ce070300a1ae07030ca1ae07031ca18e070328a16e070338a12e07034ca0ce070360a06e0703789f8e71000000000000000000000000071381c0de275395cae070371b8d747739dcee070369b4d4478ba1d0e070365b2d66b3495e8ea75381c0d137bbadd6e070340df6e07033c9fce070338a06e070334a10e070330a1ae070330a26e070330a32e07032ca3ee07032ca4ae070330a54e070330a5ee070330a6ae070330a72e07032ca7ce070324a84e07031ca8ce070314a94e070308a9ce0702fcaa4e0702f4aaae0702ecab0e0702e8ab6e0702e8abae0702e4ac0e0702e4ac4e0702e8ac8e0702e8acce0702ecad0e0702f0ad2e0702f4ad6e0702fcad8e070300adce070308adee070310ae0e070318ae4e070320ae6e07032cae8e070338ae8e070344aeae070350aece070360aece070370aeee21bbbac6eef51bbbf06ef001bbc0dcee070348eed3c9e40dd8e0703292ed3d9ec11e4e07030d2eb3c9e40df2e0702f52e94fa7caa550582b81c0b75b9ca6530482381c0b24b94a6530482381c0ad4b8ca250e0702a0ee12894381c0a33b749e4ee07027ced92693381c09a3b5c964ae070258ed12492381c0923b3381c08f2b1b81c08b2b0b81c0882af381c0852adb81c0822ac381c07e2aab81c07b2a9381c0782a7b81c0752a6381c0722a4b81c06f2a2b81c06c2a0b81c06a29eb81c06829cb81c06529ab81c063299381c0612) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b44_ok : Covered b44 := finish b44c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨192,208,256,512,32768,81920⟩ := (cutB 384 (cutF 57344 (cutB 320 (cutB 288 (cutF 45056 b0_ok b1_ok) (cutF 45056 b2_ok b3_ok)) (cutF 45056 (cutB 352 b4_ok b5_ok) (cutB 352 b6_ok b7_ok))) (cutB 320 (cutF 69632 (cutB 288 (cutA 200 b8_ok b9_ok) (cutA 200 b10_ok b11_ok)) (cutB 288 (cutA 200 b12_ok (cutF 75776 b13_ok b14_ok)) (cutA 200 (cutF 75776 b15_ok b16_ok) (cutF 75776 b17_ok b18_ok)))) (cutF 69632 (cutB 352 (cutA 200 b19_ok b20_ok) (cutA 200 b21_ok b22_ok)) (cutB 352 (cutF 75776 b23_ok (cutA 200 b24_ok b25_ok)) (cutF 75776 b26_ok b27_ok))))) (cutB 448 (cutF 57344 (cutB 416 (cutF 45056 b28_ok b29_ok) (cutF 45056 b30_ok b31_ok)) (cutF 69632 (cutB 416 b32_ok b33_ok) (cutB 416 (cutF 75776 b34_ok b35_ok) b36_ok))) (cutF 57344 (cutB 480 (cutF 45056 b37_ok b38_ok) (cutF 45056 b39_ok b40_ok)) (cutB 480 (cutF 69632 b41_ok b42_ok) (cutF 69632 b43_ok b44_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
