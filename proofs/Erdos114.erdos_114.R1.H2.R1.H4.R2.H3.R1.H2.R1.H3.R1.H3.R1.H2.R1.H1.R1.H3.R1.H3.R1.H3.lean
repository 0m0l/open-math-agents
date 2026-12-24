import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
def b0 : Box := ⟨160,176,256,288,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 28379 :=
  Segment.checked (readColumns 256 0x83381c083283b81c07f283b81c07c283381c079283381c075282b81c073282381c070281b81c06d280b81c06b27fb81c06927e381c0a351998df4e070289446437b381c0a25118cde4e07030582a1509851dae070341a0c0602814060573381c0dc6e369b4d86c341a0c06027d3e5e86c1745b05c172381c05b275381c05a277b81c05a27a381c05927c381c05927e381c059280381c059281b81c059283b81c059285b81c059287381c05a288b81c05a28ab81c05b28c381c05c28db81c05d28f381c05e290b81c05f292381c060293b81c062295381c063296381c065297b81c067299381c06829a381c06a29b381c06c29cb81c06f29d381c07129e381c07429f381c07729fb81c07a2a0b81c07d2a1381c0812a2381c0842a2b81c0882a3381c08c2a4381c0902a4b81c0942a5381c0982a5c562ae070270e99168b381c0a13a6c5a2ce070298e9b168b381c0aa3a745e2ee0702bce9d178bbedf6e0702d129b168b3edf6e0702e929b168b3edf6e07030129b3198c5a2cfb7dbddeef47a3b5dae07031a29922913e1d4e07033529722913e9cae070359296fb1a53e4692f41a3ba468ce01a2381c0db2a1b81c0d82a0b81c0d529fb81c0d329eb81c0d029e381c0cf29d381c0cd29c381c0cc29b381c0ca29a381c0c9299381c0c8298381c0c8297381c0c7295b81c0c7294b81c0c7293b81c0c7292381c0c7291381c0c828fb81c0c828e381c0c928d381c0ca28b381c0cc289381c0ce287381c0d0285381c0d3282b81c0d6280381c0da27db81c0de27a39040000000000000001c0de10000076b81c0dc27a381c0d827cb81c0d527f381c0d2280b81c0ce282381c0cb283b81c0c8284b81c0c5286381c0c2287381c0bf287b81c0bc288b81c0b9289381c0b6289b81c0b328a381c0b028ab81c0ad28b381c0aa28bb81c0a728bb81c0a428bb81c0a128bb81c09e28bb81c09b28bb81c09928b381c09628ab81c09428a381c092289b81c091289381c08f288b81c08d287b81c08b287381c08a286381c088285381c086284381c085283381c084282381c082280b81c08127fb81c08027e381c07f27cb81c07e27b381c07d279381c07b277b81c07a275381c07a272b81c07926d1e059c771661d85cce070375a0a3519d91e4e07034da6d0683359ac6632ad567677d381c0c6632ad5676480b81c0c6632ad5676483b81c0c6632ad5676486381c0ab559d8e22e0702b1587738b381c0ac561e0e34e0702b55a7938f381c0ad569e8e44e0701f0a4ce0701f4a52e0701fca5ae070204a60e070208a66e070210a6ce070218a72e070220a78e070228a7ee070230a82e070238a86e070240a8ce070248a90e070250a94e07025ca98e070268a9ae070274a9ce070280a9ee07028caa0e070298aa2e0702a8aa4e0702b4aa4e0702c0aa4e0702ccaa4e0702d8aa6e0702e8aa4e0702f4aa4e070300aa4e07030caa2e070318aa0e070324aa0e070334a9ee070340a9ae07034ca98e07035ca94e07036ca90e01a33a4688f31a0be467d0119cc21c0de29a441cae070364e551a73b81c0d6374381c0d4275381c0d3275b81c0d2276381c0d2276b81c0d2277381c0d2277b81c0d2278381c0d1278381c0d1278b81c0d0279381c0cf279381c0ce279b81c0cd279b81c0cc27a381c0cc27a381c0cb27ab81c0cb27ab81c0ca27ab81c0ca27b381c0ca27bb81c0ca27cb81c0ca27e381c0c9280381c0c7282381c0c6285381c0c428a381c0c2291b81c0bf296b81c0be299b81c0bc29c381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨160,176,256,288,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27445 :=
  Segment.checked (readColumns 256 0x20ae0702bd5e7d382b81c0ad569e4e0ae0702ad5675382b81c0a9549c4e0ae07029d4e6e382381c0a6531ace06e0702914868381381c0a351994e02e070289446337fb81c0a150984df8e070281405f37d381c09f4f974dece0702fd7e9e4f16d1e4e0702fd7e9d4e9651dce07033d9ebe5f2713858573b81c0dc6aa592c5646a2552a5526a9505c4e07014c9d2e07014c9dce0701489e4e0701489ece0701449f4e0701449fce070144a04e070144a0ae070144a12e070148a18e070148a1ee07014ca24e070150a2ae070150a30e070154a36e07015ca3ce070160a42e070164a48e07016ca4ce070170a52e070178a58e070180a5ce070188a60e070190a66e070198a6ae0701a4a6ce0701aca70e0701b8a74e0701c4a76e0701d0a78e0701e0a7ce0701eca7ee0701fca80e07020ca84e07021ca86e07022ca8b1289381c08f3a344e26e070250e8f1389b81c0983a3c4e26e070274e91148a381c0a23a3c4e26e07029ce8f1389b81c0ac3a3c4e2706833e5f2e0702c968f359ac9249017e381c0b75a3c964b047a381c0be4a349a4d0777381c0c44a3425d4e070330e8d0973381c0d53a2c1868b021a1bf4684f61a0bb467ee619f384678e070378a76e07036ca72e070364a6ee07035ca6ce070358a68e070354a64e07034ca60e07034ca5ce070348a58e070344a54e070344a50e070344a4ce070344a48e070344a44e070344a3ee070348a3ae07034ca34e070350a2ee070354a28e070358a20e070360a18e07036ca0ee070374a06e017eb945eaec10000000000000000703785c0de1000000075381c0db278381c0d727a381c0d327bb81c0d027d381c0cd27eb81c0c927fb81c0c6281381c0c3282381c0c0282b81c0bd283b81c0ba284381c0b7284b81c0b4285b81c0b1285b81c0ae286381c0ab286b81c0a9286b81c0a6287381c0a3287381c0a0286b81c09e286b81c09c286381c09a285b81c098285381c096284b81c094284381c093283b81c091283381c08f282381c08e281b81c08c280b81c08b27fb81c08a27eb81c08927d381c08827c381c08727ab81c086279381c085277b81c084276381c083274381c082271b81c08126e20059e801639fc5887e173b81c0dd621f8de6e07035d8ea3519f91f6e07033d94a4521f5206e07032190af57a5d2e7e584b81c0c8642bd5e974b9f961ee07032190af57a5d2e8b459f9a28e0702c1607f38cb81c0b0581fce3ae0702c16080391381c0b158a04e4ce0702c56282395381c0b25920ce5ce070214a62e07021ca6ae070220a70e070228a76e070230a7ce070238a82e070240a88e070244a8ee07024ca92e070254a96e07025ca9ce070264aa0e070270aa4e07027caa6e070288aa8e070294aace0702a0aace0702acaaee0702b8ab0e0702c4ab0e0702d0ab2e0702dcab2e0702e8ab2e0702f4ab2e070304ab2e070310ab0e07031cab0e070328aaee070334aace070344aaae070350aa8e070360aa4e070370aa2e11a7ba069af11a53e868f001a242467f1171381c0de39c46dcce070360dd0e0703509d6e0703489d8e0703449dce07033c9dee07033c9e2e0703389e4e0703349e6e0703349e8e070359accc37ab81c0cc27b381c0cb27bb81c0ca27c381c0c927c381c0c827cb81c0c727d381c0c627d381c0c527db81c0c427db81c0c427e3b9dce070310df8e07030c9fae07030c9fee070310a02e070310a06e07030ca0ae07030ca10e070308a18e070304a24e070300a590683381c0be39bc2e16e0702f4e7d0f87b81c0bc3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨160,176,288,320,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28423 :=
  Segment.checked (readColumns 256 0x1e8e07031c9ece0703109eee0702f9609237c381c0b65b22cdf2e0702cd668537cb81c0b158a04df4e0702bd5e7d37cb81c0ad569e8df2e0702b1587737c381c0aa551d0deee0702a5527137ab81c0a8541bcde4e07030d86a6531b11dee07030d86a5529a91d6e070349a4c361a954a69572b81c0dd6b19cdac9e4f1949ac64171381c063274381c062276b81c061278b81c06027ab81c05f27c381c05f27e381c05f280381c05e281b81c05e283381c05e285381c05f286b81c05f288381c05f289b81c06028b381c06128d381c06228eb81c062290381c064291b81c065293381c066294381c067295b81c069297381c06b298b81c06c29a381c06e29b381c07129c381c07329d381c07629e381c07829f381c07b2a0381c07e2a1381c0812a2381c0842a3381c0872a4381c08a2a5381c08e2a5b81c0922a6b81c0962a7381c09a2a846230e07027cea1188c381c0a33a8c6230e0702a0ea5198cb81c0ad3a946632e0702c8ea5198cbf1f8e0702e12a5198cbf1f8e0702f92a5359ac6632fc7e3b9dce070311aa52391bd1d8e0703312a32391bd9cae0703552a2f81a83dc6a0f11a7b9069ae070370a98e070360a96e070350a94e070344a90e070338a8ee07032ca8ae070324a88e07031ca84e070314a82e07030ca7ee070304a7ae070300a76e0702f8a74e0702f4a70e0702f0a6ce0702eca68e0702e8a64e0702e8a5ee0702e4a5ae0702e4a56e0702e4a52e0702e0a4ce0702e0a46e0702e4a3ee0702e8a38e0702eca32e0702f0a2ce0702f4a24e0702fca1ee070304a16e07030ca10e070314a08e070320a02e0703289fae0703349f4e0703449ece0703509e4e0703609dce07036c9d4e010000000000000000000075381c0d5278381c0d027a381c0cb27c381c0c827db81c0c427f381c0c0280b81c0bd281b81c0ba282b81c0b6283b81c0b3284381c0b0284b81c0ac285381c0a9285b81c0a6285b81c0a3285b81c0a1285b81c09e285b81c09c285381c09a285381c098284b81c096284381c094283b81c092283381c090282381c08e281b81c08c280b81c08b27fb81c08927eb81c08827db81c08627cb81c08527b381c084279b81c082278381c081276b81c080274381c07e271b81c07d26b9f059a7b1659e85cce0703759ea5529e91e2e070355a2a5529e51f2e07031d8ead569e5200e0703198cac561e120ce0703198cac561e1218e0702b15877388b81c0ac561dce2ce0702b1587838db81c0ac561e0e3ee0702b55a79392381c07a294381c07b295b81c07c297b81c07e299381c07f29b381c08129cb81c08229e381c08429fb81c0862a0b81c0882a2381c0892a3b81c08b2a4b81c08d2a5b81c0902a6b81c0922a7b81c0952a8b81c0972a9381c09a2aa381c09d2aab81c0a02ab381c0a32abb81c0a72abb81c0aa2ac381c0ad2acb81c0b02acb81c0b32acb81c0b62acb81c0ba2acb81c0bd2acb81c0c02acb81c0c32ac381c0c72ac381c0ca2abb81c0ce2ab381c0d12aab81c0d52aa381c0da2a9b806a2ea1a83cc69cf91a5bf1c0de2a4c8e46fe72b81c0d74a348e470074381c0d24a1c8e470375b81c0cf49fc1ddae070330e770b77b81c0ca39bc41e0e070324e631679381c0c8379381c0c7279b81c0c7279b81c0c7279b81c0c7279b81c0c8279b81c0c927a381c0ca27a381c0cb27ab81c0cc27ab81c0cc27ab81c0cc27b381c0cb27b381c0cb27b381c0cb27b381c0ca27b381c0ca27b381c0ca27b381c0ca27ab81c0cb27ab81c0cb27ab81c0cc27a381c0cd27a381c0cd27a381c0ce27ab81c0ce27bb81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨160,176,288,320,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27463 :=
  Segment.checked (readColumns 256 0x1eee0703149f0e0703109f0e07030d3e8a37cb81c0c154a08df2e0702fd647d37cb81c0c6632e572ac561e15f2e0703158aaa551d11f2e0703158aa9549c51f2e07031188a7539b91f0e07030d86a6531ad1ece07030984a4521a11eae07030984a3519991e4e070345a2c160a894464577b81c0d168b2592c160a854262675b81c0d768180dcce070375a2984c1791a45d16a16c5be5a173b81c059275b81c058277b81c058279b81c05727bb81c05727d381c05627f381c056280b81c056282381c056284381c057285b81c057287381c058288b81c05828a381c05928bb81c05a28d381c05b28eb81c05c28fb81c05d291381c05f292b81c060294381c062295381c064296b81c066298381c068299381c06a29a381c06d29ab81c07029bb81c07229cb81c07529db81c07829eb81c07c29fb81c07f2a0b81c0822a1b81c0862a3381c0892a3b81c08d2a4c5228e070248e95158ab81c0963a5c562ae07026ce99168b381c0a03a645a2ce070294e9b3f9fcc663168b381c0aa5a6cfe7f3198c5a2cfb7db81c0b06a6cc663168b3edf6e0702d969b2592bf9eee0702f129b2793c05e0e07030d29b2894411d6e07032929b0473381c0d43a6c08698ff1a5be4694f01a4b98690e01a3b81c0dc2a3381c0d82a2b81c0d52a1b81c0d32a1381c0d12a0b81c0ce29fb81c0cd29f381c0cb29e381c0c929db81c0c829cb81c0c729bb81c0c529b381c0c429a381c0c4299381c0c3298381c0c2297381c0c2296381c0c2295381c0c2294381c0c1292b81c0c2291381c0c228fb81c0c328e381c0c428cb81c0c528b381c0c6289381c0c8287b81c0c9286381c0cb284b81c0cd282b81c0cf281381c0d227f381c0d427db81c0d627bb81c0d927a381c0db278381c0de275b84400000000000000000000001c8e0703509d4e0703389dce0703249e4e0703149eae0703049eee0702f89f2e0702e89f6e0702dc9fae0702cc9fce0702c09fee0702b4a00e0702a8a00e07029ca02e070294a00e07028ca00e070284a00e07027ca00e0702749fee07026c9fce0702649fae07025c9f8e0702549f6e0702509f2e0702489f0e0702449ece07023c9e8e0702389e2e0702349dee0702309d8e0702289d2e0702249cae0702209c08716c2185988516320c58483173b81c0dd60a08de4e07035d88a351a091f6e07034590a552a05204e07032592b158a653281584381c0c8642c160984c2311880687381c0b058200e28e0702c1607f38cb81c0b0581fce3ce0702c1607f391b81c0b0581fce50e0702c16080396381c0b158a04e60e070208a66e070210a6ee070214a74e07021ca7ce070220a82e070228a88e07022ca8ee070234a92e07023ca98e070244a9ee07024caa2e070254aa6e07025caaae070264aaee070270ab0e07027cab4e070288ab6e070294ab8e0702a0abae0702acabae0702b8abce0702c4abee0702d0abee0702dcabee0702e8abee0702f4abee070304abee070310abee07031cabce07032cabce070338abae070348ab8e070358ab6e070368ab4e01acb986aef11aabe06a6ff1a8415c4e070378e9b0a73381c0d63a5439d2e070344e8d1375b81c0ce3a14b2591776b81c0cb49e4b2591d77b81c0c9498cb2592878b81c0c7479381c0c627a381c0c527ab81c0c527b381c0c427bb81c0c427bb81c0c527c381c0c527cb81c0c527d381c0c627d381c0c627db81c0c627db81c0c627e381c0c527e381c0c527e381c0c427e381c0c427e381c0c427e381c0c427e381c0c427e381c0c427db81c0c527db81c0c627d381c0c727d381c0c827d381c0c927d381c0c927d381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨160,176,320,352,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 28354 :=
  Segment.checked (readColumns 256 0x1e0e07033c9dee0703409dce0703409dce0703449dae0703489d8e0703489dae07034c9dae07034d5891377381c0d25a228ddce0703497685377381c0d360204ddae07034d887e376381c0d5641ecdd6e07035d9878374381c0da679d4dc8e070379a2733691c45a86f16f1b45cae0701ac9d4e0701a89dae0701a49e2e0701a09e8e07019c9eee0701989f4e0701989fce070194a02e070194a08e070194a0ee070194a14e070194a1ae070198a20e070198a26e07019ca2ce07019ca34e0701a0a3ae0701a4a40e0701a8a46e0701aca4ce0701b4a52e0701b8a58e0701c0a5ee0701c8a64e0701d0a68e0701d8a6ce0701e4a70e0701eca74e0701f8a7ae070204a7ee070210a82e070218a86e070228a8ae070234a8ee070240a92e070250a96e07025ca9ae07026ca9f178bb81c09f3a8c6230e07028cea5198cb81c0a73a9c6632e0702b0ea91a8d381c0b13aac6a34fd7eb81c0b74aac6a34fd7eb81c0bd4aac6a34fd7eb81c0c34aac8e46f276b81c0cb4aac9248f472b81c0d54aabdc6aaf61aa3bc6a6e11a9381c0da2a8b81c0d62a8381c0d22a7b81c0ce2a7381c0cb2a6b81c0c82a6381c0c52a5381c0c22a4b81c0c02a4381c0be2a3381c0bc2a2b81c0ba2a1b81c0b82a1381c0b62a0381c0b529f381c0b329e381c0b229d381c0b129c381c0b029b381c0af29a381c0ae299381c0ad298381c0ac296b81c0ac295381c0ac293b81c0ac292381c0ac290b81c0ad28f381c0ad28db81c0ae28bb81c0af28a381c0b0288b81c0b1287381c0b3285b81c0b4283b81c0b6282381c0b8280b81c0ba27eb81c0bc27d381c0bf27bb81c0c127a381c0c4278381c0d46a31cddae070359accc375381c0da6d34cdcce0703709c6e01000000000000000000000072b81c0ce275b81c0c7278381c0c227a381c0bd27b381c0b827cb81c0b427d381c0b127db81c0ae27e381c0ab27eb81c0a827eb81c0a627eb81c0a327eb81c0a127eb81c09e27eb81c09c27e381c09a27db81c09827d381c09627cb81c09427bb81c09227b381c09027a381c08e279381c08d277b81c08b276b81c089274b81c088273381c0862702145a68316620859280173381c0dd662994c80478381c0d767a9d4e7f47c381c0c8642bd5e7e47f381c0c8642bd5e7d482381c0c763ab95c7c485381c0ae571f0e1ee0702b95c7b38a381c0ae571ece32e0702b95c7b38eb81c0ae571f0e44e0701f0a4ce0701f4a54e0701f8a5ce0701fca64e070200a6ce070204a74e070208a7ae07020ca80e070210a86e070214a8ce07021ca92e070224a96e07022ca9ce070234aa0e07023caa4e070244aa8e070250aaae070258aaee070264ab0e070270ab2e07027cab4e070288ab6e070294ab8e0702a0abae0702acabce0702b8abce0702c8abee0702d4abee0702e0abee0702ecabee0702fcabee070308abee070318abce070328abce070334abae070344abae070358ab8e07036cab6e31ad3bc6b0f41abc9a4cf570378eab2592bd9cce0703552a72592bddd6e07033d2a2f878381c0cb3a7c5e2efb7dbb5dae07031d699168b3edf6e070311295158ac1e0efa7d381c0c25a3c4e26f97cb81c0bf4a244a24f97cb81c0bd4a044220e0702f0e790e87381c0bb39c48a450c86381c0ba498c86431285381c0b9483381c0b9282381c0b9281381c0b9280381c0ba27fb81c0bb27eb81c0bc27e381c0be27d381c0c027cb81c0c227bb81c0c527b381c0c727b381c0c927b381c0ca27ab81c0ca27ab81c0cb27a381c0cb27a381c0cc279b81c0cd279b81c0cd279381c0ce278b81c0cf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨160,176,352,384,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 28163 :=
  Segment.checked (readColumns 256 0x1e2e0703409e0e0703449dee0703449dce0703489dce07034c9dae0703509d8e0703509d6e0703549d4e0703589d2e07035c9d0e0703609cee0703649cce0703695699372b81c0db5b240dc8e0703717a8a371381c0de61a91488546420859e7e16a9ec5be79172381c077274381c075275b81c074277381c072278b81c07127a381c07027bb81c06f27cb81c06e27e381c06e27fb81c06d281381c06d282b81c06d284381c06d285b81c06d287381c06e288b81c06e28a381c06f28bb81c07028db81c07128f381c072290b81c073292b81c074294381c076295b81c078296b81c07b298381c07d299381c07f29a381c08229bb81c08529cb81c08729e381c08a29f381c08d2a0b81c0902a1b81c0932a2b81c0962a4381c09a2a54562ae070274e99168b381c0a13a745e2ee070294e9f178bb81c0a93a846230e0702b8ea5198cb81c0b33a9c6632fc7e381c0b84aa4de6f1a8d3f5fae0702f56a91a8d3f5fae0703112ab2391bc9dae07032d2ad2592bd1cae0703552acf61ab3d46acef1ab3806aae070364aa8e070350aa8e070340aa6e070330aa4e070324aa2e070318aa0e070308a9ee070300a9ce0702f4a98e0702e8a96e0702e0a94e0702d8a92e0702cca8ee0702c4a8ce0702bca88e0702b8a84e0702b0a82e0702a8a7ee0702a4a7ae07029ca76e070298a72e070294a6ee070290a68e07028ca62e070288a5ee070288a58e070288a52e070288a4ce070288a46e070288a40e070288a38e070288a32e07028ca2ce07028ca26e070290a1ee070294a18e070298a12e07029ca0ae0702a0a04e0702a89fce0702ac9f6e0702b09eee0702b89e6e07032190b0378381c0ca652ccdd6e07033198b7373b81c0d76bb399cbb46cb005a4c91000000000000000000000000000006f32c5c8e0703089d0e0702f49d4e0702e09d8e0702d09dce0702c09dee0702b49dee0702a89dee07029c9dee0702949dce0702889dae0702809d8e0702749d6e07026c9d2e0702649cee07025c9c8e0702549c09216ca4059c8e16423058a8b172b81c0dd63aa15089477b81c0d8652a5528847b381c0d56ab41a0cd66b2994b359a753a8687e381c0ca652cd6685481381c0c964ac96484484381c0b158a08e1ae0702c56282388b81c0b158a04e2ce0702c5628138db81c0b158a04e3ee070204a46e070204a50e070208a58e070208a60e07020ca68e070210a6ee070210a76e070214a7ce070218a84e07021ca8ae070220a90e070228a96e07022ca9ce070230aa0e070238aa6e070240aaae070248aaee070250ab0e07025cab4e070264ab6e070270abae07027cabce070288abee070294ac0e0702a0ac2e0702acac4e0702b8ac4e0702c4ac6e0702d4ac6e0702e0ac6e0702f0ac8e0702fcac8e07030cac8e07031cac6e07032cac6e07033cac6e07034cac4e070360ac4e01b0bb46c0f21afca250f170378ebaf173b81c0d43ae47a3cff7fbddeeef77b81c0cd6ad4763afe7f381c0c84acc7238fe7f381c0c44abc6e36fd7eb81c0c04aac6a34e0702f0ea7198cb81c0b93a846230e0702dce9d178bb81c0b43a5c562ae0702c8e91148a381c0b03a2381c0ae2a0b81c0ad29eb81c0ab29c381c0aa299b81c0a9297381c0a8293b81c0a7290381c0a728cb81c0a7289b81c0a7287b81c0a7285b81c0a8284381c0a9282381c0aa280381c0af27eb81c0b627d381c0bc27bb81c0c227ab81c0c6279b81c0ca279381c0cc278b81c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨160,176,320,352,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27184 :=
  Segment.checked (readColumns 256 0x1eae0703289e8e07032c9e6e0703309e4e0703349e2e0703389e0e07033c9dee0703413290377b81c0d053214ddee0703455a7f377b81c0d2599ecddee07034d7077377381c0d45e9d0ddae0703598271375b81c0d8621b8dd2e070369909a4d1ad1c8e070375969a4d1a519a671689945b463171b81c062274381c061275b81c060277b81c05f279381c05e27b381c05d27cb81c05d27e381c05d27fb81c05c281381c05c282b81c05d284381c05d285b81c05d287381c05e288381c05f289b81c05f28b381c06028cb81c06128e381c06328fb81c064291381c065292b81c067293b81c069295381c06b296b81c06d297b81c070298b81c072299b81c07529ab81c07829bb81c07b29cb81c07e29e381c08129f381c0842a0381c0882a1b81c08b2a2c4a24e07023ce8f1389b81c0933a4c5228e07025ce97158ab81c09b3a645a2ce07027ce9b168b381c0a43a745e2ee0702a4e9f178bbedf6e0702b92a1349a46230fc7e381c0b45a8cd269188c3f1f8e0702e96a32793bf9e2e0703092a32994c05d6e0703292a30273381c0d43a8c006a2fd1a83dc6a0ed1a7b8869ce070374a9ae070364a98e070354a96e070348a94e07033ca92e070330a90e070328a8ee07031ca8ae070314a88e07030ca86e070304a82e0702fca80e0702f8a7ce0702f0a7ae0702eca76e0702e8a72e0702e4a6ee0702e0a6ce0702dca68e0702d8a64e0702d4a5ee0702d4a5ae0702d0a54e0702d0a4ee0702d4a48e0702d4a42e0702d4a3ce0702d8a36e0702dca30e0702e0a2ae0702e4a24e0702e8a1ee0702eca18e0702f4a10e0702f8a0ae070300a04e0703089fee0703109f8e0703189f0e0703209eae0703289e4e070359accc377381c0d96cb44dd6e0703689cee0703749c6e010000000000000000000000000071381c0c8273b81c0c2275381c0bd276381c0b9277381c0b6277b81c0b3278b81c0b0278b81c0ad279381c0aa279381c0a7279381c0a5279381c0a3278b81c0a1278b81c09f278381c09d277381c09b276b81c09a275b81c098274b81c096273b81c095272381c0932702485b89016923c5908d16123057c8a173381c0dd5ea28de2e0703617ea4522251f2e07034986a653221200e07032994c562afd7eb45a2793c87783b81c0ca652cd6686486381c0ca652cd6685489381c0b259210e2ee0702c9648338e381c0b158a08e42e0702c56282393381c0b158a08e54e0702c96483397381c084299b81c08429bb81c08529db81c08629f381c0872a1381c0882a2b81c0892a4381c08b2a5b81c08c2a7381c08e2a8b81c0902a9b81c0922aab81c0932abb81c0962acb81c0982adb81c09b2ae381c09e2af381c0a02afb81c0a32b0381c0a62b0b81c0a92b1381c0ac2b1b81c0af2b1b81c0b22b2381c0b52b2381c0b92b2b81c0bc2b2b81c0bf2b2b81c0c32b2b81c0c62b2381c0ca2b2381c0cd2b1b81c0d12b1b81c0d62b1381c0da2b0b806c0eb1afbd06bafb1adbf9c4e070378eb32d96c05cce0703512af2d96c0dd4e0703392ab2d96c15dae0703292a50778b81c0c63a7c29e8e07030ce9b44a24f2792c96431eee070301a93107cb81c0be3a3451f6e0702f0e83197eb81c0bb39e47dfce0702e8e632a7fb81c0b937fb81c0b8280381c0b8280381c0b8280381c0b827fb81c0b827fb81c0b927fb81c0ba27f381c0bb27f381c0bd27eb81c0be27eb81c0c027eb81c0c127e381c0c327e381c0c327db81c0c427db81c0c527d381c0c527cb81c0c627cb81c0c727c381c0c827bb81c0c927bb81c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨160,176,352,384,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26944 :=
  Segment.checked (readColumns 256 0x1ece07032c9eae0703309e8e0703349e6e0703389e2e07033c9e0e0703409dee0703449dce0703489d8e07034c9d6e0703509d4e0703589d0e07035d3c93374381c0d8552653287473b81c0da592693481472b81c0db5c1f4dc6e0703797c793621d4598721691c05b46e1701b05cce0701a89d2e0701a49d8e0701a09dee07019c9e4e0701989eae0701949f0e0701949f4e0701909fae070190a00e070190a04e070190a0ae070190a10e070194a16e070194a1ae070198a20e07019ca26e0701a0a2ce0701a4a32e0701a8a38e0701b0a3ee0701b4a44e0701bca4ae0701c4a4ee0701d0a52e0701d8a56e0701e4a5ae0701f0a60e0701fca64e070208a6ae070214a70e070220a76e07022ca7ce070238a811088381c0923a1c4622e070258e8b1289381c09a3a3c4e26e070278e91148a381c0a23a54562ae070298e97158ab81c0ab3a645a2cfb7db81c0b04a74ca65178bbedf6e0702d569f2592c4221068340602fe7f3f1f2e0702ee2a12793bfde2e0703092a32994c05d6e0703292a30273381c0d43a94006a4fc1a9bd86a4eb1a93806a2e07036caa2e07035caa0e07034ca9ee07033ca9ce070330a9ae070324a98e070318a98e070310a94e070304a92e0702fca90e0702f4a8ee0702eca8ce0702e4a88e0702dca86e0702d4a82e0702cca80e0702c8a7ce0702c0a78e0702bca74e0702b8a72e0702b4a6ce0702b0a68e0702aca62e0702a8a5ee0702a8a58e0702a8a52e0702a8a4ce0702a8a46e0702a8a40e0702a8a3ae0702aca34e0702aca2ee0702b0a28e0702b0a22e0702b4a1ae0702b8a14e0702bca0ee0702c0a06e0702c8a00e0702cc9f8e0702d09f0e0702d89eae07033198b8378381c0ce672ecdd8e070341a0bf373b81c0dd6eb6db6d96cb49a4c460000000000000000000000000000000000006b31c5b8c016faec5c0b71702d05c0b11702b85c0ac16faa85baa816d2985aca4166a845889f15f2745769a15ba645cce0703756a98378381c0d95aa58df0e07035174a753a511fce07033d7ea954a793c92582b81c0cc6630984b85c241614e07033198b75ba39220e0702d96c8c38ab81c0b55aa28e34e0702d56a8938f381c0b45a220e46e0702d16888394381c0b45a220e58e070220a60e070220a68e070224a70e070228a78e070228a80e07022ca86e070230a8ee070234a94e070238a9ae07023caa0e070240aa6e070244aace07024cab0e070250ab4e070258ab8e070260abce07026cac0e070278ac2e070280ac4e07028cac8e070298acae0702a4acce0702b0acce0702bcacee0702c8ad0e0702d4ad0e0702e4ad2e0702f0ad2e0702fcad2e07030cad2e07031cad2e070328ad2e070338ad0e07034cad0e07035cacee070374acee71b33c86caf81b1be9c4e070378ec52e973edcee07034d2c12e973f1d8e0703312bcfd78b81c0c73ae4b259148a4221102813f1f2e07030deb51d8ec361b0582bf9fce0702fdab11c8e4361afe7f381c0bb5ab46e36fd7eb81c0b84a9c6632fc7e381c0b54a8c6230e0702cce9d178bb81c0b13a54562ae0702bce8d2c9644e26e0702b52831088381c0ac39dc361ae0702a8e670984b81c0a938d381c0a828ab81c0a8289381c0a7288381c0a7287381c0a7285b81c0a8284b81c0a9283b81c0aa282b81c0ac281b81c0ae280b81c0b327fb81c0b827eb81c0bc27db81c0c027cb81c0c327c381c0c527bb81c0c727b381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨160,176,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26059 :=
  Segment.checked (readColumns 256 0x208e0702b15877382381c0a9549c8e0ae07029d4e6e382381c0a5529a8e08e0702914867382381c0a25118ce06e0702854261381381c09f4f978e00e0702793c5b37f381c0bf5fa753a5947e381c0be5f271385747d381c0be5f26d365547b381c0bd5ea693453479b81c0cf67b198cbd5ea653252677381c0d667940dcee070371a04f368a3d1e4d2699305be4c173b81c04b276381c04a278b81c04a27ab81c04a27cb81c04927e381c049280381c04a281b81c04a283b81c04a285381c04b286b81c04b288381c04c289b81c04d28b381c04e28cb81c04f28db81c05128f381c052290b81c054291b81c055292b81c057294381c059295381c05b296381c05d297381c060297b81c062298b81c065299381c068299b81c06b29a381c06f29ab81c07229b381c07629bb81c07a29c381c07e29d381c08229e43a1ce07021ce7b0e87381c08b39ec3a1ce070240e7d0f87b81c09539ec3a1ce070264e7b0e87381c09f39e4460ce070290e79289445600e0702a52792a95465f4e0702bd2791d7b381c0b539e479e4e0702ece791d77b81c0c239e46dd6e070328e7b1773b81c0d339ec4c67b0e19e4246770319d3f0670f519bbbc66ceb19a39c666e4199388660e0197b8065ae070378a56e070374a54e070370a50e070370a4ce070370a48e070370a44e070370a40e070370a3ce070370a36e070374a32e070378a2ce070378a26e0188384618e4184398604ea17dbbc4000000000000000001c0dd17037440000000001cee0703649d8e0703509dee0703409e4e0703349eae0703289eee0703189f2e07030c9f4e0703009f8e0702f49fae0702e89fee0702dca00e0702d0a02e0702c8a02e0702bca04e0702b0a06e0702a4a06e07029ca06e070290a04e070288a04e070280a02e07027ca02e070274a00e07026c9fee0702649fce0702609fae0702589f6e0702549f4e0702509f0e0702489ece0702449e8e0702409e4e0702409e0e07023c9dae0702389d4e0702349cee0702349c8e0702309c08b16ca2c59c8a16222857c8915d2205cee0703716e8837a381c0d75b220dfae0703497088382b81c0cd5e2894488485b81c0cb65b198cc361b0180b55aa7d3e89888b81c0cb65ad56a9f4fa2562ee0702d56a9f4fa51288958e381c0b55aa7d3e944a23d1e89690b81c0b55aa28e4ae0702d56a8a395381c0b55aa28e5ce0702d96c8b399381c0b75ba34e6ce0702dd6e8e39cb81c09029eb81c0912a0381c0932a1b81c0942a3381c0962a4b81c0982a6381c0992a7b81c09b2a8b81c09d2a9b81c09f2ab381c0a12ac381c0a32acb81c0a62ad381c0a92ae381c0ac2aeb81c0af2aeb81c0b22af381c0b52afb81c0b82afb81c0bb2afb81c0be2afb81c0c12afb81c0c42afb81c0c72afb81c0cb2af381c0ce2aeb81c0d22ae381c0d52adb81c0d92ad381c0dd2acb886aee81aabc06a6f81a840069d061a543c6891871381c0de39e491cee070358dd4e07034c9d8e0703409dee0703389e0e0703349e4e07032c9e8e0703289eae0703289eee0703249f0e070351a8c837cb81c0d46a31cdf4e07034da6cd66b191f6e0703149f8e0703109fae07030c9fce0703089fee070304a00e070300a00e0702fca02e0702f8a04f178b81c0be381381c0be281b81c0be282381c0be283381c0be283b81c0bf284381c0bf284b81c0bf285b81c0be287381c0be288b81c0bd29d48e47188c4361ae0702f56871188b81c0bc3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨160,176,288,320,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26090 :=
  Segment.checked (readColumns 256 0x1f4e0703089f4e0703089f4e0703092a8237d381c0c24f1e8df4e0703094a7437d381c0c3559c0df4e07030d628f479b11f2e07030d6c8f479a11f2e07031174a552a41206557c381c0c65f2a150914898d5ece07032582b55aaa55291489819eae07033186b75baa95491489799e4e0703418a5c377b81c0d463968dd8e0703659458373381c0dd6624522564669545a25316d9485c8e0701449d2e0701409dce0701409e2e07013c9eae07013c9f2e0701389f8e0701389fee070138a06e070138a0ce07013ca12e07013ca18e070140a1ce070144a22e070144a28e070148a2ee070150a32e070154a38e070158a3ce070160a42e070164a46e07016ca4ce070174a50e07017ca54e070188a58e070190a5ce07019ca5ee0701a8a62e0701b4a64e0701c0a68e0701cca6ce0701d8a70e0701e8a74e0701f4a78e070204a7f0f87b81c0853a0c4220e070224e851188b81c08d3a1c4622e070248e871188b81c0973a24f67b379bcae571289381c09c6a24de6f2b95c4a24f97cb81c0a26a24d66b2793c2e0ce07029d68b2a9543dfae0702b528b2b95c49f0e0702cd28d1579b81c0ba3a3455dee070304e8d1475b81c0c93a3445cee07034ce8f0d1a342068d031a2bf0688f31a1bb0684e61a0b84680e070378a7ee070370a7ce070364a7ae07035ca78e070354a74e070350a72e070348a70e070344a6ce07033ca6ae070338a66e070334a62e070334a60e070330a5ce07032ca58e07032ca54e07032ca50e07032ca4ce070328a48e07032ca42e07032ca3ce070330a36e070334a30e070338a2ae07033ca24e070340a1ee070344a18e070348a12e070350a0ce070358a04e07035c9fee0703649f8e07036c9f2e0703749eae0703789e2e0176b8c4000000000000000000000000001bad3172381c0cb274381c0c6275b81c0c2277381c0be278381c0ba278b81c0b6279b81c0b3279b81c0b127a381c0ae27a381c0ac27a381c0a927a381c0a727a381c0a527a381c0a3279b81c0a1279b81c09f279381c09e278b81c09c278381c09b277381c09a276381c099275381c097274381c096273381c096271b81c0952702505b693169a48592911602405768f15b2385cee070371688e379b81c0d759238df8e07034d668d382381c0ce5c28d468d485b81c0c65f2954a8c488b81c0cb65b0582b65b28542964b22de2ee0702d56a8a38e381c0b55aa24e42e0702d16888393381c0b45a220e56e0702d16888398381c0b45a220e68e0702d56a8939c381c08a29db81c08c29fb81c08d2a1381c08f2a3381c0902a4b81c0912a6381c0932a7b81c0942a8b81c0962aa381c0982ab381c0992acb81c09b2adb81c09e2ae381c0a02af381c0a32afb81c0a62b0b81c0a92b1381c0ac2b1b81c0af2b1b81c0b22b2381c0b52b2b81c0b82b2b81c0bb2b2b81c0be2b2b81c0c12b2b81c0c42b2b81c0c82b2b81c0cb2b2381c0cf2b2381c0d22b1b81c0d62b1381c0da2b0b806c0e51af3b86b8f71adbf86b1051aac31c4e070374ea51273b81c0d53a7465d4e070340e951f76b81c0cc3a1c9ddee070328de2e07031c9e6e0703149eae0703109ece07030c9f0e0703089f2e0703049f6e0703049f8e0703049fae0703049fce0703049fee0703049fee070300a00e070300a02e070341a0c0381381c0d06832190bf481381c0bf281381c0bf281381c0be281381c0be281381c0be281381c0be280b81c0bf280b81c0c0280381c0c1280381c0c227fb81c0c327fb81c0c427f381c0c527f381c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨160,168,256,288,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26132 :=
  Segment.checked (readColumns 256 0x84b81c0a4521a0e12e0702894464384b81c0a050180e12e07027d3e5d384381c09d4e968e10e0702713857383b81c09b4d954e0ae0702653252382381c0984c140e04e0702f178974b9391fee0702ed76964b1311fae0702ed76954a9291f2e0702ed76954a9251eae0703359aba5d2512847578381c0d567918dd0e070371a08b459151a44316e90c5cae0701089d6e0701049dee0701049e6e0701009eee0701009f6e0701009fee070100a04e070104a0ce070104a12e070104a18e070108a1ee07010ca24e070110a2ae070114a30e070118a34e07011ca3ae070124a3ee070128a42e070130a48e070138a4ce070140a50e070148a52e070150a56e07015ca5ae070164a5ce070170a5ee07017ca60e070188a60e070194a60e0701a4a62e0701b4a62e0701c0a62e0701d0a62e0701e4a651d8ec2612e0701f52651d8ec2612e0702092611c8e42210e070219259248b381c08b387b81c090285381c095282b81c09b280b81c0a027eb81c0a627d381c0ac27bb81c0b227a381c0b9278b81c0c02974b1dae070320e692074381c0d239bc6066f1119b43066d0519abfc668f9199bd4664f1198bb8660ec197ba865ce919639c656e6194b94650e5193390648e4191b90642e418fb9063ae418d394630e518b398626e71883a4618ea1843b4608ef17ebd040000000000000001c4e0703589c6e0703589c6e0703609c6e07036880000000001d0e0703609d6e0703509dae0703449dee0703389e2e0703289e6e07031c9e8e0703149eae0703089ece0702fc9eee0702f09f0e0702e89f2e0702dc9f4e0702d09f4e0702c89f6e0702bc9f6e0702b49f6e0702a89f6e0702a09f4e0702989f4e0702949f2e07028c9f2e0702849f0e07027c9eee0702789ece0702709eae07026c9e8e0702689e4e0702609e2e07025c9dee0702589dae0702589d6e0702549d2e0702509cee07024c9c8e07024c9c4e0702489be9216d2485a891165a445829115d2445c8e0703756a91379b81c0d758244dfae07034d5892382b81c0ce5524ce1ae0703295294389b81c0c456254e32e0702f170a753a5523ce0702ed76a85427d3e95591b81c0ba5d29d4e9e4f2653294694381c0ba5d24ce5ae0702e57292398b81c0b95ca48e6ae0702e5729239cb81c0b95ca48e7ae0702e974933a0b81c0942a2381c0952a4381c0972a5b81c0982a7381c0992a8b81c09b2aa381c09c2ab381c09e2acb81c0a02adb81c0a22aeb81c0a42afb81c0a72b0381c0aa2b1381c0ad2b1b81c0b02b2381c0b22b2b81c0b52b2b81c0b82b3381c0bb2b3381c0be2b3381c0c12b3381c0c42b3381c0c72b3381c0cb2b3381c0ce2b2b81c0d12b2381c0d52b1b81c0d92b1381c0dd2b0b846bee61af3b06b8f31ad3e86af021aa4246a1121a5c71d0e070354e872875b81c0d0377381c0cd278b81c0ca279b81c0c827ab81c0c727bb81c0c527cb81c0c427db81c0c327e381c0c227eb81c0d168b04dfee070345a2c1380381c0d068300e02e0702fca04e0702f8a06e0702f4a08e0702eca0ae0702e8a0ce0702e4a0ef379b81c0b9384381c0b8284b81c0b8285b81c0b8286381c0b8286b81c0b8287b81c0b8288381c0b8289381c0b828a381c0b828bb81c0b829d4ba3ce0702e0e91148a381c0b83a745e2ee0702dcea91a8d381c0b73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨168,176,256,288,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 26166 :=
  Segment.checked (readColumns 256 0x84381c0a8541bce10e0702954a6a384381c0a351998e10e0702854262384381c0a05017ce0ee0702793c5c383b81c09d4e964e0ce07026d3656382381c09a4d150e06e0702f57a994c945202e0702f178984c13d1fce0702f178974b9351f6e0702ed76964b1311f0e0703399cbb5da552a4a57a381c0d76bb359aba5d2512848677381c0d766a291447473381c0dd67118da64516f1105cce07010c9d6e0701089dee0701089e6e0701049eee0701049f6e0701049fee070104a04e070104a0ae070108a12e070108a18e07010ca1ee070110a24e070114a28e070118a2ee07011ca34e070120a38e070124a3ee07012ca42e070134a46e07013ca4ae070144a4ee07014ca52e070154a56e07015ca58e070168a5ae070174a5ce070180a5ee07018ca60e070198a62e0701a4a62e0701b4a62e0701c4a64e0701d4a66e0701e4a670984b81c07e399c7a3d0984b81c0824994763b0984b81c087497c7a30e070230e1ee070244a14e070258a0ae07026ca02e0702849fae07029c9f4e0702b49ece0702cc9e6e0702e89e0e070304a652676381c0ca39b475cee070350e6f1519bc3c66f0919b40866afc19a3d8666f21993bc662ec1983a865ee819739c65ae5195b90654e319438864ee2192b88646e1190b8463ee118eb88636e218cb8862ee318a390622e518739c614e8183ba8604ed17e3c440000000000000001c4e0703649c6e0703689c4e07037080000000001c4e0703709cee0703589d4e0703489d8e0703389dce07032c9e0e0703209e2e0703149e6e0703089e8e0702fc9eae0702f49ece0702e89eee0702dc9eee0702d49f0e0702c89f0e0702bc9f2e0702b49f2e0702ac9f2e0702a49f0e07029c9f0e0702949eee07028c9eee0702849ece0702809eae0702789e8e0702709e6e07026c9e4e0702689e2e0702609dee07025c9dce0702589d8e0702589d4e0702549d0e0702509cce07024c9c6e07024c9c09216ea485b092168a445909115fa4457091174b81c0db59a44dece0703595a9237fb81c0d255248e0ee0703355293387381c0c954a4ce28e07030d569438d381c0ba5ca9d4e94490381c0ba5d29d4e9e4f25164ae0702e974a753a753a984c24da54e0702e57292397381c0b95ca44e66e0702e5729139bb81c0b95ca44e76e0702e5729139fb81c0b95ca48e84e0702e974933a3381c0942a4b81c0962a6381c0972a7b81c0992a9381c09a2aab81c09c2ac381c09d2ad381c09f2ae381c0a12af381c0a42b0381c0a62b1381c0a92b1b81c0ac2b2381c0af2b2b81c0b12b3381c0b42b3b81c0b72b3b81c0ba2b4381c0bd2b4381c0c02b4381c0c32b4381c0c62b4381c0ca2b4381c0cd2b3b81c0d02b3381c0d42b2b81c0d82b2381c0db2b1b806c4e41b03a86bcf11ae3e46b5001abc1c6a91071381c0dd3a7c69d0e070350e932476381c0cf39f4c9dee070330de2e0703289e8e0703209ece0703189f0e0703149f2e07030c9f6e07030c9f8e0703089fce0703049fee070341a0c0380381c0d0682fce02e0702fca06e0702f8a06e0702f4a08e0702eca0ae0702e8a0ce0702e4a0ee0702e4a10f47a381c0b8384b81c0b8285381c0b7285b81c0b7286381c0b8286b81c0b8287381c0b9287b81c0b9288381c0b9289381c0b928a381c0b92a0cb230e0702e0e97158ab81c0b83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨160,168,288,320,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26494 :=
  Segment.checked (readColumns 256 0x80b81c0ba479ece00e0702e93273380381c0ba501b4e00e0702e94e6837fb81c0b956990dfee0702dd6a8b459851fce07030180b05827d3e5e57f381c0bf5fa793c5b47eb81c0be5f271385847e381c0be5f26d365647d381c0cf67af57a9a4d1515f0e07033d9ec6632f57a994c9499eae0703358ec46230180b95caa9548c461421e4e07034d908b459391dce07035d948b459311cee070371984b3689285b448171b81c047274381c047276b81c046278b81c04527a381c04527c381c04527db81c04527fb81c045281381c045282b81c045284381c046285b81c046287381c047288381c048289b81c04928b381c04a28c381c04b28db81c04d28eb81c04e28fb81c050290b81c052292381c054293381c056294381c058294b81c05b295381c05d296381c060296b81c063297381c066297b81c069298381c06d298b81c070299b81c07429ab81c07829c43218e0701f0e730c86381c08039cc3218e070210e73229143218e0702252733399cb65b229145e2f0c86381c08e79ccaa551c87b81c09349ccb65b2284b81c09849d49e08e070278e77287fb81c0a439e49df6e0702a8e7d267c381c0b039fc8de8e0702dce811f78b81c0bf3a0c6ddae07031ce851674381c0d13a1c3c687091a1408684fb1a0bd0680ee1a03a867ee619f38c67ae119e380676e070374a74e07036ca72e070368a70e070360a6ee07035ca6ce070358a68e070354a66e070350a62e07034ca60e070348a5ce070348a58e070344a54e070344a52e070344a4ee070340a48e070340a44e070344a3ee070344a3ae070344a34e070348a2ee07034ca2ae07034ca24e070350a1ee070354a18e070358a12e07035ca0ce070360a06e070364a00e07036c9fae0703709f4e0703749eee0179b805dee1100703785c4e0703789c6e0703749c4e070378800000000000000000000001beca171b81c0c5272b81c0c1273b81c0bd274381c0ba274b81c0b7275381c0b4275b81c0b2275b81c0af275b81c0ad275b81c0ab275b81c0a9275b81c0a7275381c0a5275381c0a3274b81c0a2274381c0a1273381c09f272b81c09e272381c09d271381c09c2702705ba9b16d2685aa9a167a6458a9915e26056c98172381c0dd58260de6e07035d529a37eb81c0d351274e0ae07033ca18e070328a26e0703154e9938cb81c0bd5ba9d4e9648fb81c0ba5d29d4e9e4f251648e0702e572a6532713892594b81c0b85c291489a4d2552a90697381c0b85c23ce66e0702dd6e8e39bb81c0b75ba38e76e0702dd6e8e39fb81c0b85c23ce86e070240a8ce070244a94e070248a9ae07024caa0e070254aa6e070258aace070260ab2e070264ab6e07026cabce070274ac0e07027cac4e070288ac6e070290acae07029cacce0702a8ad0e0702b0ad2e0702bcad4e0702c8ad4e0702d4ad6e0702e0ad8e0702ecad8e0702f8ad8e070304ad8e070310ad8e070320ad8e07032cad6e07033cad6e070348ad4e070358ad2e070368ad0e070378acee21b33a06c8f01b13e06c1001af4206b71074381c0d43ac45dd8e070338ea71e77b81c0ca3a7499e2e070318e8f2f7a381c0c437b381c0c127c381c0bf27d381c0be27e381c0bd27eb81c0bc27fb81c0bb280381c0bb280b81c0ba281b81c0ba282381c0ba282b81c0ba282b81c0b9283381c0b9283b81c0cd66ae4e0ee0703359ab9384381c0b9284381c0b8284381c0b8284381c0b8284381c0b8284381c0b8284381c0b9283b81c0ba283b81c0bb283b81c0bc283381c0bd283381c0be283381c0be283381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨168,176,288,320,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26314 :=
  Segment.checked (readColumns 256 0x202e0702f0a00e0702f0a00e0702f5247737fb81c0bd4d1c0dfee0702f5426b37f381c0be5321d0e6747f381c0bf55a1d0e6347eb81c0c0582713888441815fae0703056a9f4fa25125d57e381c0c35c2b55aa150a25125a67db81c0c55e2c160a351a29145867cb81c0c95fae572b2592954a8a451c0e05587bb81c0cc60a29145347a381c0d06222d1651478b81c0d463140dd8e070361908b459391cae070375964c36892c5b64a171b81c049274381c048276381c047278381c04727a381c04627bb81c04627db81c04627f381c046280b81c046282381c046283b81c047285381c047286b81c048288381c049289381c04a28ab81c04b28c381c04c28d381c04e28e381c04f28fb81c051290b81c053291b81c055292b81c057293b81c059294b81c05b295381c05e295b81c061296381c064296b81c067297381c06a297b81c06e298b81c071299b81c07529ab81c07929bc2e16e0701f0e730c86381c08139cc3218e070214e730c86381c08a39ccce672d96c8a45178bc3218e07023de732a9546e1ee0702512732d96c8610e0702652752681b81c09f39dc9dfee070294e7b267db81c0ab39f491eee0702c4e7f227a381c0b83a0479e0e070300e831a76381c0c93a1451cee070350e850e1a1420685001a0be0682f21a03b067ee819fb9467ce219eb80678e070374a76e070370a74e070368a72e070360a70e07035ca6ee070358a6ae070350a68e07034ca66e070348a62e070348a60e070344a5ce070340a58e070340a54e07033ca52e07033ca4ee07033ca48e07033ca44e07033ca3ee07033ca3ae070340a34e070340a2ee070344a2ae070344a24e070348a1ee07034ca18e070350a14e070354a0ee070358a08e07035ca02e0703609fce0703689f6e07036c9eee0703709e8e0703789e2e0176b84401c4e0703789c4e0703789c4e0703788000000000000000000000001bcc817030c5c6e0702fc9cae0702f09cce0702e49cee0702d89d0e0702cc9d0e0702c49d2e0702b89d2e0702b09d2e0702a89d2e0702a09d0e0702989d0e0702909cee07028c9cce0702849cae0702809c6e07027c9c4e0702789c09d16f2705b69c16ba6c5a49a165a685829915ca6456699174381c0db56268deae070359449f37f381c0d2283381c0ce286b81c0ca28a381c0c550a78e34e0702f566a653261240e0702ed76a85427d3e95592b81c0b95ca994c9c4e249654e0702e170a45226934954aa41a5ee0702e1708f39a381c0b75ba38e70e0702dd6e8d39e381c0b75ba38e80e0702dd6e8e3a2381c08f2a4381c0902a5b81c0922a7381c0932a8b81c0942aa381c0952abb81c0972ad381c0992ae381c09b2afb81c09c2b0b81c09f2b1b81c0a12b2b81c0a32b3381c0a62b4381c0a92b4b81c0ac2b5381c0ae2b5b81c0b12b6381c0b42b6381c0b72b6b81c0ba2b6b81c0bd2b7381c0c02b7381c0c42b7381c0c72b6b81c0ca2b6b81c0ce2b6b81c0d12b6381c0d52b5b81c0d92b5381c0dd2b4b886d0e81b33bc6c8f81b1bfc6c10771381c0dc3aec3dd2e07034ceb51676381c0cd3abc71dee070324ea52379381c0c53a6ca9e8e07030ce87357bb81c0c037cb81c0bf27db81c0bd27e381c0bc27f381c0bb27fb81c0ba280b81c0ba281381c0b9281b81c0b9282381c0b9282b81c0b9283381c0b9283381c0b9283b81c0b9284381c0cd66ae4e10e07033198b8384381c0b8284381c0b8284381c0b8284381c0b8284381c0b8284381c0b9283b81c0ba283bf5faf379b81c0bb483381c0bc283381c0bd282b81c0be282b81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨160,168,320,352,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 27719 :=
  Segment.checked (readColumns 256 0x7d381c0c427cb81c0c527c381c0c627bb81c0c727b381c0c84ba08deae070325407a37ab81c0ca539d4deae07032d587137a381c0cc591b4de8e0703396c6a379b81c0cf5d99cde4e0703457e92491ecf664578381c0d361188ddce0703598a60375b81c0d964178dcce070375965c3681685b258171381c057273b81c056275b81c055277381c054279381c05327ab81c05327c381c05227db81c05227f381c052280b81c052282381c052283b81c052285381c053286b81c054288381c054289381c05528ab81c05628c381c05728d381c05928eb81c05a290381c05b291381c05d292b81c05f294381c061295381c063296381c066297381c068298381c06b299381c06e29a381c07129b381c07429c381c07829d381c07b29eb81c07e29fc3e1ee070208e851188b81c0863a1c4622e070228e8b1289381c08e3a344e26e070248e8f1389b81c0973a4cee772e9745228e07026d6952f97c562ae07028129730984562afa7d381c0a55a64c663168b422110180bedf6e0702ade9b2b95c29f6e0702c529b0d7ab81c0b83a7435e0e0702fce9d0b76381c0c83a7421cee070348e9d021a73f069cf31a6ba869ae31a6380696e07036ca96e070360a94e070358a92e07034ca90e070344a8ee070338a8ce070330a8ae070328a88e070320a86e070318a82e070314a80e07030ca7ce070308a7ae070304a76e0702fca74e0702f8a70e0702f4a6ce0702f4a68e0702f0a64e0702eca60e0702eca5ae0702e8a56e0702e8a50e0702e8a4ce0702eca46e0702eca40e0702eca3ae0702f0a34e0702f4a2ee0702f4a28e0702f8a22e0702fca1ce070304a16e070308a10e07030ca0ae070314a04e07031c9fce0703209f6e0703289f0e0703309e8e070361b0cf378381c0d5276b81c0db274b81c0dd272b81c0de200000000000000000000000000006e3205c0c2171b81c0bd272b81c0b9273b81c0b6274381c0b3274b81c0b0275381c0ad275381c0aa275381c0a8275381c0a6274b81c0a4274381c0a2273b81c0a0273381c09f272b81c09d271b81c09c2702685be9916e2605ac9616725458a9415fa485c8e0703797292378b81c0d85aa44df4e0703516691381381c0cf5a240e10e07032578a65323d21ee07033198b75ba89448d58a381c0b65b28542974ba31634e0702d96c8b38fb81c0b55aa7d3e944a23d1e89692381c0b45a220e52e0702d16888397381c0b45a21ce64e0702d1688739b381c0b45a21ce76e070220a7ee070224a84e070228a8ce07022ca94e070230a9ae070234aa0e070238aa6e070240aaae070244ab0e07024cab4e070254ab8e07025cabce070268ac0e070270ac4e07027cac6e070284acae070290acce07029cacee0702a8ad0e0702b4ad2e0702c0ad4e0702ccad4e0702d8ad6e0702e4ad6e0702f0ad6e0702fcad6e07030cad6e070318ad6e070328ad6e070334ad4e070344ad4e070354ad2e070364ad0e070378acee31b33b46c8f61b1bf46c10473b81c0d43af425d6e070334eb90c77381c0c83acc41e2e070310ead349a44de8e0703012a7349a459eee0702f929f349a465f2e0702ed2971e7db81c0b93a348dfae0702dce7f2a7f381c0b6380381c0b4280b81c0b3281381c0b3281381c0b2281b81c0b2281b81c0b3281b81c0b3281b81c0b4282381c0b4281b81c0b5281b81c0b7281b81c0b8281b81c0b9281b81c0bb281b81c0bc281381c0bd281381c0be280b81c0be280b81c0bf280381c0c027fb81c0c127f381c0c227f381c0c327eb81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨168,176,320,352,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 27636 :=
  Segment.checked (readColumns 256 0x1f8e0703109f6e0703109f2e0703149f0e0703189eee0703209ece0703249eae070329348037a381c0cb511e4de8e0703315274379b81c0ce571c0de6e07033d666d379381c0d15c1a8de2e0703497867377b81c0d5602492464476b81c0d761988dd4e0703698c5f372381c0dd65174da25c16c9685c059173381c058275381c056277381c056278b81c05527a381c05427bb81c05427db81c05327f381c053280b81c053282381c053283381c054284b81c054286381c055287b81c055289381c05628a381c05728bb81c05828d381c05a28e381c05b28fb81c05c291381c05e292381c060293b81c062294b81c064295b81c067296b81c069297b81c06c298b81c06f299b81c07229ab81c07529bb81c07929d381c07c29e381c07f29fc3e1ee07020ce831088381c0873a1c4622e07022ce891289381c08f3a2c4a24e07024ce8d1389b81c0983a44ee772e9745228e0702716932e9745228e0702852952f97c562b0783be9f4e07029da992994c1a02e0702b12992b95c29f2e0702c929b0d7a381c0b93a6c35dee070304e9b0a75b81c0ca3a7419cce070354e9d011a6bec69af11a6ba0698e21a6381c0de2a5b81c0da2a5381c0d72a4b81c0d52a4b81c0d22a4381c0d02a3b81c0cd2a3381c0cb2a2b81c0c92a1b81c0c72a1381c0c52a0b81c0c42a0381c0c229f381c0c129eb81c0c029db81c0be29cb81c0bd29c381c0bc29b381c0bb29a381c0bb299381c0ba298381c0b9296b81c0b9295b81c0b9294381c0b9292b81c0b9291b81c0b9290381c0ba28eb81c0ba28d381c0bb28bb81c0bc28a381c0bc288b81c0bd287381c0bf285b81c0c0284381c0c1282b81c0c3281381c0c427f381c0c627db81c0c827c381c0ca27a381c0d66b330de0e070361b0d0376b81c0d9274b81c0dc272381c0de2000000000000000000000000000006cb205bcc11702f45c6e0702e49cae0702d49cce0702c89cee0702bc9cee0702b09cee0702a89cee07029c9cee0702949cce07028c9cae0702889c8e0702809c6e0702789c09d1702705ba9a16ca645a6971652585849515e24c5cee0703716c93379b81c0d75924cdf6e07034d6292381b81c0ce59244e12e07032174a552a41220e07033198c2612dd6ea351a39a2ae0702dd6ea251261308d58db81c0b65b28542964b22d640e0702d56a8a392b81c0b55aa24e54e0702d16888397381c0b45a21ce66e0702d1688739bb81c0b45a21ce76e070220a7ee070224a86e070228a8ee07022ca94e070230a9ce070234aa2e070238aa8e07023caace070244ab2e07024cab6e070254abae07025cabee070264ac2e070270ac6e070278ac8e070284acce070290acee07029cad0e0702a4ad2e0702b0ad4e0702bcad6e0702c8ad8e0702d4ad8e0702e0ad8e0702f0adae0702fcadae070308adae070318ad8e070324ad8e070334ad8e070344ad6e070354ad4e070364ad2e070374ad0e41b3bb46ccf61b23f9c4e070374ec50374381c0d23b0421d6e070330ebd0b77b81c0c73adcd2690d79381c0c34accd269107ab81c0bf4ab4d269137c381c0bc4a9459f6e0702e8e9f41a0cd2691a7eb81c0b85a5d168b3f9fcd2691e7fb81c0b66a349200e0702d0e7d2c81381c0b3381b81c0b2281b81c0b1282381c0b1282381c0b1282b81c0b1282b81c0b1282b81c0b2282b81c0b3282381c0b4282381c0b5282381c0b7281b81c0b8281b81c0b9281b81c0bb281381c0bc281381c0bd280b81c0be280381c0bf280381c0c027fb81c0c127f381c0c227eb81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨160,168,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27190 :=
  Segment.checked (readColumns 256 0x1f8e0703189f6e07031c9f2e0703209f0e0703249ece0703289eae07032c9e6e0703349e2e0703389e0e07033d248c377381c0d1501fcddae0703495079376381c0d4571d0dd6e0703596670375381c0d85c9b4dd0e0703697c6a372381c0dd6219cd966516998c5b6611701805cae0701789d2e0701749d8e0701709dee07016c9e4e0701689eae0701689eee0701649f4e0701649fae070164a00e070164a04e070164a0ae070164a0ee070168a14e070168a1ae07016ca1ee070170a24e070174a28e070178a2ee070180a34e070184a38e07018ca3ee070194a44e07019ca46e0701a4a4ae0701b0a4ee0701bca52e0701c4a56e0701d0a5ae0701dca60e0701eca66e0701f8a6ce070204a730c86381c08539dc361ae070220e7d0f87b81c08c3a044220e070240e831088381c0943a1cf279369b4aa551188b81c0996a24de6f2b95c4a24e07027568d2c9644e26e0702892912e97452290783be9f4e07029da932994c2a00e0702b12972c96435f4e0702c92990e7ab81c0b83a6c35e0e070300e9d0b76381c0c83a7c1dcee070348ea1011a83ec6a0f21a83a06a0e11a8381c0dd2a7b81c0d92a7b81c0d62a7381c0d32a6b81c0d02a6b81c0cd2a6381c0cb2a5b81c0c82a5381c0c62a4b81c0c42a4381c0c22a3b81c0c02a3381c0be2a2b81c0bc2a1b81c0ba2a1381c0b92a0381c0b729f381c0b629eb81c0b529db81c0b329cb81c0b229bb81c0b129ab81c0b1299381c0b0298381c0b0296b81c0af295381c0af294381c0af292b81c0af291381c0af28fb81c0b028e381c0b028cb81c0b028b381c0b1289b81c0b2288381c0b3286381c0b4284b81c0b5282b81c0b6281381c0b727f381c0b927d381c0bb27b381c0cf67af4de4e070345a2c1376b81c0d369b18dd0e07037080000000000000000000000000000000000000001a2c116a2f05aab816aad45aab3169ac45a2af1662b8588ac15daac568aa15829c5c8e0703789e0e0703609f2e070350a00e070344a0ce070330a1ae07031968a954a75224e0702f178aa55285429858c381c0ba5d29d4e9e4f265329468eb81c0b95ca48e44e0702e1708f393b81c0b75ba38e56e0702d96c8c398381c0b65b230e68e0702d96c8c39cb81c08c29eb81c08c2a0b81c08d2a2381c08d2a4381c08e2a6381c08f2a7b81c0902a9381c0912aab81c0922ac381c0932adb81c0952aeb81c0962afb81c0982b0b81c09a2b1b81c09c2b2b81c09f2b3b81c0a12b4381c0a42b4b81c0a72b5381c0aa2b6381c0ac2b6381c0af2b6b81c0b22b7381c0b62b7381c0b92b7b81c0bc2b7b81c0bf2b7b81c0c32b7b81c0c62b7b81c0ca2b7b81c0ce2b7b81c0d22b7381c0d62b6b81c0da2b6b806d8e91b5bcc6d4fa1b4401cee07034cecd0375b81c0cb3b24d2690578381c0c64b14d269067a381c0c14b04ce67077c381c0bc4af4ce67097eb81c0b94ae51e8f3399c7a3d148a43e1f0a81381c0b58accca651e8f452290b83b81c0b36ab46e370c863f5fae0702c16a7198cc2a14fc7e381c0ae5a8462310a853f1f8e0702ad6993198c92491789381c0aa5a3cce671f88b81c0a84a04d2692888b81c0a6488b81c0a5288381c0a4288381c0a3287b81c0a3287b81c0a2287381c0a2286381c0a3285b81c0a3285381c0a4284b81c0a6284381c0a8283381c0ab282b81c0af281b81c0b3280b81c0b7280381c0ba27fb81c0bd27eb81c0bf27e381c0c127db81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨168,176,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27112 :=
  Segment.checked (readColumns 256 0x7f381c0c527e381c0c627db81c0c727cb81c0c827c381c0c927b381c0ca27ab81c0cc279b81c0cd278b81c0ce278381c0d0277381c0d14b220ddae673381c0d3511f91d8e0703515478375381c0d6581d0dd2e0703616c70373b81c0da5e1b4dc6e070375866a36599c5a46516c98c5c061172381c060274381c05f275b81c05e277381c05d278b81c05c27a381c05b27b381c05b27cb81c05a27e381c05a27fb81c05a280b81c05a282381c05b283381c05b284b81c05c285b81c05c287381c05d288b81c05e289b81c06028b381c06128c381c06228db81c06428f381c066290381c068291381c06a292381c06d293381c070293b81c072295381c075296381c078297381c07c298b81c07f29ab81c08229c43218e070218e750d86b81c08a39e43a1ce070234e7d0f87b81c0913a044220e070254e831088381c09a3a1cda6d2a9544622e07027968b2b95c4a250582be5f2e07028da8d2c9644e270c8641a0cf97cb81c0a87a44a6530b7f381c0ae4a54b2590e7c381c0b44a5c3de8e0702e8e990d77b81c0c13a6c2dd6e070328e9d0673381c0d53a7c0469efa1a7bbc69ee61a7b8069ee070370a9ce070364a9ce070354a9ae070348a9ae07033ca98e070334a96e070328a96e07031ca94e070314a92e07030ca90e070304a8ce0702fca8ae0702f4a88e0702eca86e0702e4a82e0702e0a80e0702d8a7ce0702d4a78e0702d0a76e0702c8a72e0702c4a6ce0702c0a68e0702c0a64e0702bca5ee0702bca5ae0702b8a54e0702b8a4ee0702b8a4ae0702b8a44e0702b8a3ee0702b8a38e0702bca32e0702bca2ce0702c0a24e0702c0a1ee0702c4a18e0702c8a10e0702cca0ae0702d0a02e0702d49fce0702dc9f4e07033198b837b381c0ce672ecde2e07033d9ebe376b81c0d96cb45a2c2473b81c0dc6c320c00000000000000000000000000000000000000000198c11672f059cb9166adc592b6160ad840001cee0703709e4e07035c9f4e070350a02e070340a0ee070330a1ae07031958a85428d226e0702f57aac5628d469a58cb81c0bb5da58e3ce0702e97493391b81c0b85c240e50e0702dd6e8e396381c0b75ba34e62e0702d96c8c39ab81c0b65b230e72e070230a7ae070230a82e070234a8ae070234a92e070238a98e07023caa0e070240aa6e070244aace070248ab2e07024cab6e070254abce070258ac0e070260ac4e070268ac8e070270acce07027cacee070284ad2e070290ad4e07029cad6e0702a4adae0702b0adae0702bcadce0702c8adee0702d4ae0e0702e4ae0e0702f0ae0e0702fcae0e07030cae0e070318ae0e070328ae0e070338ae0e070348adee070358adee07036cadce01b6ba86d8f41b5bedc4e070374ed2ff74381c0d13b4409d8e070328ecd349a40de2e0703112c9349a411ece0702fd2c53399c15f6e0702ed2c140a048241108842211048240a050080381c0b89aec7a3d0e873fdfee0702d16b71d8ec361afe7f381c0b15ac47238fe7f381c0af4aac6a34fd7eb81c0ac4a946632e0702a8e9f3399c5e2ee0702a12952f97c562ae07029d2892b95c4a24e070295277298c381c0a438ab81c0a328a381c0a2289b81c0a1289381c0a0288b81c0a0287b81c0a0287381c0a1286b81c0a2285b81c0a3285381c0a5284381c0a8283381c0ad282381c0b1281b81c0b5280b81c0b927fb81c0bc27f381c0be27eb81c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨160,168,320,352,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 26011 :=
  Segment.checked (readColumns 256 0x1fee0703009fae0703049f8e0703089f4e0703109f2e070315287637c381c0c64e1c0deee070321446b37bb81c0c95399cdece07032d586437ab81c0cd58984de8e0703396a5e379b81c0d15ca29145b478b81c0d35ea2d1659477381c0d6602311857475b81c0d962154dcce07037190533671445ac5016f93c5cae0701349d2e0701309dae0701309e0e07012c9e6e07012c9eee0701289f4e0701289fae070128a00e070128a04e070128a0ae07012ca10e07012ca14e070130a1ae070134a1ee070138a24e07013ca28e070140a2ce070144a32e07014ca36e070154a3ae070158a3ee070160a42e070168a46e070174a48e070180a4ae070188a4ce070194a4ee0701a0a50e0701aca52e0701bca54e0701c8a56e0701d8a5ae0701e4a631c8e42210e0701f52671e8f42612e07020526b1f8fc2a14e07021526f2190c2e16e07022927132994b65b229145e2f0c86381c08e79d4aa551a88381c09349e4b65b1e85381c09849fc860ae070274e832180b81c0a33a1c81f8e0702a0e8b1f7c381c0af3a3475eae0702d8e8f1a78b81c0be3a3c59dae070318e911174381c0d13a4c2c693051a4bf8690f51a43b8690e81a3b9068ee01a3381c0de2a2b81c0db2a2b81c0d92a2381c0d62a1b81c0d42a1381c0d22a0b81c0d02a0381c0cf29fb81c0cd29f381c0cc29e381c0ca29db81c0c929d381c0c829c381c0c729bb81c0c629ab81c0c5299b81c0c4298b81c0c3297b81c0c3296b81c0c2295b81c0c2294381c0c2293381c0c2291b81c0c2290381c0c228f381c0c328db81c0c328c381c0c428ab81c0c4289381c0c5287b81c0c6286381c0c7284b81c0c8283381c0c9281b81c0cb280381c0cc27eb81c0ce27cb81c0cf27b381c0d96cb48de4e0703609dce07036c9d2e0703749cae07037480000000000000000000000000000000000198c8169b005acbb16bae05b0b516c2cc5b0b116babc5acae16a2b45a2ac1672ac590ab15f2b04001c8e0703749e4e07035c9f8e07034ca06e07033ca16e070330a22e07031ca2ee070308a3ae0702e16ca2391381c0bd5ea68e50e0702ed7696396b81c0ba5d24ce64e0702e5729139b381c0b85c240e76e0702e1708f39fb81c0b85c23ce86e0702e1708f3a3b81c0902a5b81c0912a7381c0912a9381c0922aab81c0932ac381c0952ad381c0962aeb81c0982afb81c09a2b1381c09c2b2381c09e2b3381c0a02b3b81c0a32b4b81c0a52b5381c0a82b6381c0ab2b6b81c0ae2b7381c0b02b7b81c0b32b7b81c0b62b8381c0b92b8381c0bd2b8b81c0c02b8b81c0c32b8b81c0c62b8b81c0ca2b8381c0cd2b8381c0d12b7b81c0d52b7b81c0d92b7381c0dd2b6b886d8e91b5bc86d2fb1b3c086cb0a74381c0d33b1c41d8e070330ec11577b81c0c73aec65e4e07030ceb51e7ab81c0bf3ab48df0e0702f0ea5287d381c0b93a64b9f8e0702dce7f3c7f381c0b5380381c0b4280b81c0b2281b81c0b1282381c0b1282b81c0b0283381c0b0283381c0b0283b81c0b0284381c0b0284381c0b1284381c0b1284381c0b2284b81c0b3284b81c0b4284381c0b5284381c0b6284381c0b7283b81c0b8283381c0b9283381c0ba282b81c0bb282381c0bc281b81c0bd281381c0be280b81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨168,176,320,352,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 28881 :=
  Segment.checked (readColumns 256 0x208e0702eca04e0702f0a00e0702f89fce0702fd1c7f37eb81c0c04b9dcdf6e0703093c7237d381c0c3519b4df2e070315506a37c381c0c75699cdeee070325626437b381c0cb5a984deae070335708b459791e6e07033d785c378b81c0d25f968ddee070355848d469611d6e0703618a56372b81c0dd65150da25216c9445c050172b81c04f274b81c04e276b81c04d278381c04c27a381c04c27bb81c04b27d381c04b27eb81c04b280381c04b281b81c04b283381c04c284b81c04c285b81c04d287381c04e288b81c04f28a381c05028b381c05128cb81c05228e381c05428f381c055290b81c057292381c059293381c05b294b81c05d295b81c060296b81c062297381c065298381c068299381c06b29ab81c06e29bb81c07229cb81c07529e43a1ce0701e4e7d0f87b81c07c39fc3e1ee070200e833a9d4d269289444220e070211a85359aca6531188b81c0895a24de6f2b95c4a24e07023568b2b95c4a24e07024928f2d96c4e26e0702592912e9745228e070271295158abe9f4e0702852972b95c3208e07029d299107eb81c0ad3a6c41eee0702d0e9b0e79b81c0bc3a742ddce070318e9d0673b81c0d23a740069cfa1a73c869ceb1a6b9869ae21a6381c0de2a6381c0db2a5b81c0d92a5381c0d62a4b81c0d42a4b81c0d12a4381c0cf2a3381c0cd2a2b81c0cb2a2381c0ca2a1b81c0c82a0b81c0c62a0381c0c529fb81c0c429eb81c0c229db81c0c129d381c0c029c381c0bf29b381c0bf29a381c0be299381c0bd297b81c0bd296b81c0bd295381c0bd293b81c0bd292b81c0bd291381c0bd28fb81c0be28e381c0be28cb81c0bf28b381c0c0289b81c0c1288381c0c1286b81c0c3285381c0c4283b81c0c5281b81c0c7280381c0c827eb81c0ca27cb81c0cb27b381c0d76bb38de4e070365b2d2377381c0d9275381c0dc272b81c0de2000000000000000000000000000000006a30c5b0bc16dae05bab416f2c05bead1702a85c0a816fa985bea416f2885baa016da785b29d16ba6c5a69a167a605929716125457a94174b81c0db5b250dece070355629537fb81c0d056a54e0ee0703315895387381c0c756a50e28e0703359aba5d29d4e9358d381c0b95ca954a91490381c0b85c2914890492b81c0b85c291489a4d23d654e0702dd6ea251261309349a35a5ee070230a68e07022ca70e07022ca78e07022ca82e07022ca8ae070230a90e070230a98e070234aa0e070238aa6e07023caace070240ab2e070248ab8e070250abce070254ac0e07025cac6e070264acae07026cacee070278ad0e070280ad4e07028cad6e070294adae0702a0adce0702acadee0702b8ae0e0702c4ae2e0702d0ae2e0702dcae4e0702e8ae4e0702f4ae6e070304ae6e070310ae6e070320ae6e07032cae4e07033cae4e07034cae2e07035cae2e07036cae0e01b7b986dcee1b6bd86d6fd71b81c0dc3b4c11d4e070340ecf0877381c0c93b2c31e4e07030cec70f7b381c0bf3b0c45f2e0702ecebd389c44dfae0702e12b7389c45600e0702d52b1389c46204e0702c92ab389c46e0ae0702c12a3389c47e0ee0702b929b2384b81c0ac3a44a614e0702ace813186381c0aa386381c0a9286b81c0a8287381c0a8287381c0a8287b81c0a8287b81c0a8287b81c0a8287b81c0a9287b81c0aa287b81c0ac287b81c0ad287381c0ae286b81c0b0286381c0b1285b81c0b3285381c0b4284b81c0b5284381c0b7283b81c0b8283381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨168,176,320,352,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 28057 :=
  Segment.checked (readColumns 256 0x20ce0702e4a08e0702e8a04e0702f0a00e0702f51c7937f381c0bf4b1c8dfae070301386d37db81c0c2509a4df4e0703114c6537cb81c0c655188df0e0703215c5f37bb81c0ca5921d0e5c47ab81c0cc5b168de8e07033d72884415d1e4e0703497889449551dee0703558053375b81c0d861944dcae07037590503681385b04d16f92c5c8e0701289d0e0701289d8e0701249dee0701209e6e0701209ece07011c9f2e07011c9f8e07011c9fee07011ca04e070120a0ae070120a0ee070120a14e070124a1ae070128a1ee07012ca24e070130a28e070134a2ee07013ca32e070140a38e070148a3ce070150a42e070154a46e070160a4ae070168a4ee070174a50e07017ca54e070188a56e070194a5ae0701a0a5ce0701b0a62e0701bca66e0701cca6d0b85b81c07639bc2e16e0701e8e730c86381c07e39d4361ae070208e7930984964b0e87381c08659f4ca65269343e1ee07022d681289444220e0702412852994c4622e0702552892c964521ae07026928d1982b81c09f3a446600e070294e93177e381c0ac3a5459eee0702cce971379b81c0bb3a5c3ddce070314e990a74381c0d23a6410698fe1a63dc698f01a5bac696e61a538c694e01a4b81c0dd2a4b81c0da2a4381c0d82a3b81c0d52a3381c0d32a2b81c0d12a2381c0cf2a1b81c0ce2a1381c0cc2a0381c0cb29fb81c0c929f381c0c829e381c0c629d381c0c529cb81c0c429bb81c0c329ab81c0c3299b81c0c2298b81c0c1297b81c0c1296381c0c1295381c0c1293b81c0c1292b81c0c1291381c0c128fb81c0c128e381c0c128d381c0c228bb81c0c328a381c0c3288b81c0c4287381c0c5285b81c0c6283b81c0c7282381c0c9280b81c0ca27eb81c0cc27d381c0cd27b381c0d86c33cde6e0703509dce0703689d4e0703749cae07037480000000000000000000000000000000000019ebf1692e45a8b516aac85aaaf16aab05aaaa16a2a05a6a6168a9459ca3165a8858ca016027c5749e15aa745d4e07036d56a037bb81c0d4280381c0d0284381c0cc287b81c0c828ab81c0c428e381c0bd290b81c0be5f2b55aa552a7164ee0702f178aa552854298596381c0bb5daa1509f4fa693495698b81c09329b381c09129d381c09029fb81c08f2a1b81c08f2a3b81c08f2a5b81c0902a7381c0902a9381c0912aab81c0922acb81c0932adb81c0942af381c0962b0b81c0982b1b81c0992b2b81c09b2b3b81c09d2b4b81c0a02b5b81c0a22b6b81c0a52b7381c0a72b8381c0aa2b8b81c0ad2b9381c0b02b9b81c0b32b9b81c0b62ba381c0b92bab81c0bc2bab81c0bf2bab81c0c32bab81c0c62bab81c0c92bab81c0cd2bab81c0d12bab81c0d52ba381c0d92b9b81c0dd2b9b886e4e81b83c06def81b73fdc6e070370ed90675381c0cf3b542ddee070320ed11079b81c0c23b2c4dece0702f8ec7167d381c0ba3b0465fae0702dcebb1c80381c0b43ad4f2791f81b81c0b14ab4f2792382b81c0af4a94f2792783b81c0ad4a6cf2792c84b81c0ab4a3506833c9e4ce16e0702a9618e0702a4a1ae0702a0a1ce07029ca1ee070298a20e070298a22e070298a22e070298a22e070298a22e07029ca22e0702a0a22e0702a4a22e0702a8a22e0702aca20e0702b4a1ee0702bca1ce07032190b0386b81c0b2286381c0b3285b81c0b4285381c0b6284381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨160,176,352,384,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26533 :=
  Segment.checked (readColumns 256 0x206e070300a02e0703089fee07030c9fae0703109f6e0703189f2e0703209eee0703249eae07032c9e6e0703351a82378b81c0cf4c9e0ddee0703414072376b81c0d2531b8dd6e070351586a375381c0d75899cdd0e0703656c64372b81c0dc5e184d845f1651745a05b16b9645ba58171381c057273381c055275381c055276b81c054278381c053279381c05327ab81c05227c381c05227d381c05227eb81c05327fb81c053280b81c054282381c054283381c055284b81c056285b81c057286b81c058287b81c05a289381c05b28a381c05d28b381c05e28cb81c06128db81c06328e381c06628eb81c06928f381c06c28fb81c06f28fb81c072290381c075290b81c078291381c07c292381c07f29545e2f0582b81c083497c6e370783b81c08749942612e07022ce690a85381c08f39b4c2612b95c82410b85b81c09469ccb65b229145e2f0c86381c09869e4a2511584b81c09d4a04b2591882381c0a24a1469fee0702a0e8b1a7db81c0ae3a3c61eee0702d0e931679b81c0bc3a5c49dce070310e990e74b81c0cf3a742869d051a7bf869ef71a7bbc69ee81a738c69ce01a6b81c0db2a6b81c0d82a6381c0d52a5b81c0d22a5b81c0cf2a5381c0cd2a4b81c0cb2a4381c0c82a3b81c0c62a3381c0c42a2381c0c22a1b81c0c12a1381c0bf2a0381c0be29fb81c0bc29eb81c0bb29e381c0b929d381c0b829c381c0b729ab81c0b7299b81c0b6298381c0b6297381c0b5295b81c0b5294381c0b5293381c0b5291b81c0b5290381c0b628eb81c0b628d381c0b728bb81c0b7289b81c0b8288381c0b9286b81c0ba284b81c0ba283381c0bb281381c0bc27fb81c0bd27db81c0cf67af8deee070345a2c1379b81c0d369b14ddce070359accb374381c0dd20000000000000000000000000000000000000000000000000000074b81c0db27ab81c0d627eb81c0d2282b81c0cf285b81c0cc288b81c0c828bb81c0c328eb81c0bd291381c0c261290e4ee0702fd7e9d396381c0bd5ea68e62e0702f1789739b381c0bb5da58e74e0702ed769539f381c0952a1381c0952a3381c0952a5381c0952a7381c0952a8b81c0952aab81c0962ac381c0962adb81c0972af381c0982b0381c0992b1b81c09b2b2b81c09c2b3b81c09e2b4b81c0a12b5b81c0a32b6381c0a62b6b81c0a92b7b81c0ac2b8381c0ae2b8b81c0b12b9381c0b42b9381c0b82b9b81c0bb2b9b81c0be2ba381c0c22ba381c0c52ba381c0c92ba381c0cc2ba381c0d02ba381c0d42b9b81c0d92b9b81c0de2b93946e4ee1b8bd86e0fd1b7409c4e070370edb0774b81c0d03b5c29dce070324ed33a9d42de4e07030d2cf399cc31ece0702f92cb399cc39f4e0702e92c5389c43dfce0702d92c1389c44206e0702cd2bb1283b81c0b03add2693379bc964b1c8e45e2f1385b81c0ad8ac4da6d2592c763b1587b81c0aa6aacda6d269347a3d1789b81c0a86a8cda6d289446e28e07029969b369b4ae57208ab81c0a45a4cde6f2e9749a2ce07028d685389c4ce672e8b381c0a158b381c0a028b381c09e28b381c09d28b381c09c28a381c09c289b81c09c289381c09c288b81c09c288381c09c287381c09d286381c0a1285381c0a8284b81c0ad283b81c0b1283381c0b4282381c0b7281b81c0b9280b81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨160,168,352,384,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 28066 :=
  Segment.checked (readColumns 256 0x20ee0702f0a0ae0702f8a04e0702fca00e0703049fce0703089f8e0703109f2e070319247637bb81c0c84d1c0deae070329406b379b81c0cc529a0de4e0703395464378381c0d057984ddce070349685e376381c0d55c170dd4e0703617a5a373381c0dc61960d96561691505b25216f9445c6e0701409cee07013c9d4e0701389dae0701349e0e0701349e6e0701309ece0701309f2e0701309f6e0701309fce070130a00e070134a06e070134a0ae070138a10e07013ca14e07013ca18e070144a1ee070148a22e07014ca26e070154a2ce070158a30e070160a34e070168a3ae070170a3ce07017ca3ee070184a40e070190a42e07019ca44e0701a8a46e0701b4a48e0701c4a4ce0701d0a50e0701e0a590683381c07b397c1e0ee0701fce630884381c08339942612e07021ce6b2a9547e3f0a85381c08c59ccb65b229143218e0702416792b95c6e1ee07025527f1f84b81c09a3a147a0ae070280e8b1d80381c0a53a3c69f8e0702ace93187c381c0b23a5c51e8e0702e8e991077b81c0c33a6c2dd2e070338e9f041a7bf869ef61a7bbc69eea1a7b9469ee11a7b81c0de2a7381c0db2a7381c0d82a6b81c0d52a6381c0d22a6381c0d02a5b81c0ce2a5381c0cc2a4b81c0c92a4381c0c72a3b81c0c62a3381c0c42a2381c0c22a1b81c0c02a1381c0bf2a0381c0bd29f381c0bc29eb81c0bb29db81c0ba29cb81c0b929bb81c0b829a381c0b7299381c0b7297b81c0b7296b81c0b6295381c0b6293b81c0b6292381c0b6291381c0b628fb81c0b628e381c0b728c381c0b728ab81c0b8289381c0b9287b81c0b9285b81c0ba284381c0bb282381c0bc280381c0be27e381c0d068300df0e070345a2c237a381c0d46a31cddee07035daece374b81c0dc2000000000000000000000000000000000000000000000000000072b81c0dd27a381c0d627eb81c0d1282b81c0ce286381c0ca289b81c0c728cb81c0c328f381c0bd292381c0ae294b81c0a1297381c09c299b81c09829bb81c09629e381c0942a0381c0932a2381c0932a4381c0932a6381c0932a8381c0942a9b81c0942abb81c0952ad381c0962aeb81c0962b0381c0982b1381c0992b2b81c09a2b3b81c09c2b4b81c09e2b5b81c0a02b6b81c0a32b7b81c0a52b8381c0a82b8b81c0aa2b9b81c0ad2ba381c0b02bab81c0b32bb381c0b62bb381c0b92bbb81c0bc2bbb81c0c02bc381c0c32bc381c0c62bc381c0ca2bc381c0ce2bbb81c0d22bbb81c0d62bbb81c0da2bb3806eae41ba3b06e6f51b93f06e30374b81c0d03b7c21dce070320edb0b79b81c0c13b5c39eee0702f0ed33c9e43df6e0702dd2cf3b9dc4200e0702cd2cb3b9dc4608e0702c12c53a9d44a10e0702b12bf399cc4e1ae0702a52bb3d9ec7a3d168b43a1cff7fb81c0a77ad52a953b9dc763b158ac361afe7f381c0a48ab46e371389c3218fd7eb81c0a26a9ce6732c964964b1f8c381c0a06a7c9630e070278e933a9d4ca652e974ae30e070271a83358c381c09b38c381c09928c381c09828c381c09628bb81c09528b381c09428b381c09328ab81c09228a381c091289b81c08e288b81c08b288381c092287381c09f286381c0a6285b81c0ab285381c0af284381c0b2283b81c0b5282b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨168,176,352,384,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 28129 :=
  Segment.checked (readColumns 256 0x27f3b84b81c0bb3a14e60ee0702f0e833982b81c0be381b81c0c0280381c0c127f381c0c327e381c0c527cb81c0c642a08deee070321287537ab81c0ca4d9bcde6e070331426b378ba1d0e0703394e67478381c0d056190ddce07034d6261376381c0d55b178dd2e070365785c372b81c0dd61964d96571691585b05416e94c5c4e0701489cce0701449d2e0701409d8e07013c9dee0701389e4e0701389eae0701389f0e0701349f4e0701349fae0701389fee070138a04e070138a08e07013ca0ce070140a12e070144a16e070148a1ae07014ca20e070150a24e070158a28e07015ca2ee070164a32e07016ca36e070174a38e070180a3ae070188a3ce070194a3ee0701a0a40e0701aca42e0701b8a44e0701c8a46e0701d4a48e0701e4a510482381c07d395c160ae070200e590683381c084396c1a0ce070224e612b95c9a4d1c8e42210e070235a6b289446e28e0702492732286381c09639ec8610e07026ce812081b81c0a13a1c79fee07029ce8d1b7db81c0ad3a4461eee0702d0e931479b81c0bc3a5c3ddce070314e990a74381c0d23a6c1069cfd1a73d469cee1a73a069ce41a738069ce070374a9ae070368a9ae07035ca98e070350a98e070348a96e07033ca94e070334a92e07032ca90e070324a8ee07031ca8ce070314a8ae07030ca88e070304a84e070300a82e0702f8a7ee0702f4a7ce0702eca78e0702e8a74e0702e4a70e0702e0a6ce0702dca66e0702d8a62e0702d8a5ee0702d4a58e0702d4a52e0702d4a4ee0702d4a48e0702d4a42e0702d4a3ce0702d4a36e0702d4a30e0702d8a2ae0702d8a22e0702dca1ce0702e0a16e0702e4a0ee0702e8a06e0702eca00e0702f09f8e07033d9ebd37bb81c0d068300de6e070349a4c3377381c0d56ab24dd0e07037080000000000000000000000000000000000000000000000000001d4e07036c9ece0703549fee070340a0ce070334a1ae070328a28e070318a34e07030ca3ee0702f8a4ae0702d4a54e070290a5ee070274a68e070264a70e07025ca7ae070254a82e070250a8ae07024ca92e07024ca9ae070250aa2e070250aa8e070250aaee070254ab6e070258abce07025cac2e070260ac6e070264acce070268ad0e070270ad4e070278ad8e070280adce070288ae0e070294ae2e07029cae6e0702a8ae8e0702b4aeae0702c0aece0702ccaeee0702d8aeee0702e4af0e0702f0af0e0702fcaf2e07030caf2e070318af2e070328af2e070338af2e070344af0e070354af0e070368aeee01bbb946eced1babd46e8fd71b81c0db3b940dd4e070338ee30777b81c0c63b7c29e8e070300edb0b7c381c0bb3b5cee770c7eb81c0b64b4cea750c81381c0b24b3ce6730b84b81c0af4b250e872291446230180b81c0ab6b1506832190c42210080381c0a86afc7e3eff7fb81c0a64ae47a3cff7fb81c0a34acc7238e070284ead1b8db81c09f3a94d66b2793c6632e07027569d329949249178bb81c09b5a44e6732b8f381c09948eb81c09828e381c09628db81c09528d381c09328cb81c09228c381c09128bb81c08f28b381c08d28a381c089289381c0b45a21ce22e0702d56a89387b81c097286b81c0a3285b81c0a9285381c0ae284381c0b1283b81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨160,176,384,416,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 28025 :=
  Segment.checked (readColumns 256 0x25b0683381c0c539544e08e070320e4b1f7db81c0cb37ab81c0ce278b81c0d0277381c0d3276b81c0d4275b81c0d6275381c0d7274b81c0d8274381c0d8273b81c0d9273381c0da272b81c0db271b81c0dd271381c0de2005e25c58c90167a305ae8816fa145c6e0702089cee0702009d4e0701f89d8e0701f09dee0701e89e4e0701e49e8e0701e09eee0701e09f4e0701dc9fae0701dca00e0701dca06e0701dca0ce0701dca12e0701dca18e0701dca1ee0701e0a24e0701e4a2ce0701e4a32e0701e8a3ae0701f0a42e0701f8a46e070200a4ce07020ca50e070214a56e07021ca5ce070228a62e070230a66e07023ca6ce070248a72e070254a78e07025ca7ee07026ca831088381c09e3a244a24e070284e8d1389b81c0a53a445228e0702a0e95158ab81c0ac3a5c562ae0702c0e9b168b381c0b53a745e2efb7db81c0ba4a7c5e2efb7db81c0bf4a846230fc7e3d5eaee77381c0c56a8c8e46f576381c0cc4a949248f672b81c0d54a9be06a6f61aa3bc6a8e11aa381c0da2aa381c0d52a9b81c0d02a9b81c0cc2a9b81c0c82a9381c0c52a9381c0c12a8b81c0be2a8381c0bb2a7b81c0b82a7381c0b52a6b81c0b32a6381c0b02a5b81c0ae2a4b81c0ac2a4381c0aa2a3381c0a82a2b81c0a62a1b81c0a42a0b81c0a22a0381c0a129f381c09f29e381c09e29cb81c09c29bb81c09c29a381c09b298b81c09a297381c09a295b81c099294b81c099292b81c099291381c09928fb81c09928e381c09928cb81c09928ab81c099289381c099287381c09a285b81c09a283b81c09b282381c09c280381c09d27e381c09e27c381c09f279b81c0c060280ddce07030582a2374b81c0d26930d86a546e29c5b2c2612a89b6ae172b81c0b1274381c0b5275381c0b9276381c0be276b81c0c2276b81c0c7276381c0cc275381c0d3200000000000000000000000000000006c3105b6be16e2e45b6b516d2c45acad1672a858ca61612885809e15ea705cae0703757a9a376b81c0da60ab1589747a381c0d562a54df4e070335929237fb81c0cc662e1708f482381c0cc662dd6e8d484b81c0b65b22ce1ce0702d56a8a389b81c0b55aa24e2ee0702d1688838e381c0b45a220e40e070220a48e070220a50e070220a58e070220a60e070224a68e070224a70e070228a76e070228a7ee07022ca84e070230a8ce070234a92e070238a98e07023ca9ce070244aa2e070248aa6e070250aaae070258aaee070260ab2e070268ab6e070270abae07027cabce070284ac0e07028cac2e070298ac6e0702a4ac8e0702b0ac8e0702bcacae0702c8acce0702d8acce0702e4acee0702f4acee070304acee070314acee070324acee070334acee070348acee07035cacce070378accec1b2bc06c8ef70378ac6ee74b81c0d33b14864300803c1e0e07032d6c3209040200e0703192bf1f8fbfdfee0703052bd1f8fb81c0bc3ae47a3ce0702e0eb51d8eb81c0b53ac47238e0702c4eace0702b8aa8e0702b0aa2e0702a4a9ce070298a98e070290a92e070288a8ce070280a86e070278a7ee070270a78e070268a72e070264a6ae07025ca62e070254a5ae070250a52e070248a4ae070240a3ee070238a34e070234a2ae070234a20e070238a18e070238a10e070238a0ae07023ca02e0702409fce0702e572923) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨160,176,384,416,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26854 :=
  Segment.checked (readColumns 256 0x25f2482b81c0c437fb81c0c727d381c0c927bb81c0cc27a381c0ce279381c0d0278381c0d1277b81c0d3276b81c0d4276381c0d5275381c0d6274b81c0d7273b81c0d9273381c0da272381c0dc271381c0de25524856e8915fa1058e801679f05ac7a16e1dc5c075172b81c073274381c072275b81c070276b81c06f278381c06e279381c06e27ab81c06d27bb81c06d27d381c06d27e381c06d27fb81c06d281381c06d282381c06e283b81c06f285381c06f286b81c070287b81c071289381c07328b381c07528c381c07728d381c07928e381c07c28f381c07e290381c081291b81c084292b81c087294b81c089296381c08c298381c09029a42a14e07024ce6f0b85b81c09639d4361ae070264e7b0e87381c09d39fc3e1ee070284e831088381c0a53a1c4622e0702a4e8b3e9f4e2712b95c4a24f97cb81c0ad7a344e2706833e5f2e0702c96912e97452290783c0200fa7d381c0b77a549a4d027ab81c0bd4a5c9e4f0377b81c0c34a64a2510475b81c0cb4a7411cce070350e9f011a7bf86a0f71a83b46a0e11a8381c0dc2a8381c0d72a8381c0d32a8381c0cf2a8381c0cb2a8381c0c82a7b81c0c52a7381c0c22a6b81c0bf2a6381c0bc2a5b81c0ba2a5381c0b82a4b81c0b52a4381c0b32a3b81c0b12a2b81c0af2a2381c0ad2a1381c0ab2a0b81c0aa29fb81c0a829eb81c0a729db81c0a529cb81c0a429bb81c0a329a381c0a3298b81c0a2297b81c0a2296381c0a1294b81c0a1293381c0a1291b81c0a1290381c0a128eb81c0a128d381c0a128b381c0a1289b81c0a2288381c0a2286381c0a2284381c0a3282b81c0a4280b81c0a527eb81c0a527c381c0c46229cde8e0703158aa9377b81c0c6632acdd2e070351a8c763ab51b4b116b2d45acb8171381c0bd272b81c0c2273b81c0c7274381c0cb274381c0d0273381c0d620000000000000000000000000000000000000000000072b81c0dd277b81c0d927b381c0d627e381c0d2281381c0ce283b81c0c85da80e18e0702f57a9a388b81c0bc5e25ce2ce0702e9749438db81c0b95ca48e40e0702e17090392381c0b85c240e52e0702e1708f396b81c08f298b81c08f29ab81c08f29cb81c09029eb81c0902a0b81c0902a2381c0912a4381c0912a5b81c0922a7381c0932a8b81c0942aa381c0952abb81c0972acb81c0992adb81c09a2aeb81c09c2afb81c09e2b0b81c0a12b1b81c0a32b2381c0a52b3381c0a72b3b81c0aa2b4381c0ad2b4b81c0b02b5381c0b32b5b81c0b62b5b81c0ba2b6381c0bd2b6381c0c12b6381c0c42b6381c0c82b6381c0cc2b6381c0d12b6381c0d52b6381c0db2b5b906d6f11b53d86d330983ddc4e0703752d12f97bddd0e0703492cd2e973dddce07032d2cb43a1c8a450180be1f0f078381c0c57b1c86430080381c0c04b1486430080381c0bb4b048240e0702dcebd1f8fb81c0b43ae47a3ce0702c0eb51d8eb81c0ad3abc6e36e0702a8ea91a8d381c0a83a8c6230e070294e9ce07028ca96e070284a8ee07027ca86e070274a7ee07026ca74e070264a6ae07025ca60e070258a54e070250a4ae070248a42e070244a3ae07023ca30e070230a28e07022ca20e07022ca18e07022ca12e070230a0ce070230a08e0702dd6e8d380b81c0b75ba38dfce0702bd4c8f3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨160,176,416,448,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 28426 :=
  Segment.checked (readColumns 256 0x286e0702d0a86e0702e0a84e0702eca84e0702f8a851188b81c0c23a0c4220e070314e831088381c0c83a044220f87c381c0cb49fc7e3eff7bb81c0ce49ec7e3f1088426130278381c0d169e40dd8e07034ce750374b81c0d639bc11cee070360e6b0572b81c0da399472390772381c0dc497421c4e070378e5709193c2063f0f1000005da8058e981682485b08e16fa2c5c6e0702249cce07021c9d2e0702149d8e0702109dee07020c9e4e07020c9eae0702089f0e0702089f6e0702089fce070208a02e070208a0ae070208a10e07020ca18e070214a1ee07021ca24e070224a2ae07022ca30e070234a36e07023ca3ce070244a42e07024ca4ae070258a52e070260a5ae07026ca62e070274a690a85381c0a039c43218e07028ce750d86b81c0a639ec3a1ce0702a4e7f0f87b81c0ac3a0c4220e0702c0e871188b81c0b43a2c4a24f97cb81c0b84a3c4e26f97cb81c0bc4a445228fa7d381c0c14a548240f778b81c0c74a5c8642f875381c0cd4a648a44f972b81c0d64a6be869cf81a7bc469ee31a8381c0db2a8381c0d62a8381c0d22a8381c0ce2a8381c0ca2a8381c0c62a8381c0c32a7b81c0bf2a7b81c0bc2a7381c0b92a7381c0b62a6b81c0b32a6b81c0b02a6381c0ad2a5b81c0aa2a5381c0a82a4b81c0a52a3b81c0a32a3381c0a12a2381c09f2a1381c09d2a0b81c09c29fb81c09a29e381c09829d381c09729c381c09629ab81c095299381c094298381c094296b81c093295381c092293b81c092292381c091290381c09128eb81c09128d381c09128b381c091289b81c091287b81c091285b81c091283b81c091281b81c09227fb81c09227d381c09327b381c094278381c0bb5da54dd4e0703399cbb5da591ba9816da685c4e0702709d0e07027c9d8e0702849dee0702909e4e0702989e8e0702a49ece0702b09f0e0702bc9f2e0702c89f2e0702d89f2e0702e89f2e0702f89f2e0703089eee07031c9eae0703349e4e0703509d2e01000000000000000000000000000000000072381c0de275b81c0da278b81c0d827bb81c0d427e381c0d05daa0e00e07032586a1382b81c0be5f270e14e0702f57a99387381c0bb5da58e26e0702e9749438bb81c0ba5d24ce36e0702e5729238fb81c091292381c091294381c091296381c091298381c090299b81c09129bb81c09129db81c09129fb81c0912a1381c0922a2b81c0932a4381c0942a5b81c0952a7381c0962a8b81c0982a9b81c09a2aab81c09c2abb81c09d2acb81c09f2adb81c0a12ae381c0a42af381c0a62b0381c0a82b0b81c0ab2b1381c0ad2b2381c0b02b2b81c0b32b3381c0b62b3b81c0b92b4381c0bc2b4b81c0c02b4b81c0c32b4b81c0c72b5381c0cc2b5381c0d02b5381c0d62b4b81c0dd2b4bac6d2ef1b44aa54ed70378ecf2391c0602f0783b1d8e874381c0d27b348e470180bc1e0e0703296cb229140602e0703112c9229140602e0702fd2c72190b81c0ba3b0c8240e0702d4ec12090381c0b13af381c0ae2ae381c0aa2ad381c0a72ac381c0a42aab81c0a12a9b81c09e2a8b81c09b2a7381c0992a5b81c0962a4b81c0942a3381c0922a1b81c08f2a0381c08d29eb81c08b29d381c08929bb81c08729a381c085298381c083295b81c081293b81c080291b81c08028fb81c07f28db81c07f28bb81c07e289b81c07e287b81c07d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨160,176,416,448,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 27780 :=
  Segment.checked (readColumns 256 0x292e0702d8a92e0702e4a95158ab81c0bc3a54562ae0702fce95158ab81c0c23a54562afa7d381c0c54a541204e070320e932994c29f0e07032d2930b79b81c0cd3a442ddee070340e8f0b76381c0d23a2c29d4e070354e890a74381c0d73a142dcce070364e810b72b81c0db39fc29c4e070374e7b0719dc106710519ac1c6610b1954405689415f23458c88166a105a88116d1f85be7c171b81c07b272b81c07a274381c079275b81c078276b81c078278381c077279381c07727ab81c07727bb81c07827d381c07827e381c07927fb81c079280b81c07a282381c07c283381c07e284381c081284b81c083285b81c086286381c088286b81c08b287381c08d287b81c090288381c093288b81c095289381c09828a381c09b29445a2d0482381c09e496c66330683381c0a2498c7239128942210e0702956691f8fc52290f87c2a14e0702a5a6f20904562b0f87c32190a82b81c0ac79cc29fee0702c4e792f97c8e470a7db81c0b559f492490a7b381c0ba4a0c964b0a79381c0bf4a1c9a4d0a77381c0c54a2c29d4e070330e8f0873381c0d53a4414695001a5be8696f01a6390698e070378a98e070364a9ae070354a9ae070344a9ae070334a9ae070328a9ae070318a9ae07030ca9ae070300a98e0702f4a98e0702e8a96e0702dca96e0702d0a94e0702c4a92e0702bca90e0702b4a8ce0702a8a8ae0702a0a88e070298a84e070294a80e07028ca7ee070284a78e070280a74e07027ca70e070278a6ae070274a66e070270a60e07026ca5ae07026ca54e070268a4ee070268a48e070264a42e070264a3ce070264a36e070264a2ee070260a28e070260a20e070264a18e070264a10e070264a08e070264a00e0702689f6e0702f57a9a37b381c0be5f26cde2e0702fd7e9d375381c0d068301809f46e2845b2a316da945cee0702a09d6e0702ac9dce0702b89e0e0702c49e4e0702d09e6e0702dc9eae0702ec9eae0702f89eae0703089eae0703189e8e07032c9e2e0703449dae07036480000000000000000000000000000000000001cae0703749dae0703649e6e07035c9f2e0703549fce070348a06e07033ca10e07032ca1ae07031ca24e070300a2ce07030d86b55aa99236e07030582a1390381c0bf5fa74e48e0702f97c9b394381c0bd5ea68e5ae070264a62e070260a6ae070260a72e07025ca7ae07025ca82e07025ca88e07025ca90e070260a96e070260a9ce070264aa2e070268aa8e07026caace070274ab2e070278ab6e070280abae070288abee070290ac0e070298ac4e0702a0ac8e0702a8acae0702b0acee0702bcad0e0702c4ad2e0702d0ad4e0702dcad6e0702e4ad8e0702f4adae070300adce07030cadce07031cadce07032cadce07033cadce070350adce070368adce21b73c06daf51b64c260f571381c0dd4b64c260f574381c0d14b54964b02813e5f2f57abcde6f178b81c0c98b4c92490281381c0c34b4492490281381c0bd4b3c8e470180b81c0b94b2c8a44e0702d0ec92291381c0b03b148642e0702b0ec12090381c0a93aeb81c0a52adb81c0a22ac381c09f2ab381c09c2a9b81c09a2a8381c0972a6b81c0952a5381c0922a3b81c0902a2381c08d2a0381c08b29e381c08929cb81c08629ab81c084299381c082296b81c07f294381c07d291b81c07c28fb81c07b28db81c07b28bb81c07a28a381c079288381c078286b81c0782) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨160,176,384,416,57344,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 28333 :=
  Segment.checked (readColumns 256 0xa3c4e26e070300e8f1784381c0c23a3c6e04e070314e8f1c7eb81c0c73a3c75f4e070324e8d1d7c381c0cb3a2c79ece070334e871e7a381c0ce3a0c81e4e070340e7d2278381c0d239dc91dce07034ce6f2676381c0d5399ca5d4e070358dd0e0703609cce0703694089371b81c0dd56204d6c7b15f1dc58a741659c45a26f16b9b45b86b1701a45c8e0701a09d0e0701989d4e0701949dae0701949dee0701909e4e0701909e8e07018c9ece07018c9f2e07018c9f6e07018c9fce070190a00e070190a06e070194a0ae070198a10e07019ca16e0701a0a1ae0701a4a20e0701a8a26e0701b0a2ce0701bca30e0701c4a32e0701d0a36e0701d8a3ae0701e4a3ee0701f0a42e0701fca48e070208a50e070214a5b0683381c088398c2210e070230e6b0a85381c08f39bc2e16e07024ce750d86b81c09739e43a1ce07026ce7d389c4ca65269343e1ee07027da81349a4a2511088381c0a35a14a6531188be1f0e0702a16892b95c4a24f97cb81c0ad5a349a4d067eb81c0b24a44a251097bb81c0b84a542de4e0702fce990a76b81c0c73a6c1dd0e070344e9f031a83f86a0f81a8bbc6a2e61a8b806a2e07036caa2e070358aa2e07034caa2e07033caa2e07032caa0e070320aa0e070314a9ee07030ca9ce070300a9ae0702f8a98e0702eca96e0702e4a94e0702dca92e0702d4a8ee0702cca8ce0702c4a88e0702bca86e0702b8a82e0702b0a7ee0702a8a7ae0702a4a76e0702a0a70e07029ca6ce070298a66e070298a62e070294a5ce070294a56e070294a50e070294a4ae070290a44e070290a3ee070294a36e070294a30e070294a2ae070294a22e070298a1ce070298a14e07029ca0ce07029ca04e0702a09fce0702a49f4e0703158aaa37ab81c0c6632b0de0e07032190af375381c0d56ab2592b246cad45a6c763ae89a8be16f30c5c6e0703249cae0703389cae0703489c4e0703648000000000000000000000000000000000000000000001cee0703709e4e07035c9f2e070350a00e070344a0ce070334a18e070324a22e07030ca2ce07030582a238db81c0be5f270e40e0702f57a99392b81c0bb5da58e54e0702ed7695397381c0ba5d250e64e0702e9749339bb81c09329db81c09329fb81c0932a1b81c0932a3381c0932a5381c0942a6b81c0942a8b81c0952aa381c0952abb81c0962ad381c0972ae381c0992afb81c09b2b0b81c09c2b1b81c09e2b2b81c0a02b3381c0a22b4381c0a52b5381c0a72b5b81c0a92b6b81c0ac2b7381c0af2b7b81c0b22b7b81c0b52b8381c0b82b8b81c0bb2b8b81c0bf2b9381c0c32b9381c0c62b9381c0ca2b9381c0ce2b9381c0d32b9381c0d72b8b81c0dd2b8b986e0f11b83dc6defa71381c0dd3b74d268fb74b81c0d04b64ce66fa77b81c0c84b5c964b02813e5f2f178b81c0c26b4d1a8d249240a04e0702f16d146a3492490281381c0b85b348e470180b81c0b34b248a44e0702c0ec52190b81c0ac3b048240e0702a4ebd1f8fb81c0a63ae47a3ce07028ceb31c8e381c0a03ab46e36e070274ea7198cb81c09b3a8381c0982a6b81c0962a4b81c0942a3381c0912a1381c08f29eb81c08d29bb81c08a298b81c088295381c085292b81c08228f381c07f28cb81c07d28ab81c07d288b81c07c287381c07b285b81c0ad569e8e10e0702b55a7a382b81c0ad569e4e06e0702b55a793) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨160,176,384,416,63488,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 28053 :=
  Segment.checked (readColumns 256 0xa5c5e20e0702fce971d83b81c0c13a647e04e07030ce99207fb81c0c53a6481f8e07031ce97207cb81c0c93a5481eee07032ce93217ab81c0cd3a3c85e6e07033ce8b2278b81c0d13a1c8ddee070348e852476b81c0d43a048dd4e070358e7d2274381c0d84b2292792173381c0da521fd2771f71b81c0dd571e52731c5b1d0a69205f9c098a6e1659ac5a26916b19c5b6651701905c8e0701889cee0701849d4e0701809d8e0701809dee07017c9e2e07017c9e6e07017c9eae07017c9f0e07017c9f4e07017c9f8e07017c9fee070180a02e070184a06e070188a0ce07018ca10e070190a14e070194a1ae07019ca1ee0701a4a22e0701aca26e0701b8a28e0701c0a2ae0701cca2ce0701d8a2ee0701e4a30e0701f0a30e0701fca32e070208a34e070218a36e070224a4b1c8e44e270281381c08d596466330683381c091497c6e370783b81c0954994763b0984b81c09949acbe5f2a9547e3f148a43e1f0a85381c09d89c4ba5d249244210e0702856792793c4e06e07029927f2a95455fce0702ad285167d381c0b13a2c55ece0702dce8f1379381c0be3a4c41dce070318e970c74381c0d03a642069b021a73f069ef31a7bac69ee41a83806a0e070368aa0e070358aa0e07034caa0e07033ca9ee070330a9ee070324a9ce070318a9ae070310a98e070304a96e0702fca94e0702f4a92e0702eca90e0702e4a8ee0702dca8ae0702d4a88e0702cca84e0702c4a82e0702c0a7ee0702b8a7ae0702b4a76e0702b0a70e0702aca6ce0702a8a66e0702a8a62e0702a4a5ce0702a4a56e0702a0a50e0702a0a4ae0702a0a44e0702a0a3ee0702a0a38e0702a0a32e0702a4a2ae0702a4a24e0702a4a1ce0702a8a14e0702a8a0ee0702aca06e0702ac9fee0702b09f4e07031d8eae37ab81c0c8642c0de0e070355aac964ac91d4e070359accb65ad91aeba1682fc59ec5106f3545c0d810000000000000000000000000000000000000000000000074381c0dc279b81c0d627d381c0d3280b81c0d0283b81c0cd286b81c0ca289b81c0c628c381c0c228eb81c0ba291381c0c361a94e4ee070301809f396381c0be5f270e60e0702f57a9a39ab81c0bc5e260e72e070260a7ae07025ca82e07025ca8ae07025ca92e07025ca98e07025caa0e07025caa6e07025caace070260ab2e070264ab8e070268abee07026cac2e070274ac6e070278acae070280acee070288ad2e070290ad6e07029cad8e0702a4adce0702acadee0702b8ae0e0702c0ae2e0702d0ae4e0702dcae6e0702e8ae6e0702f4ae8e070304ae8e070310ae8e070320aeae070330aeae070340ae8e070354ae8e070368ae8e01b9ba46e6f31b93e46e2fd71381c0dc3b8401d2e07033cedd379bc01dce07031d2db369b3fdeae0703052d72592c0a04f178b81c0bc5b551e8f2592c0a04e0702dd6d146a3492490281381c0b35b348e470180b81c0af4b248a450180b81c0ab4b148642e0702a0ec12090381c0a53aec7a3ce070288eb71d8eb81c09f3ac47238e070270eab1a8d381c09a3a8c6230e070260e9d178bb81c0953a54562ae07024ce8d1389b81c0903a0c4220e070238e74e070230a64e070224a56e07021ca4ae070210a40e070204a36e0701f4a2ee0701eca28e0701e8a22e0701e4a1ce0702b15878385b81c0ac561e0e12e0702b15877383381c0ab559d8e08e0702ad56763) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨160,176,416,448,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 27150 :=
  Segment.checked (readColumns 256 0x29f178bb81c0b73a846230e0702e8ea3188c381c0bd3a8c6230e070300ea5198cc2a14fc7e381c0c25a944602e070314ea5329944df6e07031d2a5137b381c0ca3a9449e6e070330ea51178381c0cf3a8c45dae070344ea11075b81c0d33a7c41d2e070358e9d0f74381c0d83a6c39cae070368e990b71b81c0dd3a5c1c695031a440c68d034e25ca890456a24a83055b20ca7d075e9f8a770a621eca6f0d651e0a6512681d4a57196b1cc9b67116f9c05c4e0701bc9cae0701b89cee0701b49d2e0701b49d8e0701b49dce0701b49e0e0701b49e4e0701b89e8e0701b89eee0701bc9f2e0701c09f6e0701c49fae0701c89fee0701d0a02e0701d8a04e0701e4a06e0701f0a08e0701f8a0ae070204a0ae070210a0ce07021ca0ce070228a0ce070234a0ce070240a0ae07024ca08e07025ca06e070268a04e070278a00e0702849fce0702949f8e0702a49f4e0702b89eee0702c89e8e0702dc9e2e0702f4a6b2477381c0c339d475d6e070328e7d1673b81c0d33a0c406870a1a2c0c68cfb1a3bc4690e81a4384692e070374a92e070360a94e070354a94e070344a94e070338a94e070328a94e07031ca94e070310a94e070304a92e0702f8a92e0702eca90e0702e4a90e0702d8a8ee0702d0a8ae0702c8a88e0702c0a86e0702b8a82e0702b0a80e0702a8a7ce0702a4a78e07029ca74e070298a70e070294a6ae070290a66e07028ca60e07028ca5ce070288a56e070284a50e070284a4ae070284a44e070280a3ee070280a38e070280a30e070280a2ae070280a22e070280a1ae070280a12e070280a0ae070280a02e0702849f8e07030582a137bb81c0c26128cde4e07030984a4375b81c0d26930d86a646d2a45acc160ab09aeaf172381c0b2274381c0b6275b81c0b9276b81c0bc277b81c0bf278381c0c3278381c0c6278381c0ca277b81c0cf276381c0d62000000000000000000000000000000000000000073381c0dc277381c0d827ab81c0d527db81c0d3280381c0d2283381c0d0285b81c0cd288381c0cb28ab81c0c828d381c0c428fb81c0c0292381c0ba294b81c0b4296b81c0ad299381c0a729b381c0a429d381c0a129f381c0a02a1381c09f2a3381c09e2a5381c09d2a6b81c09d2a8b81c09e2aa381c09e2abb81c09f2ad381c0a02ae381c0a12af381c0a22b0b81c0a42b1381c0a62b2381c0a82b3381c0aa2b4381c0ac2b4b81c0ae2b5b81c0b02b6381c0b22b6b81c0b52b7b81c0b82b8381c0ba2b8b81c0bd2b8b81c0c02b9381c0c42b9b81c0c72b9b81c0cb2b9b81c0cf2b9b81c0d32b9b81c0d82b9b81c0de2b9ba46e4f41b93e86e2fd71381c0dd3b84de6efe74381c0d14b74da6cfe77381c0c94b6cd66afe7a381c0c24b652693269340e06f178b81c0bc6b54964b0281381c0b84b4492490281381c0b34b3c8e470180b81c0af4b2c8a44e0702acec72190b81c0a73b048240e070290ebd1f8fb81c0a13adc763ae070278eb11c8e381c09b3aab81c0982a8b81c0962a7381c0932a5381c0902a3381c08e2a1381c08b29eb81c08929c381c087299b81c084297b81c082295b81c07f293381c07c291381c07a28f381c07928d381c07828bb81c07628a381c075288b81c074287381c073285b81c0722) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨160,176,384,416,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 27732 :=
  Segment.checked (readColumns 256 0xa7c7e1ce0702f4e9f2284381c0c03a848e06e070308ea12380381c0c43a848dfae070318ea1227db81c0c83a7c89f0e070328e9f237b381c0cc3a6c8de8e070338e992379381c0d03a5c8ddee070344e952376b81c0d33a4c89d6e070354e8f2074b81c0d74e1f528d1d73381c0d9531d928b1a71b81c0dc571c5289175b9b4a85195f9a8a7f1b6219ca771e65194a6d226818c9aa6116d1805be5e171b81c05d273381c05c274b81c05b276381c05b277381c05a278381c05a279381c05a27a381c05a27b381c05a27cb81c05b27db81c05b27eb81c05c27fb81c05d280b81c05e281b81c05f283381c060284381c061285381c063286381c065287381c068287b81c06a288381c06d288381c070288b81c073288b81c076289381c079289381c07c288b81c080288b81c083288381c087287b81c08b286b81c08e285b81c092284b81c097283381c09b281b81c0a0280381c0a4299cadfae0702a8e77247d381c0af39fc7dece0702d8e871b79381c0bd3a2c59dce070314e911174b81c0d03a5430697061a640069af81a6bc069ce91a738c69ce070378a9ce070368a9ce07035ca9ce07034ca9ce070340a9ae070334a9ae070328a98e070320a96e070314a94e07030ca92e070304a90e0702f8a8ee0702f0a8ce0702e8a8ae0702e4a86e0702dca84e0702d4a80e0702cca7ee0702c8a7ae0702c4a76e0702c0a70e0702bca6ce0702b8a66e0702b4a62e0702b4a5ce0702b0a56e0702b0a50e0702b0a4ce0702b0a46e0702b0a3ee0702b0a38e0702b0a32e0702b0a2ce0702b0a24e0702b4a1ee0702b4a16e0702b8a0ee0702b8a06e0702bc9fee07032190af37db81c0c964ac4dece07032994b3378381c0cb65ad8dd4e07035daecd66ae91aabf1000000000000000000000000000000000000000000000000000074381c0db279b81c0d627db81c0d3281381c0d0284b81c0cd287b81c0cb28a381c0c828d381c0c428fb81c0c0292381c0bb294b81c0b5297381c0aa299381c0c26128ce6ee07030180a039db81c09e2a0381c09c2a2381c09b2a4381c09b2a5b81c09a2a7b81c09a2a9b81c09a2ab381c09a2acb81c09b2ae381c09b2afb81c09c2b1381c09d2b2381c09f2b3381c0a02b4381c0a22b5381c0a42b6381c0a62b7381c0a82b7b81c0ab2b8b81c0ad2b9381c0b02b9b81c0b22ba381c0b52bab81c0b92bb381c0bc2bb381c0bf2bbb81c0c32bbb81c0c62bbb81c0ca2bbb81c0ce2bbb81c0d22bbb81c0d72bbb81c0dc2bb3886ecec1babd46e8fc1b9c01c4e070370ee50374b81c0cf3b84ea750577381c0c74b7cea75057a381c0c14b6ce673057cb81c0bb4b5d22912592c4e270a8541a0d0281381c0b68b551e8f2592c0a04e0702c96d146a3492490281381c0ae5b2c8a450180b81c0ab4b1c86430080381c0a74b0c8240e070290ebf1f8fb81c0a13ae47a3ce070278eb31c8e381c09c3ab46e36e070264ea5198cb81c0973a745e2ee070250e95158ab81c0923a2c4a24e07023ce7f0f87b81c08d39a381c08a295381c088292381c085290b81c08228f381c07f28d381c07c28bb81c07928a381c078288b81c0ac561dce1ce0702ad5676386381c0ab559d4e12e0702a95474383b81c0aa551cce0ae0702a552723) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨160,176,384,416,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 27771 :=
  Segment.checked (readColumns 256 0x2a72487381c0bc3a9c9a12e0702f8ea92682b81c0c03aac9a02e070308eab257f381c0c43aac95f8e07031cea9257d381c0c93aa491eee07032cea7257ab81c0cd3a9491e6e07033cea32478381c0d03a8c8ddce070348ea12176381c0d54a1f129f1f74b81c0d74f1d129d1c73b81c0d9539bd29d1872381c0dc579ad29b155b99ca97155f190a931662188a8f1765180a891968178a831b6a970a7b1e6d16ca71226f1649c4e0701609cce07015c9d2e07015c9d6e0701589dae0701589dee0701549e2e0701549e6e0701589eae0701589eee0701589f2e07015c9f8e0701609fce070164a00e070168a04e07016ca08e070170a0ce070178a0ee07017ca12e070188a16e070190a18e07019ca18e0701a8a1ae0701b4a1ce0701c0a1ce0701cca1ce0701d8a1ce0701e8a1ce0701f4a1ae070204a18e070210a16e070220a14e070230a10e070240a0ce070254a08e070264a04e0702789fee07028c9fae0702a09f4e0702b89eee0702d0a792479b81c0bc3a0c79dee070310e891774b81c0cf3a34446910b1a4c10694fd1a5bd4696ee1a63a0698e31a638069ae07036ca9ae07035ca9ae070350a98e070344a98e070338a96e070330a94e070324a92e07031ca90e070310a90e070308a8ce070300a8ae0702f8a88e0702f0a86e0702eca82e0702e4a80e0702dca7ce0702d8a7ae0702d0a74e0702cca70e0702c8a6ce0702c8a66e0702c4a62e0702c0a5ce0702c0a56e0702c0a52e0702bca4ce0702bca46e0702bca40e0702bca3ae0702bca32e0702bca2ce0702c0a26e0702c0a1ee0702c0a18e0702c4a10e0702c4a08e0702c4a00e07032592b237db81c0ca652d0dece07032d96b6378b81c0cd66ae4dd4e070361b0cf67af91a2c61000000000000000000000000000000000000000000000000000074b81c0db27a381c0d627e381c0d2281b81c0cf285381c0cd288381c0cb28b381c0c828db81c0c6290b81c0c3293381c0bf295b81c0bb298381c0b629ab81c0b129cb81c0ab29f381c0a62a1381c0a32a3381c0a12a5381c09f2a7381c09e2a9381c09e2aab81c09d2ac381c09d2ae381c09d2afb81c09e2b1381c09e2b2381c0a02b3b81c0a12b4b81c0a22b5b81c0a42b6b81c0a62b7b81c0a82b8381c0aa2b9381c0ad2b9b81c0af2bab81c0b22bb381c0b42bbb81c0b72bbb81c0bb2bc381c0be2bcb81c0c12bcb81c0c52bcb81c0c82bd381c0cc2bd381c0d02bd381c0d42bcb81c0d92bcb81c0de2bcb946f0ee1bbbdc6eefe1bac0dc4e070370ee90775381c0cf3b9c25dee07031cee33e9f42de6e0703012df3d9ec2df0e0702ed2db3c9e42dfce0702d92d73b9dc2e08e0702c52d346a3492491389c0a04e0702b5acf45a2c8e47128940602e0702a9acb54aa50e87229140602e070299ac52190b81c0a33b048240e070280ebb1e8f381c09e3ad4763ae07026ceaf1b8db81c0983a9cda6d198cb81c0964a745e2ee07024ce93148a381c0913a144622e070238e6ce070230a50e070224a48e07021ca42e070210a3ee070204a38e0701f8a32e0701e8a2ee0701dca28e0702ad5676388b81c0ab559d4e1ee0702a95473386b81c0a9549c8e16e0702a55271384381c0a8541c0e0ce0702a9426e3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨160,176,416,448,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 27160 :=
  Segment.checked (readColumns 256 0xaac6a34e0702dcead1b8db81c0ba3ac47238fe7f381c0bd4acc5e16e0702fceb51a82381c0c13ad4ea751b7fb81c0c44adcea752a95469f6e0703196b7197bb81c0c93adc61e8e07032ceb71778b81c0cd3adce2711677b81c0d04ad455dae070348eb51475b81c0d43acc49d2e07035ceb31073381c0d93ac431c6e070370eb1081abc0d328a2aac094a7f2aa4055c7a2a94056a752a8c0576722a7c09846f2a6c0d8e6c2a54119a6a2a4419a4682a2c21ae672a1429b66529f43dbe6429cc55c4e070190e631e72381c063373381c063274381c063275381c063276b81c063277b81c064278b81c064279b81c06527ab81c06627bb81c06727cb81c06827d381c06a27e381c06c27f381c06f27fb81c072280381c075280b81c077280b81c07b281381c07e281381c081281381c084281b81c088281381c08b281381c08f280b81c092280b81c096280381c09a27f381c09e27eb81c0a227db81c0a627cb81c0ab27bb81c0b027ab81c0b5279b81c0ba278381c0c1276b81c0c9274381c0d2299c886751819ec4067f081a03fc684f51a1bb4688e71a2b8468ce070374a8ce070364a8ee070358a8ee070348a8ee07033ca8ee070330a8ee070324a8ee070318a8ee07030ca8ee070300a8ce0702f8a8ae0702eca88e0702e4a86e0702dca84e0702d4a82e0702cca7ee0702c8a7ce0702c0a78e0702bca74e0702b4a70e0702b0a6ae0702aca66e0702a8a62e0702a8a5ce0702a4a56e0702a0a52e0702a0a4ce07029ca46e07029ca40e07029ca38e07029ca32e07029ca2ce07029ca24e07029ca1ce07029ca14e07029ca0ce07029ca04e07029c9fae07031188a837c381c0c562aa4de4e0703198cab375b81c0d46a31d8eae46c2c45a2b51692e45bebd172b81c0c1274381c0c5275381c0c8275381c0cb275381c0cf274b81c0d4272381c0dd200000000000000000000000000000000000000000073b81c0dc278381c0d727bb81c0d427eb81c0d2281b81c0d0284b81c0cf287381c0cd28a381c0cc28cb81c0ca28f381c0c7291b81c0c5294381c0c2296b81c0bf299381c0bb29b381c0b729db81c0b229fb81c0ae2a1b81c0ab2a3b81c0a82a5b81c0a62a7b81c0a42a9b81c0a32ab381c0a32acb81c0a32ae381c0a32afb81c0a42b1381c0a52b2381c0a72b3381c0a82b4381c0aa2b5381c0ac2b6381c0ad2b6b81c0af2b7b81c0b22b8381c0b42b9381c0b62b9b81c0b92ba381c0bb2bab81c0be2bb381c0c12bbb81c0c42bbb81c0c72bc381c0cb2bc381c0cf2bc381c0d32bc381c0d72bc381c0dd2bc3906eeef1bbbe06ecfe1bac0dc4e070374ee90674b81c0d03b9421dae070320ee33d9ec25e4e0703052df3c9e429eee0702f12dd3c9e42dfae0702dd2d93a9d48643158ac3e1f0982b81c0b27b551e8f2592c4e270281381c0ae6b455eaf46a3492490281381c0aa6b2c8a450180b81c0a64b1c8642e07028cec12090381c0a03aec7a3ce070274eb51d8eb81c09a3ab46e36e07025cea3188c381c0953a6c5a2ce070248e8f1389b81c08f3a044220e070234e70e070228a62e070220a58e070214a50e07020ca4ce070200a46e0701f4a40e0701e8a3ae0701dca34e0701d8a2ee0701d0a2ae0701cca24e0701c4a20e0702a1506f386b81c0a7539b8e16e0702994c6c3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨160,176,448,480,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 28700 :=
  Segment.checked (readColumns 256 0xa7381c0a82a7381c0ac2a7381c0af2a7b81c0b32a7b81c0b62a7b81c0ba2a7b81c0bd2a7b81c0c02a7381c0c42a745e2ee07031ce9b168b381c0ca3a645a2cfb7db81c0ce4a5c562afa7d3b5dae070345694f375381c0d53a4bcdcae070360e8ef271381c0dc3a347238f32a23c0684ec1a03a067ce519db90672e519aba0664ed1973c8652f81913fc4001c4e0703789c6e07037574a2372381c0dc60a70dcae0703698e98373381c0d968a54dcee07024c9d0e0702449d2e0702409d8e0702409dee07023c9e2e07023c9e8e0702449eee07024c9f4e0702549f8e07025c9fce070260a00e070268a04e070270a08e070278a0ae070280a0ee070284a12e07028ca16e070294a1ee0702a0a47128940602e0702a9253168b41208e0702b125b0683381c0af398c2210e0702c8e690a85381c0b539b42e1700803d5eae0702e16730c8640602f67b381c0bb59dbfdeee0702fce7afe79381c0c439fc7a3cfe76b81c0c94a0c7e3efe74b81c0cf4a1c8642ff72b81c0d64a2bf868cfa1a3bd0690e81a4b81c0de2a5381c0d92a5381c0d42a5381c0d02a5b81c0cd2a5b81c0c92a5b81c0c52a5b81c0c22a5b81c0bf2a5b81c0bb2a5b81c0b82a5381c0b52a5381c0b22a4b81c0af2a4b81c0ac2a4381c0a92a3b81c0a72a3381c0a42a2b81c0a12a2381c09f2a1b81c09c2a1381c09a2a0381c09829f381c09629e381c09529d381c09329c381c09229ab81c091299381c090298381c08f296b81c08e295381c08d293b81c08d292381c08c290381c08b28eb81c08b28cb81c08b28b381c08a289381c08a287381c08a285381c08a283381c08a281381c08a27eb81c08a27c381c08b279381c08b275b81c0cb65ad96c8c46f2345b68f171b81c090275381c092277b81c094279b81c09627b381c09827cb81c09a27e381c09c27f381c09e280381c0a1281381c0a3281b81c0a6282381c0a9282b81c0ab283381c0ae283381c0b1283381c0b5283381c0b8282b81c0bc282381c0c0281b81c0c4280b81c0c927f381c0cf27cb81c0d6278b804000000000000000000000000001c6e0703789d2e07036c9dae0703649e4e07035c9ece0703589f6e07034c9fee070340a06e070330a10e070318a18e07032190bc5e2bd220e07031188a738ab81c0c26128ce32e07030180a038eb81c0bf5fa78e42e070274a4ce070270a54e07026ca5ce07026ca64e070268a6ce070268a72e070268a7ae070268a80e070268a88e070268a8ee07026ca94e070270a9ae070278a9ee07027caa2e070284aa6e070288aaae070290aaee070298ab2e0702a0ab6e0702a8abae0702b0abce0702b8ac0e0702c0ac2e0702ccac4e0702d4ac8e0702e0acae0702ecacce0702f8acee070304acee070310ad0e070320ad2e070330ad2e070344ad4e070358ad4e070370ad4eb1b5bbc6d4ed70378ad52592c0a04f178ba1d0e070345ad3249240a04f178b81c0c95b4492490281381c0c34b3c8e46e0702f4ecd2391b81c0b83b2c8a44e0702ccec72190b81c0af3b1381c0ab2b0381c0a72af381c0a32ae381c0a02ad381c09d2ac381c09a2ab381c0972aa381c0942a8b81c0912a7b81c08e2a6381c08c2a5381c0892a3b81c0872a2b81c0842a1381c0822a0381c08029eb81c07e29cb81c07b29b381c07a299381c078297381c077295381c076293b81c075291b81c07428fb81c07428e381c0732) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)

def b35 : Box := ⟨160,176,448,480,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b35c0 : Segment b35 0 256 28015 :=
  Segment.checked (readColumns 256 0x2a8e0702a8aa8e0702b4aaae0702c4aace0702d0aace0702dcaad1b8db81c0ba3abc6e36e0702f8eaf1b8db81c0c13abc6e36e070310eaf1b8dbf5fae07031d2ad1b8dbf5fae0703292ab2793c422104823e5e8e070339aaafb76b81c0d13aa3e9d2e070350ea726933e5cae0703612a52592be5c6e0703712a2f81a83cc69cef1a63ac696e81a4b9c68ee71a23a0684eb19fbb8678f119cbd466afa55a88a5f025ba5ca510b5ea449c6e070375808e372381c0dc6222cdcae0703699089373b81c0d966a1cdd0e07036db6d56ab2994b359a199d2e0702149d4e0702109d6e0702109dae0702109dce0702109e0e0702149e6e07021c9eae0702249ece07022c9f0e0702389f2e0702409f6e0702489f8e0702549fae07025c9fce0702649fce0702709fee0702789fee0702809fee07028c9fce0702949fae0702a09f8e0702ac9f6e0702b89f2e0702c49eee0702d49eae0702e49e4e0702f4a591f78381c0c2399c65dae07031ce711475381c0cd39dc3dcce070354e7d0a1a0c10684fe1a1bd4688ea1a2b8468ce070370a8ee070360a8ee070350a90e070340a90e070334a92e070324a92e070318a92e07030ca92e0702fca92e0702f0a90e0702e4a90e0702d8a90e0702cca8ee0702c4a8ce0702b8a8ce0702aca8ae0702a4a88e070298a86e070290a82e070284a80e07027ca7ce070278a78e070270a74e07026ca70e070268a6ae070264a66e070260a60e07025ca5ae070258a54e070254a50e070250a48e070250a42e07024ca3ce07024ca34e070248a2ee070248a26e070248a1ee070244a16e070244a0ee070244a04e0702449fce0702489f0e0702489e4e0702e97493375b81c0cd66ae9749446ea545b4971702f57a99274b81c09b277381c09d278b81c09f27a381c0a227bb81c0a427d381c0a627e381c0a827eb81c0ab27fb81c0ae280381c0b0280b81c0b3280b81c0b6280b81c0ba280b81c0bd280b81c0c1280381c0c527f381c0ca27e381c0cf27c381c0d6278b804000000000000000000000000000001c8e0703749d6e0703649dee07035c9e8e0703589f2e0703509fae07034ca04e070344a0ee07033ca18e070330a20e070324a2ae070314a32e070304a3ce0702e8a44e0702c8a4ee0702b0a56e0702a0a5ee070294a68e07028ca70e070288a78e070284a7ee070280a86e070280a8ee070280a94e070280a9ae070280aa0e070284aa6e07028caaae070290aaee070294ab2e07029cab6e0702a0abae0702a8abee0702b0ac2e0702b8ac4e0702c0ac8e0702c8acae0702d0acee0702d8ad0e0702e4ad2e0702f0ad4e0702f8ad6e070304ad8e070314adae070320adae070330adce070340adce070350adee070368adee21b7bbc6def41b7cc662f471381c0dd4b74c662f474b81c0d14b6c9a4d0381be9f4f178b81c0c86b649a4d0381b81c0c24b5c964b0281381c0bc4b54964b0281381c0b74b4c9248e0702c8ecf2391b81c0ad3b2c8a44e0702a4ec92291381c0a53b1381c0a22afb81c09e2aeb81c09b2adb81c0982ac381c0952ab381c0922a9b81c08f2a8b81c08c2a7381c0892a5b81c0872a4381c0842a2b81c0812a1381c07f29fb81c07c29e381c07a29c381c07829a381c076298381c074296381c073294381c071292381c070290b81c06f28eb81c06e28d381c06d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b35_ok : Covered b35 := finish b35c0 (by decide)

def b36 : Box := ⟨160,176,480,512,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b36c0 : Segment b36 0 256 28388 :=
  Segment.checked (readColumns 256 0xaab81c09f2ab381c0a32abb81c0a72abb81c0aa2ac381c0ae2ac381c0b22ac381c0b52acb81c0b92acb81c0bd2acb81c0c02ac47238e070310eb11c8e381c0c83ac47238fe7f381c0cc4abc6e36fd7eb81c0d04ab46e36fd7ebb9dce0703556aaeb71b81c0db3aa3b06a6eb1a938c6a0e070370a9ce070364a9ae07035ca96e070358a92e070354a8ee070354a88e070354a84e070354a80e070358a7ae070360a74e070368a6ee070370a66e070378a5eec72381c0dd394bddcae070370e470273381c0db373b81c0da273b81c0d9274381c0d8274b81c0d7275381c0d6275b81c0d5276381c0d4276b81c0d3276b81c0d96cb44ddce0703089dce0702e09dee0702d09dee0702c89e0e0702c49e2e0702c49e4e0702c49e6e0702c49e8e0702c49eae0702c89ece0702cc9ece0702d09ece0702d89ece0702dc9eae0702e49e8e0702ec9e6e0702f89e2e0703049dee070310a4b1c8e44ddae07031d2591d8ec3dd4e0703312610d74381c0d139a425cae07035ce710519d3fc678f919f3c067ee41a0381c0dd2a0b81c0d82a1381c0d42a1b81c0d12a2381c0cd2a2381c0ca2a2b81c0c62a2b81c0c32a2b81c0c02a2b81c0bc2a3381c0b92a2b81c0b62a2b81c0b32a2b81c0b02a2b81c0ad2a2381c0aa2a1b81c0a72a1b81c0a52a1381c0a22a0b81c09f2a0381c09d29f381c09a29eb81c09829db81c09629cb81c09429bb81c09229ab81c091299b81c08f298b81c08e297b81c08c296381c08b294b81c08a293381c089291b81c08828fb81c08728e381c08728c381c08628a381c086288381c085286381c085284381c084281b81c08427f381c08427cb81c084279b81c084276381c0ca652cd668546f2185b887172381c088276381c089278b81c08b27ab81c08c27cb81c08e27e381c090280381c091281381c093282b81c095283b81c097284b81c099285b81c09b286b81c09d287381c0a0287b81c0a2288381c0a4288b81c0a7289381c0aa289381c0ac289381c0af289381c0b2289381c0b6289381c0b9288b81c0bc288381c0c0287b81c0c4286381c0c9284b81c0ce282381c0d427f381c0da279b98400000000000000000001c6e1703789cce07036c9d0e0703649d6e0703609dce07035c9e2e0703589eae0703589f2e0703549fce07034ca04e070344a0ee070338a16e07032ca20e070318a28e070304a32e0702e4a3ae0702c8a44e0702b4a4ce0702a8a54e0702a0a5ce07029ca64e070294a6ce070294a74e070290a7ce070290a82e070290a88e070294a8ee070298a94e07029ca98e0702a0a9ce0702a4aa0e0702acaa4e0702b0aa8e0702b4aace0702bcab0e0702c4ab4e0702c8ab6e0702d0abae0702d8abce0702e4ac0e0702ecac2e0702f8ac4e070300ac6e07030cac8e070318acae070328acce070338acee070348acee07035cad0e070374ad0ec1b4bc06d32b95bb5c0de3b44924902813c5e2ec763a1d0e070345ed1249240a04f178b81c0ca5b4492490281381c0c34b3c8e46e0702f4ecf2391b81c0b73b348e46e0702c8ecb2291381c0ad3b2381c0a92b1381c0a52b0b81c0a12afb81c09d2aeb81c09a2adb81c0972acb81c0932abb81c0902aab81c08d2a9b81c08a2a8b81c0882a7381c0852a6381c0822a5381c0802a3b81c07d2a2b81c07b2a1381c07929fb81c07629e381c07429cb81c07329ab81c071299381c070297b81c06f295b81c06e294381c06d292381c06c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b36_ok : Covered b36 := finish b36c0 (by decide)

def b37 : Box := ⟨160,176,480,512,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b37c0 : Segment b37 0 256 28122 :=
  Segment.checked (readColumns 256 0x2b6e070280ab8e070290abae0702a0abce0702acabce0702bcabee0702c8ac0e0702d8ac0e0702e4ac0e0702f4ac12090381c0c13b048240e070310ec1209040200e0703212c1209040200e0703312bf1f8fbfdfef77bbbddee070341abf28943c5d0e0703552bcf171b81c0db3aec9e4ef12ae3b86b6e71ad3806b2e070370aaee070368aaae070360aa8e07035caa4e070358aa0e070358a9ce07035ca98e07035ca94e070364a8ee07036ca88e070374a82e070378a7ce872b81c0dc39d3c5cce07036ce6cfa73b81c0d9398c0dd0e070360e550c75381c0d7375b81c0d5276381c0d4276b81c0d3277381c0d156278ddee070341689a378381c0d76bb49a4cd5da715e2e070341a0c0602811e4e07028c9e4e0702949e6e0702989e8e07029c9e8e0702a09e8e0702a49eae0702a49eae0702a89eae0702ac9eae0702b49ece0702b89ece0702c09eae0702c49eae0702cc9e8e0702d89e8e0702e09e6e0702ec9e2e0702f89e0e0703049dce0703149d8e0703289d2e07033c9cce070358a5319198c386690619bbf8672f419dba4678e219f381c0dd29fb81c0d92a0381c0d52a0b81c0d12a1381c0ce2a1381c0ca2a1b81c0c72a1b81c0c42a2381c0c12a2381c0bd2a2381c0ba2a2381c0b72a1b81c0b42a1b81c0b22a1b81c0af2a1381c0ac2a0b81c0a92a0381c0a729fb81c0a429f381c0a229eb81c0a029db81c09e29cb81c09c29c381c09a29b381c09829a381c097298b81c095297b81c094296381c092295381c091293b81c091291b81c090290381c08f28eb81c08e28cb81c08e28ab81c08d288b81c08d286b81c08c284b81c08c282381c08c27fb81c08c27d381c08c27a381c0b65b230dd8e07033198b75ba351ba8e16d23c5c4e0702409d4e0702489e0e07024c9e8e0702549f0e07025c9f6e0702649fce070268a00e070270a06e070278a0ae070280a0ee07028ca10e070294a14e07029ca16e0702a8a18e0702b0a18e0702bca1ae0702c8a1ae0702d0a1ae0702e0a1ae0702eca1ae0702f8a18e070308a14e070318a12e070328a0ce07033ca06e0703509fae07036c9e0e910000000000000000000000072389c4e070374dd0e0703689d6e0703609dce0703589e2e0703549eae0703509f2e07034c9fae070348a04e070348a0ee070344a18e070340a22e070338a2ae070330a34e070324a3ee070314a46e070304a50e0702f4a58e0702e0a62e0702cca6ae0702c0a72e0702b4a7ae0702b0a82e0702a8a88e0702a8a90e0702a8a96e0702a8a9ce0702acaa0e0702b0aa4e0702b4aa8e0702b8aaee0702bcab2e0702c0ab4e0702c8ab8e0702ccabce0702d4ac0e0702d8ac2e0702e0ac6e0702e8ac8e0702f0acae0702fcacce070304ad0e070310ad2e07031cad2e070328ad4e070338ad6e070344ad8e070358ad8e07036cad8e31b6bc06daf51b6cc662f571381c0dd4b6cc260f474381c0d14b649a4d0381be9f4f57abc5e2e070325ed949a4c9a4d0381b81c0c25b5c964b0281381c0bc4b5d66b348a44964b0281381c0b66b54964ae0702c4ed32492381c0ac3b449248e07029cecd2391b81c0a33b2381c09f2b1381c09b2b0381c0982af381c0942ae381c0912ad381c08e2abb81c08b2aab81c0882a9381c0852a8381c0822a6b81c07f2a5b81c07d2a4381c07a2a2b81c0772a1b81c07529fb81c07229e381c07029c381c06f29ab81c06d298b81c06b297381c06a295381c068293b81c067291b81c0662) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b37_ok : Covered b37 := finish b37c0 (by decide)

def b38 : Box := ⟨160,176,448,480,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b38c0 : Segment b38 0 256 27962 :=
  Segment.checked (readColumns 256 0xad381c0ac2adb81c0af2ae381c0b22ae47a3ce0702d4ebb1e8f381c0b83af47e3ee0702ecebd1f8fb81c0be3afc7e3eff7fb81c0c14afc7e3eff7fb81c0c44afc7e3eff7fb81c0c74afcc261198cc361b027ab81c0ca6af409e0e070338ebd0176381c0d13aec01d2e070350eb8ff73381c0d73ae3f9c6e070370eb6fc1ad3d86b2f21ac3b86aceb1aaba46a6e81a8ba069eea1a6bb146982a5bb9628d2a43c572872a33d57c832a13e9848129f401c4e070379887f49d41dc6e0703758c7d49ac39cae07036d927b496c5dcce070365987a474381c0d7699e4dd2e070369b4d46a31d8ead569e59d6e0701e09d8e0701e49dce0701e49dee0701e49e2e0701e89e4e0701ec9e6e0701f49eae0702009ece0702089eee0702149f2e0702209f4e0702289f4e0702349f6e0702409f8e07024c9f8e0702589f8e0702609f8e07026c9f8e0702789f8e0702849f6e0702909f4e07029c9f2e0702ac9f0e0702b89ece0702c89eae0702d89e6e0702e89e2e0702fc9dce0703149d6e0703309cee070350a651b19bc446770a19ec0867cf81a03b8682e71a1384686e070370a88e070360a8ae070354a8ae070344a8ce070338a8ce070328a8ce07031ca8ee070310a8ee070304a8ce0702f8a8ce0702eca8ce0702e0a8ae0702d4a8ae0702cca88e0702c0a86e0702b8a84e0702aca82e0702a4a80e07029ca7ce070294a78e07028ca74e070288a70e070284a6ce070280a66e07027ca62e070278a5ce070274a56e070270a50e07026ca4ae07026ca44e070268a3ee070268a36e070264a30e070264a28e070264a20e070264a18e070260a10e070260a06e0702609fce0702f57a9937cb81c0bd5ea64de6e0702f57a9a376381c0cf67af97c9c46da785aebb5da7c9b4a1173b81c0a4276381c0a6277b81c0a9279381c0ab27ab81c0ae27bb81c0b027cb81c0b327d381c0b527db81c0b827e381c0bb27e381c0bf27e381c0c227e381c0c627d381c0cb27c381c0d027ab81c0d6277b804000000000000000000000000000000001cae0703709d8e0703609e4e0703589eee0703509f8e070348a00e070344a0ae070340a14e07033ca1ee070338a28e070330a32e070328a3ce07031ca46e070310a50e070300a58e0702f0a62e0702e0a6ae0702cca72e0702bca7ae0702aca82e0702a4a8ae07029ca92e070298a98e070294aa0e070294aa6e070294aace070298ab2e07029cab6e0702a0abae0702a8abee0702acac2e0702b0ac6e0702b8acae0702c0acce0702c8ad0e0702d0ad4e0702d8ad6e0702e0ad8e0702e8adae0702f4adce0702fcadee070308ae0e070314ae2e070320ae4e070330ae4e070340ae6e070350ae6e070360ae6e070378ae6e81b9bcc6e6f91b9bf1c4e070374ee5379bbf1d0e0703412e3369b3f1dce0703212e1359ac62310984c0a04fe7f3edeee0703062df4ba5c9e4f0381b81c0bb5b6c9a4d0381b81c0b64b649a4d0381b81c0b14b54964ae0702b0ed32492381c0a83b3c8e46e070290ecb2291381c0a03b1c8642e070274ec12090381c0993aeb81c0962adb81c0932ac381c0902aab81c08d2a9381c08a2a7b81c0872a5b81c0842a4381c0822a2381c07f2a0b81c07c29eb81c07929d381c07729ab81c074298b81c072296381c070294b81c06f292b81c06d290b81c06b28f381c06a28db81c06928c381c0672) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b38_ok : Covered b38 := finish b38c0 (by decide)

def b39 : Box := ⟨160,176,480,512,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b39c0 : Segment b39 0 256 28152 :=
  Segment.checked (readColumns 256 0x2c2e070288ac4e070298ac6e0702a4ac8e0702b0acae0702c0acce0702ccacf2391b81c0b63b3c8e46e0702e8ed12492381c0bd3b449248e070304ed1249240a04e0703112d1249240a04e0703212d1249240a04f178b81c0cc5b3be1d8e070340ecef773b81c0d53b3cba5cf671b81c0db4b33d46caf11b23a86c6e31b1381c0de2b0b81c0dc2b0381c0da2af381c0d92aeb81c0d82adb81c0d82acb81c0d82abb81c0d82aab81c0da2a9b81c0db2a8b81c0dd2a7381c0dd2a5c562afa7d3b5dae673391c6e07036de90ed73b81c0da3a23d5d2e07036148974a0bf5d4e070359529249e411d8e070355588f49bc31dae07034d5c8d498455dce070345628b478381c0d05a228de2e07033d728a379381c0d46a3218a8a47a381c0d66b32d96b65b22d5eae07033198b85c23d1eae0702489ece0702589eee0702649eee0702709f0e0702789f0e0702809f0e0702889f2e07028c9f2e0702949f2e07029c9f2e0702a49f0e0702ac9f0e0702b49eee0702bc9eee0702c89ece0702d09eae0702dc9e6e0702ec9e4e0702f89e0e07030c9dce07031c9d6e0703349cee07035480025511197c18664fb19abc4670e919d38c676e070378a7ae070368a7ce070358a7ee07034ca80e07033ca82e070330a82e070324a84e070314a84e070308a84e0702fca84e0702f0a84e0702e4a82e0702d8a82e0702cca80e0702c4a80e0702b8a7ee0702b0a7ce0702a4a7ae07029ca76e070294a72e07028ca70e070284a6ce070280a68e070278a64e070270a5ee07026ca5ae070268a54e070264a4ee070260a48e07025ca42e070258a3ae070254a34e070254a2ce070250a24e070250a1ce07024ca14e07024ca0ae070248a00e0702e5729237d381c0ba5d24cde8e0702e97493376381c0cd66ae9749446e2545b09716f2605d2e0702689dce0702709e4e0702789ece0702809f2e0702889f8e0702909fce070298a00e0702a0a04e0702a8a08e0702b0a0ae0702bca0ce0702c4a0ee0702d0a0ee0702dca10e0702e8a10e0702f4a0ee070300a0ee070310a0ce070320a08e070330a04e0703449fee07035c9f4e0703748000000000000000000000000001cae0703709d4e0703609dce0703589e2e0703509eae07034c9f2e0703489fae070344a04e070340a0ee070340a18e07033ca22e07033ca2ce070338a36e070334a40e070330a4ae070328a54e07031ca5ce070310a66e070304a6ee0702f4a76e0702e4a7ee0702d8a86e0702cca8ee0702c4a96e0702c0a9ce0702bcaa2e0702bcaa8e0702c0aace0702c0ab2e0702c4ab6e0702c8abae0702ccabee0702d0ac2e0702d4ac4e0702dcac8e0702e0acce0702e8acee0702f0ad0e0702f8ad4e070300ad6e07030cad8e070314adae070320adce07032cadee070338adee070344ae0e070354ae0e070368ae2e01b8ba86e2f41b8be86e2fc71381c0dd3b8cde6efd74381c0d04b84da6cfd77381c0c84b84d66b188c4261302813f9fcfb7bb81c0c18b7d2e972793c0e06e0702ed6dd2793c0e06e0702d52db269340e06e0702c12d92693381c0aa3b5c964ae070298ed32492381c0a23b3c8e46e070278ecb2291381c09a3b1b81c0962b0b81c0932af381c08f2ae381c08c2acb81c0892ab381c0852aa381c0822a8b81c07f2a7381c07c2a5b81c07a2a4381c0772a2b81c0742a1381c07129f381c06f29d381c06c29b381c06a299b81c069297b81c067295b81c065294381c063292b81c062290b81c0602) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b39_ok : Covered b39 := finish b39c0 (by decide)

def b40 : Box := ⟨160,176,448,480,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b40c0 : Segment b40 0 256 28086 :=
  Segment.checked (readColumns 256 0xb048240e0702b4ec32090381c0b03b148642e0702ccec72190b81c0b63b248a44e0702e4ecb2291381c0bc3b348e470180b81c0bf4b348e470180b81c0c14b3cde6f1f8fc21fee0703116cf389c48643158ac29f0e07031dacf0979b81c0ca3b3d3e9f379bc21dee0703356cd0776381c0d03b34da6d0674b81c0d34b3415cce07035cecb0271b81c0db3b2bf86c8f81b1bd06c4f01b0bb46c0eb1af3a46bae953214ab6ea579fcab4eb5b1ecab0ec5e1e0aacee609d4aa6f1629ccaa2f6639c4a9cfb71381c0de641c12970172381c0dc651bd28f0673381c0da661b92870c73b81c0d8681b927d1374b81c0d96cb49a4c46229d4e6e79c46dd6e070365b2d26931188a7539b5ddae0701b89dce0701b89e0e0701bc9e4e0701bc9e6e0701c09eae0701c89ece0701d09f0e0701dc9f2e0701e89f2e0701f49f4e0702009f6e07020c9f8e0702189f8e0702249fae0702309fae0702409fae07024c9fae0702589fae0702649fae0702709f8e0702809f8e07028c9f6e07029c9f2e0702ac9f0e0702bc9eee0702cc9eae0702e09e4e0702f49e0e07030c9d8e0703289d0e07034c8024f22198c4c66b0919c3f8674f519e3b467ce719fb88682e070374a84e070368a84e070358a86e07034ca88e07033ca88e070330a88e070324a88e070318a88e07030ca88e070300a88e0702f4a86e0702e8a86e0702e0a84e0702d4a82e0702c8a80e0702c0a7ee0702b8a7ce0702b0a78e0702aca74e0702a4a70e0702a0a6ce07029ca66e070298a62e070294a5ce070290a58e07028ca52e070288a4ce070288a46e070284a3ee070284a38e070280a32e070280a2ae07027ca22e07027ca1ae07027ca12e07027ca08e07027c9fee070301809f37d381c0c060280de8e07030582a1376381c0d168b0984a346d2945aabe5f29c9acaa172b81c0ad275381c0b0276b81c0b2278381c0b5279381c0b727a381c0ba27ab81c0bd27b381c0c027bb81c0c327bb81c0c727b381c0cb27ab81c0d0279381c0d62763804000000000000000000000000000000000001cce0703709dce07035c9e8e0703509f2e0703489fce070344a08e07033ca12e070338a1ce070334a26e070330a32e070330a3ce07032ca46e070324a50e07031ca5ae070314a62e070308a6ce0702fca74e0702f0a7ee0702e4a86e0702d4a8ee0702c8a96e0702bca9ee0702b4aa4e0702acaace0702acab2e0702a8ab8e0702acabce0702acac2e0702b0ac6e0702b4acae0702bcacee0702c0ad2e0702c8ad6e0702ccad8e0702d4adce0702dcadee0702e4ae0e0702ecae4e0702f8ae6e070300ae8e07030caeae070318aeae070324aece070330aeee070340aeee070350aeee070360af0e070374af0e41bc3b86f0f81bc3f86ef0171381c0dd3bb415d2e07033ceeb3d9ec19dce07031d2e93d9ec19e6e0703012e53c9e41df2e0702e92e34ca64a251168b4361b0482381c0b57b7d2e972793c562b0381b81c0b06b6c9a4d0381b81c0ab4b656ab549a4c9a4d0381b81c0a76b54964ae07028ced12492381c09f3b2c8a44e070270ec72190b81c0983b048240e070254eb91e8f381c0923acb81c08f2aab81c08b2a9381c0882a7381c0852a5381c0822a2b81c07f2a0381c07d29db81c07a29bb81c07729a381c074297b81c071295b81c06e294381c06c292381c06a290b81c06928f381c06728db81c06528c381c06328b381c0622) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b40_ok : Covered b40 := finish b40c0 (by decide)

def b41 : Box := ⟨160,176,480,512,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b41c0 : Segment b41 0 256 28317 :=
  Segment.checked (readColumns 256 0x2cce070290ad0e07029cad2e0702a8ad52592b81c0ae3b649a4ce0702c4edb2693381c0b43b6c9a4ce0702dcedd2793b81c0ba3b7c9e4f0381b81c0be4b7c9e4f0381b81c0c14b7c9e4f0381b81c0c54b84da6d198cc2e16fd7c381c0c86b84de6f1a8d432190582c0602ff78381c0cc8b7bf5d6e070340edf359abf1cee0703552df359abedc6e0703692def91b73cc6daed1b63986d6e11b5381c0de2b4b81c0dc2b4381c0da2b3381c0d92b2b81c0d92b1b81c0d92b1381c0d92b0381c0da2af381c0dc52234eb8e07037952883acb81c0dd56a10eaf1b8dbf5faee7739dcee371b81c0db57a0a2a91a8d3f5faee7739dcee07036560807a8bc5d4e07035d627f4a6be1d8e070355647d4a53fddce07034d687d4a3419dee0703456c7c4a0c35e2e07033d707c49e451e4e07035daed2693417a7c69a479e8e070351a8ce6732190af579f5deae070351a8c8642bd5e7d57b381c0d46a32190b0581fd5eee07032592b25920d1f0e0702189f2e0702289f4e0702349f4e0702449f6e0702509f6e07025c9f8e0702689f8e0702709f8e07027c9f8e0702849f8e07028c9f6e0702989f6e0702a09f4e0702ac9f2e0702b89f0e0702c49eee0702d09ece0702e09e8e0702f09e4e0703009dee0703149d8e07032c9d0e070350800000253061973e8664f219abac66ee519cb80676e070370a78e070360a7ae070354a7ce070344a7ee070338a7ee070328a80e07031ca80e070310a80e070304a80e0702f8a80e0702eca7ee0702e0a7ee0702d8a7ce0702cca7ae0702c0a78e0702b8a76e0702b0a72e0702a8a70e0702a0a6ce07029ca68e070294a64e07028ca60e070288a5ae070280a56e07027ca50e07027ca4ae070278a44e070274a3ce070270a36e07026ca2ee07026ca26e070268a1ee070268a16e070264a0ce070264a02e0702f57a9937db81c0bd5ea64deae0702f57a9a376b81c0cf67af97c9b46da745ac9f16ca805cee0702889d8e0702949e0e07029c9e8e0702a49eee0702ac9f2e0702b49f6e0702bc9fae0702c49fee0702d0a00e0702d8a02e0702e4a04e0702f0a04e0702fca04e070308a04e070318a02e0703249fee0703389fae07034c9f4e0703649e6e1100000000000000000000000000000073381c0dc276381c0d7278381c0d527a381c0d327c381c0d127e381c0d0280b81c0cf283381c0ce285b81c0cd288b81c0cd28b381c0cd28db81c0cd290b81c0cc293381c0cc295b81c0cb298381c0ca29a381c0c829cb81c0c629eb81c0c32a1381c0c02a3381c0bd2a5381c0ba2a6b81c0b72a8b81c0b52aa381c0b42abb81c0b42ad381c0b42aeb81c0b42afb81c0b52b0b81c0b62b1b81c0b72b2b81c0b82b3b81c0b92b4381c0ba2b5381c0bc2b5b81c0be2b6b81c0c02b7381c0c22b7b81c0c42b8381c0c62b8b81c0c92b9381c0cc2b9b81c0cf2ba381c0d22ba381c0d62bab81c0da2bab81c0de2bab946ecef1bb3e06ecfe1bac09c4e070374eeb0674b81c0d03ba41ddae07031cee73d9ec1de6e0703012e73c9e419f2e0702e92e54da6ca653168b4361b0482381c0b47b84a2510482381c0af4b7c9e4f0381b81c0a94b749e4f0381b81c0a54b649a4ce070280ed52592b81c09c3b449248e070260ecd2391b81c0953b1c8642e070244ec12090381c08e3aeb81c08a2ad381c0872abb81c0842aa381c0802a8b81c07d2a6b81c07a2a4b81c0772a2b81c0742a1381c07129fb81c06e29db81c06b29bb81c069299b81c067297b81c064296381c062294381c060292b81c05f291381c05d28fb81c05b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b41_ok : Covered b41 := finish b41c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨160,176,256,512,32768,81920⟩ := (cutB 384 (cutF 57344 (cutB 320 (cutB 288 (cutF 45056 b0_ok b1_ok) (cutF 45056 b2_ok b3_ok)) (cutF 45056 (cutB 352 b4_ok b5_ok) (cutB 352 b6_ok b7_ok))) (cutB 320 (cutF 69632 (cutB 288 b8_ok b9_ok) (cutB 288 (cutA 168 b10_ok b11_ok) (cutA 168 b12_ok b13_ok))) (cutF 69632 (cutB 352 (cutA 168 b14_ok b15_ok) (cutA 168 b16_ok b17_ok)) (cutB 352 (cutA 168 b18_ok (cutF 75776 b19_ok b20_ok)) (cutF 75776 b21_ok (cutA 168 b22_ok b23_ok)))))) (cutB 448 (cutF 57344 (cutB 416 (cutF 45056 b24_ok b25_ok) (cutF 45056 b26_ok b27_ok)) (cutF 69632 (cutB 416 (cutF 63488 b28_ok b29_ok) b30_ok) (cutB 416 (cutF 75776 b31_ok b32_ok) b33_ok))) (cutF 57344 (cutB 480 (cutF 45056 b34_ok b35_ok) (cutF 45056 b36_ok b37_ok)) (cutF 69632 (cutB 480 b38_ok b39_ok) (cutB 480 b40_ok b41_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
