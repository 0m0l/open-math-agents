import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
def b0 : Box := ⟨32,48,0,24,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 28417 :=
  Segment.checked (readColumns 256 0x74b81c0ab559d8dcce0703198cac561e11c6e070375bada6d351a8c763ab55a7976d1ec5b47d16fa005c08216fa185a8891662385c0de622b15893371381c0de5ca6cdc6e0703749c8e0703709cae07036ca490f73381c0db394c29cee070368e590674381c0d9397c01d8e070360e630884381c0d839942612e070358e66e070350a68e070344a68e07033ca6ae070330a6ae070328a6ae07031ca68e070310a68e070308a64e0702fca60e0702f0a5ce0702e8a5ae0702e4a56e0702dca52e0702d4a4ee0702cca4ae0702c8a46e0702c0a42e0702b8a3ee0702aca3ae07028ca36e0702ed769538cb81c0b75ba89448d48b381c0b45a2793c88489b81c0b259210e20e0702c56281386b81c0af579f8e14e07031d8eae571ed20ce07031d8eba5d2b55a79581381c0c5612f97cb95cac1609d4e9dddfce070331827537c381c0d260a693473479381c0d660a653271475b81c0db6126532704611b85886d1649b05a86b1701a85cee0701a49d8e0701a49e0e0701a49e8e0701a09f0e0701a09f6e0701a09fee0701a0a04e0701a4a0ae0701a4a12e0701a8a18e0701aca1ee0701aca24e0701b0a2ae0701b4a2ee0701b8a34e0701bca3ae0701c0a3ee0701c8a44e0701cca48e0701d4a4ce0701dca4ee0701e4a52e0701eca54e0701f4a58e070200a5ae070208a5ce070214a5ee070220a60e07022ca62e070238a64e070244a64e070250a66e07025ca66e07026ca68e07027ca68e070288a68e070298a68e0702a8a68e0702b8a68e0702cca690a85381c0b7399c2612e0702f0e650984b81c0c1398c2210e070318e6108843d1e8e07033125d0783bcde6e974b81c0d35963adc0de29543218ef2943bc64ae1191b81c0da290381c0d728f381c0d428db81c0d128cb81c0cf28b381c0ce28a381c0cd288b81c0cc287381c0cb285b81c0cb284381c0cb282381c0cc280381c0cd27e381c0cf27b381c0d1277b81c0d62000000000000000000000000000000000072381c0d7273b81c0d1275381c0cc277b81c0c72883e1f0e07030ce2cfb7db81c0be38d3f5fae0702e8e3afe7f381c0b638fbfdfee0702c4e430080381c0ad391381c0a9291b81c0a5292381c0a2292b81c09e292b81c09a292b81c097293381c093293381c08f293381c08c292b81c089292b81c086292381c083292381c080291b81c07d291381c07a290381c07728fb81c07528eb81c07328e381c07128d381c06f28c381c06d28b381c06b28a381c06a289381c068287b81c067286b81c065285381c064284381c063282b81c062281381c06127fb81c06027db81c06027c381c05f27a381c05e278381c05e276381c05d273381c05d26f97459e5e165178594944a1789d8e07036994954a97d1eae07034d96964b1811f6e070345a2c160a854261580b81c0c160a854262483b81c0c160a894463486381c0a351994e20e07028d466638a381c0a4521a0e30e0702954a6a38e381c0a6531b0e3ee0701b8a46e0701c4a4ce0701cca52e0701d8a58e0701e4a5ee0701f0a64e0701fca68e070208a6ee070214a72e07021ca78e070228a7ce070234a82e07023ca86e070248a8ae070254a8ee070264a90e070270a92e07027ca96e070288a98e070298a9ae0702a4a9ae0702b0a9ce0702bca9ee0702c8a9ee0702d4a9ee0702dcaa0e0702e8aa0e0702f4aa0e070300aa0e07030ca9ee070318a9ee070324a9ce07032ca9ae070338a98e070344a97158ab81c0d43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨32,48,24,48,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 28082 :=
  Segment.checked (readColumns 256 0x76b81c06c274b81c0a7539b4dcae070349a4c46229d4e6e56e9c05b871171b81c073273381c075273b81c077274381c079274381c07c273b81c07f273381c082272381c085272381c0d868a24dcae07036d888e372b81c0da5d254dcce07036554a2373b81c0d9274381c0d8274b81c0d7275381c0d6275b81c0d6276381c0d5276ba5d2e673381c0d4478b81c0d427d381c0d328c3f1f8e070348e3ce070344a42e07033ca40e070334a3ee07032ca3ce070324a3ce070320a3ae070318a38e070310a36e07030ca34e070308a32e070304a30e070300a2ee0702fca2ce0702fca28e0702fca24e0702fca20e0702fca1ce070301409a386381c0c255240e12e0703115e8b383381c0c659a1ce06e0703256c8337fb81c0cd5c204df6e070341727e37bb81c0d45da6d367b478b81c0d75e26d3679475381c0db5e9dcd7e741611cc58e711681c05be6f172b81c06e274b81c06d277381c06d279381c06c27ab81c06c27cb81c06c27e381c06c280381c06c281b81c06c283381c06c285381c06d286b81c06d288381c06e289b81c06f28b381c07028c381c07128db81c07228f381c073290381c074291b81c075292b81c077294381c078295381c07a296381c07c296b81c07f297b81c081298381c084298b81c086299381c089299b81c08c29a381c08f29ab81c09229b381c09629bb81c09929bb81c09d29c381c0a029c381c0a429c381c0a829cb81c0ac29cb81c0b129cc3218e0702d4e730c86381c0ba39c43218e0702fce6f0b85b81c0c539b42e16f57ab81c0cb49ac2a14f57aba9d4e07034d6692190c3a1ce9703792650f87bb4a60ed197381c0de296381c0d8295381c0d4294381c0d0293381c0ce292381c0cb291381c0c9290381c0c728f381c0c528e381c0c428d381c0c328bb81c0c228ab81c0c1289381c0c1288381c0c1286b81c0c1285381c0c1283381c0c2281b81c0c327fb81c0c527d381c0c727a381c0cb276b81c0d12000000000000000000000000000072381c0d9272b81c0d5273b81c0d0274b81c0cc276381c0c7278b81c0c327c381c0bf284bd1e8e0702e8e1ef77bb81c0b6389be5f2e0702c8e2cfb7db81c0ae38c381c0aa28d381c0a628db81c0a328e381c09f28eb81c09b28f381c09728f381c09428fb81c09028fb81c08d28fb81c08a28f381c08728f381c08328f381c08028eb81c07d28db81c07b28d381c07928cb81c07628bb81c07428b381c07228a381c070289b81c06e288b81c06d287b81c06b286b81c069285b81c068284381c067283381c065281b81c064280381c06327eb81c06227d381c06127bb81c061279b81c060277b81c05f275b81c05f273381c05e26f17859e5e165178594944a1789d8e07036996954a9791eae070349985f37e381c0c06028140804017d604e07030180a050181210e07030582a15098521ae0702854262388b81c0a251190e2ce07028d466538d381c0a45219ce3ce0702954a69391381c06b292b81c06d294b81c070296381c072297b81c075299381c07829ab81c07a29c381c07d29d381c07f29eb81c0822a0381c0842a1381c0872a2b81c0892a3b81c08b2a4b81c08e2a5b81c0922a6b81c0952a7381c0982a8381c09b2a8b81c09e2a9381c0a12a9b81c0a42aa381c0a72aab81c0aa2aab81c0ad2ab381c0b02abb81c0b32abb81c0b62abb81c0b92abb81c0bc2abb81c0bf2abb81c0c22abb81c0c62ab381c0c92ab381c0cc2aab81c0cf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨32,48,0,48,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27270 :=
  Segment.checked (readColumns 256 0x1d0e07030984a45219d1cae070345a2c2612914868571b81c0dd6c1a4db26b16ca8d466c26f1b85c07016e1c85a8751671e05c4e07037992a2511ed1c6e070371867f372381c0db5e2814083473381c0da5aa7d3e88473b81c0d956a793c8e474381c0d7275381c0d6275b81c0d5297471dae070350e651977b81c0d339a459e0e070344e6d1479381c0d039c441e6e07033ce730b7c3b1d8e0703392750d86bd9ece0703352750d86b81c0cb39d381c0ca29d381c0c929d381c0c829bb81c0c6299b81c0c5297b81c0c4296381c0c3294b81c0c2293b81c0c1292b81c0c0291b81c0bf290b81c0bf28fb81c0be28f381c0be28e381c0bd28d381c0be28c381c0be28b381c0bf289b81c0c0288b81c0c1287381c0c34fa4ce16e0703154c8c384381c0c754a613087482381c0ca5625d2e82480381c0cd56a592c7e47db81c0d0579ecdeae0703516278377381c0d85a9d4d747215f9c058c6f1671b45b06c16f9ac5c8e0701ac9d2e0701a89dae0701a49e2e0701a49e8e0701a49f0e0701a09f6e0701a09fce0701a4a04e0701a4a0ae0701a4a10e0701a8a16e0701a8a1ce0701aca22e0701b0a28e0701b0a2ce0701b4a32e0701b8a38e0701c0a3ce0701c4a42e0701c8a46e0701d0a48e0701d8a4ce0701e4a4ee0701eca50e0701f8a52e070204a54e07020ca56e070218a58e070228a5ae070234a5ae070240a5ce070250a5ce07025ca5ee07026ca5ee07027ca5ee07028ca5ee07029ca5ee0702b0a5f0783b81c0b039741e0ee0702d4e5b0683381c0ba39641a0ce0702fce550582bc9e4e07031125104823c9e4e07032d24d178bc2210eb75381c0d259242a14f070374e46f5190bc463ce918db80632e07036ca2ce070360a26e070358a22e070350a1ce07034ca16e07034ca0ee070348a08e07034ca00e07034c9f6e0703549ece07035c9dae0703748000000000000000000000000000000000001c4e0703789cce07035c9d0e0703489d2e0703389d4e0703249d8e0703149dee0703009e4e0702f09eee0702dc9fce0702cca0ef379b81c0af386bd9ece0702ace20e070298a26e070288a2ae070278a2ce070268a2ee070258a30e07024ca32e07023ca34e07022ca34e070220a34e070210a34e070204a32e0701f8a32e0701e8a30e0701dca2ee0701d4a2ae0701cca28e0701c4a26e0701bca22e0701b4a20e0701aca1ce0701a4a18e07019ca14e070198a10e070190a0ce07018ca08e070188a04e0701849fee07017c9f8e0701789f2e0701789ece0701749e6e0701709e0e07016c9d8e07016c9cee0701689c4e0701689b25a1671685905a1621685dee07036188904816d1f0e0703498a9148971200e070341a0c864301809f4f975a0ce070301809f4f9fcfe5e586381c0c0602814060488b81c0c160a85426148ab81c0a150a09047239189634e070289446438f381c0a351994e44e0702914867393381c0a5529a4e52e0702994c6b396381c06e298381c071299b81c07429b381c07729cb81c07a29e381c07d29fb81c0802a1381c0832a2381c0862a3b81c08a2a5381c08d2a6b81c08f2a8381c0942a9381c0982a9b81c09d2aab81c0a12ab381c0a42abb81c0a82acb81c0ab2ad381c0ae2ad381c0b12adb81c0b52ae381c0b72ae381c0ba2aeb81c0bd2aeb81c0c02aeb81c0c32aeb81c0c62aeb81c0c82aeb81c0cb2ae381c0ce2ae381c0d02adc763ae07034ceb51d8eb81c0d53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨32,48,0,48,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27132 :=
  Segment.checked (readColumns 256 0x1d0e07030180a0501811cae070365b2d168b0582a1509859c6e070375ac6236b98c5b06416e9985be6816e1a45aa6c1679b85c4e0703759471372381c0dc621d0dcae0703697c77373381c0d95ca69347b49949e4f1d74381c0d859265327f69b4a2511a75381c0d655a61308569cc61d6e070355428d49e45ddae070350e7d1677b81c0d239fc55e0e070344e811479381c0cf3a0c45e8e070338e850e7b381c0cd3a1419fcef77b81c0cb4a1c4622f87c381c0ca4a144622e070324e851188b81c0c73a0b81c0c62a0381c0c529eb81c0c329cb81c0c229ab81c0c2298b81c0c1297381c0c0295b81c0c0294b81c0bf293b81c0bf292b81c0be291b81c0be290b81c0be28fb81c0be28eb81c0be28db81c0bf28c381c0bf28b381c0c0289b81c0c2288381c0c3286b81c0c5285381c0c7283381c0c9280b81c0cc4e214df8e07033d447f37b381c0d3539e8ddce0703615a773599d0574711609bc5906e1689b45b26c16f9ac5c8e0701a89d0e0701a49d8e0701a49e0e0701a09e6e0701a09eee0701a09f4e0701a09fae0701a0a02e0701a0a08e0701a4a0ee0701a4a14e0701a8a1ae0701a8a20e0701aca24e0701b0a2ae0701b4a30e0701b8a34e0701bca38e0701c4a3ee0701cca40e0701d4a42e0701dca46e0701e8a48e0701f0a4ae0701fca4ce070208a4ee070214a50e070220a50e07022ca52e070238a54e070248a54e070254a54e070264a54e070274a54e070284a54e070298a550582b81c0aa3954160ae0702bce530482381c0b3393c0e06e0702e0e4d0381b81c0be391c0602f078381c0c349040200f078381c0ca48f44a250783bc5cee0703456370984bddc0dd38d3ec630f718a3c8622e7187384616e070374a12e070370a0ce070368a04e0703689fee0703689f6e07036c9eae0703749d8e3100000000000000000000000000000000000000071381c0dd273381c0d6274381c0d1275381c0cc275b81c0c7276381c0c3277381c0be278381c0b9279b81c0b527bb81c0b127e381c0ac281381c0a8284381c0a4286b81c09f287b81c09b288b81c097289b81c09328a381c08f28ab81c08c28b381c08828b381c08528b381c08128b381c07e28ab81c07b28ab81c07828a381c075289b81c072289381c070288381c06e287b81c06c287381c06a286381c068285381c067284b81c065283b81c063282b81c062281b81c061280381c06027f381c05e27db81c05d27cb81c05d27b381c05c279b81c05b277b81c05a276381c05a274381c059271b81c05926e9645a858165160588581601645e0e0703617a5a37cb81c0d25e16ce02e0703357c8d4697120ee07031182904817921ae07030180a050201005f589381c0c160a8542814098562ee07030582a150a09046258e381c0a251190e40e07028d4666392381c0a45219ce50e0702954a69395b81c0a6531b0e5ee07029d4e6e399381c0a9549c4e6ae0701d4a70e0701e0a78e0701f0a7ee070200a84e070210a8ae070220a90e07022ca96e07023ca9ce070248aa2e070254aa8e070264aace070274ab0e070284ab2e070290ab6e0702a0ab8e0702acabce0702b8abee0702c4ac0e0702d0ac2e0702d8ac2e0702e4ac4e0702f0ac6e0702f8ac6e070304ac6e070310ac6e070318ac6e070324ac6e070330ac6e070338ac72190b81c0d13b148642e07034cec32090381c0d63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨32,48,48,96,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26067 :=
  Segment.checked (readColumns 256 0x1dee0701949d6e07028d4665373381c0c26128d466646e99c5ba69172381c06a274381c06c275381c06d276381c06f276b81c072276b81c074277381c076276b81c079276b81c07c275b81c07f275381c082274381c086273b81c0b55aa28dcee07033198b85c23d1d0e0703596e96374b81c0d6275381c0d5275b81c0d4276381c0d4276381c0d3276b81c0d3277381c0d2277b81c0d1277b81c0d1278381c0d0278381c0d0278381c0d0278381c0d0278381c0cf278381c0cf278381c0cf278ba1d0e07033cde6e07033c9eae07033c9eee07033c9f0e07033c9f4e07033c9f6e0703409f6e0703409f6e0703409f6e0703409f4e0703449f2e0703489f0e0703489ece0703509e6e0703549e0e07035c9dae0703649d0e07036c9588f15aa2457885161a0c59a8016d9f85c4e0701f09cce0701ec9d4e0701e49dce0701e09e4e0701dc9eae0701dc9f0e0701d89f8e0701d89fee0701d4a04e0701d4a0ae0701d4a10e0701d4a16e0701d8a1ee0701d8a24e0701dca2ae0701dca2ee0701e0a34e0701e4a3ae0701e8a40e0701eca46e0701f0a4ae0701f8a4ee070200a52e070208a56e070210a5ae070218a5ee070220a62e070228a64e070234a68e07023ca6ae070248a6ee070254a70e070260a72e070270a74e07027ca74e07028ca76e07029ca76e0702b0a78e0702c0a790e87381c0b539e43a1ce0702e4e790e87381c0bf39dc361ae070310e750d86bd9ece07032d2730c863d9eceb75b81c0d259c3a1c0de29bc4622ec29b3b0668e070370a66e070358a62e070348a5ee07033ca5ce07032ca58e070324a54e070318a50e070310a4ee070308a4ae070300a46e0702f8a42e0702f4a3ee0702f0a3ae0702eca36e0702e8a32e0702e4a2ce0702e4a28e0702e0a22e0702e0a1ee0702e0a18e0702e4a10e0702e4a0ae0702e8a02e0702f09f8e0702f89eee0703049e4e0703149d6e070330800000000000000000000001c6e0703749c8e0703709cae07036c9cce07036c9cce07036c9cce070375bad9373381c0d6273381c0d1273b81c0cc274381c0c7275b81c0c3277381c0be279b81c0ba27c381c0b527eb81c0b1280b81c0ac282381c0a8283b81c0a4284b81c0a0285381c09c285b81c098286381c094286b81c090286b81c08c286b81c089286381c086286381c083285b81c081285381c07f284b81c07c284381c07a283b81c078283381c076282b81c074282381c072281381c071280381c06f27fb81c06e27eb81c06d27d381c06b27c381c06a27b381c069279b81c068278381c067276381c066274381c065271b81c06426d19059a6316418c590964b18c9d8e07036992964b18d1e8e070351926337db81c0d168b0582a25118d602e07030582a25118d20ce07030582a251191218e0702894464388b81c0a351994e2ce07028d466638d381c0a45219ce3ee0702914868391b81c06a293381c06c295381c06e296b81c070298381c073299b81c07529b381c07829cb81c07a29e381c07c29fb81c07f2a1381c0812a2381c0832a3b81c0852a5381c0882a6381c08a2a7381c08e2a8381c0912a9381c0942a9b81c0972aa381c09a2ab381c09d2abb81c0a02ac381c0a32acb81c0a62ad381c0aa2adb81c0ad2adb81c0b02ae381c0b32ae381c0b62aeb81c0b92aeb81c0bc2aeb81c0c02aeb81c0c32aeb81c0c62ae381c0ca2ae381c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨32,48,48,96,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27523 :=
  Segment.checked (readColumns 256 0x77b81c058275b81c09c4e160dcce0702fd7e9d4e9651ba5a16e16c5c8e0701709d0e0701789d4e07017c9d6e0701849d8e07018c9dae0701909dae07019c9dae0701a49d8e0701ac9d6e0701b49d4e0701c09d4e0701cc9d4e0701d89d6e0702b55a79376b81c0d46a32190af579f55dce07035daed369b397881578381c0ce59218de2e070335528c379b81c0cc27a381c0cb27ab81c0ca27bb81c0c927c381c0c827cb81c0c727d381c0c627d381c0c627d381c0c527d381c0c527d381c0c527dbb5dae070314dfaee77381c0c437fbbddee070310e02e070310a04e070310a06e070314a08e070314a0ae070314a0ae070318a0ae070318a0ae07031ca08e070320a06e070324a02e0703289fee07032c9fae0703349f4e07033c9ece0703489e4e0703549d8e0703609568a15aa1057a801621f85987c16a1e85b6781701d85cae0701d49d2e0701d09dae0701cc9e0e0701c89e8e0701c89eee0701c49f6e0701c49fce0701c4a02e0701c4a08e0701c4a0ee0701c4a14e0701c4a1ae0701c8a20e0701c8a26e0701cca2ce0701d0a32e0701d4a38e0701d8a3ce0701dca42e0701e4a46e0701eca4ae0701f4a4ee0701fca52e070204a56e07020ca58e070218a5ce070220a60e07022ca62e070234a66e070240a68e070250a68e07025ca6ae07026ca6ce07027ca6ce07028ca6ee0702a0a6f0b85b81c0ac39bc2e16e0702c4e6f0b85b81c0b639b42e16e0702f0e6d0b85bd5eae07030926b0a853d5eae0703212691f8fc2a14f57aba9d4e070341a670f87badc0dd3993c0662ed197b8065ae070364a58e070354a54e070344a50e070338a4ee070330a4ae070324a46e07031ca42e070314a3ee070310a3ae070308a36e070304a32e070300a2ee0702fca28e0702fca24e0702f8a1ee0702f8a18e0702f8a12e0702f8a0ce0702fca04e0703009fce0703089f4e07030c9eae0703189dee0703289cce0703448000000000000000000000001c4e0172b81c0db273b81c0d9274381c0d8274b81c0dc6e35cdd2e07036db6d6375381c0d96cb48dd4e0703389d4e0703249d4e0703109d4e0702fc9d4e0702e89dae0702d49e0e0702c49e8e0702b09f0e0702a09f8e07028ca00e07027ca06e07026ca0ae07025ca0ce07024ca0ee07023ca10e070230a12e070220a12e070214a12e070204a10e0701f8a10e0701f0a0ee0701e8a0ce0701e0a0ce0701d8a0ae0701d0a08e0701c8a06e0701c0a02e0701b8a00e0701b09fee0701ac9fae0701a49f6e0701a09f2e07019c9eee0701949e8e0701909e4e07018c9dee0701889d8e0701849d0e0701849c8e0701809be5f16b17c5985e1631785865e177b81c0d861178df0e07034d8891489791fee070341a0c8643198cc462301809f4f97a20ce07030180a050201005f586381c0c06028140804017d624e07030180a05018122ee0702814080401c0e06058e381c0a150984e42e0702854262393381c0a25118ce54e0702894464397381c066299381c06929ab81c06b29cb81c06d29e381c07029fb81c0722a1381c0752a2b81c0772a4381c07a2a5b81c07c2a7381c07f2a8b81c0812aa381c0842ab381c0872acb81c08b2ad381c08e2ae381c0922af381c0952afb81c0992b0b81c09c2b1381c09f2b1b81c0a32b2b81c0a62b3381c0a92b3381c0ac2b3b81c0b02b4381c0b32b4381c0b62b4b81c0b92b4b81c0bc2b4b81c0c02b4b81c0c32b4b81c0c62b4b81c0ca2b4b81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨32,48,48,96,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27280 :=
  Segment.checked (readColumns 256 0x77b81c0994c948dd6e0702653252373381c0cf67af57a9a4d14d5b85416e1545c8e0701589cee07015c9d4e0701609d6e0701689d8e0701709d8e0701749d8e07017c9d8e0701849d8e0701909d6e0701989d4e0701a09d4e0701ac9d6e07029d4e6e376b81c0a9549c4ddee07034da6c562aa95474578381c0d56ab257c78479381c0d66b345a2cb5a1f15e6e07032d588137ab81c0ca51220deee0703209f0e07031c9f2e0703189f6e0703149f8e0703109fae07030c9fae07030c9fae0703089fcf67b3bddee0703091fef77bbbddee070309200f078381c0c23813c5e2e070304e08f279381c0c1382b81c0c1283b81c0c2284381c0c2284381c0c2284b81c0c2284b81c0c3284381c0c4284381c0c4283b81c0c5282b81c0c7282381c0c8281381c0ca27fb81c0cb27e381c0ce27c381c0d1279b81c0d4276b81c0d824d2545588715b20857a7f1621f45987a16a1e05b47716f9d45c8e0701d09d0e0701cc9d8e0701c89dee0701c49e6e0701c09ece0701c09f2e0701c09fae0701c0a00e0701c0a06e0701c0a0ce0701c0a12e0701c0a18e0701c4a1ee0701c8a24e0701c8a2ae0701cca2ee0701d0a34e0701d8a3ae0701dca3ee0701e4a42e0701eca46e0701f4a4ae0701fca4ce070204a50e070210a54e070218a56e070224a5ae070230a5ce070238a5ee070248a60e070258a62e070264a62e070274a64e070288a64e070298a650984b81c0ab39942612e0702c0e650984b81c0b5398c2210e0702ece6108843d1e8e07030525f1b8dc1e0ef379b81c0c8596c663306833cde6ee773add6e974b81c0d089643a1cf070374e56f41953c4650e6193381c0dd292b81c0d8291b81c0d4290b81c0d128fb81c0cf28eb81c0cd28e381c0cb28d381c0c928c381c0c828ab81c0c7289b81c0c6288b81c0c5287381c0c5286381c0c4284b81c0c5283381c0c5281381c0c627fb81c0c727d381c0c827b381c0cb278381c0ce274381c0d4200000000000000000000000000071381c0de273381c0da274381c0dc6e369b4d8474b81c0dc6e369b4d7475381c0db6db54dd4e070369b4d3375b81c0d86c33cdd6e07032c9d6e0703189d6e0703009d4e0702ec9d4e0702d89d6e0702c89dce0702b49e2e0702a09eae0702909f0e0702809f8e07026c9fee07025ca02e07024ca04e07023ca06e070230a08e070220a0ae070214a0ae070204a0ae0701f8a0ae0701eca08e0701e4a08e0701dca06e0701d4a04e0701cca02e0701c4a00e0701bc9fee0701b49fce0701ac9f8e0701a89f6e0701a09f2e07019c9eee0701989eae0701949e6e07018c9e2e0701889dce0701849d6e0701809d0e0701809c8e07017c9c05e16d1785a25d1641745845d15f1745dee070361765d37cb81c0d35d974e00e070335788d4697920ee070315808f4797921ae07030180a050201005f589b81c0c06028140804017d632e07030180a050201006058f381c0a150984e46e0702854262394381c0a25118ce5ae0702894464398381c0a351998e68e070291486839c381c06b29db81c06e29fb81c0702a1381c0732a2b81c0762a4381c0792a6381c07c2a7b81c07e2a9381c0812aa381c0842abb81c0862ad381c08a2aeb81c08d2afb81c0912b0381c0942b1381c0982b2381c09b2b2b81c09e2b3b81c0a12b4381c0a52b4b81c0a82b5b81c0ab2b6381c0ae2b6381c0b12b6b81c0b42b7381c0b72b7381c0ba2b7b81c0bd2b7b81c0c02b7b81c0c32b7b81c0c72b7b81c0ca2b7b81c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨32,48,0,48,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 27055 :=
  Segment.checked (readColumns 256 0x1d0e070341a0bf5fa753a59572b81c0d86aad96c974b9655c6e070379aa5a36b16c5ae5d16e1785be5f16e1845aa63170379a06529b479c6e070375946849dcaa551a72381c0db629a967d1773381c0da601b52832b95c59cee07036174705a1cb2591574b81c0d75a9d168b2c96451d6e0703555e785a3c51d8e070351507d4a4451dce07034940834a4c51e0e070344e931379381c0cf3a5449e8e070338e95107b381c0cc3a5431f4ed76b81c0cb4a54562afa7d3b5dae070325695158abe9f4e070321295158ab81c0c63a4c5228e070314e90e07030ca8ee070308a86e070304a7ee070300a76e0702fca6ee0702f8a66e0702f8a60e0702f4a5ae0702f4a54e0702f4a50e0702f4a4ce0702f0a48e0702f4a44e0702f4a3ee0702f4a3ae0702f8a36e0702f8a30e0702fca2ce070304a26e070308a1ee070310a18e070318a10e070320a06e07032c9fce070339228937bb81c0d24e9fcddee07035d4a793569d45687215e1c05846f1651b45a46c16c9ac5be6a171b81c069273b81c068275b81c068277b81c067279b81c06727b381c06727cb81c06727e381c067280381c067281b81c068283381c068284b81c069285b81c06a287381c06b288b81c06c289b81c06d28b381c06e28c381c06f28d381c07128e381c07328eb81c07528fb81c078290381c07a290b81c07d291381c080291b81c083292381c086292381c089292b81c08c293381c090293381c094293381c097293381c09b293381c0a029340e06e070290e4b0281381c0a839240a04e0702b4e470180b81c0b2390c0200e0702dce3eff7fb81c0bd38dbf5faee77381c0c248bbc9dce070324e2506833edcee0703451c0dd100007dbc05f4e917c3985e8e710000000000000000000000000000000000000000000071381c0dd273b81c0d5274b81c0d0275381c0cb276381c0c6276b81c0c1276b81c0bc277b81c0b7278b81c0b327a381c0ae27c381c0a927e381c0a5280b81c0a1283381c09c285381c098286b81c094287b81c090288381c08c288b81c089289381c085289381c082289381c07e289381c07b289381c078288b81c075288381c072287b81c06f287381c06d286b81c06b286381c069285381c068284b81c066283b81c064282b81c063281b81c061280b81c06027fb81c05f27eb81c05d27d381c05c27c381c05b27ab81c05b279381c05a277b81c059276381c059274381c058272381c05826f95c5b05716795c58c5716015c57858178b81c0d75c164df4e0703496a5b381381c0cd5a170e10e07032168894497521ce0703096c8b4597d228e07030582b95cac562a150a05026178cb81c0c160a8542824118963ae07030582a25120d0664591381c0a351a150a763b19964ce0702914868395381c0a5529a8e5ae07029d4e6d398b81c0a8541c0e68e0702a9547339c381c0ac561dce76e0702b95c7c39f381c0b158a04e84e07021ca8ae070230a90e070244a96e070250a9ce07025caa2e070264aaae07026cab0e07027cab4e070288ab8e070294abce0702a0abee0702acac2e0702b4ac4e0702c0ac8e0702ccacae0702d4acce0702e0acee0702e8ad0e0702f4ad0e0702fcad2e070308ad2e070314ad2e07031cad4e070328ad4e070330ad32492381c0cf3b4c9248e070344ed32492381c0d33b4492490281381c0d64) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨32,48,0,48,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27371 :=
  Segment.checked (readColumns 256 0x1d0e07033d9ebd5ea653252572b81c0da69b0d86b359a4d2652671381c0de6a14cdaa5416b1545b85619cc8dbe5829fc71b8592a1c61ac5b2a3455c4e070379a05d4a444dc6e070375965f4a5cba5d1272381c0db629896991173381c0d96019129d2f97c45d0e07036176675a7cc2611175381c0d65b1a96a11276381c0d4589b92a31277381c0d3559c52a51378381c0d1529d92a51279381c0cf4e9ed2a5127a381c0ce49a152a7117b381c0cc3a9c39f2f2793b1d8e0703296a508803c1e0e0703252a5198cbf1f8e07031d2a3188c3f1f8e0703192a3188c381c0c43a7c5e2ee070308e9ce070304a9ae070300a92e0702f8a8ae0702f4a82e0702f0a78e0702f0a70e0702eca68e0702eca62e0702e8a5ce0702e8a58e0702e8a52e0702e8a4ee0702e8a4ae0702eca44e0702eca40e0702f0a3ae0702f4a36e0702f8a30e0702fca2ae070304a22e070308a1ce070314a14e07031ca0ae0703289fee0703349f2e0703449e0e070359387e3531e055c7415b1c457a6f1621b85986c1699ac5b26a16f1a45c6e0701a09cee07019c9d4e07019c9dce07019c9e4e0701989eae0701989f0e0701989f6e07019c9fee07019ca04e07019ca0ae0701a0a0ee0701a4a14e0701a4a1ae0701a8a1ee0701aca24e0701b4a28e0701b8a2ee0701bca30e0701c8a34e0701d0a36e0701d8a38e0701e4a3ae0701eca3ce0701f8a3ee070204a40e070210a40e07021ca42e07022ca44e070238a44e070248a44e070258a44e070268a44e070278a430080381c0a2390c0200e07029ce3eff7fb81c0ac38ebf9fce0702c4e36fd7eb81c0b638bbedf6e0702ece22f87c3c9e4ec76381c0c1576381c0c8273b81c0d0271381c0dd2000000000000000000000000000000000000000000000000000071381c0dd273b81c0d4274b81c0cf275b81c0c9276381c0c4276b81c0bf277381c0ba277b81c0b5278381c0b0279381c0ab27ab81c0a727c381c0a227e381c09e280381c09a282381c095284381c091285b81c08d286381c089287381c086287b81c082287b81c07f287b81c07b287b81c078287381c075287381c072286b81c06f286381c06d285b81c06b285381c069284381c067283b81c065282b81c063282381c062281381c060280381c05f27f381c05e27e381c05c27cb81c05b27bb81c05a27a381c05a278b81c059277381c058275b81c057274381c057272381c0572701585b456169958594561619585785615b95c5e2e07035d665937db81c0d157968e06e070335585b385381c0c855174e20e070311545f38ab81c0bf55a190c6148d381c0b956221106348fb81c0c2612cd66af57aad56a351a110865892381c0c2612cd66a4522190c67694381c0a5529a8e58e0702994c6c398381c0a8541bce66e0702a5527239bb81c0ac56249247749d381c0ae572552a7c49f381c0b45a21ce82e070254a88e070264a90e07026ca96e070270a9ce070274aa4e070278aaae070280ab0e070284ab8e07028cabce070298ac0e0702a0ac4e0702acac8e0702b4acce0702bcacee0702c8ad2e0702d0ad4e0702dcad6e0702e4ad8e0702ecadae0702f8adce070300adce07030cadee070314adee070320ae0e070328ae12894381c0cc3b84a250e07033cedf2793b81c0d13b7c9e4f0381b81c0d44b7c9e4f0381b81c0d64) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨32,48,48,96,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27027 :=
  Segment.checked (readColumns 256 0x77b81c0964b130dd6e0702ed76964b1311cce0703399cbc5e25d2e4d56d9345b64e172381c04f273b81c050274b81c052275b81c053276381c055276381c057276381c058276381c05a275b81c05c275b81c05f275b81c061275b81c064276b81c0a351998ddee0702954a69378381c0d26930d86a6531b15e4e070349a4c4622a1507057a381c0d46a3399cc85b1cd5eae070351a8ce673215c7857bb81c0c7531f4df2e070319388537d381c0c527e381c0c427eb81c0c327fb81c0c1280381c0c0280381c0c0280be1f0f078381c0c04813e5f2f178b81c0bf481bc5e2e0702fce0af279381c0bf383bcde6e0702fce10f47a381c0bf385381c0bf285b81c0bf286381c0bf286381c0c0286381c0c0286381c0c1286381c0c1285b81c0c2285381c0c3284381c0c5283381c0c6282381c0c8280b81c0ca27f381c0cc27d381c0cf27ab81c0d3277381c0d7205023855a8515aa0457a7e1629ec598791699dc5b27516f1d05c6e0701c89cee0701c49d4e0701c09dce0701c09e4e0701bc9eae0701bc9f0e0701bc9f8e0701b89fee0701b8a04e0701bca0ae0701bca10e0701bca16e0701c0a1ce0701c4a22e0701c8a26e0701cca2ce0701d0a32e0701d8a36e0701dca3ae0701e4a3ee0701eca42e0701f4a44e070200a48e070208a4ce070210a4ee07021ca52e070228a54e070234a56e070240a58e070250a58e070260a5ae070270a5ae070280a5d0783b81c0a539741e0ee0702a4e5b0683381c0ae39641a0ce0702d0e570582b81c0ba39548241178bc160af279381c0c069445a2d04823c9e4e07031d64f0b85bc1d2e07033d24b0d86bd9c4e070375248f9191bd4642ed18fb8463ae070370a36e070360a32e070354a2ee07034ca2ae070344a26e07033ca22e070338a1ee070334a1ae070330a14e070330a0ee070330a0ae070330a02e0703309fce0703349f2e07033c9eae0703449dce07035480000000000000000000000000000001c4e0703789cce0703689d0e070371b8d7375381c0db6db54dd6e070369b4d3375b81c0d86c340dd8e070359accc376381c0c7276381c0c2276381c0bd275b81c0b8275b81c0b3275b81c0ae276381c0a9277b81c0a5279381c0a027ab81c09c27cb81c09827e381c09327f381c09027fb81c08c280381c088280b81c085280b81c081281381c07e281381c07b280b81c078280b81c076280381c074280381c07227fb81c07027f381c06e27eb81c06c27e381c06b27d381c06927cb81c06727bb81c06627b381c06527a381c064279381c062277b81c061276b81c060275381c060273b81c05f272381c05e2701745b65d16a1705985c16297057c5c15d1705e0e07035d6c5c37d381c0d259974e02e070335645d384381c0c85a225125e487b81c0c25ba2d165e48ab81c0c06028140804017d634e07030180a0502010060590381c0c160a8542814098564ae0702854262395381c0a25118ce5ee07028d4665399b81c0a45219ce6ee0702954a6939d381c0a6531ace7ce0701b8a82e0701c8a8ae0701d4a90e0701e0a96e0701f0a9ee0701fcaa4e070208aaae070214ab0e070220ab6e070228abce070238ac0e070244ac6e070254acae070260acce07026cad0e070278ad4e070284ad8e070290adae07029cadce0702a8ae0e0702b0ae2e0702bcae4e0702c8ae4e0702d4ae6e0702e0ae8e0702ecae8e0702f8aeae070304aeae070310aeae07031caeae070328aeb2a95381c0ce3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨32,48,48,96,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26695 :=
  Segment.checked (readColumns 256 0x77381c09349918dd4e0702e97493499191cce0703359aba5d251284756d91c5b648171b81c049273b81c04a274b81c04b275381c04d275b81c04e275b81c050275b81c052275b81c054275b81c056275b81c058275b81c05a276381c05c277381c0a05017cde0e0702854262379381c0d168b0984a3519955e8e070345a2c261291486857b381c0d26930d726c47bb81c0d369b3198c5581c15f2e070315507437db81c0c4501e8dfae0703092c8237f381c0c1280381c0c0280b81c0bf281381c0be281be9f4f178b81c0bd482bedf6f279381c0bd4833cde6e0702f4e10f47a381c0bc3853d5eae0702f0e18f67b381c0bc386bd9ece0702f0e1ce0702f0a1ee0702f0a20e0702f4a20e0702f4a20e0702f8a20e0702f8a1ee0702fca1ce070300a1ae070304a16e07030ca12e070310a0ce070318a06e070320a00e07032c9f6e0703389ece0703489dee07035c801448b15621456a8015e9f458a7a1661e05a47616c1d05ba721701c45cae0701c09d2e0701bc9dae0701b89e2e0701b89e8e0701b89eee0701b49f6e0701b49fce0701b4a02e0701b8a08e0701b8a0ee0701bca14e0701bca1ae0701c0a1ee0701c4a24e0701c8a2ae0701d0a2ee0701d8a32e0701e0a36e0701e8a3ae0701f0a3ce0701f8a40e070200a44e07020ca46e070214a4ae070220a4ce07022ca4ee070238a50e070248a50e070258a52e070268a530482381c09f394c1208e07028ce530482381c0a839441208e0702b4e4f0381b81c0b3392c0a04e0702e0e471a8d44a250180bc1e0e0702fda43108840200f078381c0c658f42a14f774381c0cf48ebf9c4e070374e36ff18d3ec62ef518aba8626e2188b81c0dd288381c0da287381c0d8286381c0d7285381c0d5284381c0d4282b81c0d4281381c0d427fb81c0d427db81c0d527bb81c0d7278b81c0da27338840000000000000000000000000000000001c4e0703789cee0703649d2e07036db6d6375381c0da6d350dd6e070365b2d1376381c0d76bb38ddae0703249dae0703109dae0702fc9d8e0702e49d8e0702d09d6e0702bc9d6e0702a89d8e0702949dce0702849e0e0702709e6e0702609ece0702509f2e0702409f6e0702309f8e0702209fae0702149fce0702049fce0701f89fee0701ec9fee0701e09fce0701d49fce0701cc9fae0701c49f8e0701bc9f8e0701b49f6e0701ac9f2e0701a89f0e0701a09eee0701989eae0701949e8e0701909e4e07018c9e0e0701849dce0701809d6e07017c9d2e07017c9cce0701789c6e0701749c05d16d9705ac5c16796c58e5b16096c5745b15a96c5e2e07035d625c37db81c0d156970e04e070335565d384b81c0c955178e20e070311545e38b381c0be56a190c5f48e381c0b658a251260491381c0c160a8542814098564ee070285428241189258e0702894464398b81c0a351a1108753a99566ae070291486839cb81c0a5529a8e7ae07029d4e6d3a0381c0a8541c0e88e0702a954743a4381c0ad569e4e96e0701f4a9ce070208aa4e070218aaae070224ab0e070230ab8e070238abee070240ac4e07024cac8e070258acee070264ad2e070270ad6e070278adae070284adce070290ae0e070298ae4e0702a4ae6e0702b0ae8e0702b8aece0702c4aeee0702d0af0e0702d8af0e0702e4af2e0702f0af4e0702fcaf4e070308af4e070314af4e070320af6e07032caf52d96b81c0ce3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨32,48,0,48,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27622 :=
  Segment.checked (readColumns 256 0x1cee07035daece672ed76964b12d9cae070369a24c371381c0de69934e792b6a134a89216b138a931a6e13ca9b156f944a9f126e148aa3106b150aa70f71381c0de681592ab3198c39c6e07037196585ab4ca650e72b81c0db631696af3299439cee070365825c5ac4ce670f74b81c0d75e17d6b31075381c0d55b9852b51176b81c0d3591912b51177b81c0d1561a12b51278b81c0d0539b12b71179b81c0ce509c12b7117ab81c0cc4d1d52b50f7c3d5eaf2793b1d8e070329227d7ad431f8f57abb9dce0703216b51d8ebf9fcef77b81c0c75acc7238fe7f381c0c54ac47238fe7f381c0c34abc6e36e070308ead1b8db81c0c03aa381c0bf2a9b81c0bd2a7b81c0bc2a5b81c0ba2a3381c0ba2a1381c0b929eb81c0b929cb81c0b829b381c0b8299381c0b8297b81c0b8296b81c0b8295381c0b8294381c0b9292b81c0b9291b81c0ba290381c0bb28eb81c0bc28d381c0be28bb81c0bf289b81c0c1288381c0c3285b81c0c6283381c0c9280b81c0cd27d381c0d1278b81c0d624f1f0550761581cc56c7115f1bc58a6d1661ac5a66a16c1a45ba68171381c067273381c067274b81c066276b81c066278b81c06627a381c06627bb81c06627d381c06627f381c066280b81c067281b81c067283381c068284b81c069286381c06a287381c06b288b81c06c289b81c06e28a381c07028b381c07228bb81c07428c381c07728cb81c07a28d381c07c28db81c07f28e381c08228eb81c08628eb81c08928f381c08c28f381c09028f381c09428f381c09828f381c09c28ebf9fce070284e38fe7f381c0a538d3f5fae0702a8e2efb7db81c0af389be5f2e0702d4e18f67b381c0ba378381c0c1275b81c0c7273b81c0d0271381c0dd2000000000000000000000000000000000000000000000000000071381c0dd273b81c0d3275381c0cd276381c0c8276b81c0c3277381c0bd277b81c0b8277b81c0b3278381c0ae278b81c0a9279b81c0a427b381c0a027cb81c09b27e381c097280381c092282381c08e283b81c08a284b81c086285b81c083286381c07f286381c07c286381c078286381c075285b81c072285b81c06f285381c06c284b81c06a284381c068283381c066282b81c064282381c063281381c061280381c05f27f381c05e27e381c05d27d381c05b27c381c05a27b381c059279b81c058278b81c058277381c057275b81c056273b81c056272381c0552701545b65516a95459c5516315457e5515c95456657179381c0d657160df8e0703455459382381c0cc5316ce16e070321465d388b81c0c45017ce2ee0703013c6138e381c0bc4e990e42e0702dd3a824119924ae0702cd3c84421a5254e0702b93c85429b125ce0702a93886431ecf670599381c0a74c1d0e6ae070295247a39cb81c0a429eb81c0a32a0381c0a22a2381c0a22a3b81c0a22a5b81c0a22a7381c0a22a9381c0a32aab81c0a32acb81c0a42ae381c0a52afb81c0a62b1381c0a82b2381c0ab2b3381c0ad2b4381c0af2b5381c0b12b6381c0b32b6b81c0b52b7b81c0b82b8381c0ba2b8b81c0bc2b9381c0bf2b9b81c0c12ba381c0c32bab81c0c62bab81c0c82bacaa54e070328eed2b95b81c0cd3bb4ae56e07033ceed2b95c160ae0703452eb2a954160ae0703512eb2a954160af279381c0d65) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨32,48,0,48,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 27998 :=
  Segment.checked (readColumns 256 0x1cee070355a0453a2cb5cae07036d9e454a6491c4e070379a2464a8c71a6472aa45daa482abc49b6492ad4d2690e6f128eb70c6e12cabb349a42dae4d3af4d2690a71381c0de689396bf359ac2dc6e07037196505b04d66b0b72b81c0da631496c3369b431cee07036182555b0cde6f0d74b81c0d65e15d6c50e75b81c0d45b9652c51076b81c0d2599712c51078381c0d05697d2c51179381c0ce5418d2c5117a381c0cc519992c5107bb81c0cb4e9ad2c50e7d3cde6ed76b81c0c94b1c1ac308813c5e2e07031d1c775b04824100803c1e0e0703156bf1f8fbfdfee07030d2bd1f8fbfdfee0703052bb1e8f381c0c03ae47a3ce0702f8eb4e0702f0ab0e0702ecaaae0702e4aa0e0702e0a98e0702dca8ee0702dca84e0702d8a7ce0702d8a74e0702d8a6ce0702d8a66e0702d8a60e0702d8a5ae0702d8a56e0702dca50e0702dca4ae0702e0a46e0702e4a40e0702eca38e0702f0a32e0702f8a2ce070300a24e070308a1ae070314a10e070320a04e0703309f6e0703409e4e070354922831501e8552751581c856e7015f9b858c6c1669ac5a66916c1a05ba671701985cae0701989d2e0701949d8e0701949e0e0701949e6e0701949ece0701949f4e0701949fae070198a00e070198a04e07019ca0ae0701a0a10e0701a4a16e0701a8a1ae0701aca1ee0701b0a22e0701b8a24e0701c4a28e0701cca2ae0701d4a2ce0701e0a2ee0701eca30e0701f8a32e070204a32e070210a34e07021ca36e070228a36e070238a36e070248a34e070258a34fd7eb81c09b38c3f1f8e07027ce2efb7db81c0a438a3e9f4e0702a4e1ef77bb81c0ae3843d1e8e0702ccdeae0702e49dee0703009d4e07031c9cee07033c9c4e07037480000000000000000000000000000000000000000000000000001c4e0703709d0e07034c9d6e0703309d8e0703189dce0703049dee0702ec9dee0702d89e0e0702c49e0e0702b09e0e07029c9e4e0702889e8e0702749ece0702609f2e0702509fae070240a00e07022ca06e07021ca0ce07020ca10e070200a12e0701f0a12e0701e4a12e0701d8a12e0701c8a10e0701bca10e0701b4a0ee0701a8a0ce07019ca0ae070194a06e070190a04e070188a00e0701809fee0701789fae0701749f6e0701709f2e0701689eee0701649eae0701609e4e07015c9e0e0701589dae0701589d4e0701549cee0701549c8e0701509c05416e1505ae5416894c594541611505765415a95455e56179b81c0d65515cdfae0703414859382b81c0cb5016ce18e07031d385d389381c0c34c97ce30e0703012a6238eb81c0bc49194e44e0702e11e69393b81c0b5469b4e58e0702c51272398381c0ae401f0e68e0702b0a70e0702a8a76e0702a4a7ee07029ca86e070298a8ce070298a94e070294a9ce070294aa2e070294aaae070294ab2e070298ab8e070298ac0e07029cac6e0702a0acce0702a8ad2e0702b0ad6e0702b8adae0702c0adee0702c8ae0e0702d0ae4e0702d8ae8e0702e0aeae0702e8aece0702f4aeee0702fcaf0e070304af2e070310af52d96b81c0c63bdcb65ae070320ef72d96b81c0cb3bdcb65ae070334ef92e9741e0ee07033d2f92e9741e0ee0703492f92e9741e0ee0703512f72d96c1a0cf379b81c0d65) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨32,48,48,96,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26238 :=
  Segment.checked (readColumns 256 0x1dce0702412040375381c0b85c2412040472b81c0d76bb359ab95ca45224166d1045b442171b81c043273b81c044274b81c045275381c047275b81c048275b81c04a275b81c04b275b81c04d275b81c04f275b81c051276381c053276b81c056277b81c09c4e160de2e0702793c5b379b81c0d068301809f4f9795eae070345a2c160a85426157bb81c0d168b0582a2511915f2e070345a2c1591a11f6e070345a2c964b05546c57eb81c0d168b2592c1519c55fee0703013477380b81c0bf47204e04e0702f8a08e0702f4a0cfc7e3cde6e0702ed20efd7ebcde6e0702ed212f47a381c0ba385bd5eae0702e8e1af67b381c0ba387bddeee0702e8e22f87c381c0ba3893e5f2e0702e8e26e0702e8a28e0702e8a28e0702e8a28e0702eca28e0702f0a26e0702f0a24e0702f4a22e0702f8a1ee070300a1ce070304a16e07030ca12e070314a0ce07031ca04e0703289fae0703349eee0703449e0e0703588001428b15621056a7f15e9f058a791659d85a47416b9c85b8711701c05cae0701bc9d0e0701b89d8e0701b49e0e0701b49e6e0701b09eee0701b09f4e0701b09fae0701b0a00e0701b4a06e0701b4a0ce0701b8a12e0701bca18e0701c0a1ce0701c4a22e0701c8a26e0701d0a2ae0701d8a2ee0701e0a32e0701e8a36e0701f0a38e0701f8a3ce070204a40e070210a42e070218a46e070224a48e070234a48e070240a4ae070250a4ae070264a4b0281381c09d392c0a04e070288e490281381c0a739140602e0702b0e410080381c0b138f3fdfee0702dce371389c3218fd7ebb9dce0702f9a2d0e8741e0ef977381c0c5588425cee070338dc4e070370800204fd1823b4608e6181b88604e01803805fae0703789f4e0703789ece01783884000000000000000000000000000000000000001c4e0703789cee070371b8d8375381c0db6db54dd6e070365b2d2376381c0d86c33cddae070359accb376b81c0c6276b81c0c1276b81c0bb276b81c0b6276b81c0b0276381c0ab275b81c0a6275b81c0a2276381c09d277b81c099278b81c09427a381c09027bb81c08c27cb81c08827d381c08527db81c08127db81c07e27e381c07b27e381c07827e381c07527db81c07227db81c07027d381c06e27cb81c06c27c381c06a27bb81c06927b381c06727ab81c066279b81c064279381c063278381c062277381c060276381c05f275381c05e274381c05e272b81c05d271381c05c26f9705b65b16b16c5a25a1651685865a15e16856c5a1589685e4e070359585b37db81c0d154170e08e0703314a5d385b81c0c851174e22e070311425e38c381c0bf50180e3ae0702e94261391b81c0b55220d0662494b81c0c160ac964aa552994ca25120d0663897381c0a351a110865499b81c0a4522190c773b99d66ee0702954a6a39db81c0a7539b4e7ee0702a1508c461c1286e0702a9548f479d128ee0702b95c7b3a5381c0842a7381c08c2a8b81c08f2aab81c0912ac381c0932ae381c0942afb81c0952b1381c0962b2b81c0982b4381c09a2b5381c09d2b6b81c09f2b7b81c0a12b8b81c0a42b9b81c0a62ba381c0a82bb381c0ab2bc381c0ad2bcb81c0b02bd381c0b22be381c0b52beb81c0b82beb81c0ba2bf381c0bd2bfb81c0c02bfb81c0c22c0381c0c52c0381c0c82c04c260e07032cf013098381c0ce3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨32,48,48,96,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26043 :=
  Segment.checked (readColumns 256 0x1dce0702dd6e8e470ed1d4e0702dd6e8e470ed1cae070359accc662dd6e8e470ed9b23c16d0f05c6e0700f49cee0700f89d2e0700fc9d4e0701009d4e0701089d6e07010c9d4e0701149d4e07011ca7d3375381c0493a0cc5d6e07012ce873076381c04d3a24ea753177381c04f4a2cc9e0e07026532524a2ccde6e07026934544a2cd5eae07033d9ebe5f27138576a24d9eee070341a0bf5fa753a5a6a1ce5f2e070341a0c06027d3e5e6a04f5f6e070345a2c160ae572b158a85426187eb81c0cf67af55a6547fb81c0cf67b198cbd529a5602e07033d9ec6632f53a6f581b81c0ce673158abc4a9d560b028140200fb7dbc9e4e0702eda0efd7ebcde6e0702e9212fe7f3d1e8e0702e5216f57ab81c0b83873ddeee0702e0e20f87c381c0b83893e5f2e0702dce28fa7d381c0b738b3edf6e0702dce2efb7db81c0b738c381c0b728c381c0b828c381c0b828c381c0b928bb81c0b928b381c0ba28ab81c0bb28a381c0bd289381c0be288381c0bf287381c0c1285b81c0c3284381c0c6282381c0c927fb81c0cc27cb81c0d0278b81c0d520000502285588215a9f857a7a1621dc596751689cc5ac7116d9bc5c06e172381c06d274381c06c275b81c06c277b81c06b279381c06b27b381c06b27cb81c06b27e381c06b27fb81c06c281381c06c282b81c06d284381c06e285b81c06f286b81c071287b81c072289381c07428a381c07628ab81c07828bb81c07a28cb81c07d28db81c07f28e381c08228f381c08528fb81c087290381c08b290b81c08f290b81c093290b81c097290c0200e07026ce410080381c0a038fbfdfee070294e3afe7f381c0aa38d3f5fae0702c0e2afa7d381c0b63873e9e8e0702f4dd8e0703149cee0703389c4e07037080000000000000000000000000000000000000000000000000001c4e0703789d0e070371b8d7375381c0da6d34cdd8e070361b0d0376b81c0d76bb34ddce070351a8c8377381c0c3277381c0bd277381c0b8277381c0b2276b81c0ad276b81c0a8276381c0a3275b81c09e276381c09a276b81c095278381c091279381c08d27ab81c08927bb81c08527c381c08227cb81c07e27cb81c07b27cb81c07827cb81c07527cb81c07227cb81c06f27c381c06d27bb81c06b27bb81c06a27b381c06827a381c066279b81c065279381c063278381c062277381c060276b81c05f275b81c05e274381c05d273381c05c272381c05c27016c5bc5a16d1685ac5a1689645985916296457e5915c164564591569685e4e0703594e5a37e381c0d05116ce0ae07032d3e5c386381c0c74e178e26e07030d325f38cb81c0bf4b980e3ee0702ed2c62392b81c0b74b18ce56e0702c92c65398381c0ad4ca01006649ab81c0a84ca05026949cb81c0a44b209046d49eb81c0a149209047a3d1c9682e07027916793a2b81c09c2a4b81c09b2a6b81c09a2a8b81c09a2aa381c09a2ac381c09a2adb81c09a2afb81c09a2b1381c09a2b3381c09b2b4b81c09c2b6381c09e2b7381c0a02b8b81c0a22b9b81c0a42bab81c0a62bbb81c0a82bcb81c0aa2bdb81c0ad2be381c0af2bf381c0b12bfb81c0b42c0381c0b62c0b81c0b92c1381c0bb2c1b81c0be2c2381c0c02c2b81c0c32c2b81c0c62c2b81c0c92c2cca64e070330f0d3399b81c0cf3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨32,48,96,144,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 26289 :=
  Segment.checked (readColumns 256 0x1e6e0701649dce0701649cee0702753a5a36f1685bc5b173381c05c275b81c05d277b81c05f279381c06027ab81c06227bb81c06327cb81c06527d381c06727e381c06927e381c06b27eb81c06e27eb81c07027eb81c07327eb81c07527e381c07827db81c07b27d381c07f27c381c08227b381c08627a381c08a279b81c08f278b81c095278381c09e277b81c0b0278381c0c4278381c0cb278381c0d86c33cde2e0703409e2e0703409e2e0703409e2e0703409e2e0703409e0e0703409e0e0703409e0e0703409e0e0703409dee0703449dee0703449dce0703449dce0703489dae0703489dae974b99cce07034d1d8e07034c9d8e673381c0d4376381c0d5275b81c0d6275381c0d8274381c0d9273381c0db20000005ca7c5989716ca485c08e172b81c08b274b81c089276381c087278381c085279b81c08427bb81c08327d381c08227eb81c081280b81c081282381c081283b81c080285381c080286b81c081288381c08128a381c08128bb81c08228d381c08328eb81c08428fb81c086291381c088292381c089293381c08b294381c08d295381c08f296381c091297381c094298381c096299381c099299b81c09b29ab81c09e29bb81c0a129c381c0a529cb81c0a829db81c0ac29e381c0b029ec3a1ce0702d0e7d0f87b81c0b839fc3e1ee0702f4e7f0f87b81c0c33a044220f87c381c0c94a044220f87c3b1d8e07034567ee770378a7ceb19eba8678e070368a76e070350a74e07033ca72e07032ca70e070320a6ee070310a6ae070304a68e0702f8a66e0702f0a64e0702e4a60e0702dca5ee0702d4a5ae0702cca58e0702c4a54e0702bca52e0702b4a4ee0702b0a4ae0702aca46e0702a4a42e0702a0a3ee07029ca3ae07029ca36e070298a30e070298a2ae070294a24e070298a1ee070298a18e07029ca10e0702a4a0ae0702a8a02e0702b09fce0702b89f4e0702c09eee0702cc9e6e0702d89dee0702e89d6e0702f89cce0703149bece100000000000072381c0dd272381c0db272b81c0db272b81c0da272b81c0da273381c0da273381c0da273381c0da272b81c0db272b81c0db272b81c0db272381c0dc272381c0dc271b81c0dd271381c0de2006eb245c4e0702f89cce0702d89d2e0702c09d8e0702a89dce0702949e2e0702809e4e07026c9e8e07025c9eae0702509ece0702449eee07023c9eee0702309eee0702289f0e07021c9eee0702149eee07020c9eee0702049ece0701fc9eae0701f49e8e0701ec9e6e0701e89e4e0701e09e0e0701d89dce0701d49d8e0701d09d4e0701c89cee0701c49c6e0701c09bc6f1691b85926d1621b05866c175381c0db62261306b479381c0d662261306b47c381c0d0629acdfce07030d86a6531ad206e07030d86a6531ad210e0702994c6b386b81c0a6531ace22e0702994c6b38b381c0a6531b0e34e07029d4e6d38fb81c06e291b81c070293b81c071295b81c073297b81c074299b81c07629bb81c07729db81c07929f381c07a2a1381c07c2a2b81c07d2a4381c07f2a5b81c0802a7381c0822a8381c0852a9381c0872aa381c08a2ab381c08c2ac381c08f2ad381c0922ae381c0952aeb81c0982afb81c09b2b0381c09e2b0b81c0a12b1381c0a42b1b81c0a72b2381c0ab2b2b81c0ae2b3381c0b12b3381c0b52b3b81c0b82b3b81c0bc2b3b81c0c02b3b81c0c42b3b81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨32,48,96,120,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27537 :=
  Segment.checked (readColumns 256 0x1e8e0701349dce07025d2e4d374381c0bc5e25d2e4e46e9385ba4f173381c050275b81c051277b81c052279b81c05327ab81c05527c381c05627cb81c05827db81c05a27e381c05c27e381c05e27eb81c06027e381c06227e381c06527db81c06727db81c06a27d381c06d27c381c07027bb81c07427b381c07727ab81c07b27a381c08027a381c08527a381c08c27ab81c09527b381c0b427bb81c0bf27bb81c0c427bb81c0d369b18deee070351a8c837bb81c0d46a3399cc847bb81c0c927bb81c0c927bb81c0c927bb81c0c927bbc5e2eb75b81c0c947c3b1d8e070324df0ec76381c0ca37cb81c0ca27d381c0cb27d381c0cb27d381c0cc27d381c0cd27cb81c0ce27c381c0cf27b381c0d027a381c0d2279381c0d4277381c0d7274b81c0da200000592485808c1662205ac8416ea045c4e0701fc9cce0701f49d4e0701f09dce0701ec9e2e0701e89eae0701e49f0e0701e09f8e0701e09fee0701e0a04e0701e0a0ae0701e0a10e0701e0a16e0701e0a1ce0701e4a22e0701e4a28e0701e8a2ee0701eca34e0701f4a38e0701f8a3ce070200a40e070208a44e070210a48e070218a4ce070220a50e070228a54e070234a56e07023ca5ae070248a5ce070254a60e070260a62e070270a64e07027ca66e07028ca68e07029ca6b0a85381c0ab39b42e16e0702c0e6f0b85b81c0b539bc2e16e0702e8e6d0b85bd5eae07030526b0a853d5eae07032126b1f8fc2a14f57aba9d4e070341a6910883b5c0dd399bc8664f0198b8465ee070364a5ce070350a5ae070340a58e070330a56e070324a54e070318a50e070310a4ee070304a4ce0702fca4ae0702f4a46e0702eca44e0702e4a40e0702e0a3ee0702d8a3ae0702d4a36e0702d0a32e0702cca2ee0702c8a2ae0702c4a26e0702c4a22e0702c0a1ce0702c0a18e0702c0a12e0702c4a0ae0702c8a04e0702cc9fce0702d49f4e0702dc9ece0702e89e4e0702f49dae0703049cee0703189c0ce10000000000000000713805cce07036c9cee371b81c0da374391c8e070364dd0e0703609d0e0703609d0e0703609d0e0703609d0e0703609d0e0703609d0e0703649cee07036db6d66b32d1cee0703049cce0702e89cae0702d09cee0702bc9d4e0702a89dce0702989e2e0702849e8e0702749ece0702649eee0702589f2e0702489f4e07023c9f6e07022c9f6e0702209f8e0702149f8e07020c9f8e0702049f8e0701fc9f6e0701f09f6e0701e89f4e0701e09f2e0701d89f2e0701d49eee0701cc9ece0701c89eae0701c09e6e0701bc9e2e0701b49dee0701b09dae0701ac9d6e0701a89d0e0701a49cae0701a09c4e07019c9ba6716a1985946616119457a6515d1945d8e0703696e6537ab81c0d65b194df8e0703456c8e47195204e0703316e8f47999210e070319708f4799921ae07030984b359a914867589381c0c2612cd66a45219d62ee070291486838e381c0a5529a4e42e0702954a6a393381c0a6531ace54e07029d4e6d397381c06f299381c07129b381c07429d381c07629f381c0782a1381c07a2a3381c07c2a4b81c07e2a6381c0802a7b81c0822a9381c0842aab81c0862ac381c0882ad381c08b2ae381c08d2afb81c08f2b0b81c0922b1b81c0942b2b81c0972b3381c09a2b4381c09c2b5381c09f2b5b81c0a22b6381c0a52b6b81c0a82b7b81c0ab2b8381c0ae2b8381c0b12b8b81c0b42b9381c0b82b9381c0bc2b9381c0bf2b9b81c0c32b9b81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨32,48,120,144,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27318 :=
  Segment.checked (readColumns 256 0x7ab81c04a277b81c04a274381c0bb5da552a4a46e9285ba4b173b81c04b276b81c04c278b81c04d27ab81c04f27c381c05027db81c05127eb81c05327fb81c055280b81c056281381c058281b81c05a282381c05c282381c05f282381c061282381c064281b81c066281381c069280b81c06c280381c06f27fb81c07327f381c07627e381c07a27db81c07e27d381c08327cb81c08927c381c09227bb81c09d27bb81c0a927c381c0b327c381c0ba27c381c0bf27c381c0c227c381c0c527bb81c0d46a31cdeee070351a8c837b381c0d56ab24dece0703289eae07032c9eae07032c9e8e0703309e8ea75381c0cd37a3a9d4e070334de8ea75381c0ce379b81c0d0279381c0d1278b81c0d3277b81c0d4276381c0d7274381c0da2000000005fa5c5989116b2305ba89171381c086273381c084275381c082277381c081279381c08027ab81c07f27cb81c07e27e381c07d27fb81c07d281381c07d283381c07d284b81c07d286381c07e287b81c07e289381c07f28ab81c08028bb81c08128cb81c08328e381c08528f381c086290381c088291381c08a292381c08d293381c08f294381c091295381c094295b81c097296b81c09a297381c09d298381c0a1298b81c0a4299381c0a8299c2612e0702b0e690a85381c0b139ac2a14e0702d8e6b0a85381c0bb39ac2a14f57ab81c0c149ac2a14f57ab81c0c849ac7e3f0a853d5eaea75381c0d069ac4622ed70374e6af219a3c0666e0199381c0d8298b81c0d3298381c0cf297b81c0cb297381c0c8296b81c0c5296381c0c2295b81c0bf295381c0bd294b81c0ba294381c0b8293b81c0b6293381c0b4292381c0b2291b81c0b1290b81c0af290381c0ae28f381c0ac28e381c0ab28d381c0aa28c381c0aa28b381c0a928a381c0a9288b81c0a8287381c0a9285b81c0a9284381c0aa282b81c0ab281381c0ac27f381c0ae27db81c0b027bb81c0b227a381c0b4278381c0b7276381c0bb273b81c0bf271381c0c526bb44400000000001c4e0174381c0db275b81c0da277381c0d9278381c0d8278b81c0d7278b81c0d7278b81c0d7276b99cce07035cdd0e0703609cee0703609cee0703649cce0703689cae07036c9cae0703709c6e0703749c4e070379a4bf36dad45c0af171b81c0a9272b81c0a5273b81c0a0274b81c09c275b81c098276b81c095277381c091277b81c08e278381c08c278b81c089278b81c087278b81c085278b81c082278b81c080278b81c07e278381c07c278381c07b277b81c079277381c077276b81c076275b81c075275381c073274381c072273381c071272381c0702701bc5ba6e16b9b459c6c1631ac57e6b15d1a856e6a176381c0da599a8de8e070359646a37d381c0d25923d1e6b480381c0ce5923d1e6b483381c0c959a3d1e6b485b81c0c35a241207e3f1ad620e07030d86b55aa994c6c58ab81c0c361a994c6c48d381c0a7539b4e3ee07029d4e6d391b81c0a7539b8e50e0702a15070396381c072298381c07429a381c07629cb81c07929eb81c07b2a0381c07d2a2381c07e2a4381c0802a6381c0812a7b81c0832a9381c0842aab81c0852ac381c0872adb81c0892aeb81c08b2b0381c08d2b1381c08f2b2381c0922b3381c0942b4381c0972b5381c0992b5b81c09c2b6b81c09f2b7381c0a22b8381c0a52b8b81c0a82b9381c0ab2b9b81c0ae2ba381c0b22bab81c0b52bab81c0b92bb381c0bd2bb381c0c12bb381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨32,48,144,168,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27917 :=
  Segment.checked (readColumns 256 0x1ece0701449e0e0701449d2e070265325136f1485bc52173b81c053277381c054279b81c05527bb81c05627db81c05727f381c058280b81c05a282381c05b283381c05d284381c05f285381c061286381c063286b81c065287381c067287b81c069288381c06c288381c06e288381c071288381c074288381c077287b81c07a287381c07d286b81c080285b81c084284b81c088283381c08e281b81c09327fb81c09a27e381c0a027cb81c0a727bb81c0ae27ab81c0b4279b81c0ba279381c0bf278b81c0c3278b81c0c7278381c0cb278381c0cd277b81c0cf277b81c0d96cb44ddce070365b2d66b3491dae07034c9d8e0703509d8e0703509d6e0703549d2e0703589d0e0703609cee371b81c0d9372b89c4e07036cc00000000182a916a2785bc98171b81c094273b81c091275b81c08f277b81c08d279b81c08b27b381c08a27d381c08827eb81c088280b81c087282381c086283b81c086285b81c086287381c086288b81c08728a381c08728bb81c08828d381c08928e381c08b28fb81c08c290b81c08e291b81c090293381c092294381c094295381c096296381c098297381c09a298381c09d299381c0a0299b81c0a329ab81c0a629bb81c0a929c381c0ad29d381c0b129dc361ae0702d4e790e87381c0b939ec3a1ce0702f8e7d0f87b81c0c339f43e1ef77bb81c0ca49f43e1ef77bbadd6e07034567f2994c4e26e77037927f158abaca7eea19f381c0da29f381c0d429f381c0ce29eb81c0ca29eb81c0c629e381c0c229db81c0be29db81c0bb29d381c0b829cb81c0b529c381c0b229bb81c0af29b381c0ad29a381c0aa299b81c0a8299381c0a6298b81c0a4297b81c0a2297381c0a0296381c09f295381c09d294b81c09c293b81c09b292b81c09a291381c099290381c09828eb81c09828d381c09828bb81c09828a381c098288b81c098287381c099285b81c09a284381c09a282b81c09b281381c09c27fb81c09e27e381c09f27c381c0a127ab81c0a3279381c0a5277381c0a7275381c0aa273381c0ae271381c0b326baec400001d0e0703709dae0703689e2e0703649e8e0703609ece07035c9f0e0703589f2e0703589f4e07035c9f6e0703609f6e0703649f4e0703689f0e07036c9eae0703709c6e0703749c4e07037880000001a2bb16cac45bcaa171381c0a5272381c0a2273b81c09e274b81c09b275381c098276381c095276b81c092276b81c08f277381c08d277381c08b277381c088277381c086276b81c084276b81c082276381c081275b81c07f274b81c07d273b81c07b272b81c07a271b81c07826f9dc5ae761669d458c731611c858072175381c0db602653271478b81c0d760265327147bb81c0d260a65327047eb81c0cb611c0e04e07031188b65b2a15070583b81c0c4622a1506f485b81c0a8541bce20e0702a1507038a381c0a8541c0e32e0702a5527138eb81c072290b81c073292b81c074295381c075297381c077298b81c07829ab81c07a29cb81c07b29eb81c07c2a0381c07d2a2381c07f2a3b81c0802a5381c0812a6b81c0832a8381c0842a9b81c0862ab381c0882ac381c08a2ad381c08c2ae381c08e2af381c0902b0381c0932b1381c0952b2381c0982b2b81c09b2b3b81c09e2b4381c0a12b4b81c0a42b5381c0a82b5b81c0ab2b6381c0af2b6b81c0b32b6b81c0b72b7381c0bb2b7381c0c02b7b81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨32,48,168,192,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27537 :=
  Segment.checked (readColumns 256 0x1eee07013c9e2e07013c9d2e070261304f36f13c5bc4f174381c050277b81c05127a381c05127cb81c05227eb81c053280b81c055282381c056283b81c057284b81c059286381c05b287381c05c288381c05e289381c06028a381c06228ab81c06428b381c06728bb81c06928c381c06c28cb81c06e28cb81c07128cb81c07428cb81c07728cb81c07a28cb81c07d28c381c08128b381c085289b81c08a288381c08f286381c094284381c099282381c09e280381c0a327eb81c0a927d381c0ae27bb81c0b327ab81c0b8279b81c0bc278b81c0c0278381c0c4277b81c0c8277b81c0cb277381c0ce276b81c0d0276381c0d2275b81c0d4275381c0db6db58dd0e0703609cee0703649cae070370800000000000019eac16da8c5c4e0702749cee0702649d6e0702589dee0702509e6e0702489eee0702409f6e07023c9fce070238a04e070238a0ae070234a12e070234a18e070234a1ee070238a24e07023ca2ae070240a30e070244a34e07024ca3ae070250a3ee070258a42e07025ca48e070264a4ce07026ca50e070274a54e070280a58e070288a5ce070294a60e0702a0a64e0702aca66e0702bca6ae0702c8a6f0b85b81c0b639c43218e0702e8e730c86381c0bf39d4361ae070310e750d86bd9ece0703292770d86bd9eceb75b81c0d259dba1c0de29e44e26eb29e3ac678e07036ca78e070350a76e07033ca76e07032ca76e070318a76e070308a76e0702fca74e0702eca74e0702e0a72e0702d0a72e0702c4a70e0702b8a6ee0702aca6ce0702a4a6ae070298a68e070290a66e070288a64e070280a62e070278a5ee070270a5ce070268a58e070264a54e07025ca50e070258a4ce070254a46e070250a42e070250a3ce07024ca38e07024ca32e07024ca2ce07024ca26e07024ca20e07024ca1ae07024ca14e070250a0ee070254a08e070254a02e0702589fce07025c9f4e0702609eee0702689e6e07026c9e0e0702749d8e0702789d0e0702809c6e0702889b6a5164a9c584aa15d2c45c4e0175381c0db278381c0d827a381c0d527c381c0d227db81c0cf27f381c0cd280b81c0cc281b81c0cb282b81c0cb283381c0cb283b81c0cc284381c0cd284b81c0cf285381c0d1285381c0d3284b81c0d6284b81c0d8283b81c0dc282b805fee9100000000060ae459aae169aa05b0a316da7c5bc9c1702645c09617024c5c4e0702409c4e0702389c08c1702285be8816ea185b284169a08596801629fc5827d15e9f05747b174b81c0db5c9ecddee070361749a4d1e91eae070351749a4d1e51f4e070341769a4d225127857fb81c0ca5e1e0e08e0703198cb95cab15877584381c0c6632ad5676486b81c0ab559d8e22e0702ad567638ab81c0ac561dce34e0702b1587738f381c078291381c079293381c07b295381c07c297381c07d299381c07e29b381c07f29d381c08029f381c0812a0b81c0822a2b81c0832a4381c0842a5b81c0852a7b81c0872a8b81c0882aa381c08a2abb81c08c2acb81c08e2adb81c0902aeb81c0922b0381c0942b1381c0962b2381c0982b2b81c09b2b3b81c09d2b4b81c0a02b5381c0a32b5b81c0a62b6381c0aa2b6b81c0ae2b7381c0b12b7b81c0b62b8381c0ba2b8381c0be2b8b81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨32,48,144,168,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 26906 :=
  Segment.checked (readColumns 256 0x7b381c047278381c047274b81c0ba5d251284746e91c5ba47173b81c048277381c049279b81c04a27bb81c04b27d381c04c27eb81c04d280381c04f281b81c050282b81c052283b81c054284381c055284b81c057285381c05a285b81c05c285b81c05e286381c061285b81c063285b81c066285381c069284b81c06c284381c06f283b81c072282b81c076282381c07a281381c07e280381c08427f381c08a27e381c09127db81c09927d381c0a127cb81c0a827c381c0af27c381c0b427c381c0b927c381c0bd27bb81c0c027bb81c0c327b381c0c627ab81c0c827a381c0d56ab28de6e070359accb379381c0d76bb34de2e07035daece378381c0d86c351a8cf477b81c0d127739dcee07034cdd8e673381c0d5375395cae07035cdcee371b81c0da3000000000006227c5a29716ca485c08f172381c08c274381c08a276381c088278381c08627a381c08527bb81c08427db81c08427f381c083281381c083282b81c083284381c083285b81c084287381c084288b81c086289b81c08728b381c08828c381c08a28db81c08c28eb81c08e28fb81c090290b81c092291b81c094292b81c096293b81c099294b81c09c295381c09f296381c0a2296b81c0a6297c1e0ee0702a8e610884381c0ae398c2210e0702c8e650984b81c0b739942612e0702f0e650984bd1e8e070309267289447a3d0984bd1e8e070321a671e8f42612f47a3a9d4e070341a6710883b9c0dd399bc8664f0199384664e070360a62e07034ca62e07033ca62e07032ca60e07031ca5ee070310a5ee070304a5ce0702f8a5ae0702eca58e0702e0a56e0702d8a54e0702d0a52e0702c4a50e0702bca4ee0702b8a4ce0702b0a48e0702a8a46e0702a4a42e07029ca3ee070298a3ce070294a38e070290a34e07028ca2ee070288a2ae070288a24e070288a1ee070288a18e07028ca12e070290a0ce070290a06e070294a00e0702989fae0702a09f4e0702a49ece0702ac9e6e0702b49dee0702c09d8e0702cc9d0e0702dc9c6e0702f09bcc2100000000713805d4e07036c9dee0703649e6e0703609ece07035c9f2e07035c9f8e07035c9fce07035ca00e07035ca02e07035ca04e070360a06e070360a06e070364a06e070368a02f0783a1d0e472381c0db57dbc1c6e070374dc4e0703788000192b8168abc5aaa816c28c5b69e16f26c5c0981702545c6e0702489c8e0702409c8e0702349cae07022c9cae0702249cae07021c9cae0702149cae07020c9cae0702049c8e0702009c6e0701f89c4e0701f49c07b16f9e85ba7916c9dc5aa761671d458e741601cc5767215b1c856472175b81c0da571c8de4e070359587237cb81c0d3559c8dfce07033d568f479c9208e07032d588f479c9212e07031d5a90481c921ce0703095c72389b81c0ba582a552a150a45227268bb81c0c562aa5527248e381c0aa551cce40e0702a95474392b81c0ab559d4e52e0702b15877397381c079299381c07b29b381c07d29d381c07f29f381c0812a1381c0822a3381c0832a5381c0842a6b81c0852a8b81c0862aa381c0872abb81c0892ad381c08a2aeb81c08c2b0381c08d2b1381c08f2b2b81c0912b3b81c0932b4b81c0952b5b81c0972b6b81c09a2b7381c09d2b8381c0a02b8b81c0a32b9b81c0a62ba381c0a92bab81c0ac2bb381c0b02bbb81c0b32bc381c0b72bc381c0bb2bcb81c0c02bcb81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨32,48,168,192,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26191 :=
  Segment.checked (readColumns 256 0x7bb81c045278b81c044274b81c09249110dba4416e9145d0e0701149dce0701189e8e07011c9f0e0701209f8e070124a00e070128a06e07012ca0ce070134a10e070138a14e070140a18e070148a1ce07014ca1ee070154a22e070160a24e070168a24e070170a26e07017ca26e070184a26e070190a26e07019ca24e0701a8a22e0701b4a20e0701c0a1ee0701cca1ae0701dca16e0701f0a10e070204a0ce070218a06e070230a02e0702489fee0702609fae0702789f6e0702909f4e0702a49f2e0702b89f0e0702cc9eee0702dc9eee0702ec9ece0702fc9eae0703089e8e0703149e6e07031c9e4e0703289e2e0703309dee0703389dae070365b2d1375b81c0da6d34cdd2e07036db6d6373381c0dd6eb64c0000000000000184a916827c5b2991702545cae0702489d2e0702409dae0702389e2e0702309eae07022c9f2e0702289f8e070228a00e070224a06e070224a0ce070228a12e07022ca18e070230a1ee070234a22e070238a28e070240a2ce070244a32e07024ca36e070254a3ae07025ca3ee070264a42e070270a46e07027ca4ae070288a4ee070294a50e0702a0a550582b81c0ab395c160ae0702bce590683381c0b3396c1a0ce0702e0e5d0783b81c0bd39741e0ef379b81c0c249741e0ef379b81c0c9497c6e370783bcde6ee773a5d2e070345e5f0f87bbdc0dd397bcc65ef1197b8865ee070364a5ee070350a5ee07033ca5ee07032ca5ee070320a5ee070310a5ce070304a5ce0702f4a5ce0702e8a5ce0702dca5ae0702d4a58e0702c8a56e0702c0a54e0702b8a52e0702b0a50e0702a8a4ee0702a0a4ce070298a4ae070290a46e07028ca42e070284a40e070280a3ce07027ca38e070278a32e070278a2ee070274a28e070274a22e070274a1ee070274a18e070278a12e070278a0ce07027ca06e07027ca00e0702809fae0702849f4e07028c9eee0702909e6e0702989e0e0702a09d8e0702a89d2e0702b49c8e0702c49c0b616ab00400001c4e0175b81c0db278b81c0d927b381c0d727db81c0d527f381c0d4281381c0d3282b81c0d2283b81c0d1285381c0d1286381c0d1287381c0d2288381c0d2288b81c0d3289381c0d5289b81c0d628a381c0d828a381c0da28a381c0dd28a380624e61883b8614f9100000060aac58ca51652845989d167a685a2971692545a69216a2405a88e16a2305a68a1692205a087167214594841632085808115da0056e7f1599f855e7d1559f45d4e0703694c7d378b81c0d7519f4deee070351427d37e381c0d1501f4e02e070339407d383381c0ca51241207d485b81c0c6521f4e1ee0703094a7c38a381c0bc531ece30e0702d54ea2512713891489eda3ae0702b95ca2512552a7c590b81c0af57a592c7d493381c0b058261307f495381c0b158a04e5ce0702c96483399b81c08529bb81c08629db81c08729fb81c0882a1b81c0892a3b81c0892a5b81c08a2a7b81c08a2a9381c08b2ab381c08c2acb81c08d2ae381c08e2af381c0902b0b81c0912b1b81c0932b3381c0952b4381c0962b5381c0982b6381c09a2b7381c09d2b8381c09f2b9381c0a12ba381c0a42bab81c0a72bb381c0ab2bbb81c0ae2bc381c0b22bcb81c0b62bd381c0ba2bdb81c0bf2bdb81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨32,48,96,144,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 26910 :=
  Segment.checked (readColumns 256 0x1e6e07010c9dce0702492443374381c0b95ca49244346e10c5b844173381c045275b81c046277381c047278b81c04827a381c04927b381c04b27bb81c04c27c381c04e27cb81c05027d381c05227d381c05427d381c05627d381c05827cb81c05b27cb81c05d27c381c06027c381c06227c381c06527c381c06827c381c06c27cb81c06f27db81c07327e381c07727f381c07b27fb81c083280381c0b95ca48e02e07032190b0380b81c0cc662dce02e0703399cbb380b81c0cf67af4e02e07033d9ebe380b81c0d06832190bf480381c0d06832190c0480381c0c127fb81c0c127f381c0c227f3d9ecef77b81c0c247f3d9ecef77b81c0c347f3bddee07030cdfaee77381c0c437ebb9dce070314dfaee77381c0c637e3b9dce070320df6e0703249f4e07032c9f0e0703349eae0703409e4e07034c9d8e07035c80000001669615fa3c5908a167a185aa8316da045c07f172381c07d274381c07c276381c07b278381c07a279b81c07927bb81c07927d381c07827eb81c078280b81c078282381c078283b81c079285381c079286b81c07a288381c07b289381c07d28ab81c07f28bb81c08028cb81c08228db81c08428eb81c08628fb81c089290b81c08b291b81c08e292b81c090293b81c093294381c096294b81c09a295b81c09d296381c0a1296c1a0ce070294e5d0783b81c0a9397c1e0ee0702b8e5f0783b81c0b3397c1e0ee0702e0e5f0783bcde6e0702f925f1b8dc1e0ef379b81c0c5597c3a1ced75381c0ce49744220f271381c0dd496bd8658f2195ba0654e070374a50e070360a4ee07034ca4ce070340a4ae070334a48e070328a44e070320a42e070318a40e07030ca3ce070308a3ae070300a36e0702f8a32e0702f4a2ee0702f0a2ce0702eca28e0702e8a22e0702e4a1ee0702e4a1ae0702e0a14e0702e0a10e0702e0a0ae0702e0a04e0702e49fee0702e89f6e0702ec9eee0702f49e4e0703009dae0703109cce0703249b4d41000000000000000000071b81c0de274b81c0da275b95cae070360dd8e673381c0d6376399cce070354dd6e874395cae0703551d6e0703549d6e0703549d6e0703549d4e0703589d4e0703589d2e07035c9d0e0703609cee0703649cce07036c9cae0703709c6e070379a8b536d2b45bca71702845c6e0702749cae0702609cee0702509d0e0702409d2e0702309d4e0702249d6e0702189d8e0702109d8e0702049dae0701fc9dae0701f49dae0701ec9dae0701e49d8e0701dc9d8e0701d89d6e0701d09d4e0701c89d2e0701c49d0e0701bc9cee0701b89cae0701b49c6e0701b09c06b16f1a85b66916b9a05a66716699858c661601945746515a9945dee07035d606537c381c0d356994dfee0703395666382b81c0ca55998e16e070319588a4519d222e0703015e8b4599d22ce0702e1668d4699d236e07030984a4522190c68590381c0a4522190c773b9a164ae0702954a69395381c0a5529a8e5ee0702994c6b39a381c0a6531b0e70e07029d4e6e39eb81c0702a0b81c0722a2b81c0742a4b81c0772a6b81c0792a8b81c07b2aab81c07d2ac381c07f2ae381c0812afb81c0832b0b81c0852b2381c0882b3381c08b2b4b81c08e2b5b81c0912b6b81c0942b7b81c0972b8381c09a2b9381c09c2ba381c09f2bab81c0a22bbb81c0a62bc381c0a92bcb81c0ac2bd381c0af2bdb81c0b22be381c0b62be381c0b92beb81c0bd2beb81c0c02beb81c0c42beb81c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨32,48,96,144,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 26473 :=
  Segment.checked (readColumns 256 0x1e6e07023d1e3d377381c08f478f4dcee07033198b85c23d1e3e56e0f85b88d468f89cae0700fc9d4e0701009dce0701049e2e0701089e6e0701109eae0701149eee07011c9f0e0701209f0e0701289f2e0701309f2e0701389f2e0701409f0e0701489f0e0701549f0e07015c9f0e0701689f0e0701709f0e07017c9f2e0701889f4e0701989f8e0701a49fae0701b49fee0701c0a02e0701d4a04e0701f0a06e0702d16888381b81c0c46229ce08e07032592b2382381c0cb65ad8e08e07033198b8381b81c0cd66ae8e06e0703399cbb381b81c0ce673158abc481381c0cf67b198cbd481381c0cf67b1d8ebe4813e5f2f178b81c0bf480be1f0f078381c0d06832190c4622fde02f078381c0c0380bc1e0e070304e02f078381c0c2380bc1e0e07030ce00f078381c0d26932d96c8643198cc477fbbddee070318dfce0703209fae0703289f4e0703309eee07033c9e6e0703489dae07035c800000001689215fa3058e871672105a88116d1fc5be7d171b81c07b273b81c07a275b81c079277b81c078279381c07727b381c07727cb81c07727eb81c077280381c077281b81c077283381c078284b81c078286381c07a287381c07b288b81c07d289b81c07f28ab81c08028bb81c08228cb81c08528db81c08728eb81c08928fb81c08c290b81c08e291b81c091292381c095292b81c098293381c09c29441208e07027ce530482381c0a3394c1208e0702a0e530482381c0ac394c1208e0702c8e530482381c0b7394c7e3f168b41208f279381c0bd694c5a2d04823c9e4e0703156510d86bc9d2e07033924ef871381c0dc3933e864af71923b8644e2190b81c0db290381c0d728fb81c0d428eb81c0d128e381c0ce28db81c0cc28d381c0ca28c381c0c828bb81c0c628ab81c0c5289b81c0c4288b81c0c3288381c0c2286b81c0c1285b81c0c0284b81c0c0283381c0c0282381c0c0280b81c0c027f381c0c127db81c0c227bb81c0c3279b81c0c5277381c0c8273b81c0cd20000000000000000000000071b81c0de275381c0d9276399cce07035cddae673381c0d637739dcee070354ddae673381c0d4376381c0d4276381c0d4275b81c0d4275b81c0d5275b81c0d5275381c0d6274b81c0d7274381c0d9273b81c0da272b81c0dc682d4dc6e070375aead36da9c5bca11702705c6e0702609c8e0702509cae0702409cee0702309d0e0702209d0e0702149d2e0702089d4e0702009d4e0701f89d4e0701f09d4e0701e89d4e0701e09d2e0701d89d2e0701d09d0e0701cc9cee0701c49cce0701c09cae0701b89c8e0701b49c4e0701b09c06b16f9a85b86916c9a05ac6716919859a661639945826415e19056c641581905e0e07035d566537cb81c0d253194e00e0703394866383381c0ca5119ce18e0703194267389381c0c2509a0e30e0702f54887439a523ae0702dd4c88441a5244e07030d86b45a2b55aa954a954a88441aa24ee0702994c6b396381c0a653225127a3d1cce66b698b81c0a7539b4e6ce07029d4e6e39db81c0a8541c0e7ee0702a552723a2381c0ab559d4e90e0702b158783a6381c07b2a8381c07e2aa381c0802ac381c0822ae381c0832afb81c0852b1381c0872b2b81c0892b4381c08c2b5381c08e2b6381c0912b7b81c0942b8b81c0962b9b81c0992bab81c09c2bbb81c09f2bc381c0a12bd381c0a42bdb81c0a72beb81c0aa2bf381c0ad2bfb81c0b02c0381c0b32c0b81c0b62c0b81c0ba2c1381c0bd2c1381c0c12c1b81c0c52c1b81c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨32,40,96,144,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 27979 :=
  Segment.checked (readColumns 256 0x1e8e0702311837377b81c08c460dcdd0e0702d96c8c460e11ba38172381c039275381c039277381c03a278b81c03b27a381c03c27b381c03e27c381c03f27cb81c04127d381c04227d381c04427db81c04627db81c04827db81c04a27db81c04c27db81c04e27db81c05127db81c05427e381c05627eb81c05927f381c05c280381c05f281381c063282381c066283381c06a283b81c06e284b81c074284b81c07c284b81c089284b81c0c060280e12e0703158aaa384b81c0c8642bce10e07032592b2384381c0ca652d0e10fe7f3d1e8e07032d96b5584bf9fcf47a381c0cc662dd612f47a381c0cc662e1212f47a381c0cd66b0d86b9584bd1e8e0703359ac4622e9612f47a381c0ce673158abc584bd1e8e07033d9ec6632f5610f47a381c0cf67b1d8ebe583bcde6e070341a0c86430160ce070345a2c964b0520ae070349a4cb65b0d206e07034da6cc66315202e070351a8ce6731d1fce070355aad0683291f4e07035daed2693351ece070361b0d46a3411dee07036db6d86c3550000001529515b22c57e8616320459a7e1699f05b07916e9dc5c076172b81c075274b81c074276b81c073278381c07227a381c07227bb81c07227d381c07227f381c072280b81c072282381c073283b81c073285381c074286381c076287b81c077288b81c07928a381c07b28b381c07d28c381c07f28d381c08128e381c08328f381c08628fb81c089290b81c08c291381c08f292381c092292b81c095293381c099293c0e06e070274e4f0381b81c0a1393c0e06e070298e4f0381b81c0aa393c7a3d158ac0e06e0702c164f158ac0e06e0702d524f158ac0e06e0702f124d0381bc5e2e07030d24af874b81c0cd392be1c4e070370e48f4191ba8642e1190381c0dc28fb81c0d928f381c0d628e381c0d328db81c0d128d381c0cf28c381c0cd28b381c0cb28ab81c0ca289b81c0c9288b81c0c8287b81c0c7286381c0c6285381c0c6283b81c0c6282381c0c6280b81c0c627f381c0c727db81c0c827bb81c0c9279381c0cb276b81c0ce273381c0d320000000000000000000000000075b81c0d9278381c0d62793a5d2e070350de8ea75381c0d337aba9d4e070348de8ea75381c0d1379ba5d2e070344de0ec763a1d0e0703451dce0703489dce0703489dae07034c9d8e0703509d8e070359accc662dd1d4e070369b4d76bb51a8c8642bd9d2e070369b4d369b158aa9573b81c0dd6eb65b2d168b0984a3672b81c09e271381c09a272381c096273381c092273b81c08e274381c08b274b81c087275381c084275b81c080275b81c07e276381c07b276381c079276381c077275b81c075275b81c073275b81c072275381c070274b81c06e274381c06d273b81c06b273381c06a272b81c069271b81c067271381c0662701945bc6516e1905b26316b1885a4621671845926116198457a6015b1805dee07035d5e6137cb81c0d154988e02e0703354a62384381c0c95098ce1ce0703153e6438a381c0c14e994e34e0702f5386638fb81c0b94e19ce4ae0702d13c83419a1254e0702b54686431a525ee0702954a88441a9268e0702994c89449e8f46b59cb81c0a7539b4e7ce07029d4e6e3a1381c0a8541c0e8ee0702a552723a5b81c0ab559d4ea0e0702b158783aa381c07b2ac381c07e2ae381c0802afb81c0822b1b81c0832b3381c0862b4b81c0872b6381c08a2b7381c08c2b8b81c08f2b9b81c0912bb381c0932bc381c0962bd381c0982be381c09b2beb81c09e2bfb81c0a02c0b81c0a32c1381c0a62c1b81c0a92c2381c0ac2c2b81c0af2c3381c0b22c3b81c0b52c4381c0b92c4381c0bc2c4381c0c02c4b81c0c42c4b81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨40,48,96,144,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 27989 :=
  Segment.checked (readColumns 256 0x7c381c037279b81c08c460dcddce0702d96c8c460dd1cee07032d96b65b231183756e0e05cce0700e09d6e0700e49dee0700e89e4e0700ec9eae0700f09eee0700f49f2e0700fc9f4e0701009f6e0701089f6e07010c9f8e0701149f8e07011c9f8e0701249f8e07012c9f8e0701389f8e0701409f8e07014c9f8e0701549fae0701609fce07016ca00e070178a04e070188a08e070194a0ce0701a4a0ee0701b4a10e0701cca12e0701e8a12e070214a12e070258a12e07030d86a5384381c0c6632b0e10e07032190af38440e06fe7f3d1e8e07032592b26843f9fcf47a381c0ca652d1610fe7f3d1e8e07032d96b65843d1e8e07033198b84843d1e8e0703359ab94843d1e8e0703359aba4843d1e8e0703399cc562aed60ef379b81c0cf67b198cbd583bcde6e07033d9ec763af960cf379b81c0d06832190c0582bc9e4e070345a2c964b05608e070349a4cb65b0d204e07034da6cc66315200e070351a8ce6731d1fae070355aad0683291f2e07035daed2693351eae070365b2d56ab451dce07036db6d63000000057a505748b161a18594831682005aa7d16d1ec5be79171b81c078273b81c077275b81c076277b81c075279381c07427b381c07427cb81c07427e381c074280381c074281b81c075283381c075284b81c077285b81c078287381c079288381c07b289b81c07d28ab81c07f28bb81c08128cb81c08328db81c08528eb81c08828fb81c08a290381c08d291381c090291b81c094292381c097292b81c09b29340e06e07027ce4f0381b81c0a3393c0e06e07029ce4f0381b81c0ac393c7a3d158ac0e06e0702c564d148a40e06e0702dd24d148a40e06e0702f924d0381bc5e2e07031524cf774381c0cf392bd8648f1191b98644e0190b81c0da290381c0d728f381c0d428eb81c0d128e381c0cf28d381c0cd28cb81c0cb28bb81c0c928b381c0c828a381c0c6289381c0c5288381c0c4286b81c0c4285b81c0c3284381c0c3283381c0c3281b81c0c3280381c0c327e381c0c427cb81c0c527ab81c0c7278381c0c9275b81c0cc271b81c0d2200000000000000000000000072381c0de276b81c0d8278b81c0d527a381c0d327b3add6e070348deeeb75b81c0d137bbadd6e070344deceb75b81c0d137a3a9d4e070344de0ec763a1d0e0703451dce0703489dce0703489dae07034c9d8e07035592bc375b81c0d669ac4dd2e070369b2d76bb4da6c562aa99d0e070365b2d168b0984a4573381c0dc6e361b0d068301809f671b81c09a271381c096272381c092272b81c08e273381c08a274381c087274381c083274b81c080275381c07d275381c07b275381c079275381c077275381c075275381c073274b81c071274b81c06f274381c06e273b81c06c273381c06b272b81c06a272381c068271b81c0672701985be6516e9905b66316c18c5aa6216898459a611641845846015e18056a60178b81c0d657184df6e0703455061381381c0cc52188e12e0703214263387b81c0c44f190e2ae070301386538d381c0bc4e198e3ee0702e13867392b81c0b34fa110868495381c0ac51a190c69497b81c0a552a2110793c9a9668e0702994c89449e8f46b59cb81c0a6531b0e7ce07029d4e6e3a1381c0a8541bce8ee0702a552723a5b81c0aa551d0ea0e0702b158783aa381c07a2ac381c07d2ae381c07f2afb81c0812b1b81c0832b3381c0842b4b81c0862b6381c0892b7b81c08b2b8b81c08d2ba381c0902bb381c0922bc381c0952bd381c0972be381c09a2bf381c09d2bfb81c0a02c0b81c0a22c1381c0a52c2381c0a82c2b81c0ab2c3381c0ae2c3b81c0b22c3b81c0b52c4381c0b82c4b81c0bc2c4b81c0c02c4b81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨32,40,96,144,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 27516 :=
  Segment.checked (readColumns 256 0x7a381c089448c8ddce0702251232374381c0cb65ad56a89448c95ba33172381c033275381c034277381c035278b81c03627a381c03727b381c03827bb81c03a27c381c03b27cb81c03d27cb81c03e27d381c04027d381c04227d381c04427d381c04727d381c04927db81c04b27e381c04e27eb81c05127fb81c053280b81c056281b81c05a282b81c05d283b81c060284381c064285381c068285b81c06e286381c076286381c080286381c0ba5d250e190984c1a0d0180bd9ece07030984a378641a0d0180bd9ece0703158aa968640602f67b381c0c6632b16190180bd9ece07032190af58640602f67b381c0c964ac561af67b381c0ca652cd21af67b381c0ca652d121af67b381c0cb65ad521af67b381c0cc662dd21af67b381c0cc662e1218f67b381c0cd66b1188ba5863d9ece0703399cc562aed616f57ab81c0cf67b198cbd585381c0cf67b1d8ebe484381c0d06832190c0483381c0d168b2994c2481b81c0d369b3198c5480381c0d46a3399cc847e381c0d66b32cdeee070361b0cf378381c0da6d350c0000001588f15ba1c57e821631f859a7b1691e45ae7716e1d45c074172b81c073274381c072276381c071278381c070279b81c07027bb81c07027d381c07027eb81c071280381c071281b81c072283381c073284b81c074285b81c076287381c077288381c079289381c07b28ab81c07d28bb81c07f28c381c08228d381c08428e381c08728f381c08a28fb81c08d290381c090290b81c09429140602e07025ce470180b81c09b391c0602e070280e450180b81c0a439140602e0702a4e43188c442210080381c0af590c42210080381c0b4490442210080381c0bb48fc2a14f678b81c0c348f3f9d2e070330e3cfc71381c0db38ebe0636f018d398632e018c381c0dd28b381c0da28ab81c0d7289b81c0d5289381c0d3288381c0d2287381c0d1286381c0d0285381c0cf284381c0cf282b81c0ce281381c0ce27fb81c0cf27db81c0d027c381c0d1279b81c0d3276b81c0d62000000000000000000000000000000076381c0d8278b81c0d527a3a9d4e07034cdeceb75b81c0d237bbadd6e070344df0ec76381c0d86c351a8d2693419eeeb75b81c0d037a3a9d4e070340de2ec763a1d0e070361b0d46a349a4d0777b81c0d1277381c0d86c351a8d0476b81c0d66b33198b8476381c0da6d35daed46a32190af675b81c0da6d34da6c562aa55d2e070365b2d168b0984a3573b81c0dc6e361b0d0682fd7e9e672b81c09a271381c096272381c091272b81c08e273381c08a273b81c087274381c083274b81c080274b81c07d274b81c07a275381c078274b81c076274b81c074274b81c072274381c070274381c06f273b81c06d273381c06b272b81c06a272381c069271b81c0672701985c06516f1905b86316d18c5ae6216a1845a2611671805926016218057c6015c98056460178381c0d755984df4e0703454a61381381c0cc4f988e12e0703213663388381c0c44c194e2ce0703012a6638db81c0bd4919ce42e0702e52269393381c0b5481a8e58e0702c5206c398b81c0ac489b4e6ce0702a12682411c1276e0702892883419c9280e0702712884421f0f8745a2b81c0ac5624924774a4b81c0ad56a512887439e969ce0702c562823a9381c0882abb81c0892adb81c08a2afb81c08a2b1b81c08a2b3381c08b2b4b81c08c2b6b81c08d2b8381c08f2b9381c0912bab81c0922bbb81c0942bd381c0972be381c0992bf381c09b2c0381c09d2c1381c0a02c1b81c0a22c2b81c0a52c3b81c0a72c4381c0aa2c4b81c0ad2c5381c0b02c5b81c0b32c6381c0b62c6b81c0b92c6b81c0bd2c6b81c0c02c7381c0c42c7381c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨40,48,96,144,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 27562 :=
  Segment.checked (readColumns 256 0x1f0e0702251232379b81c089448c8ddce0702d56a89448c91cee070359accb65ad56a89448c99b887438c89cae0700cc9d6e0700d09dee0700d09e4e0700d49e8e0700dc9ece0700e09f0e0700e49f2e0700ec9f4e0700f09f4e0700f89f6e0701009f6e0701089f6e0701109f6e0701189f6e0701209f6e07012c9f8e0701349fae0701409fce07014ca00e070158a04e070164a08e070170a0ce070180a10e07018ca14e07019ca16e0701b4a16e0701d0a16e0701f4a16e07022ca16e0702f97c9c385b81c0c361a94e170582c0200f57ab81c0c562aa9a1700803d5eae07031d8ead585c0200f57ab81c0c8642c1618f67b381c0c964ac9218f67b381c0ca652cd218f67b381c0cb65ad5218f67b381c0cc662dd218f67b381c0cc662e1216f57ab81c0cd66ae9216f57ab81c0ce672ed214f57ab81c0cf67b198cbd584bd1e8e070341a0c8642fd60ee070341a0c0382b81c0d26932d96c3481b81c0d369b14dfee070351a8c837db81c0d66b32cdece070361b0cf377381c0db6db54c00000001628f15da20586831652005a07d16a9ec5b47916f9dc5c6e0701d89cee0701d49d6e0701d09dce0701cc9e4e0701cc9eae0701cc9f2e0701cc9f8e0701cc9fee0701cca04e0701d0a0ae0701d4a10e0701d8a14e0701e0a1ae0701e4a1ee0701eca22e0701f4a28e0701fca2ce070204a30e07020ca32e070218a36e070224a3ae070230a3ce07023ca3ee070248a42e070254a450180b81c09939140602e070274e450180b81c0a139140602e070298e451d8ec66331188c0602e0702ada43188c442210080381c0b0590442210080381c0b6490442210080381c0bd49042a14f578381c0c548fbf1d0e07033ce3efa18ebd4638eb18db8c634e070378a32e070368a2ee070360a2ce070354a2ae07034ca26e070344a22e070340a1ee070338a1ae070334a16e070330a12e070330a0ee07032ca08e07032ca02e07032c9fce0703309f4e0703349ece0703389e4e0703409d8e07034c9c4e07036c80000000000000000000000000001c8e0703749dce07035c9e6e0703509ece070365b2d66b351a8d257c3b1d8e070344df4ed76b81c0d037dbb5dae070340df6ed76b81c0d037d3b5dae070340deceb75b81c0d03783b1d8e874381c0d1477b81c0d96cb55aad369b455dce070365b2d66b351a8d2642f59dae070355aac964ac51d8e070369b4d76bb4da6c562aa99d4e070365b2d168b0984a4574381c0dc6e369b4d86c341a0c06027ddcce070371b8d86c33d9ebd5ea699c6e0702549c4e0702449c6e0702349cae0702289cce0702189cee07020c9cee0701fc9d0e0701f09d0e0701e89d0e0701e09d0e0701d89d0e0701d09d0e0701c89cee0701c09cee0701b89cce0701b09cae0701ac9c8e0701a89c6e0701a09c4e07019c9c06616f9945ba6416d98c5b26216b1845a66116818059a601641805865f15e97c5705f15897c5e4e070355526037e381c0d051984e06e07032d3c62385381c0c74d18ce20e07030d2e6438b381c0c04a194e38e0702f12467390b81c0b8481a0e4ee0702d1206a396381c0b0481ace62e0702ad2680401b526ce07029d2882411bd276e0702852a83419e8f4715a0381c0aa552753a964b23d1e736a2b81c0ab55a4120754a4b81c0ad56a4d2686431e569ce0702c1607f3a9381c0852abb81c0872adb81c0882afb81c0892b1b81c0892b3381c0892b5381c08a2b6b81c08c2b8381c08d2b9b81c08f2bab81c0912bc381c0932bd381c0952be381c0982bf381c09a2c0381c09c2c1381c09f2c2381c0a12c2b81c0a42c3b81c0a72c4381c0a92c4b81c0ac2c5381c0af2c5b81c0b22c6381c0b52c6b81c0b92c6b81c0bc2c7381c0c02c7381c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨32,48,144,168,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 28474 :=
  Segment.checked (readColumns 256 0x1ece0700f09e0e0702391c3c374b81c0b75ba391c3c46e8f05ba3d173b81c03d276b81c03e279381c03f27bb81c04027d381c04127eb81c042280381c044281381c045282381c047283381c048284381c04a284b81c04c285381c04e285381c050285b81c052285b81c055285b81c057285381c05a285381c05c284b81c05f284381c062283b81c065283381c068282b81c06c282b81c070282381c075281b81c07a281b81c07f281381c086281b81c08c281b81c093281381c09b281381c0a2281381c0a8280b81c0ad280381c0b1280381c0b527fb81c0b827f3f1f8fa7d3d9ecef77b81c0bb67ebe5f2f57abb9dce07033d9ebd67e3d5eaee77381c0d0683015f6f47a3b5dae070345a2c257d3b5dae070349a4c447cbb1d8e070351a8c747c3b1d8e070355aac947b3add6e070359accc479ba5d2e070361b0cf4783a1d0e070365b2d2476381c0d7200000000005ca68588931662385a68a16ca1c5be85171b81c083273b81c081275b81c080277b81c07f279b81c07e27bb81c07e27d381c07d27eb81c07d280b81c07d282381c07d283b81c07e285381c07f286b81c080287b81c082289381c08328a381c08528bb81c08628cb81c08828db81c08a28eb81c08d28fb81c08f290b81c092291b81c094292381c098293381c09b293b81c09e294b81c0a22954160ae070298e570582b81c0aa39641a0ce0702b8e590683381c0b3396c1a0ce0702e4e5b2391c663306833cde6e0702fda5b198cc1a0cf379b81c0c6596c361aee75381c0ce496c3e1ef271381c0dd4973d865af2196b9865ae070370a58e070358a58e070348a58e070338a56e070328a56e07031ca54e070310a52e070304a50e0702f8a4ee0702f0a4ce0702e8a4ae0702e0a48e0702d8a46e0702d0a42e0702c8a40e0702c0a3ce0702bca3ae0702b4a36e0702b0a32e0702aca2ee0702a8a2ae0702a4a26e0702a0a22e0702a0a1ce0702a0a18e0702a0a12e0702a0a0ce0702a4a06e0702a4a00e0702a89f8e0702ac9f2e0702b49ece0702b89e4e0702c09dce0702c89d4e0702d49cce0702e09c0bc16db0840000000001c6e0703789dae0703649e6e07035c9f0e0703549f8e070350a00e070350a06e07034ca0ce07034ca10e070350a14e070350a18e070354a1ce070358a1ee07035ca20e070360a22f87c3b1d8e673381c0da588ba1c8e07036ce22ed71b81c0dd3883cc61cf91642b859ca81692885aa9e16ba685b29616da485ba8f16f2345be8a1702205c0861702105c4e0702089c4e0702009c4e0701f89c4e0701f09c07a1701e45c07716f9d85ba7416e1cc5b47216b9c45aa701689bc59a6e1639b45846c15e9ac56e6b1591ac5dee07035d5a6b37bb81c0d3551acdfce07033d4e6b382381c0cb531ace14e07031d4c6c388381c0c353a29146c48ab81c0be5522d166c48d381c0b7572391c6d48fb81c0c46229d4e8a451f0f86d692381c0a753a29147c3e1b5652e07029d4e6e397381c0a8541bce64e0702a1507039bb81c0a9549c4e76e0702a954733a0381c0752a2381c0782a4381c07a2a6381c07c2a8381c07d2aa381c07f2abb81c0812adb81c0822af381c0832b1381c0852b2381c0872b3b81c0892b5381c08b2b6381c08d2b7b81c08f2b8b81c0912b9b81c0932bab81c0962bbb81c0982bcb81c09b2bd381c09e2be381c0a22beb81c0a52bf381c0a82bfb81c0ac2c0381c0af2c0b81c0b32c1381c0b72c1b81c0bb2c1b81c0c02c1b81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨32,48,168,192,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 27858 :=
  Segment.checked (readColumns 256 0x1eee0700e89e2e0702351a3a374b81c0b75ba351a3a46e8e85ba3a173b81c03b277381c03b27a381c03c27c381c03d27e381c03e280381c03f281b81c040282b81c042284381c043285381c045286381c047287381c048287b81c04a288381c04c288b81c04f289381c051289381c053289381c056289381c058289381c05b288b81c05e288b81c061288381c064287b81c067286b81c06a286381c06f285381c073284b81c078283b81c07d283381c083282b81c088282381c08e281b81c094281b81c09a281381c09f281381c0a5280b81c0a9280381c0ae27fb81c0b227eb81c0b527e381c0b927d381c0bc27cb81c0bf27bb81c0c227ab81c0c5279bb9dce974b81c0d46a3215e2e874381c0d66b3311dce773b81c0d86c3411d4e572b81c0db6db55000000000000016aa616226859a9416a2405b48d1702285c8e0702209d2e07021c9dae0702189e2e0702149e8e0702109f0e07020c9f6e07020c9fee07020ca04e070210a0ae070214a10e070218a16e07021ca1ae070224a20e070228a24e070230a28e070238a2ee070240a32e070248a36e070250a3ae07025ca3ee070268a42e070274a44e070280a490281381c0a4392c0a04e07029ce4d0381b81c0ac393c0e06e0702c0e510482381c0b539441208e0702e8e5104823c9e4e070301251168b41208f279381c0c6594c3218ef74b81c0cf494c3a1cf471381c0dd4953dc654f31953a0654e070374a54e07035ca54e070348a54e070338a54e07032ca54e07031ca52e070310a52e070304a52e0702f8a52e0702eca50e0702e0a4ee0702d8a4ce0702d0a4ae0702c8a48e0702c0a46e0702b8a44e0702b0a40e0702a8a3ee0702a4a3ae07029ca38e070298a34e070294a30e070290a2ce07028ca26e070288a22e070288a1ce070288a18e070288a12e070288a0ce07028ca06e07028ca00e0702909fae0702949f4e0702989eee07029c9e6e0702a09e0e0702a89d8e0702b09d2e0702b89cae0702c49c0b416d2e459cc4100000071b81c0de277381c0d927ab81c0d727db81c0d5280381c0d4282381c0d3284381c0d2285b81c0d1287381c0d1288b81c0d128a381c0d228b381c0d228c381c0d328d381c0d428e381c0d628f381c0d728fb81c0d9290381c0db290b81c0dd290b80642e51903a863eef18ebd8632ff15f29c584a2162a7858e9b16525c59894166a4859c8f1682345a08b168a245a2871692145a283168a045a0801679f859c7d1661ec5947a1639e45867715f9d85767515b9d0564741561d05dce07035d4e7437b381c0d3519d0df8e07033d4075381381c0cc4f1d4e10e0703253875386b81c0c54e1d8e24e0703053a7638bb81c0bd5022d167648e381c0b8522351a76490b81c0b15423d1e82411d564ce0702ad5675395381c0ab559d8e5ee0702ad5676399b81c0ac561e0e70e0702b55a93499e5278e0702b95c7c3a0b81c07e2a2b81c0802a4b81c0822a7381c0832a9381c0842aab81c0852acb81c0862aeb81c0872b0381c0882b1b81c08a2b3381c08c2b4b81c08d2b5b81c08f2b7381c0912b8381c0932b9381c0952bab81c0972bbb81c0992bcb81c09b2bdb81c09e2be381c0a02bf381c0a32bfb81c0a62c0381c0aa2c1381c0ae2c1b81c0b12c1b81c0b52c2381c0ba2c2b81c0be2c2b81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨32,40,144,192,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 27250 :=
  Segment.checked (readColumns 256 0x7bb81c037278b81c037274b81c0b65b231183746f0dc5cce0700e09d8e0700e09e4e0700e49ece0700e89f2e0700ec9fae0700f09fee0700f4a04e0700f8a08e070100a0ce070104a0ee07010ca10e070114a12e07011ca14e070124a14e07012ca14e070134a14e07013ca14e070148a14e070150a12e07015ca12e070168a10e070174a10e070180a10e07018ca0ee07019ca0ee0701aca0ee0701c0a0ee0701d8a10e0701f0a10e07020ca10e070228a0ee070248a0ee070268a0ce070284a0ce070298a0ae0702aca08e0702bca06e0702c8a04e0702d4a00e0702e09fee0703399cbb37f3e9f4f67b3bddee07033d9ebd67ebd5eaee77381c0d0682fd5f6f47a3b5dae070345a2c257d3b5dae070349a4c447c3b1d8e07034da6c647b3add6e070355aac947a3a9d4e070359accc478ba1d0e070361b0d0476399cce07036db6d540000000000005c27058693165a385a48b16c2205ba85171381c083273381c082275381c081277381c080279381c07f27ab81c07f27cb81c07e27e381c07e280381c07f281b81c080283381c081284381c083285b81c084287381c086288381c087289b81c08928ab81c08b28bb81c08d28cb81c09028db81c09228eb81c09528f381c098290381c09b29140602e07027ce470180b81c0a239240a04e070298e490281381c0aa392c0a04e0702bce490281381c0b3392c72391389c0a04e0702e564b1389c0a04e0702fd24b1389c0a04f178b81c0c65934361af474b81c0ce493bd9c4e070370e4ef1193b9864ee070378a4ee070364a4ee070354a4ee070344a4ee070338a4ee070328a4ee07031ca4ce070314a4ae070308a48e070300a46e0702f8a44e0702f0a40e0702e8a3ee0702e0a3ce0702dca38e0702d4a34e0702d0a32e0702cca2ee0702c8a2ae0702c4a26e0702c0a22e0702bca1ee0702bca18e0702b8a14e0702b8a0ee0702b8a08e0702b8a02e0702bc9fce0702c09f6e0702c49f0e0702c89e8e0702cc9e2e0702d49dae0702dc9d4e0702e49cce0702f09c0bf16db104000000000001dae0703649e6e0703589f0e0703509f8e070348a00e070344a06e070344a0ce070340a12e070340a16e070344a1ae070344a1ee070348a22e07034ca24e070350a26e070358a28fa7d3b5dae673381c0d858ab9dcae070368e2aec71b81c0dc38abc4628f6188bf440184a71632845929b165a5c5989516724859e8f1682345a28b1692245a686169a105a68216a2045a87f1699f45a67c1691e85a2791681e059e761669d4594741641cc588721601c85787115c1c056270176b81c0d8551c4dece07034d487237eb81c0cf4f9c8e06e07032d3473384381c0c74b9d0e1ce0703112a75389b81c0c14a1d8e30e0702f5267738eb81c0b94a9dce44e0702d53288441dd24ce0702c13a8a452050277595b81c0aa501dce60e0702b1589f4fa49247759ab81c0ac56249247849cb81c0ac56249247849f381c0ad56a51287a4a1b81c0ae571f0e8ee0702c1607f3a6381c0812a8381c0822aab81c0832acb81c0842ae381c0852b0381c0862b2381c0872b3b81c0882b5381c08a2b6b81c08c2b8381c08d2b9381c08f2bab81c0902bbb81c0922bcb81c0942bdb81c0962beb81c0982bfb81c09b2c0381c09e2c1381c0a12c1b81c0a52c2381c0a82c2b81c0ab2c3381c0af2c3b81c0b32c4381c0b72c4381c0bb2c4b81c0bf2c4b81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨40,48,144,192,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 27253 :=
  Segment.checked (readColumns 256 0x7db81c03727b381c037278381c08b458d8dd0e07032d96b65b231183756e8dc5cee0700dc9dae0700e09e4e0700e09eee0700e49f4e0700e89fae0700eca00e0700f4a04e0700f8a0ae0700fca0ce070104a10e07010ca12e070110a14e070118a16e070120a16e070128a16e070134a16e07013ca16e070144a16e070150a14e07015ca14e070168a12e070170a12e07017ca10e07018ca10e070198a10e0701aca0ee0701c0a0ee0701d4a0ee0701eca10e070208a10e070224a0ee070240a0ee07025ca0ce070278a0ce070290a0ae0702a4a08e0702b4a06e0702c4a02e0702d0a00e0702dc9fee0702e89fae0703399cbc37e3d5eaee77381c0d0682fd5f6f47a3b5dae070345a2c157cbc9e4ec76381c0d2693115f0ec76381c0d369b191eceb75b81c0d56ab251e6e974b81c0d76bb351e0e874381c0d86c3411d6e572b81c0db6db5900000000000001769c16325459c9016a2305b48916fa1c5c8e0702149d0e0702109d8e07020c9e0e0702089e8e0702049eee0702049f6e0702049fce070204a02e070208a08e070210a0ee070214a14e070218a18e070220a1ee070224a22e07022ca26e070234a2ce07023ca30e070248a34e070250a38e07025ca3ae070268a3ee070274a40e070280a450180b81c0a4391c0602e0702a0e470180b81c0ac39240a04e0702c0e490281381c0b539246e371389c0a04e0702e96491389c0a04e0703012491389c0a04f178b81c0c7592c3218f374381c0d04933d464cef193b8c64ee070370a4ee07035ca4ee07034ca4ee070340a4ce070330a4ce070324a4ce070318a4ce07030ca4ae070304a48e0702f8a46e0702f0a44e0702e8a40e0702e0a3ee0702dca3ce0702d4a38e0702d0a34e0702c8a32e0702c4a2ee0702c0a2ae0702bca26e0702b8a22e0702b4a1ee0702b4a18e0702b0a14e0702b0a0ee0702b0a08e0702b0a02e0702b49fce0702b49f6e0702b89f0e0702bc9eae0702c49e4e0702c89dce0702d09d6e0702d89cee0702e09c6e0702ec9bcbf16bb1440000000001c8e0703789dce0703609eae0703549f4e07034c9fce070348a04e070344a0ae070340a10e070340a16e070340a1ae070340a20e070344a24e070344a26e070348a2ae070350a2ce070354a30e07035ca32fc7e3b9dce773b8dc6e070365a32e772381c0db38d3b1c4e070378e34f018cbd462efb189c0c578aa16128858c9c16426059295165a4c5989016723459e8b1682245a087168a145a283168a045a27f1689f85a27c1681ec59e791671e059a771659d8592751631d05867315f9c85767115b1c055e71177b81c0d7541c4deee070349447237f381c0ce4e9cce06e0703293274384b81c0c74b1d4e1ce0703112876389b81c0c0491dce30e0702f5247738e381c0b94a1e0e42e0702d53088441e124ce0702c1388a452050277595b81c0aa4f9dce60e0702b1589f4fa49247759a381c0ac56249247849cb81c0ad56a4d267949f381c0ad56a51287a4a1b81c0af579f4e8ee0702c1607f3a6381c0812a8381c0822aa381c0832ac381c0842ae381c0852b0381c0862b2381c0872b3b81c0892b5381c08a2b6b81c08c2b7b81c08e2b9381c08f2bab81c0912bbb81c0922bcb81c0942bdb81c0962beb81c0982bfb81c09b2c0b81c09e2c1381c0a12c1b81c0a42c2b81c0a82c3381c0ab2c3b81c0af2c3b81c0b32c4381c0b72c4b81c0bb2c4b81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨32,40,144,192,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 26507 :=
  Segment.checked (readColumns 256 0x1eee0700c89e2e0702251232374b81c0b55aa25123246f0c85cae0700c89d8e0700cc9e2e0700d09ece0700d09f2e0700d49f8e0700dc9fee0700e0a02e0700e4a06e0700e8a0ae0700f0a0ce0700f8a0ee070100a10e070104a10e07010ca10e070118a12e070120a12e070128a10e070134a10e07013ca10e070148a10e070154a10e070160a10e07016ca10e070178a10e070188a12e070198a12e0701aca14e0701c4a14e0701dca14e0701f8a14e070218a14e070234a14e070254a12e070270a10e070288a0ee07029ca0ce0702aca0ae0702b8a08e0702c4a06fe7f3e9f4f178b81c0b45813e5f2f178b81c0cc662dd602f87c3c1e0e0703359ab957fbddeeef77b81c0ce672f15fcef77b81c0cf67af91faee77381c0d168b051f6ed76b81c0d2693111f2ec76381c0d46a31d1eceb75b81c0d56ab291e6e974b81c0d76bb391dae673381c0da6d351000000000000156a215e25058a8e1662285a68716c2105bc82171381c080273381c07f275381c07e277381c07d279381c07d27ab81c07d27cb81c07d27e381c07d27fb81c07e281381c07f282b81c080284381c082285381c083286b81c085287b81c087288b81c08928a381c08b28b381c08e28c381c09028cb81c09328db81c09628e381c09928ebf9fce070274e3cff7fb81c0a138fbfdfee070290e3eff7fb81c0a938fbfdfee0702b4e3cff7fb81c0b238f45a2d0e873fdfee0702e163d0e873fdfee0702f923d0e873fdfef77bbbddee070315a3efc74b81c0cd3903e9c4e070370e42f5190bac642e1190b81c0dc290b81c0d8290b81c0d4290b81c0d1290381c0ce290381c0cb290381c0c828fb81c0c628eb81c0c428e381c0c228db81c0c028d381c0bf28c381c0bd28bb81c0bc28ab81c0bb289b81c0ba288b81c0b9287b81c0b8286b81c0b7285b81c0b6284b81c0b6283b81c0b6282381c0b5280b81c0b627f381c0b627db81c0b727c381c0b827ab81c0b9278b81c0bb276b81c0bd274b81c0bf272381c0c326fb1c40000000000000001dae0703609e8e0703549f2e07034c9fce070348a04e070344a0ae070340a12e070340a16e070340a1ce070340a22e070340a26e070344a2ae070348a2ee070350a30e070354a32fc7e3b9dce773b81c0d758dbf5faee7739dcee572b8dc6e070365e36ea72381c0dc38e3b8638f218dbd8634fc5e2b4a2d0561a9098c9e164a645969516624859a8f16723459e8b167a245a0871682145a283168a045a27f1681f85a07c1679ec59e791671e059a771659d8594751641d058a731611c857e7115d9c456e701599c055870177381c0d7521c4deee0703493a7237f381c0ce4b9d0e08e0703292476385381c0c6469e0e1ee07030d0e7c38a381c0c028cb81c0bd28f381c0b9292381c0b6294381c0b2296b81c0af299381c0ab29bb81c0a729e381c0a22a0b81c09d2a3381c0982a5381c0932a7b81c0902a9b81c08e2ac381c08d2ae381c08c2b0381c08c2b2381c08c2b3b81c08c2b5b81c08d2b7381c08e2b8b81c08f2ba381c0902bb381c0922bcb81c0932bdb81c0942bf381c0962c0381c0982c1381c09a2c1b81c09c2c2b81c09f2c3381c0a22c4381c0a52c4b81c0a92c5381c0ac2c5b81c0b02c6381c0b32c6b81c0b72c6b81c0bb2c7381c0bf2c7381c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨40,48,144,192,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 26516 :=
  Segment.checked (readColumns 256 0x1f6e0700c89ece0702251232378381c089448c4dd0e07032d96b55aa25123256e8c85cee0700c89dae0700cc9e4e0700cc9ece0700d09f4e0700d49fae0700d8a00e0700dca04e0700e4a08e0700e8a0ae0700f0a0ee0700f4a10e0700fca12e070104a12e07010ca12e070114a14e07011ca14e070128a12e070130a12e07013ca12e070148a12e070154a10e07015ca10e07016ca10e070178a12e070184a12e070198a12e0701aca14e0701c0a14e0701d8a14e0701f4a14e070210a14e07022ca12e07024ca12e070264a10e07027ca0ee070294a0ce0702a4a0ae0702b4a08e0702c0a04e0702cca02e0702d8a00f87c3c1e0e0703359ab957fbddeeef77b81c0ce672ed5fcef77b81c0cf67af91f8ee77381c0d168b051f4ed76b81c0d2693111f0ec76381c0d46a31d1eaea75381c0d56ab291e2e874381c0d86c33d1d8e673381c0db6db550000000000000162a015fa545908f167a2c5aa8816da185c084172381c082274381c081276381c080278381c08027a381c07f27bb81c07f27d381c08027f381c081280b81c082281b81c083283381c084284b81c086285b81c087287381c089288381c08b289381c08d28a381c09028b381c09228c381c09528d381c09828db81c09b28e3f9fce07027ce3afe7f381c0a238f3fdfee070298e3cff7fb81c0aa38f3fdfee0702bce3d1a8d45a2d0e873fdfee0702d1a3b158ac361afe7f381c0b958ec361afe7f381c0bf48f42210f278381c0c748f3edd0e070340e3ef81903cc640e8190380640e070368a40e070358a40e07034ca40e070340a40e070334a40e070328a3ee07031ca3ee070314a3ce070308a38e070304a36e0702fca34e0702f4a30e0702f0a2ee0702e8a2ae0702e4a26e0702e0a24e0702dca20e0702d8a1ce0702d4a18e0702d0a12e0702d0a0ee0702cca0ae0702cca04e0702cc9fee0702d09f8e0702d09f2e0702d49eae0702dc9e4e0702e09dce0702e89d4e0702f09cce0702fc9c0c216db1c400000000000001c8e0703749dee07035c9ece0703509f6e070348a00e070344a08e070340a0ee07033ca16e07033ca1ce07033ca20e07033ca26e070340a2ae070344a2ee070348a32e07034ca36e070350a3ae070358a3cff7fbbddee773b81c0d858fb99cae07036ce40ea71381c0de390bb4642f11903d863efc5fa98a390361a7ca290f6326899095164a4859490165a345988b166a2459c8716721459c83167a0459e7f1671f859c7c1671ec59a791661e0596771651d8590751631d0588731609c857a7115d1c456a701589c055470178381c0d6511c4df0e070345387337fb81c0cd4b1d0e0ae0703252077385381c0c6459e4e1ee07030d067e38a381c0bf28cb81c0bc28f381c0b9291b81c0b6294381c0b2296b81c0af299381c0ab29bb81c0a729e381c0a22a0b81c09d2a2b81c0982a5381c0932a7b81c0902a9b81c08e2ac381c08d2ae381c08c2b0381c08c2b2381c08c2b3b81c08c2b5b81c08d2b7381c08e2b8b81c08f2b9b81c0912bb381c0922bcb81c0932bdb81c0952beb81c0962c0381c0982c1381c09a2c2381c09c2c2b81c09f2c3b81c0a22c4381c0a52c4b81c0a82c5381c0ac2c5b81c0af2c6381c0b32c6b81c0b72c6b81c0bb2c7381c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨32,40,144,192,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 26135 :=
  Segment.checked (readColumns 256 0x7bb81c02d278b81c087438b4dd2e0702d16887438b51ba2d172b81c02d276381c02e278b81c02f27ab81c02f27cb81c03027e381c03127f381c033280381c034281381c035282381c037282b81c039283381c03a283381c03c283b81c03e283b81c041283b81c043283b81c045283b81c048283b81c04a283b81c04d283b81c050284381c053284381c056284b81c05a285381c05d285b81c061286381c067286381c06c286b81c072286b81c079286b81c081286381c089286381c090285b81c098285381c09e285381c0a2284c1a0d0381bf9fcf47a381c0a768440e06fe7f3d1e8e0702a960efd7ebcde6e0702b920cfc7e3cde6e0702c520afb7dbc9e4e07032994b35823c9e4e07032d96b64813c5e2e0703359ab9480bc1e0e0703399cbb4803c1e0e07033d9ebe47f3bddee070345a2c147dbb5dae070349a4c447c3b1d8e070351a8c847a3a9d4e07035daecd47739dcee070369b4d3400000000000005a25857e8e163a2459c8616a20c5b28116f1fc5c6e0701f49cee0701f09d6e0701f09dce0701ec9e4e0701ec9ece0701ec9f2e0701ec9f8e0701f09fee0701f4a04e0701f8a0ae070200a0ee070204a14e07020ca18e070214a1ce07021ca20e070224a24e070230a28e070238a2ce070244a2ee070250a32fc7e381c09838cbf1f8e07026ce34fd7eb81c09f38d3f5fae07028ce34fd7eb81c0a738cbf1f8e0702b0e2efb7db81c0b138b43e1f08843edf6e0702d96290783be9f4e0702f52290377381c0c438b411d2e070334e30ff71381c0dc38cbe4632f118cb98634e018d381c0dc28d381c0d828d381c0d528d381c0d228cb81c0cf28cb81c0cd28c381c0cb28b381c0c928ab81c0c728a381c0c6289381c0c5288381c0c3287b81c0c2286b81c0c1285b81c0c0284b81c0c0283b81c0bf282b81c0bf281381c0bf280381c0be27eb81c0bf27d381c0bf27bb81c0c0279b81c0c1277b81c0c3275b81c0c5273381c0c826fb34400000000000000000001dce0703609eae0703549f6e070348a00e070344a08e070340a10e07033ca16e07033ca1ce07033ca22e07033ca28e070340a2ce070344a32e070348a36e07034ca3ae070354a3cff7fbbddee773b81c0d659040200f0783a1d0e673391c8e070365e42e972381c0db3913b0646ef191bcd7ea82913e188a1290bf58e9c28f4159298265a4c59890166a3459a8a16722059c8616721059e82167a0459e7f1671f459c7c1669e859a791661e0596771651d8590751639d058a731619c85807115e9c45747015b1c05646f1569bc54e70177b81c0d74f9c4df0e0703452e7337fb81c0cd479d8e0ce0703250c7c385b81c0c5288b81c0c228b381c0bf28db81c0bb290381c0b8293381c0b5295b81c0b2298381c0b029a381c0ad29cb81c0aa29f381c0a72a1b81c0a42a4381c0a12a6b81c09e2a9381c09b2abb81c0992adb81c0972afb81c0952b1b81c0932b3b81c0922b5b81c0922b7b81c0922b9381c0922bab81c0932bbb81c0942bd381c0952beb81c0962bfb81c0972c1381c0982c2381c09a2c3381c09b2c4381c09e2c4b81c0a12c5b81c0a32c6381c0a62c7381c0a92c7b81c0ad2c8381c0b02c8b81c0b42c8b81c0b72c9381c0bb2c9b81c0c02c9b81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)

def b35 : Box := ⟨40,48,144,192,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b35c0 : Segment b35 0 256 26178 :=
  Segment.checked (readColumns 256 0x7db81c02d27b381c087438b4de0e07021d0e2d374381c0ca652d16887438b55ba2d173b81c02d276b81c02e279381c02e27b381c02f27cb81c03027e381c03127fb81c032280b81c034281b81c035282381c037283381c038283b81c03a283b81c03c284381c03e284381c040284381c042284381c045284381c047284381c04a284381c04d284381c050284381c053284381c056284b81c059285381c05c285b81c061286381c066286381c06c286b81c072286b81c078286381c07f286381c086286381c08e285b81c095285381c09b284b81c0a0284381c0a5283b81c0a9283381c0ac282bedf6f279381c0b04823edf6f279381c0b2481be9f4f178b81c0cb65ad5604f178b81c0cc662e1200f078381c0ce672ed1feef77b81c0cf67af91faee77381c0d168b051f4ed76b81c0d369b151eeeb75b81c0d46a3211e6e974b81c0d76bb351dae673381c0da6d35100000000000000170971612405948b16821c5ac8516da0c5c081172b81c080274b81c07f276381c07e278381c07e27a381c07d27bb81c07e27d381c07f27eb81c080280381c081281b81c082283381c084284381c085285b81c087286b81c089287b81c08b288b81c08e289b81c09028ab81c09328b381c09628c3f1f8e070264e32fc7e381c09d38cbf1f8e070284e32fc7e381c0a538cbf1f8e0702a4e30fc7e381c0ae38bbedf6e0702cce2b0e8741e0efa7d381c0b858a41e0efa7d381c0bf48a409dae070318e2d0274381c0cf38c3f4632f718cbb4632e418cb81c0de28cb81c0da28cb81c0d728cb81c0d428cb81c0d128cb81c0ce28cb81c0cb28c381c0c928bb81c0c728ab81c0c528a381c0c4289381c0c2288b81c0c1287b81c0c0286b81c0bf285b81c0be284b81c0bd283b81c0bd282b81c0bc281b81c0bc280381c0bc27f381c0bc27db81c0bc27c381c0bd27a381c0be278b81c0bf276b81c0c1274381c0c4271b81c0c726db384000000000000000001c8e0703749e0e07035c9eee0703509fae070348a02e070340a0ce07033ca12e07033ca1ae070338a20e070338a26e070338a2ce07033ca32e070340a36e070344a3ce070348a40e070350a44e070354a470180bc1e0e874391c8e070361a4b02813c5e2e874399c8e070369a4ce971381c0dd393bb064eef5d2a8a4ef360288a4ef862270a4cfd63a5ca47046424ca3d0d6523c9968d165a285988816621859a84166a0859a811669fc59a7d1661f05987a1659e4594781649dc590751639d058a741619cc5827215f9c45787115c1c0568701581bc5586f1529c05e2e07036db6d86bb553a7257cb81c0d04a9d0e00e0703311a77383381c0c8286381c0c5288b81c0c128b381c0be28db81c0bb290381c0b8292b81c0b5295381c0b2297b81c0af29a381c0ac29cb81c0aa29f381c0a72a1b81c0a42a4381c0a12a6b81c09e2a9381c09b2ab381c0992adb81c0962afb81c0952b1b81c0932b3b81c0922b5b81c0922b7381c0922b9381c0932bab81c0932bbb81c0942bd381c0952beb81c0962bfb81c0972c1381c0982c2381c09a2c3381c09b2c4381c09d2c5381c0a02c5b81c0a32c6b81c0a62c7381c0a92c7b81c0ac2c8381c0b02c8b81c0b32c9381c0b72c9381c0bb2c9b81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b35_ok : Covered b35 := finish b35c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨32,48,0,192,32768,98304⟩ := (cutB 96 (cutF 65536 (cutB 48 (cutF 49152 (cutB 24 b0_ok b1_ok) (cutF 57344 b2_ok b3_ok)) (cutF 49152 b4_ok (cutF 57344 b5_ok b6_ok))) (cutF 81920 (cutB 48 (cutF 73728 b7_ok b8_ok) (cutF 73728 b9_ok b10_ok)) (cutB 48 (cutF 90112 b11_ok b12_ok) (cutF 90112 b13_ok b14_ok)))) (cutF 65536 (cutB 144 (cutF 49152 b15_ok (cutB 120 b16_ok b17_ok)) (cutF 49152 (cutB 168 b18_ok b19_ok) (cutB 168 b20_ok b21_ok))) (cutB 144 (cutF 81920 (cutF 73728 b22_ok b23_ok) (cutF 90112 (cutA 40 b24_ok b25_ok) (cutA 40 b26_ok b27_ok))) (cutF 81920 (cutF 73728 (cutB 168 b28_ok b29_ok) (cutA 40 b30_ok b31_ok)) (cutF 90112 (cutA 40 b32_ok b33_ok) (cutA 40 b34_ok b35_ok))))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
