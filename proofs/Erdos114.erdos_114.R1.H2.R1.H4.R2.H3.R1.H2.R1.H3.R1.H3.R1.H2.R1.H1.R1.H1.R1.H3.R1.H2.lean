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
def b0 : Box := ⟨32,48,192,224,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26199 :=
  Segment.checked (readColumns 256 0x1f0e0701389e2e0701349d4e07025d2e4d36f1345bc4d174381c04e277b81c04e27ab81c04f27d381c05027f381c051281381c052282b81c053284b81c054286381c056287381c057288b81c059289b81c05b28ab81c05d28bb81c05f28cb81c06128d381c06328e381c06528eb81c06728f381c06a28fb81c06c290381c06f290b81c072291381c075291381c078291b81c07b291b81c07f290b81c083290381c08828eb81c08c28d381c09128b381c096288b81c09b286381c09f283b81c0a4281b81c0a927fb81c0ad27db81c0b227c381c0b627ab81c0ba279b81c0be278b81c0c2277b81c0c6276b81c0c9276381c0cc275b81c0cf275381c0d2274381c0d5273b81c0d8272b81c0da2000000000000000000632f45b2ad171381c0a7273b81c0a2276381c09f278381c09d27a381c09b27c381c09927e381c099280381c099282381c099283b81c09a285381c09b286b81c09b288381c09c289b81c09e28b381c09f28c381c0a028db81c0a228f381c0a4290381c0a6291381c0a8292381c0aa293b81c0ad294b81c0b0295b81c0b2296c1a0ce0702d8e5d0783b81c0b939842210e0702f4e630884381c0c139942612f47a381c0c6499c2612f47a381c0cc49a42a14f57aba9d4e07034d668e970378a6b1188bb4a6aec19b381c0dc29b381c0d629b381c0d129b381c0cc29b381c0c829bb81c0c429bb81c0c029bb81c0bd29bb81c0b929bb81c0b629b381c0b329b381c0b029b381c0ad29ab81c0aa29ab81c0a729a381c0a429a381c0a1299b81c09f299381c09d298b81c09b297b81c099297381c097296381c095295381c094294381c093293381c092292381c091290b81c09028fb81c09028e381c08f28cb81c08f28b381c08f28a381c08f288b81c08f287381c08f285b81c08f283b81c08f282381c090280b81c09027f381c09127d381c09227bb81c092279b81c093278381c094276381c095273b81c097271381c0982692645949a1632705c4e0642cd669e375b81c0da652d56aab55a815e2e07035598a137b381c0d168b2994c26128d5f6e070345a2ca6530984a457f381c0c361a94e04e07031188a7382b81c0c562aa4e0ee0703198cab385381c0c763ab8e18e07032190b0387381c0ca652cce20e0702d8a22e0702e4a24e0702f0a28e0702f8a2ae070304a2ae070310a2ce07031ca2ce070328a2ce070338a2ce070348a2ce07035ca28e07036ca26e11883ac608fc10000000000000000000055a8455a9b156a5c55695153a505cee0703714894376381c0d952248de2e07035d4c9037ab81c0d454a6d368d47d381c0d15626d369349a3d1e8a67f381c0cd57220e04e0703256086383381c0c358a14e14e07032592be5f2e170b259211a1ee0702c96483389b81c0b25920ce2ee0702c9648438db81c08528fb81c086291b81c086293b81c087296381c088298381c08829a381c08829c381c08929e381c0892a0381c08a2a2381c08a2a3b81c08b2a5b81c08c2a7381c08e2a8b81c08f2a9b81c0912ab381c0922ac381c0942adb81c0962aeb81c0972afb81c0992b0b81c09b2b1b81c09e2b2b81c0a02b3b81c0a22b4b81c0a52b5381c0a82b6381c0ab2b6b81c0ae2b7381c0b12b8381c0b52b8b81c0b92b8b81c0be2b9381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨32,48,224,256,32768,40960⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 28511 :=
  Segment.checked (readColumns 256 0x7c381c04e279381c04d275381c04d26f9305bc4c174b81c04c278381c04d27b381c04d27e381c04e280381c04f282381c04f284381c050286381c052288381c053289b81c05428b381c05528cb81c05728db81c05928f381c05a290381c05c291381c05e292b81c060293b81c062294b81c064295381c067296381c069297381c06b298381c06e298b81c070299b81c07329ab81c07729ab81c07a29b381c07e29bb81c08229bb81c08629bb81c08a29c381c08e29c381c09229c381c09629cb81c09b29cb81c09f29cc3218e07028ce730c86381c0a839c43218e0702b0e6f0b85b81c0b039b42e16e0702d0e690a853fdfef57ab81c0b859941df2e0702f4e5d0b7a381c0c1395441e2e070314e471977381c0c9375b81c0cd274b81c0d2273381c0d720000000000000000000000064af45b2b1171381c0ab274381c0a9277381c0a7279381c0a627bb81c0a627db81c0a627fb81c0a6281b81c0a6283b81c0a7285381c0a7287381c0a8288b81c0a928a381c0aa28bb81c0ac28d381c0ae28e381c0af28fb81c0b2290b81c0b4292381c0b629340e06e0702e4e510482381c0bc3954160ae070300e590683381c0c339741e0ee070320e5f0783bcde6e07033526108843d1e8ea75381c0d359943218e770378e670f87baca68e919ab81c0db29ab81c0d529b381c0d129b381c0cc29bb81c0c829bb81c0c429c381c0c129c381c0bd29c381c0ba29c381c0b629c381c0b329c381c0b029c381c0ac29c381c0a929bb81c0a629bb81c0a329b381c0a029b381c09e29ab81c09b29a381c098299b81c096299381c093298b81c091298381c08f297381c08d296381c08b295381c08a294381c089293381c088291b81c087290381c08628f381c08528db81c08528c381c08428ab81c084289381c083287b81c083286381c083284381c083282b81c083280b81c08327f381c08327d381c08327b381c083279381c084277381c084274b81c084271381c08526a2185a2ac562189c6e06aabd5e88377381c0d66b32d96b55aa255eae07032d96b55aa291f4e07032d96b65b22d1fee0702d96c8c381b81c0b75ba38e0ee0702e1708f385b81c0b95ca44e1ce0702e97493388b81c0bb5da54e28e070260a2ce070268a30e070274a36e07027ca3ae070288a3ce070294a40e07029ca44e0702a8a46e0702b4a4ae0702c0a4ce0702cca4ee0702d8a50e0702e8a50e0702f4a52e070304a54e070318a52e070328a50e070338a4ce07034ca48e070360a42e070374a3ce418c3b8616ff100000000000000000073b81c0db276381c0d8277b81c0d6279b81c0d427bb81c0d127db81c0cf53a6cdfce07032d5c94381381c0c759a40e0ce0703016eb55aac964ad56a89448d785381c0b65b22ce1ce0702d56a89389381c0b55aa24e2ee0702d1688838db81c08828fb81c088291b81c088294381c089296381c089298381c08929ab81c08929cb81c08a29eb81c08a2a0b81c08a2a2b81c08b2a4381c08c2a6381c08e2a7381c0902a8b81c0922aa381c0932ab381c0952ac381c0972adb81c0992aeb81c09b2afb81c09d2b0b81c09f2b1b81c0a12b2b81c0a42b3b81c0a62b4381c0a92b5381c0ac2b5b81c0af2b6b81c0b22b7381c0b62b7b81c0ba2b8381c0be2b8b81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨32,48,224,256,40960,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27761 :=
  Segment.checked (readColumns 256 0x7c381c049279381c048275381c0944a120dbc4716f11c5d0e07011c9e0e07011c9ece0701209f6e070124a00e070124a08e070128a10e07012ca18e070130a1ee070138a24e07013ca2ae070140a30e070148a34e07014ca3ae070154a3ee07015ca42e070164a46e07016ca4ae070174a4ee07017ca52e070188a56e070190a58e07019ca5ce0701a4a5ee0701b0a62e0701bca64e0701c8a66e0701d8a66e0701e8a68e0701f8a68e070208a68e070218a68e070228a68e07023ca68e07024ca6ae070260a6b0a85381c09c39ac2a14e070280e691f8fc2a14e0702952671e8f44e270984b81c0a959844a0ae0702b8e5b167fb81c0b2392c7df4e0702d8deee0702e89e8e0702fc9e4e07030c9dee07031c9dae0703309d4e0703449cee07035880000000000000000000000188bb16a2b85baa9172381c0a6274b81c0a4277381c0a3279381c0a327bb81c0a327db81c0a327f381c0a3281381c0a4282b81c0a4284b81c0a5286381c0a7287b81c0a8289381c0a928a381c0ab28bb81c0ad28cb81c0af28e381c0b228f3fdfee0702d4e430080381c0b739140602e0702ece490281381c0be39340e06e070308e4f0381bc5e2e07031d25104823c9e4e07033125304823c9e4e974b81c0d3595c2e16eb70374e590d86bbca5aec197381c0de297b81c0d8298381c0d3298381c0cf298b81c0cb298b81c0c7299381c0c3299381c0c0299381c0bc299381c0b9299b81c0b6299b81c0b3299381c0af299381c0ac299381c0a9299381c0a7298b81c0a4298b81c0a1298381c09e297b81c09c297b81c099297381c097296381c095295b81c093295381c091294381c08f293381c08e292381c08d290b81c08c28fb81c08b28e381c08a28d381c08a28bb81c08928a381c089288b81c088287381c088285b81c088284381c088282b81c088280b81c08827f381c08827db81c08827bb81c089279b81c089277b81c08a275b81c08a272b81c08b26ea2c5a08c1662345c6e067abd5e8e377b81c0d8692c5629047b381c0cd66ae572a552a455f8e0703359ab95ca49202e0703359aba5d24d20ae0702e97494384b81c0bb5da58e1ae0702f17897388381c0bd5ea64e26e0702f97c9b38b381c0bf5fa74e32e070280a36e070288a3ae070294a40e07029ca44e0702a8a48e0702b0a4ae0702bca4ee0702c8a50e0702d0a54e0702dca56e0702eca58e0702f8a5ae070308a5ae070314a5ce070328a5ae070338a58e070348a56e070358a52e07036ca4ce1191ba063cf118abf84000000000000000001d2e0703689dae07035c9e2e0703509eae0703489f2e0703409f8e070338a00e07032ca08e070320a10e070314a18e0703054a92388381c0bb5523ce28e0702dd6ead56aa150a251235a32e0702d96ca150a3123ae0702d96ca150a2d244e0702d96c8c393381c08c295b81c08c297b81c08c29a381c08c29c381c08c29e381c08c2a0b81c08c2a2b81c08d2a4b81c08d2a6b81c08e2a8381c0902a9b81c0922ab381c0932ac381c0952adb81c0962aeb81c0982afb81c09a2b1381c09c2b2381c09e2b3381c0a02b4381c0a22b5381c0a42b6381c0a72b6b81c0a92b7b81c0ac2b8381c0af2b9381c0b32b9b81c0b62ba381c0ba2bab81c0be2bb381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨32,48,192,224,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27269 :=
  Segment.checked (readColumns 256 0x7c381c043279381c043275381c0924910cdbc4316f10c5d0e07010c9dee0701109eae0701149f4e0701149fce070118a04e07011ca0ae070120a12e070128a18e07012ca1ce070134a22e070138a26e070140a2ae070148a2ee070150a32e070158a36e070160a38e070168a3ae070170a3ce07017ca3ee070184a40e070190a42e070198a42e0701a4a44e0701b0a44e0701bca44e0701cca42e0701e0a3ce0701f0a36e070200a2ee070214a26e070228a1ee07023ca16e070250a10e070264a08e070278a04e07028c9fee07029c9fae0702b09f6e0702c09f4e0702d09f2e0702e09eee0702f09ece0703009e8e07030c9e4e07031c9e0e0703289dae0703389d6e0703489cee070358800000000000000000194a816a2845b89d171381c099273b81c097275b81c095278381c09327a381c09227c381c09227e381c09227fb81c093281381c093283381c094284b81c095285b81c096287381c097288b81c09928a381c09b28b381c09c28cb81c09e28db81c0a028eb81c0a3290381c0a5291381c0a8292381c0ab29340e06e0702b8e4f0381b81c0b2394c1208e0702d8e550582b81c0ba395c160ae0702f8e5906833cde6e07031125b06833cde6e07032925d1a8d41e0ef379ba5d2e070345a5f0d86bb1c0dd3983c4660ee198380662e070360a62e07034ca62e07033ca64e07032ca64e07031ca64e07030ca64e070300a64e0702f0a64e0702e4a64e0702d8a62e0702cca62e0702c0a62e0702b4a60e0702a8a60e0702a0a5ee070294a5ce07028ca5ae070280a58e070278a54e070274a52e07026ca4ee070264a4ce070260a48e07025ca42e070258a3ee070254a38e070250a34e070250a2ee07024ca2ae07024ca24e07024ca1ee07024ca18e07024ca12e07024ca0ce07024ca06e07024ca00e0702509fae0702509f4e0702549ece0702589e6e07025c9dee0702609d6e0702649cee0702689c4e0702709b69d16727c58ea11602905c6e07037976a9377381c0da27ab81c0d627d381c0d25eadcdfee07033586b5381b81c0cb65b198cc0602d560ee07032d96b5385381c0cb65ad8e1ae07033198b8388381c0cd66ae8e24e0702f0a2ae0702f8a2ee0702fca32e070300a36e070308a38e070310a3ce070318a3ee070320a40e070328a42e070334a44e070340a44e070350a44e070360a44e070374a42e21903a063af018bbe84000000000000166a415c2785749a15da585769315d2405728e15ba2c56a8915822055688175b81c0d953220de2e070355448837b381c0d25021cdf6e07033d4087380381c0cc50a14e08e07032548944a211212e07031950954aa0921ae0703055881389381c0bb579fce2ce0702bd5e7e38db81c0af579f4e3ee0702bd5e7d391b81c0af579f4e50e0702bd5e7e396381c07f298b81c08029ab81c08129cb81c08229f381c0832a1381c0842a3381c0852a5381c0852a7381c0862a9381c0872aab81c0892ac381c08b2adb81c08c2af381c08e2b0381c0902b1b81c0922b2b81c0942b4381c0962b5381c0982b6381c09a2b7381c09c2b8381c09f2b9381c0a12b9b81c0a42bab81c0a72bb381c0aa2bc381c0ad2bcb81c0b12bd381c0b42bdb81c0b92be381c0bd2be381c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨32,48,192,224,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26283 :=
  Segment.checked (readColumns 256 0x7c381c03e279381c03e275381c08f478f8dbc3e16e8f85d0e0700f89dee0700fc9eae0700fc9f2e0701009fce070104a02e070108a0ae07010ca10e070114a16e070118a1ce07011ca20e070124a24e07012ca28e070134a2ce070138a2ee070140a32e07014ca34e070154a36e07015ca38e070168a38e070170a3ae07017ca3ae070188a3ae070190a3ae07019ca3ae0701aca36e0701bca32e0701cca2ce0701e0a26e0701f0a20e070204a1ae070218a14e07022ca10e070240a0ce070254a06e07026ca04e070280a00e0702909fee0702a49fce0702b89f8e0702c89f6e0702d89f2e0702e89f0e0702f49ece0703049e8e0703109e2e0703209dee0703309d8e0703409d0e070354800000000000000000184a91672805ac9b16ea605c4e0702549cee07024c9d6e0702449e0e0702409e8e0702409eee0702409f6e0702409fce070244a02e070248a08e07024ca0ee070250a14e070254a1ae07025ca1ee070260a24e070268a2ae070270a2ee070278a32e070284a36e07028ca3ae070298a3eff7fb81c0a9390c0200e0702b4e450180b81c0b0391c0602e0702d0e490281381c0b8392c0a04e0702f4e4b02813c5e2e07030d24d1d8ec52290381bc5e2e070325a4f0a853b5d2e0703412510c863c5c0dd394bd4654f1195394654e07036ca56e070358a56e070344a56e070334a56e070328a58e070318a58e07030ca58e070300a58e0702f0a58e0702e4a58e0702d8a56e0702cca56e0702c4a56e0702b8a54e0702aca52e0702a4a52e070298a50e070290a4ee070288a4ae070284a48e07027ca44e070278a40e070270a3ce07026ca38e070268a34e070264a2ee070264a2ae070264a24e070260a20e070260a1ae070260a14e070260a0ee070260a08e070264a02e0702649fce0702649f6e0702689f0e07026c9eae0702709e2e0702749dce0702789d4e0702809cce0702849c4e07028c9b6a5167aa0586ab15c2c441c6e0703789dee0703649ece0703589f6e07034ca00e070340a0ae070338a12e07032ca18e070324a1ee07031ca24e070318a2ae070318a30e070314a34e070318a38e070318a3ce07031ca40e070320a44e070324a46e07032ca48e070334a4ce07033ca4ce070348a4ee070358a4ee070368a4ee070378a4ee31933a4648ef18fbe062d04100000000000054a985609e15926456696159a4c56490158a3855e8c156a28550891512285d8e070361348d379381c0d427c381c0d127eb81c0ce281381c0cb283381c0c8285b81c0c6287b81c0c228a381c0be4da1ce30e0702e9408438eb81c0b551a08e42e0702b54aa150a71389349a05a4ce0702c562994ca05254e0702c5629a4d20925ee0702c9649b4da0d266e0702cd668539c381c08629e381c0872a0b81c0882a2b81c0882a5381c0892a7381c0892a9381c08a2ab381c08a2acb81c08c2ae381c08d2afb81c08f2b1381c0912b2b81c0922b3b81c0942b5381c0952b6381c0972b7381c0992b8381c09b2b9381c09d2ba381c0a02bb381c0a22bc381c0a52bd381c0a72bdb81c0aa2be381c0ad2bf381c0b12bfb81c0b52c0381c0b92c0b81c0bd2c0b81c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨32,40,224,256,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26140 :=
  Segment.checked (readColumns 256 0x1f0e07010c9e4e0701089d4e070245224236f1045cee0701049dee0701049eae0701089f4e0701089fee07010ca06e070110a0ee070114a14e070118a1ce07011ca22e070120a26e070128a2ce07012ca30e070134a36e070138a3ae070140a3ce070148a40e070150a44e070158a46e070164a48e07016ca4ae070178a4ce070180a4ee07018ca4ee070198a50e0701a4a50e0701b0a4ee0701c0a4ce0701d0a48e0701e0a44e0701f4a3ee070204a36e070214a2ee070228a24e07023ca1ce07024ca14e070260a0ce070274a06e0702889fee0702989fae0702ac9f4e0702bc9f0e0702d09ece0702e09e8e0702f09e4e0703009e0e0703109dce0703249d8e0703349d4e0703449cce07035c8000000000000000000000184b61692a85b6a4171381c0a1273b81c09f275b81c09e277b81c09d279b81c09d27bb81c09d27d381c09d27f381c09d280b81c09e282381c09f283b81c0a0285381c0a2286381c0a3287b81c0a5288b81c0a7289b81c0a928abe9f4e0702b0e2efb7db81c0af38cbf1f8e0702c8e34fd7eb81c0b538dbf5fae0702e0e38fe7f381c0bc38ebf9fce070304e3afe7f3bddee07031523d0e873fdfeef77b81c0cb58fc2210f173b81c0d24903d1c0dd2913c4646e5191b81c0dc292381c0d7292b81c0d3293381c0d0293b81c0cc293b81c0c9294381c0c5294381c0c2294b81c0bf294b81c0bc294b81c0b9294b81c0b6294b81c0b3294b81c0b1294b81c0ae294b81c0ab294381c0a9294381c0a6293b81c0a4293b81c0a2293381c0a0292b81c09e291b81c09c291381c09a290b81c09828fb81c09728eb81c09628db81c09528c381c09528b381c09428a381c094288b81c093287b81c093286381c093284b81c092283381c092282381c093280b81c09327f381c09327db81c09327c381c09427a381c095278b81c095276b81c096275381c097272b81c0982702645a89a164a6c5889c176b81c0da60a78de8e07035586b2592811f6e07033d90b55aab158a2580381c0d168b2592c160a8960ae07030582a2385381c0c160a88e1ce07030984a3388b81c0c26128ce2ae07030984a438c381c0c361a98e36e07031188a738eb81c0c562aa4e40e0703198cab391381c0ad292b81c0af293b81c0b1294b81c0b3295381c0b6296381c0b8296b81c0bb297b81c0be298381c0c1298381c0c5298b81c0c8299381c0cc299381c0cf298b81c0d3297b81c0d7297381c0dc296380650e71923bc63afa100000000000000000073b81c0db276381c0d7278381c0d527a381c0d327c381c0d127db81c0cf27fb81c0cd281b81c0cb283b81c0c9285b81c0c7287b81c0c5289b81c0c228bb81c0bf28e381c0bc290381c0b9292b81c0b5294b81c0b1297381c0ad299b81c0a829c381c0a429e381c0a02a0b81c09d2a2b81c09b2a5381c0992a7381c0982a9381c0982aab81c0982ac381c0992adb81c0992af381c09a2b0b81c09b2b1b81c09c2b3381c09d2b4381c09e2b5381c0a02b6b81c0a12b7b81c0a32b8b81c0a52b9381c0a72ba381c0aa2bb381c0ac2bbb81c0af2bc381c0b22bd381c0b62bdb81c0ba2be381c0be2beb81c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨40,48,224,256,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26141 :=
  Segment.checked (readColumns 256 0x7eb81c04427bb81c043278b81c042274381c0b95ca45224246f1085d0e0701089e0e0701089ece0701089f6e0701089fee07010ca08e070110a0ee070114a16e070118a1ce07011ca22e070120a28e070124a2ee07012ca32e070134a36e070138a3ae070140a3ee070148a42e070150a44e070158a48e070164a4ae07016ca4ce070178a4ee070180a50e07018ca50e070198a52e0701a4a52e0701b0a50e0701c0a4ee0701d0a4ce0701e0a48e0701f0a42e070204a3ae070214a32e070228a28e070238a1ee07024ca16e070260a0ee070270a06e070284a00e0702989fae0702a89f4e0702bc9f0e0702cc9ece0702dc9e6e0702f09e4e0703009e0e0703109dce0703249d8e0703349d2e0703489cce0703608000000000000000000000018eb516a2ac5baa6171b81c0a3274381c0a2276381c0a1278381c0a027a381c0a027c381c0a027db81c0a027f381c0a1280b81c0a2282381c0a3283b81c0a4285381c0a5286b81c0a7287b81c0a9288b81c0ab28a3e9f4e0702b8e2afa7d381c0b038bbedf6e0702cce30fc7e381c0b638d3f5fae0702e8e34fd7eb81c0be38dbf5fae070308e36fd7ebb9dce07031d2390d86bf9fcef77b81c0cd58ec1e0ef173381c0d448fbd0640f0190b84644e07036ca46e070358a48e070348a4ae07033ca4ae07032ca4ce070320a4ee070314a4ee070304a50e0702f8a50e0702eca50e0702e0a50e0702d4a50e0702cca50e0702c0a50e0702b4a50e0702aca50e0702a0a4ee070298a4ce07028ca4ce070284a4ae07027ca48e070274a44e07026ca42e070264a40e070260a3ce07025ca38e070254a34e070254a30e070250a2ae07024ca26e07024ca22e070248a1ce070248a16e070248a12e070244a0ce070244a06e070244a00e0702489fae0702489f4e0702489eee07024c9e8e07024c9e0e0702509dae0702549d2e0702549c8e0702589be97168a6059099171b81c0de61a6cddce070365829d37b381c0d4622c5629e47e381c0cd64ad56aab55a81604e070341a0c06028120ee07030180a0385b81c0c060280e1ee07030582a1389b81c0c160a84e2ce07030582a238cb81c0c261290e38e07030d86a538fb81c0c46229ce44e0703158aa9392381c0ab293381c0ad294b81c0af295b81c0b1296381c0b4297381c0b6298381c0b9298b81c0bc299381c0bf299b81c0c229a381c0c629a381c0c929a381c0cd29a381c0d1299b81c0d4298b81c0d9298381c0dd296b88654e91933c863cfd10000000000000000074381c0da276b81c0d7278381c0d427a381c0d227bb81c0d127db81c0cf27fb81c0cd281381c0cb283381c0ca285381c0c7287381c0c5289381c0c328b381c0c028d381c0bd28fb81c0ba291b81c0b6294381c0b2296b81c0ae299381c0aa29bb81c0a629e381c0a22a0381c09f2a2b81c09d2a4b81c09b2a6b81c0992a8b81c0992aa381c0992ac381c09a2adb81c09a2aeb81c09b2b0381c09b2b1b81c09c2b2b81c09e2b4381c09f2b5381c0a02b6381c0a22b7381c0a42b8381c0a62b9381c0a82ba381c0aa2bab81c0ad2bbb81c0b02bc381c0b32bcb81c0b72bd381c0ba2bdb81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨32,40,192,224,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 27735 :=
  Segment.checked (readColumns 256 0x7cb81c038279381c038275381c0b65b231183846f0e05cce0700e09dce0700e49e8e0700e49f2e0700e89fce0700eca04e0700f0a0ae0700f4a10e0700f8a16e0700fca1ce070100a22e070108a26e07010ca2ae070114a2ee07011ca30e070124a34e07012ca36e070134a38e07013ca3ae070148a3ae070150a3ce07015ca3ce070168a3ce070170a3ae07017ca3ae070188a38e070198a34e0701a8a2ee0701b8a2ae0701c8a24e0701dca20e0701f0a1ae070204a16e070218a12e07022ca0ee070240a0ce070254a0ae070268a08e07027ca04e070290a02e0702a49fee0702b49fae0702c49f8e0702d49f4e0702e49f0e0702f49ecf379bc1e0eb75b81c0c1579b81c0c5278bb1d8e874381c0c947739dcee070338dd4e572b81c0d3300000000000000005d29c58e9d16825c5ae9316ea405c4e0702389cce0702309d6e07022c9dee0702289e6e0702249ece0702249f4e0702289fae070228a00e07022ca06e070230a0ce070234a12e07023ca18e070240a1ce070248a22e070250a26e070258a2ce070260a30e070268a34e070274a38e070280a3afe7f381c0a338fbfdfee070298e410080381c0aa390c0200e0702b4e450180b81c0b139140602e0702d8e471a8d44a250180b81c0bb591c4a250180b81c0c149244e2702813c5e2e07031d64b0b85bc5d2e07033d24cf471381c0dc393bc0650e4194381c0dc294b81c0d8294b81c0d3294b81c0d0294b81c0cc295381c0c9295381c0c6295381c0c2295381c0bf294b81c0bd294b81c0ba294b81c0b7294381c0b4294381c0b2293b81c0af293b81c0ad293381c0ab292b81c0a9291b81c0a7291381c0a5290381c0a428fb81c0a228eb81c0a128db81c0a028cb81c09f28bb81c09e28ab81c09e289381c09d288381c09d286b81c09c285b81c09c284381c09c283381c09c281b81c09c280381c09d27eb81c09d27d381c09e27bb81c09e27a381c09f278b81c0a0277381c0a1275b81c0a2274381c0a4272381c0a527029c5b6a91692b058cb010077381c0d927b381c0d527eb81c0d3281381c0d0283b81c0cd285b81c0cb287b81c0c9289381c0c728b381c0c628cb81c0c528e381c0c528f381c0c5290b81c0c5291b81c0c6292b81c0c7293b81c0c8294381c0ca295381c0cb295b81c0cd296381c0d0296b81c0d4296b81c0d7297381c0db29738065ae31963a4654ef1933d8642fe100000005928456c9c15c2605749515da485788f15e2345788b15da245748715c21856c84159a0c56082155a045d8e070361488237a381c0d44ea0cdf4e0703412e8537fb81c0cd48220e08e070328a12e07031ca1ce070310a24e070304a2ee0702f8a38e0702e8a42e0702d9268d46a1d24ae0702c93084395381c0ad4da08e5ce07028d40994ca452282599b81c0b158a69348249c381c0b25926d368349e381c0b259210e82e0702cd66863a2b81c0862a5381c0872a7381c0872a9381c0882ab381c0882ad381c0892af381c0892b0b81c08a2b2381c08c2b3b81c08d2b5381c08f2b6381c0912b7b81c0922b8b81c0942b9b81c0962bb381c0972bc381c0992bd381c09c2be381c09e2beb81c0a02bfb81c0a32c0381c0a62c1381c0a92c1b81c0ac2c2381c0b02c2b81c0b32c3381c0b82c3b81c0bc2c3b81c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨40,48,192,224,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27609 :=
  Segment.checked (readColumns 256 0x1fce0700e49f0e0700e09e2e0702311838374381c0cb65ad96c8c460e15bc38174381c038277b81c03927ab81c03927d381c03a27f381c03b281381c03b283381c03c284b81c03e286381c03f287b81c040288b81c04228a381c04328b381c04528bb81c04728cb81c04928db81c04b28e381c04d28eb81c04f28f381c05228f381c05428fb81c05728fb81c05928fb81c05c28fb81c05f28f381c06228eb81c06628db81c06a28c381c06e28b381c072289b81c077288b81c07b287381c080286381c085285381c08a284381c08f283381c094282b81c099281b81c09e281381c0a3280b81c0a827fb81c0ac27eb81c0b127db81c0b527cb81c0b927bb81c0bd27ab81c0c1279bc1e0ee773a5d2e0703155e0e0703249dae974b99cce0703391d0e0703548000000000000000017aa71652785a49916ca545be92172381c090274381c08e276381c08d278381c08c27a381c08c27c381c08c27db81c08d27f381c08e280b81c08e282381c08f283b81c091285381c092286b81c094287b81c096289381c09728a381c09a28b381c09c28c381c09f28d381c0a128e3f9fce070290e3afe7f381c0a838fbfdfee0702ace410080381c0af390c0200e0702cce430080381c0b8390c0200e0702f4e451188c0602e070309247128940602f078381c0c959242a14f173b81c0d1492bcc64cee193b8864ee07036ca4ee070358a50e070348a50e07033ca50e07032ca52e070320a52e070314a52e070308a52e0702fca50e0702f0a50e0702e4a50e0702d8a50e0702d0a4ee0702c4a4ce0702bca4ce0702b0a4ae0702a8a48e0702a0a46e070298a44e070290a40e07028ca3ce070284a3ae070280a36e07027ca32e070278a2ee070274a28e070270a24e070270a20e07026ca1ae07026ca16e07026ca10e07026ca0ae07026ca06e07026ca00e07026c9fae07026c9f4e0702709eee0702749e8e0702749e2e0702789dce07027c9d6e0702809cee0702889c6e07028c9bea516d29c5a2aa162ab4574b3172381c0de278381c0d827c381c0d527f381c0d2282381c0cf284381c0cc286b81c0ca288381c0c828a381c0c628bb81c0c428db81c0c428eb81c0c3290381c0c3291b81c0c3292b81c0c4293b81c0c5294b81c0c6295b81c0c7296381c0c9297381c0cb297b81c0ce298381c0d1298381c0d4298b81c0d8298b81c0db298b80660e41973a8658f01943dc6450010000000572845669c15aa6056e9515c2485708f15c2345708b15ba2456a87159a185628415720c55083177381c0d750a10deae07034d348637d381c0cf49224dfee070330a08e070324a12e07031ca1ce070310a24e070304a2ee0702f8a36e0702e8a40e0702dca4ae0702c92a86394b81c0ad4c210e5ce0702993483399b81c0b25926d368349bb81c0b25926d369048211678e0702cd66863a0b81c0872a2b81c0882a4b81c0882a7381c0882a9381c0882ab381c0892ad381c0892aeb81c08a2b0b81c08b2b2381c08d2b3b81c08e2b4b81c0902b6381c0912b7381c0932b8b81c0942b9b81c0962bab81c0982bc381c09a2bd381c09c2bdb81c09e2beb81c0a12bfb81c0a32c0381c0a62c1381c0a92c1b81c0ad2c2381c0b02c2b81c0b42c3381c0b82c3b81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨32,40,192,224,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26969 :=
  Segment.checked (readColumns 256 0x1f2e0700d09e4e0700cc9d4e0702d56a8a450cd1bc33173381c033277381c03427a381c03427cb81c03527eb81c036280b81c037282b81c038284381c039285b81c03a286b81c03b288381c03d289381c03e28a381c04028ab81c04228bb81c04428c381c04628cb81c04828d381c04b28d381c04d28d381c05028d381c05228d381c05528d381c05828cb81c05b28c381c05e28bb81c06228ab81c066289b81c06a289381c06e288381c073287381c078286b81c07d285b81c082285381c087284b81c08d284381c092283b81c097283381c09c282381c0a1281b81c0a6280b81c0aa27fb81c0ae27f381c0b327e381c0b627d3d9ecf379bb5dae0702e95f0f2793b1d8e0702f91eaef77ba9d4e07030d1e6ee773a5d2e07031d1dee773b81c0cc375b95cae070348c00000000000000001849c165a585a49216c23c5bc8c171b81c08a273b81c089275b81c088277b81c087279b81c08727b381c08727d381c08827eb81c089280381c08a281b81c08b283381c08c284381c08e285b81c08f286b81c091288381c093289381c09628a381c09828b381c09b28bb81c09e28cbf1f8e070284e34fd7eb81c0a438dbf5fae0702a0e38fe7f381c0ac38e3f9fce0702c0e38fe7f381c0b538e452290d86bf9fce0702e96390d86bf9fce07030123b0d86bf9fcef77b81c0c658f3e5d0e07033ce40f871381c0dc390bcc642e9191380644e07036ca44e070358a46e07034ca46e07033ca46e070330a46e070324a46e070318a46e07030ca46e070300a46e0702f8a46e0702eca44e0702e4a44e0702d8a42e0702d0a40e0702c8a40e0702c0a3ee0702b8a3ae0702b0a38e0702a8a34e0702a4a32e0702a0a2ee070298a2ae070294a26e070294a22e070290a1ee07028ca18e07028ca14e07028ca0ee07028ca0ae070288a04e07028ca00e07028c9fae07028c9f4e0702909eee0702909e8e0702949e2e0702989dce07029c9d6e0702a09d0e0702a49cae0702ac9c0ad16eac05aeb3167ae040001dee0703649eee0703549fce070348a06e070340a10e070338a1ae070334a22e07032ca2ae070328a30e070324a36e070324a3ce070320a42e070320a48e070324a4ce070324a50e070328a54e07032ca58e070330a5ae070334a5ee07033ca60e070348a62e070354a64e070360a64e070370a64e0199390662e9197bbc658f51943f464107100000572805649b15a25c56a9415b24856e8f15ba3456e8b15b22856a88159a1c56285157a1055883154a0854882176b81c0d84da10deae07034d208a37db81c0cf280b81c0cc283381c0c8285b81c0c5288381c0c328a381c0c028cb81c0bd28f381c0ba291b81c0b7293b81c0b4296381c0b1298b81c0ad29b381c0a929d381c0a529fb81c0a02a2381c09c2a4381c0972a6b81c0942a8b81c0922ab381c0902ad381c08f2af381c08e2b0b81c08e2b2b81c08f2b4381c0902b5b81c0912b7381c0922b8381c0932b9b81c0942bab81c0962bc381c0972bd381c0992be381c09b2bf381c09d2c0381c09f2c1381c0a12c2381c0a42c2b81c0a62c3b81c0a92c4381c0ac2c4b81c0b02c5381c0b42c5b81c0b82c6381c0bd2c6381c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨40,48,192,224,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26918 :=
  Segment.checked (readColumns 256 0x1fce0700d09f0e0700cc9e2e0702291433374381c0cb65ad56a8a450cd5ba33174381c033277b81c03427ab81c03427d381c03527f381c036281381c036282b81c037284b81c039285b81c03a287381c03b288381c03d289b81c03e28a381c04028b381c04228bb81c04428cb81c04628d381c04828d381c04a28db81c04d28db81c04f28db81c05228db81c05528db81c05828d381c05b28cb81c05e28c381c06128b381c06528a381c06a289381c06e288381c072287b81c077286b81c07c285b81c081285381c086284b81c08c284381c091283b81c096282b81c09b282381c0a0281b81c0a5280b81c0a927fb81c0ae27eb81c0b227db81c0b627cb81c0ba27bb81c0be27abbddeea75381c0c34793b5dae974b81c0c7477b9dcee070334dd2e472381c0d33000000000000000005a2a85889d166a5c5a89316d2405c08e172381c08c274b81c08b276b81c08a278b81c08a27a381c08a27c381c08b27db81c08b27f381c08c280b81c08d282381c08f283b81c090284b81c092286381c093287381c095288b81c098289b81c09a28a381c09d28b381c0a028c3f1f8e07028ce32fc7e381c0a638d3f5fae0702a8e34fd7eb81c0ad38dbf5fae0702c8e36fd7eb81c0b638dc4e270c863f5fae0702ed6370c863f5faee77381c0c158e4361afe7f3bddee07032163af973b81c0d138fbdc640f1190398642e070378a42e070364a42e070354a44e070348a44e070338a44e07032ca44e070320a44e070314a44e070308a44e0702fca44e0702f4a44e0702e8a42e0702e0a42e0702d4a40e0702cca40e0702c4a3ee0702b8a3ce0702b0a3ae0702aca38e0702a4a34e0702a0a30e070298a2ee070294a2ae070290a26e07028ca22e070288a1ce070288a18e070284a14e070284a0ee070284a0ae070284a04e0702849fee0702849fae0702849f4e0702889eee0702889e8e07028c9e2e0702909dce0702949d6e0702989d0e0702a09c8e0702a49c0ab16e2b45aeb01672d44001c8e0703789e2e0703609f2e0703509fee070348a0ae07033ca14e070334a1ce070330a26e070328a2ce070324a34e070320a3ae07031ca40e07031ca46e07031ca4ce07031ca50e07031ca54e070320a58e070324a5ce070328a60e07032ca62e070334a66e07033ca68e070348a68e070358a6ae070364a6ae070374a6ae019ab94666ea198bc065cf6194bf86450a1000005528455e9b158a5c56494159a445668f159a345668b15922856088157a1c5588515521054e83150a105dee07035d2e8837b381c0d227e381c0ce280b81c0cb283381c0c8285b81c0c5288381c0c228a381c0c028cb81c0bd28f381c0ba291381c0b7293b81c0b4296381c0b1298381c0ae29ab81c0aa29d381c0a629fb81c0a12a1b81c09d2a4381c0982a6b81c0952a8b81c0922aab81c0912acb81c0902aeb81c08f2b0b81c08f2b2b81c08f2b4381c0902b5b81c0912b6b81c0922b8381c0942b9b81c0952bab81c0962bc381c0982bd381c0992be381c09b2bf381c09d2c0381c09f2c1381c0a22c1b81c0a42c2b81c0a72c3381c0aa2c4381c0ad2c4b81c0b02c5381c0b42c5b81c0b82c6381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨32,40,224,256,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27143 :=
  Segment.checked (readColumns 256 0x1f2e0700e49e4e0700e09d4e0702d96c8c460e11bc37173b81c037277b81c03727ab81c03827d381c03827fb81c039281b81c03a283b81c03b285b81c03c287381c03d288b81c03e28a381c03f28bb81c04128cb81c04228db81c04428eb81c04628fb81c048290b81c04a291381c04c292381c04e292b81c051293381c053293b81c056294381c058294b81c05b294b81c05e295381c062294b81c065293b81c069292b81c06d291b81c07128fb81c07528e381c07a28c381c07e28a381c083288b81c088287381c08d285b81c092284381c096283381c09b281b81c0a0280b81c0a527fb81c0a927eb81c0ae27db81c0b327cb81c0b727b381c0bc27a381c0c1278b81c0c6276b81c0cb274b81c0d220000000000000000000005d2bc592a31692785b29a16fa605c8e0702589d0e0702549d8e0702549e0e0702549e8e0702549eee0702589f4e07025c9fae070260a00e070264a06e070268a0ce070270a12e070278a16e070280a1ae070288a1ef77bb81c0a4388be1f0e07029ce24f97cb81c0aa389be5f2e0702b4e28fa7d381c0b138abe9f4e0702d0e2afa7d381c0b938abe9f4e0702f4e2b0e8741e0efa7d381c0c258b40e06f177b81c0c948c3e9d0e070340e36f871381c0dc38ebc863ce918fb80640e070368a42e070358a42e07034ca44e07033ca46e070330a46e070324a48e070318a48e07030ca48e070300a48e0702f4a48e0702e8a48e0702dca48e0702d4a48e0702c8a46e0702c0a46e0702b4a44e0702aca44e0702a4a42e070298a40e070290a3ee070288a3ce070280a3ae070278a36e070274a34e070270a30e07026ca2ae070268a26e070264a22e070260a1ee070260a18e07025ca14e07025ca0ee07025ca08e07025ca04e07025c9fee07025c9f8e07025c9f2e07025c9ece07025c9e6e0702609e0e0702609dae0702649d2e0702689cae07026c9c09c16da745a29e16427c582a1177b81c0d95d294df0e07035168ab37fb81c0d0282381c0ca602d4e14e07032190b0387381c0c763ab8e26e0702b0a2ee0702b0a34e0702b0a3ce0702b4a42e0702b8a48e0702bca4ee07032190b0394b81c0b2296381c0b3297381c0b5298381c0b7299381c0b929a381c0bc29ab81c0be29bb81c0c129c381c0c429cb81c0c829d381c0cb29d381c0ce29d381c0d229d381c0d629cb81c0da29c381c0de29b38c668e81993b865cf6194bf863f0b1000000000000000075b81c0d8279381c0d427bb81c0d127db81c0ce280381c0cb282381c0c8284381c0c6286381c0c3288381c0c128ab81c0bf28cb81c0bd28f381c0ba291381c0b8293b81c0b5296381c0b3298381c0af29ab81c0ac29d381c0a829fb81c0a42a2381c0a02a4b81c09d2a6b81c09a2a8b81c0972ab381c0952ad381c0942aeb81c0952b0381c0952b1b81c0962b3381c0972b4b81c0982b6381c0992b7381c09a2b8b81c09b2b9b81c09c2bab81c09e2bbb81c0a02bcb81c0a22bdb81c0a42beb81c0a62bfb81c0a92c0381c0ab2c0b81c0ae2c1b81c0b22c2381c0b52c2b81c0b92c3381c0bd2c3b81c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨40,48,224,256,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 27178 :=
  Segment.checked (readColumns 256 0x1fae0700e89f0e0700e49e2e0702311838374381c0cb65ad96c8c460e15bc38174381c037278381c03827b381c03827db81c038280381c039282381c03a284381c03b285b81c03c287b81c03d289381c03e28a381c03f28bb81c04128d381c04228e381c04428f381c046290381c048290b81c04a291b81c04c292381c04e293381c051293b81c053294381c056294b81c058295381c05b295381c05e295b81c062295381c065294b81c069293b81c06d292381c071290b81c07528eb81c07a28cb81c07e28ab81c083289381c088287381c08c285b81c091284381c096283381c09b281b81c0a0280b81c0a427fb81c0a927eb81c0ae27db81c0b227cb81c0b727b381c0bc279b81c0c1278381c0c6276b81c0cc274381c0d4200000000000000000000005eabc596a4169a7c5b49c1702685cae0702649d2e0702649dae0702609e2e0702609e8e0702649f0e0702649f6e0702689fce07026ca02e070270a08e070278a0ee070280a12e070288a16e070290a1ae070298a1ef77bb81c0a93883e1f0e0702b0e24f97cb81c0af389be5f2e0702c8e26f97cb81c0b6389be5f2e0702e8e26f97cb81c0bf389c321906833e5f2e07031162b0381bc9dae07032922ef973b81c0d238cbdc636f118e39863ae070378a3ce070364a3ee070354a40e070348a42e070338a42e07032ca44e070320a44e070314a46e070308a46e0702fca46e0702f0a46e0702e4a46e0702dca46e0702d0a46e0702c4a44e0702bca44e0702b0a42e0702a8a42e0702a0a40e070298a3ee070290a3ce070288a3ae070280a38e070278a34e070270a32e07026ca2ee070268a2ae070264a26e070260a20e07025ca1ce07025ca18e070258a12e070258a0ce070258a08e070254a02e0702549fce0702549f8e0702589f2e0702589ece0702589e4e0702589dee07025c9d8e0702609d0e0702609cae0702649c09a16d26c59e9c163a745c8e07037980a0378b81c0d85ca8cdf4e07034d6aa8380381c0ce283381c0c7632ed76b65b2cd66b0685b81c0c763ab4e20e0703198cab38a381c0aa28c381c0aa28e381c0aa28fb81c0ab291b81c0ac293381c0ad294381c0c763ab8e56e0702c0a5ce0702c8a60e0702cca64e0702d4a68e0702dca6ce0702e8a6ee0702f0a72e0702fca74e070308a76e070314a78e070320a7ae070330a7ae07033ca7ae07034ca78e07035ca76e07036ca74e019c39066cea199bc065ef719540063f0e100000000000000076b81c0dc6e369b4d7479381c0d327bb81c0d027e381c0cd280381c0ca282381c0c8284381c0c6286381c0c3288381c0c128a381c0bf28c381c0bd28eb81c0ba290b81c0b8293381c0b6295b81c0b3297b81c0b029a381c0ad29cb81c0a929f381c0a62a1b81c0a22a4381c09e2a6b81c09b2a8b81c0992aab81c0972acb81c0952aeb81c0962b0381c0962b1b81c0972b3381c0982b4b81c0982b5b81c0992b7381c09a2b8381c09c2b9b81c09d2bab81c09f2bbb81c0a02bcb81c0a22bdb81c0a42beb81c0a72bf381c0a92c0381c0ac2c0b81c0af2c1381c0b22c2381c0b62c2b81c0ba2c3381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨32,40,224,256,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26473 :=
  Segment.checked (readColumns 256 0x7cb81c034279381c033275381c0b55aa29143346f0c85cce0700c89dce0700c89eae0700cc9f4e0700cc9fee0700d0a06e0700d4a0ee0700d8a14e0700dca1ce0700e0a20e0700e4a26e0700e8a2ce0700f0a30e0700f4a34e0700fca38e070104a3ce07010ca3ee070114a40e07011ca42e070128a44e070130a46e07013ca48e070144a48e070150a48e07015ca48e070168a48e070174a44e070184a40e070194a3ce0701a4a36e0701b4a32e0701c8a2ce0701d8a26e0701eca22e070200a1ee070214a18e070228a14e07023ca10e070250a0ee070264a0ae070274a06e070288a02e07029c9fee0702b09fae0702c09f4e0702d49f0e0702e89eae0702fc9e4e0703109deeb75b9dcee0703291d4e07034480000000000000000000016eac16328059e9b16b25c5b89517024c5cae07024c9d2e0702489dae0702489e2e07024c9e8e07024c9f0e0702509f6e0702549fae070258a00e070260a06e070264a0ae07026ca0ee070274a12e070280a16f57ab81c0a23863d9ece070294e1af67b381c0a83873ddeee0702ace1cf77bb81c0af3873ddeee0702cce1af67b381c0b73853d5eae0702f0e0afb7dbd9ecf279381c0c1576381c0c8274381c0cf288bfdc4e070370e2af718b3bc62ee418c381c0de28cb81c0da28d381c0d628db81c0d328e381c0d028e381c0cd28eb81c0ca28eb81c0c728f381c0c428f381c0c128f381c0be28f381c0bc28f381c0b928eb81c0b728eb81c0b428eb81c0b228e381c0b028e381c0ad28db81c0ab28d381c0a928cb81c0a728c381c0a628bb81c0a428b381c0a228a381c0a1289381c0a0288381c09f287381c09f285b81c09e284b81c09e283b81c09d282381c09d281381c09d27fb81c09d27e381c09d27d381c09d27bb81c09d27a381c09e278b81c09e277381c09f275b81c0a0274381c0a1272381c0a227028c5b6a416a298592a81602a841e0e0703609f2e070350a00e070344a0ce070334a16e070324a20e070314a2ae0702fca32e0702e8a38e0702dca40e0702d8a46e0702d8a4ce0702d8a52e0702d8a58e0702dca5ee0702e0a62e0702e4a66e0702eca6ae0702f4a6ee0702fca72e070304a74e070310a76e07031ca78e070328a7ae070334a7ce070344a7ce070350a7ce070360a7ae070370a78e019d394670ea19b3c0664f71973fc64d0a1000000000000000076381c0dc6e369b4d7479b81c0d327cb81c0cf27eb81c0cc281381c0c9283381c0c7285381c0c4287381c0c2289b81c0bf28bb81c0bd28e381c0bb290381c0b9292b81c0b7294b81c0b5297381c0b3299b81c0b129c381c0ae29eb81c0ac2a1381c0a92a3b81c0a62a6381c0a42a8b81c0a12aab81c09f2acb81c09c2aeb81c09a2b0b81c09a2b2381c09a2b3b81c09a2b5381c09a2b6b81c09b2b8381c09b2b9b81c09c2bab81c09d2bbb81c09e2bd381c0a02be381c0a12bf381c0a32c0381c0a52c1381c0a72c1b81c0a92c2b81c0ac2c3381c0af2c4381c0b22c4b81c0b52c5381c0b92c5b81c0bd2c6381c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨40,48,224,256,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26479 :=
  Segment.checked (readColumns 256 0x7eb81c03527c381c034278b81c08a450ccdd0e07032d96b55aa29143356e8cc5d0e0700cc9dee0700cc9eae0700cc9f6e0700cc9fee0700d0a06e0700d4a0ee0700d8a16e0700dca1ce0700e0a22e0700e4a28e0700e8a2ce0700f0a30e0700f4a36e0700fca38e070104a3ce07010ca40e070114a42e07011ca44e070128a46e070130a48e07013ca48e070144a4ae070150a4ae07015ca4ae070168a4ae070174a46e070184a42e070194a3ee0701a4a38e0701b4a32e0701c4a2ee0701d8a28e0701eca22e0701fca1ee070210a1ae070224a14e070238a10e07024ca0ee070260a0ae070274a06e070288a02e07029c9fee0702ac9f8e0702c09f4e0702d49eee0702e89e8e0702fc9e2e0703149dcea7539dcee07032d1d2e673391c8e07034d0000000000000000000000174ac1642885a29d16ba645ba98171381c097273b81c096275b81c096277381c096279381c09627ab81c09727c381c09827db81c09927f381c09a280b81c09c282381c09d283381c09f284381c0a2284bd1e8e070290e16f57ab81c0a73863d9ece0702a8e18f67b381c0ad3863d9ece0702c4e18f67b381c0b5385bd5eae0702e4e12f47a381c0be381be1e4e07030cdd6e0703249cee070348a20fd189bd862aec18b38862ee070374a30e070364a32e070354a34e070348a34e07033ca36e070330a38e070324a38e070318a38e07030ca38e070300a3ae0702f8a3ae0702eca38e0702e0a38e0702d8a38e0702d0a38e0702c4a36e0702bca36e0702b4a34e0702aca32e0702a4a30e07029ca2ee070294a2ce07028ca28e070288a26e070280a22e07027ca1ee070278a1ae070278a16e070274a10e070274a0ce070270a08e070270a02e0702709fce0702709f8e0702709f2e0702709ece0702709e6e0702709e2e0702749dae0702749d4e0702789cee07027c9c6e0702809bea116d28c5a4a4163a9857ea8172381c0de279381c0d727db81c0d3281381c0d0283b81c0cc286b81c0c8289381c0c328b381c0bc28d381c0b728f381c0b5291381c0b4292b81c0b4294381c0b4295b81c0b4297381c0b5298381c0b6299b81c0b829ab81c0b929bb81c0bb29cb81c0bd29db81c0bf29e381c0c229f381c0c529fb81c0c82a0381c0cb2a0b81c0ce2a0b81c0d22a0381c0d52a0381c0d929fb81c0dd29f388678e719d3b0670f219a3e465f011934344000000000000001dce07036db6d637a381c0d227cb81c0cf27eb81c0cc281381c0c9283381c0c6285381c0c4287381c0c1289381c0bf28b381c0bd28db81c0bb28fb81c0b9292381c0b7294381c0b5296b81c0b3299381c0b129bb81c0af29e381c0ac2a1381c0aa2a3b81c0a72a5b81c0a42a8381c0a22aab81c09f2acb81c09d2aeb81c09b2b0b81c09b2b2381c09b2b3b81c09b2b5381c09b2b6b81c09b2b8381c09c2b9381c09d2bab81c09e2bbb81c09f2bcb81c0a02be381c0a22bf381c0a32c0381c0a52c0b81c0a72c1b81c0aa2c2b81c0ac2c3381c0af2c3b81c0b22c4b81c0b62c5381c0ba2c5b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨32,40,192,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 26434 :=
  Segment.checked (readColumns 256 0x7cb81c02f279381c087438b8dd4e0702d16887438b91bc2e173381c02e277381c02f27a381c02f27cb81c03027eb81c031280b81c032282381c033283b81c034285381c035286b81c036287b81c038288b81c03a289381c03b28a381c03d28ab81c03f28b381c04128bb81c04428bb81c04628bb81c04828bb81c04b28bb81c04e28bb81c05028b381c05328b381c05628ab81c05a28a381c05d289b81c061289381c066288381c06a287b81c06f287381c074286b81c079286381c07e286381c084285b81c089285381c08f284b81c094284381c099283381c09e282b81c0a3281b81c0a7280b81c0ac2803f1f8f87c3c1e0e0702c15fcfa7d3d9ecef77b81c0b457e3d5eaee77381c0b847d3cde6ed76b81c0bc47bbc5e2eb75b81c0c047aba9d4e070314de2e874381c0ca376399cce070344c00000000000000001789c16325459c9016a2345b48a16fa205c8e07021c9d0e0702189d8e0702149e0e0702149e6e0702149eee0702189f4e07021c9fae070220a00e070224a06e070228a0ae070230a10e070234a14e07023ca1ae070244a1ee070250a22e070258a24e070264a28fa7d381c09c38abe9f4e07027ce2cfb7db81c0a338b3edf6e070298e2cfb7db81c0aa38b3edf6e0702bce2afa7d381c0b3389be5f2e0702e4e250b85c160af97cb81c0bf589405dce070314e2b0274381c0ce38bbf9c4e070370e32f718d3bc634e418db81c0de28db81c0da28e381c0d628e381c0d328e381c0d028eb81c0cd28eb81c0ca28eb81c0c728eb81c0c528e381c0c228e381c0c028e381c0bd28db81c0bb28db81c0b928d381c0b728cb81c0b528c381c0b328bb81c0b128ab81c0b028a381c0af289381c0ad288381c0ac287b81c0ab286b81c0ab285381c0aa284381c0aa283381c0aa281b81c0a9280b81c0aa27f381c0aa27db81c0aa27cb81c0aa27b381c0ab279b81c0ac278381c0ad276b81c0ae275381c0af273b81c0b0272381c0b22702d05b8b716baec59cc2100000078381c0d827c381c0d527fb81c0d2282b81c0d0285381c0ce287b81c0cd289b81c0cc28bb81c0cb28d381c0cb28f381c0cb290b81c0ca292381c0cb293b81c0cb294b81c0cb295b81c0cc296b81c0cd297b81c0ce298b81c0cf299b81c0d129a381c0d329ab81c0d629b381c0d929b381c0dd29b38066ce519b3a4668ef198bd465cfc194410635161005428c55a9c1582605629515924c56691159a3c5668d15922c5628a15822455e87156a185568515421054a8415120c53884177381c0d727b381c0d227eb81c0ce281381c0d56ab41a0cd484381c0c7286b81c0c4289381c0c128b381c0be28db81c0bc290381c0b9292b81c0b6295381c0b4297381c0b2299b81c0af29c381c0ac29eb81c0a92a1381c0a62a3b81c0a32a6381c0a12a8381c09e2aab81c09b2acb81c0992aeb81c0972b0b81c0952b2b81c0942b4b81c0942b6381c0942b7b81c0952b9381c0952ba381c0962bbb81c0972bd381c0982be381c0992bf381c09b2c0b81c09c2c1b81c09e2c2b81c0a02c3381c0a22c4381c0a42c5381c0a72c5b81c0aa2c6b81c0ad2c7381c0b02c7b81c0b42c8381c0b82c8381c0bd2c8b81c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨40,48,192,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 26382 :=
  Segment.checked (readColumns 256 0x1fce0700bc9f0e0700bc9e2e07021d0e2e374381c0ca652d16887438b95ba2e174381c02e277b81c02f27a381c02f27cb81c03027f381c031280b81c032282b81c033284381c034285b81c035286b81c036287b81c038288b81c039289b81c03b28ab81c03d28b381c03f28bb81c04128bb81c04328c381c04628c381c04828c381c04b28c381c04d28c381c05028bb81c05328bb81c05628b381c05928ab81c05d28a381c061289381c065288b81c06a287b81c06e287381c073286b81c078286381c07e286381c083285b81c088285381c08e284b81c093283b81c098283381c09d282381c0a2281b81c0a7280b81c0ab27fb81c0af27eb81c0b327dbd1e8ed76b81c0b847cbc9e4ec76381c0bc47bbc5e2eb75b81c0c047a3a9d4e070314de0e874381c0cb375b95cae070348c0000000000000000017e9d164a585a09216b23c5b88c17022c5cae0702249d4e0702209dce0702209e2e0702209eae0702249f0e0702249f6e0702289fce07022ca02e070230a06e070238a0ce07023ca12e070244a16e07024ca1ae070258a1ee070260a22e07026ca24e070278a28fa7d381c0a138a3e9f4e070290e2afa7d381c0a838abe9f4e0702b0e2afa7d381c0b0389be5f2e0702d4e24f97cb81c0ba388c2a1504823e1f0e0703016250076b81c0c738a405cee070340e2efc18c3d4632eb18cb88634e070374a36e070364a36e070354a36e070348a38e07033ca38e070330a38e070324a38e070318a38e070310a36e070304a36e0702fca36e0702f0a34e0702e8a34e0702e0a32e0702d8a30e0702d0a30e0702c8a2ce0702c0a2ae0702b8a26e0702b4a24e0702b0a20e0702aca1ce0702a8a18e0702a4a14e0702a4a10e0702a0a0ae0702a0a06e0702a0a00e0702a09fce0702a09f6e0702a09f0e0702a49ece0702a49e6e0702a89e0e0702ac9dae0702b09d4e0702b49cee0702b89c6e0702c09c0b216e2d45acb8167af8400001c8e0703749e4e07035c9f4e070350a02e070344a0ce07033ca18e070338a20e070330a2ae07032ca32e070328a38e070328a40e070324a46e070324a4ce070324a52e070324a56e070328a5ce07032ca60e07032ca64e070330a68e070334a6ae07033ca6ce070344a70e070350a70e07035ca72e070368a74e070374a74e119cb98670eb19b3c0666f6197bf4655061000054a745589815725455e93157a4055e8e157a3455e8b1572285588915521c550861532185468515021053087178381c0d627bb81c0d127eb81c0cd281b81c0ca284381c0c7286b81c0c4288b81c0c128b381c0be28db81c0bb290381c0b9292381c0b6294b81c0b4297381c0b1299b81c0af29c381c0ac29eb81c0a92a0b81c0a72a3381c0a42a5b81c0a12a8381c09e2aa381c09b2acb81c0992aeb81c0972b0b81c0952b2b81c0942b4381c0942b6381c0952b7b81c0952b8b81c0962ba381c0972bbb81c0972bcb81c0992be381c09a2bf381c09b2c0381c09d2c1b81c09e2c2381c0a02c3381c0a32c4381c0a52c5381c0a72c5b81c0aa2c6381c0ad2c7381c0b12c7b81c0b42c8381c0b82c8381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨32,40,192,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27573 :=
  Segment.checked (readColumns 256 0x7cb81c02a279381c085428a8dd4e0702cd6685428a51bc29173381c02a277381c02a27a381c02a27cb81c02b27eb81c02c280b81c02d282381c02e284381c02f285381c030286b81c031287b81c033288b81c035289b81c03628a381c03828ab81c03a28b381c03c28bb81c03e28c381c04128c381c04328c381c04628c381c04828c381c04b28c381c04e28c381c05128bb81c05428bb81c05728b381c05b28ab81c05f28a381c06428a381c068289b81c06d289b81c072289381c077289381c07c288b81c081287b81c086287381c08c286381c091285b81c096284b81c09b283b81c0a02833f1f8f379b81c0a44823edf6f279381c0a94813e5f2f178b81c0ad480be1f0f078381c0b247f3bddee0702d8df8ee77381c0bb37c3b1d8e070300de8ea75381c0c637739dcee070338c0000000000000001649e15f25058e8f166a2c5a68916ca185bc85171381c083273b81c082275b81c082277381c082279381c08227ab81c08327c381c08427e381c08527f381c086280b81c087282381c089283381c08b284b81c08c285b81c08f286b81c091287b81c094288381c0962893e5f2e070268e26f97cb81c09d389be5f2e070280e28fa7d381c0a4389be5f2e0702a0e24e0702b4a22e0702c8a1cf77bb81c0b7385c160b00803d5eae0702f55dce070310a250574b81c0cd38abfdc4e07036ce2ef818c3c0630e618cb80632e070370a34e070360a34e070354a34e070348a34e07033ca34e070330a34e070328a34e07031ca32e070314a32e070308a32e070300a30e0702f8a2ee0702f0a2ee0702e8a2ce0702e0a2ae0702d8a26e0702d0a24e0702cca20e0702c8a1ee0702c4a1ae0702c0a16e0702bca12e0702b8a0ee0702b4a08e0702b4a04e0702b49fee0702b49fae0702b49f4e0702b49eee0702b89eae0702b89e4e0702bc9dee0702bc9d8e0702c09d2e0702c49cae0702cc9c4e0702d09bcb616d2e45aabc166b0840000001e2e07035c9f4e07034ca02e070344a0ee070338a1ae070334a22e070330a2ce07032ca34e07032ca3ce070328a42e070328a48e07032ca4ee07032ca54e07032ca5ae070330a5ee070334a62e070338a66e07033ca6ae070340a6ee070344a70e070350a72e07035ca74e070368a76e070374a76e119db94676e919cbb866ef319a3e46630056280a570957a7096298159a545689215aa4056c8d15ba2c56e8915ba2056e8615ba1056c8315b20856a8015a1fc5647e1581f455c7c1561ec5527a1521e85e0e070359387c37cb81c0d86c351a8d04a1fd600e070359acd168b2d20ee070320a18e070349a4cb65b2190c4589381c0c128bb81c0be28e381c0ba290b81c0b7293381c0b4295b81c0b1298381c0ae29ab81c0ab29d381c0a829fb81c0a62a2381c0a32a4b81c0a02a6b81c09d2a9381c09a2ab381c0972adb81c0942afb81c0922b1b81c0912b3b81c0902b5b81c08f2b7381c0902b8b81c0912ba381c0922bbb81c0932bd381c0942be381c0952bfb81c0962c0b81c0982c2381c0992c3381c09b2c4381c09d2c5381c09f2c5b81c0a12c6b81c0a42c7b81c0a62c8381c0a92c8b81c0ac2c9b81c0b02ca381c0b32cab81c0b82cab81c0bc2cb381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨32,40,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27339 :=
  Segment.checked (readColumns 256 0x1f2e07009c9e4e0702110827375381c0b259211082746e89c5cce07009c9dce0700a09e6e0700a09f0e0700a49fae0700a4a02e0700a8a08e0700aca0ee0700b0a14e0700b8a18e0700bca1ee0700c4a20e0700c8a24e0700d0a26e0700d8a28e0700e0a2ae0700e8a2ce0700f0a2ce0700f8a2ee070104a2ee07010ca2ee070118a2ee070124a2ee070130a2ee07013ca2ee070148a2ce070154a2ce070164a2ae070174a2ae070188a28e070198a28e0701aca28e0701c0a26e0701d4a24e0701e8a22e0701fca20e070214a1ee070228a1ae07023ca18e070254a14e070268a130381bf9fcf47a381c09e583bf5faf379b81c0a3482bedf6f279381c0a74823edf6f279381c0ac4813c5e2e0702c0e00f078381c0b537ebb9dce0702e8df4ed76b81c0bf37aba9d4e070318ddee773b81c0ce300000000000000005727c57894162a3c5988b1692205ae8516e2105c082172b81c081274b81c081276b81c081278b81c08127a381c08227bb81c08227d381c08327eb81c085280381c086281381c088282b81c089283b81c08b285381c08e286381c090286b81c093287b81c0962883e1f0e070264e22f87c381c09c388be1f0e070280e22e07028ca20e0702a0a1ee0702b0a18e0702c4a0ee0702d89e8e0702f49dce0703109d2e070330a1f0371381c0db389bec628f318a3a462ae318b381c0de28b381c0db28b381c0d728b381c0d428b381c0d228b381c0cf28b381c0cc28b381c0ca28b381c0c728ab81c0c528ab81c0c328a381c0c128a381c0bf289b81c0bd289381c0bb288b81c0b9287b81c0b8287381c0b6286381c0b5285b81c0b4284b81c0b3283b81c0b2282b81c0b2281b81c0b1280381c0b127f381c0b127db81c0b127c381c0b127b381c0b2279b81c0b2278381c0b3276b81c0b4275381c0b5273b81c0b6271b81c0b72702e45b6bc16b2fc59ec5100000000079381c0d727db81c0d3281381c0d0284381c0ce286b81c0cd289381c0cc28bb81c0cb28db81c0cb28fb81c0cb291381c0cb293381c0cb294b81c0cb296381c0cc297381c0cd298b81c0ce299b81c0cf29ab81c0d029bb81c0d129cb81c0d229d381c0d429db81c0d729e381c0da29eb81c0dd29eb8467ae519eba4676ee19cbcd56a229bbe55c9d299c01609a2974216497292459669425a24856a8f15aa3456c8b15b22456c8815b21856c8515aa0c5688215a2045667f1589f85607d1571f05587c1549ec54e7a1509ec5e0e07036db6d54c9f51f4e070361b0d46a33d1e81580b81c0d66b345a2cb483b81c0d46a3399cc7486b81c0c4289b81c0c028c381c0bd28eb81c0ba291381c0b7293b81c0b3296381c0b0298b81c0ad29b381c0ab29db81c0a82a0381c0a62a2b81c0a42a5381c0a12a7b81c09f2aa381c09c2ac381c09a2aeb81c0982b0b81c0962b2b81c0942b4b81c0932b6b81c0922b8381c0922b9b81c0932bb381c0942bcb81c0942be381c0952bf381c0962c0b81c0972c1b81c0992c3381c09a2c4381c09c2c5381c09e2c6381c0a02c7381c0a22c7b81c0a42c8b81c0a72c9381c0a92ca381c0ac2cab81c0b02cb381c0b32cbb81c0b82cc381c0bc2cc381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨40,48,192,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27545 :=
  Segment.checked (readColumns 256 0x1fce0700a89f0e0700a89e2e0702150a2a374381c0ca652cd6685428a55ba29173b81c02a277b81c02a27a381c02a27cb81c02b27f381c02c280b81c02d282b81c02e284381c02f285b81c030286b81c031288381c033289381c034289b81c03628ab81c03828b381c03a28bb81c03c28c381c03e28c381c04128cb81c04328cb81c04528cb81c04828cb81c04b28cb81c04e28c381c05128c381c05428c381c05728bb81c05b28b381c05f28ab81c06428a381c068289b81c06d289b81c071289381c076288b81c07b288381c081287b81c086287381c08b286381c090285b81c096284b81c09a283b81c09f282b81c0a42823edf6f279381c0a94813e5f2f178b81c0ad4803e1f0f078381c0b247f3bddee0702d8df6ed76b81c0bb37c3b1d8e070304de6e974b81c0c7376b99cce070340c00000000000000001689f16025859291167a345aa8b16da245c087172381c086274381c085276381c085278381c085279b81c08627b381c08627d381c08727eb81c08827fb81c08a281381c08b282b81c08d283b81c08f284b81c091286381c093287381c096287b81c098288be1f0e07026ce24f97cb81c09f3893e5f2e070288e24f97cb81c0a63893e5f2e0702a8e22f87c381c0ae388381c0b3286bd9ece0702e4e1504823fdfef57ab81c0bf585c25dae070318e230374381c0cf38abf462cf618bbb462ee418c380630e07036ca32e07035ca32e070350a32e070344a32e070338a32e07032ca32e070324a32e070318a32e070310a30e070304a30e0702fca2ee0702f4a2ce0702e8a2ce0702e0a2ae0702d8a28e0702d0a26e0702cca22e0702c4a20e0702c0a1ce0702bca18e0702b8a16e0702b4a10e0702b0a0ce0702b0a08e0702aca04e0702ac9fee0702ac9f8e0702ac9f4e0702ac9eee0702b09e8e0702b09e4e0702b49dee0702b49d8e0702b89d2e0702bc9cae0702c09c4e0702c89bcb416d2d85aab9167af84000001cae0703749e8e0703589f8e070348a06e070340a12e070338a1ce070330a26e07032ca30e070328a38e070328a3ee070324a46e070324a4ce070324a52e070328a58e070328a5ee07032ca62e07032ca68e070330a6ce070334a70e070338a72e07033ca76e070344a78e070350a7ae07035ca7ce070368a7ce070378a7ce219f39867aea19dbbc672f519b3ec6650254a80a590b56a6895e97158a5056491159a3c5688c15aa2856a8815aa1c56a8515a21056882159a04564801581f855e7d1569f05567b1541ec5447b179381c0da6d351347d47d381c0d86c351a8cf48a05602e07032ca0ee070351a8ce6732d96c7586381c0c4289381c0c128bb81c0bd28e381c0ba290b81c0b7293381c0b4295b81c0b0298381c0ad29ab81c0ab29cb81c0a829f381c0a52a1b81c0a32a4381c0a02a6b81c09d2a9381c09a2ab381c0972adb81c0952afb81c0932b1b81c0912b3b81c0902b5b81c08f2b7381c0902b8b81c0912ba381c0922bbb81c0932bd381c0942be381c0952bfb81c0972c0b81c0982c1b81c09a2c2b81c09b2c4381c09d2c4b81c09f2c5b81c0a12c6b81c0a42c7b81c0a72c8381c0a92c8b81c0ad2c9381c0b02ca381c0b42cab81c0b82cab81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨40,48,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27301 :=
  Segment.checked (readColumns 256 0x1fce0700a09f0e0702110827378b81c0844209cdd0e07032592b259211082756e89c5cee07009c9dee0700a09e8e0700a09f2e0700a49fae0700a4a02e0700a8a0ae0700aca10e0700b0a14e0700b8a1ae0700bca1ee0700c0a22e0700c8a26e0700d0a28e0700d8a2ae0700e0a2ce0700e8a2ee0700f0a2ee0700f8a2ee070104a30e07010ca30e070118a30e070124a2ee070130a2ee070138a2ee070148a2ee070154a2ce070164a2ae070174a2ae070188a28e070198a28e0701aca28e0701bca26e0701d0a24e0701e8a22e0701fca20e070210a1ee070224a1ae07023ca16e070250a1504823fdfef57ab81c099584381c09e283bf5faf379b81c0a3482bedf6f279381c0a7481be9f4f178b81c0ac480bc1e0e0702c0dfeef77b81c0b537e3b9dce0702e8df2ec76381c0c037a3a9d4e07031cddae673381c0cf30000000000000000058a8057c96163a4059c8d16a2285b28816f2185c6e0702149cee0702109d6e0702109dce0702109e4e0702109eae0702149f0e0702189f6e07021c9fce070220a02e070228a06e070230a0ce070238a10e070240a14e070248a18e070254a1ae07025ca1ef77bb81c09a3883e1f0e070278e20f87c381c0a13883e1f0e070294e1ee0702a4a1ce0702b8a16e0702cca0ce0702e09e6e0702f89dae0703189d0e07033ca1f011893e4626f0189b9c628e118ab81c0dd28ab81c0d928ab81c0d628ab81c0d328b381c0d028ab81c0ce28ab81c0cb28ab81c0c928ab81c0c628a381c0c428a381c0c2289b81c0bf289b81c0bd289381c0bb288b81c0b9288381c0b8287b81c0b6287381c0b5286381c0b3285381c0b2284b81c0b1283b81c0b0282b81c0b0281381c0af280381c0af27eb81c0af27db81c0af27c381c0af27ab81c0b0279b81c0b0278381c0b1276b81c0b2275381c0b2273b81c0b4271b81c0b52702dc5b8b916baf05a2c010000000072b81c0dd27a381c0d627eb81c0d2282381c0d0285381c0cd287b81c0cc28a381c0cb28cb81c0ca28eb81c0ca290b81c0ca292381c0ca294381c0ca295b81c0ca297381c0cb298381c0cb299b81c0cc29ab81c0cd29bb81c0ce29cb81c0cf29db81c0d029e381c0d229f381c0d529fb81c0d82a0381c0db2a0381c0de2a0388680e619fbac67cef19e3d552a129cbed589c29ac095c992984296096292c6562932592405668e159a305688a15a2205688615a21456684159a0856481158a0055e7f1571f85587d1551f05507b1529e853e7b179381c0da6d3512c7e47db81c0d76bb4da6ce481381c0d56ab41a0ca484381c0d369b359ac6486b81c0c3289b81c0c028c381c0bd28eb81c0b9291381c0b6293b81c0b3296381c0b0298b81c0ad29b381c0ab29db81c0a82a0381c0a62a2b81c0a42a5381c0a12a7b81c09f2a9b81c09c2ac381c09a2ae381c0982b0b81c0962b2b81c0942b4b81c0932b6381c0922b8381c0932b9b81c0932bb381c0942bcb81c0952be381c0962bf381c0972c0b81c0982c1b81c0992c2b81c09b2c4381c09c2c5381c09e2c6381c0a02c7381c0a22c7b81c0a42c8b81c0a72c9381c0aa2ca381c0ad2cab81c0b02cb381c0b42cbb81c0b82cc381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨32,40,224,240,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 27037 :=
  Segment.checked (readColumns 256 0x1f2e0700b89e6e0700b89d4e0702d16887438b51bc2d173381c02d277381c02d27ab81c02e27d381c02e27fb81c02f281b81c030283b81c031285381c032286b81c033288381c034289b81c03528ab81c03728c381c03928d381c03a28db81c03c28eb81c03e28f381c04028fb81c043290381c045290381c047290b81c04a290b81c04d290b81c050290381c053290381c05628fb81c05928eb81c05d28db81c06028d381c06428c381c06828b381c06d28a381c071289381c076288381c07a287381c07f286b81c084285b81c089285381c08e284381c093283b81c098282b81c09d281b81c0a2280b81c0a727fbedf6f77bbbddee0702b15f8e0702c49f4f379bb5dae0702d91eef178badd6e0702ed1e8ef77ba9d4e0703051e2e874381c0c8376399cce070340c000000000000000000178a016326059c9416aa405b68e1702305c8e07022c9d0e0702289d8e0702289e0e0702289e6e0702289eee07022c9f4e07022c9fae0702309fee070238a04e07023ca0ae070244a0ee07024ca12e070254a16e07025ca1ae070268a1cf77bb81c09d387bddeee070280e20f87c381c0a33883e1f0e07029ce20f87c381c0ab387bddeee0702bce1ae0702d0a14f57ab81c0b9379b81c0bf276b81c0c6274381c0ce288c05c4e070370e26fa18abc862ce618bb8062ee070370a30e070360a32e070354a32e070344a34e070338a34e070330a34e070324a34e070318a34e070310a34e070304a34e0702fca34e0702f0a32e0702e8a32e0702e0a30e0702d4a30e0702cca2ee0702c4a2ce0702bca2ae0702b8a28e0702b0a26e0702a8a22e0702a4a20e0702a0a1ce07029ca18e070298a14e070294a10e070294a0ae070290a06e070290a02e0702909fce07028c9f8e07028c9f2e0702909eee0702909e8e0702909e2e0702909dce0702949d8e0702989d0e07029c9cae0702a09c4e0702a49bcaa16cab05a6af163acc4001e2e0703609f4e070350a04e070344a10e070338a1ce07032ca26e070320a30e070318a38e07030ca40e070304a48e0702fca4ee0702f4a56e0702f0a5ce0702f0a60e0702f0a66e0702f0a6ae0702f4a70e0702f8a74e0702fca76e070304a7ae07030ca7ce070318a7ee070324a80e070330a82e07033ca84e070348a84e070358a82e070364a82e070374a80e219f39867aec19d3c466ef8199bfc65b091000000000000000077381c0db6db58dece070365b2d56ab451f8e07035daed269335204e070355aad06832920ee070351a8ce6732d96c7586381c0c5288b81c0c228b381c0bf28db81c0bd28fb81c0ba292381c0b8294b81c0b6297381c0b4299b81c0b229bb81c0af29e381c0ad2a0b81c0ab2a3381c0a82a5b81c0a62a7b81c0a32aa381c0a12ac381c09f2ae381c09c2b0381c09b2b2381c0992b3b81c0982b5381c0982b6b81c0982b8381c0982b9b81c0992bb381c0992bcb81c09a2bdb81c09b2beb81c09c2c0381c09e2c1381c09f2c2381c0a12c3381c0a32c4381c0a52c4b81c0a82c5b81c0aa2c6381c0ad2c6b81c0b12c7381c0b42c8381c0b82c8381c0bd2c8b81c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨32,40,240,256,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27042 :=
  Segment.checked (readColumns 256 0x1f2e0700bc9e4e07021d0e2e375381c0b45a21d0e2e46f0b45cce0700b49dce0700b49eae0700b89f4e0700b89fee0700bca06e0700bca0ee0700c0a16e0700c4a1ce0700c8a22e0700cca28e0700d4a2ee0700d8a32e0700e0a36e0700e4a3ae0700eca3ee0700f4a40e0700fca44e070104a46e070110a48e070118a48e070124a4ae07012ca4ae070138a4ae070144a48e070150a48e07015ca44e07016ca42e07017ca3ee070188a3ae070198a34e0701aca30e0701bca2ce0701cca28e0701e0a22e0701f4a1ee070204a1ae070218a16e07022ca14e070240a10e070254a0ce070268a08e07027ca02e0702909fee0702a49fafb7dbe5f2f57abb9dce0702bd9f4e0702d09eef178badd6e0702e91e8ef77ba9d4e0703011e0ec763a1d0e07031d1d6e572b81c0cf30000000000000000000005c29c58a9d166a605a89416d2485be90172381c08f274381c08f275b81c08f277b81c08f279381c08f27ab81c09027c381c09127db81c09227f381c094280b81c095281b81c097282b81c099283381c09c283bcde6e07027ce10f47a381c0a1384381c0a5284381c0a8283b81c0ac282b81c0b0280b81c0b527b381c0ba278381c0bf276381c0c6274381c0ce271381c0dc284404618f71873ac620e3189381c0de289b81c0da28a381c0d728ab81c0d428ab81c0d128b381c0ce28b381c0cb28bb81c0c828bb81c0c628bb81c0c328bb81c0c128bb81c0be28bb81c0bc28bb81c0b928b381c0b728b381c0b528ab81c0b328ab81c0b128a381c0af289b81c0ad289381c0ab288b81c0a9287b81c0a8287381c0a6286381c0a5285b81c0a4284b81c0a4283381c0a3282381c0a2281381c0a2280381c0a227eb81c0a127db81c0a127cb81c0a127b381c0a1279b81c0a1278b81c0a2277381c0a2275b81c0a2274381c0a3272b81c0a42702945baa616baa059ea9161ab056eb21078b81c0d827db81c0d4281381c0d0284b81c0cd287b81c0c928a381c0c528cb81c0c028eb81c0ba291381c0b6292b81c0b4294b81c0b3296381c0b3298381c0b3299b81c0b429ab81c0b429c381c0b529d381c0b729e381c0b829f381c0ba2a0381c0bd2a1381c0bf2a1b81c0c22a2381c0c52a2b81c0c82a3381c0cb2a3381c0ce2a3381c0d22a3381c0d52a3381c0d92a2b81c0dd2a2384684e61a03ac67cf119dbdc66efe198c1c64f151000000000000076b81c0db6db58deae070365b2d137db81c0d76bb34e00e070355aad06832920ae070351a8ce6731d214e070314a1ce070345a2ca653198cc2589b81c0c028bb81c0bd28e381c0bb290b81c0b9292b81c0b7295381c0b5297b81c0b429a381c0b229cb81c0b029f381c0ae2a1b81c0ac2a4381c0ab2a6381c0a92a8b81c0a62aab81c0a42ad381c0a22af381c0a12b1381c09f2b2b81c09e2b4b81c09d2b6381c09d2b7b81c09c2b9381c09d2ba381c09d2bbb81c09d2bd381c09e2be381c09f2bf381c0a02c0b81c0a12c1b81c0a32c2b81c0a52c3381c0a72c4381c0a92c5381c0ac2c5b81c0ae2c6b81c0b22c7381c0b52c7b81c0b92c8381c0bd2c8b81c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨40,48,224,240,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 27075 :=
  Segment.checked (readColumns 256 0x7f381c02f27c381c02e278b81c087438b8dd2e07032994b45a21d0e5a2d0b59ba2d174381c02d277b81c02d27ab81c02e27d381c02e27fb81c02f281b81c030283b81c031285b81c032287381c033288b81c034289b81c03528b381c03728c381c03928d381c03a28e381c03c28eb81c03e28fb81c040290381c043290381c045290b81c047290b81c04a291381c04d290b81c050290b81c052290b81c056290381c05928f381c05d28e381c06028d381c06428c381c06828b381c06d28a381c071289381c075288381c07a287381c07f286b81c084285b81c089285381c08e284381c093283381c098282b81c09d281381c0a2280381c0a727f381c0ac27e3e1f0f57abb9dce0702c55f2e0702d89eef178badd6e0702f11e8ef77ba9d4e0703091e0e874381c0c9375395cae070344c000000000000000000017ca11642685a09516ba485b8901702385cce0702349d4e0702349dae0702349e2e0702349e8e0702349f0e0702389f6e07023c9fae070240a00e070244a06e07024ca0ae070254a10e07025ca14e070264a16e070270a1af67b381c09e3873ddeee070284e1ef77bb81c0a5387bddeee0702a0e1ef77bb81c0ac3873ddeee0702c0e18f67b381c0b5384bd1e8e0702e8de4e0703009d8e07031c9cee070340a20ff1893e0626ef18a39062ae070378a2ce070368a2ee07035ca30e070350a30e070340a32e070334a32e07032ca32e070320a32e070314a32e07030ca32e070300a32e0702f8a32e0702eca30e0702e4a30e0702dca2ee0702d0a2ee0702c8a2ce0702c0a2ae0702b8a28e0702b4a26e0702aca24e0702a4a22e0702a0a1ee070298a1ae070294a16e070294a12e070290a0ee07028ca0ae07028ca04e07028ca00e0702889fce0702889f6e0702889f2e0702889ece0702889e6e07028c9e2e07028c9dce0702909d6e0702909d0e0702949cae0702989c0a716eaa45b0ab168ab458ab110072b81c0dd279b81c0d727e381c0d3282381c0d0285381c0cd288381c0ca28ab81c0c728cb81c0c428f381c0c2291381c0bf293381c0bd294b81c0bc296381c0bb297b81c0ba299381c0ba29ab81c0ba29bb81c0bb29d381c0bc29e381c0bd29f381c0bf29fb81c0c12a0b81c0c42a1381c0c72a1b81c0ca2a2381c0cd2a2381c0d02a2b81c0d32a2381c0d72a2381c0db2a1b80684e31a0ba067eed19e3cc672fa19a40465d0b100000000000000077b81c0db6db54deee070361b0d037eb81c0d76bb49a4cd481381c0ca283b81c0c7286381c0c4288b81c0c228ab81c0bf28d381c0bc28fb81c0ba292381c0b7294381c0b5296b81c0b3299381c0b129bb81c0af29e381c0ad2a0b81c0ab2a2b81c0a92a5381c0a62a7b81c0a42a9b81c0a12abb81c09f2ae381c09d2b0381c09b2b1b81c09a2b3b81c0992b5381c0992b6b81c0982b8381c0992b9b81c0992bb381c09a2bc381c09a2bdb81c09b2beb81c09d2bfb81c09e2c1381c0a02c2381c0a12c3381c0a32c3b81c0a62c4b81c0a82c5381c0ab2c6381c0ae2c6b81c0b12c7381c0b52c7b81c0b92c8381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨40,48,240,256,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 27044 :=
  Segment.checked (readColumns 256 0x7eb81c03027c381c02f278b81c087438b8dd0e07032994b45a21d0e2e56e8b85d0e0700b89dee0700b89eae0700b89f6e0700b89fee0700bca08e0700bca10e0700c0a16e0700c4a1ee0700c8a24e0700cca2ae0700d4a2ee0700d8a32e0700e0a38e0700e4a3ce0700eca3ee0700f4a42e0700fca44e070104a46e070110a48e070118a4ae070124a4ae07012ca4ae070138a4ae070144a4ae070150a48e07015ca46e07016ca42e07017ca3ee070188a3ae070198a36e0701aca30e0701bca2ce0701cca28e0701e0a22e0701f0a1ee070204a1ae070218a16e07022ca12e070240a0ee070254a0ce070268a06e07027ca02e0702909fee0702a89f8e0702bc9f2e0702d09ece0702e89e6ee773a5d2e0703051deeb75b9dcee0703211d4e572b81c0d1300000000000000000000005da9c58e9e167a685ac9616da505c093172b81c092274b81c092276381c092278381c092279b81c09327b381c09427cb81c09527e381c09627fb81c098280b81c099281b81c09b282b81c09e2833cde6e070280e0ef379b81c0a3383bcde6e070298e0ee0702a8a0ce0702b8a08e0702c89fee0702d89e8e0702ec9dee0703049d6e0703209cee070344820d00185bd061ae8187b84620e070374a24e070364a26e070358a26e07034ca28e070340a2ae070334a2ae070328a2ce07031ca2ce070314a2ce070308a2ce070300a2ce0702f4a2ce0702eca2ae0702e4a2ae0702d8a2ae0702d0a28e0702c8a26e0702c0a26e0702b8a24e0702b0a22e0702a8a20e0702a0a1ce07029ca1ae070298a16e070290a14e07028ca10e07028ca0ce070288a06e070284a02e0702849fee0702809fae0702809f4e0702809f0e0702809eae0702809e4e0702809e0e0702809dae0702849d4e0702849cee0702889c8e07028c9c0a416e2945aaa61662a0582ab15b2c05cae0703749e8e07035c9fae07034ca08e07033ca16e070330a20e070320a2ce07030ca36e0702f8a3ee0702e0a46e0702d4a4ee0702cca56e0702c8a5ce0702c4a62e0702c8a68e0702c8a6ee0702cca74e0702d0a78e0702d4a7ce0702dca80e0702e4a84e0702eca88e0702f4a8ae070300a8ce07030ca90e070318a90e070324a92e070330a92e07033ca92e07034ca92e07035ca90e070368a8ee070378a8ce31a23a0684ed1a03cc678f919c4046650a1934644000000000001dee07036db6d537b381c0d86c340df8e070359accc380b81c0d56ab3d9ec9482b81c0d46a3399cc7485381c0d26932d96c4487381c0c2289381c0c028bb81c0bd28db81c0bb290381c0b9292b81c0b7294b81c0b5297381c0b3299b81c0b229c381c0b029eb81c0ae2a1381c0ad2a3b81c0ab2a6381c0a92a8381c0a72aab81c0a52acb81c0a32aeb81c0a12b0b81c09f2b2b81c09e2b4381c09e2b5b81c09d2b7381c09d2b8b81c09d2ba381c09d2bbb81c09e2bcb81c09f2be381c09f2bf381c0a12c0381c0a22c1381c0a32c2381c0a52c3381c0a72c4381c0aa2c4b81c0ac2c5b81c0af2c6381c0b22c6b81c0b62c7b81c0b92c8381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨32,40,224,240,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26506 :=
  Segment.checked (readColumns 256 0x7cb81c029279b81c085428a4dd6e0702cd6685428a51ba28173381c028277381c02927a381c02927d381c02a27f381c02a281381c02b283381c02c285381c02d286b81c02e288381c02f289381c03128a381c03228b381c03428c381c03628d381c03828db81c03a28e381c03c28eb81c03e28eb81c04128eb81c04328f381c04628eb81c04828eb81c04b28eb81c04e28e381c05128db81c05528d381c05928cb81c05c28bb81c06028b381c06528a381c069289b81c06e289381c072288381c077287b81c07c287381c081286b81c086286381c08b285381c090284381c095283381c09a282c0a0500803edf6f279381c0a0681bf9fcfa7d3c5e2e070295602f87c3c1e0e0702a91fef77bbbddee0702bd1f8f57abb9dce0702d11f2f2793b1d8e0702e91eceb75b81c0bf3793a5d2e070318ddae673381c0cf300000000000000000005ba7c58696165a485a48e16c2305ba8a171381c088273381c088275381c087276b81c087278b81c08827a381c08827bb81c08927d381c08a27eb81c08b27fb81c08d281381c08e282381c090283b81c093284381c095284b81c098285bd5eae07026ce16f57ab81c09e385bd5eae070284e14e070294a12e0702a4a0ce0702b4a02e0702c89ece0702e09e2e0702f89d8e0703149d0e0703349c4e070370820efc185bbc61ae6187b84620e070374a22e070364a24e070358a24e07034ca24e070344a26e070338a26e07032ca26e070324a26e070318a24e070310a24e070308a24e070300a22e0702f8a22e0702f0a20e0702e4a1ee0702e0a1ee0702d8a1ce0702d0a1ae0702c8a18e0702c4a14e0702bca12e0702b8a0ee0702b4a0ae0702b4a06e0702b0a00e0702b09fce0702b09f8e0702ac9f2e0702ac9eee0702ac9eae0702ac9e4e0702b09dee0702b09dae0702b49d4e0702b49cee0702b89c8e0702bc9c0b016eac85b2b416a2e0594be10000078b81c0d827db81c0d4281b81c0d1284b81c0ce287b81c0cc28ab81c0ca28d381c0c828f381c0c6291381c0c4293381c0c3295381c0c2296b81c0c1298381c0c0299b81c0c029b381c0c029c381c0c029db81c0c129eb81c0c229fb81c0c32a0381c0c52a1381c0c82a1b81c0cb2a2381c0ce2a2381c0d12a2b81c0d42a2b81c0d72a2b81c0db2a2380686e31a13a0680ed19f3cc676f919c400665091934604000000000000001dee07036db6d637bb81c0d86c340dfce070359accc382381c0d56ab3d9ec9484b81c0c6287381c0c3289b81c0c028c381c0be28eb81c0bb291381c0b8293b81c0b6295b81c0b4298381c0b229ab81c0b029d381c0af29fb81c0ad2a2381c0ab2a4b81c0a92a7381c0a72a9381c0a62abb81c0a42adb81c0a22afb81c0a02b2381c09f2b3b81c09d2b5b81c09c2b7381c09c2b8b81c09c2ba381c09c2bbb81c09c2bd381c09c2beb81c09d2bfb81c09d2c1381c09e2c2381c09f2c3381c0a12c4381c0a22c5381c0a42c6381c0a62c7381c0a92c7b81c0ab2c8b81c0ae2c9381c0b12c9b81c0b52ca381c0b82cab81c0bd2cb381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨32,40,240,256,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 26480 :=
  Segment.checked (readColumns 256 0x7cb81c02a279381c085428a4dd4e0702cd6685428a51ba29173381c029277381c02927a381c02927d381c02927fb81c02a281b81c02a283b81c02b285381c02c287381c02d288b81c02f289b81c03028b381c03128c381c03328d381c03528db81c03728eb81c03928f381c03b28fb81c03d290381c03f290b81c042290b81c044290b81c047290b81c04a290b81c04d290381c05028fb81c05328f381c05728eb81c05b28db81c05f28cb81c06328c381c06728b381c06b28a381c070289b81c075288b81c079288381c07e287381c083286b81c088285b81c08d284b81c093283b81c098282b81c09d281b81c0a2280bf1f8f87c3c1e0e07029d5fce0702b49f8f57abb9dce0702c91f2f2793b1d8e0702e11ecf0783add6e0702f91e4e974b81c0c5376399cce070338c0000000000000000000016aa4161268596951692485b08f16ea385c08d172b81c08c274b81c08c276b81c08d278381c08d279b81c08e27b381c08f27cb81c09027e381c09127f381c093280381c095281381c097281b81c09a2823c9e4e070274e08e070280a06e07028ca04e0702989fee0702a89f4e0702bc9ece0702cc9e4e0702e49dee0702f89d8e0703149d0e0703389c4e070370800208eb184390614e0185b81c0dc286381c0d9286b81c0d6287381c0d3287381c0d1287b81c0ce287b81c0cb287b81c0c9287b81c0c7287b81c0c4287b81c0c2287b81c0c0287381c0bd287381c0bb287381c0b9286b81c0b7286381c0b5285b81c0b3285b81c0b2285381c0b0284381c0ae283b81c0ad282b81c0ac282381c0ab281381c0ab27fb81c0aa27eb81c0aa27db81c0a927cb81c0a927bb81c0a927a381c0a9279381c0a9277b81c0a9276b81c0aa275381c0aa273b81c0ab272381c0ab2702b05baae16cabc5a8b21652d840001e4e0703609f8e07034ca08e070340a14e070334a20e07032ca2ce070320a36e070314a3ee070308a48e0702fca50e0702f4a56e0702eca5ee0702e8a64e0702e4a6ae0702e4a70e0702e4a76e0702e4a7ae0702e8a7ee0702eca82e0702f4a86e0702fca8ae070308a8ce070310a8ee07031ca90e070328a92e070334a94e070340a94e070350a92e07035ca92e07036ca90e01a3b8c68ce81a23b4684f319fbe46770019ac24659161000000000000077381c0db6db54dece070361b0cf37eb81c0d66b32ce04e070351a8c8383b81c0d369b3198c5486381c0d26932d96c3488381c0d06832190c048ab81c0be28d381c0bc28f381c0b9291b81c0b7294381c0b5296381c0b3298b81c0b229b381c0b029db81c0af2a0b81c0ae2a3381c0ac2a5b81c0ab2a8381c0a92aa381c0a82acb81c0a62aeb81c0a52b0b81c0a32b2b81c0a22b4b81c0a12b6b81c0a02b8381c0a02b9b81c0a02bb381c09f2bcb81c0a02bdb81c0a02bf381c0a02c0381c0a12c1b81c0a22c2b81c0a32c3b81c0a42c4b81c0a62c5b81c0a82c6b81c0aa2c7381c0ac2c8381c0af2c8b81c0b22c9381c0b52ca381c0b92cab81c0bd2cab81c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨40,48,224,240,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 26526 :=
  Segment.checked (readColumns 256 0x1fce0700a89f0e0702150a2a378b81c085428a4dd2e07032994b359a150a2956ea0d0628274381c029277b81c02927ab81c02927d381c02a27fb81c02a281b81c02b283b81c02c285381c02d286b81c02e288381c02f289b81c03128ab81c03228bb81c03428cb81c03628d381c03828db81c03a28e381c03c28eb81c03e28f381c04028f381c04328f381c04628f381c04828f381c04b28eb81c04e28eb81c05128e381c05528d381c05928cb81c05c28bb81c06028b381c06528a381c069289b81c06d289381c072288381c077287b81c07c287381c081286b81c086285b81c08b285381c090284381c095283381c09a282381c09f281381c0a42803e1f0f078381c0aa47f3d9ecef77b81c0af47e3d5eaee77381c0b447cbc9e4ec76381c0ba47aba9d4e070300de2e874381c0c7375b95cae070344c0000000000000000000174a0162a6059a9316a2405b28e16fa305c6e07022c9cee07022c9d6e0702289dee07022c9e4e07022c9eae0702309f0e0702349f6e0702389fce07023ca00e070244a06e07024ca0ae070254a0ee07025ca10e070268a12f47a381c09c3853d5eae070280e14f57ab81c0a3384b81c0a7284381c0ab282b81c0af280381c0b427ab81c0b9278381c0bf275b81c0c7273b81c0d020083be4616ec186b9061ce0187b81c0db288381c0d8288b81c0d5288b81c0d2288b81c0d0289381c0cd289381c0ca289381c0c8289381c0c5288b81c0c3288b81c0c1288b81c0bf288381c0bd288381c0ba287b81c0b8287381c0b6287381c0b5286b81c0b3286381c0b1285b81c0b0284b81c0ae284381c0ad283381c0ac282381c0ab281381c0ab280381c0ab27eb81c0aa27db81c0aa27cb81c0aa27b381c0aa27a381c0aa278b81c0aa277b81c0ab276381c0ab274b81c0ac273381c0ad271b81c0ae2702bc5b8b116c2cc5a4b61642f440001cae0703749e8e07035c9fae07034ca0ae070340a16e070334a22e07032ca2ce070324a36e07031ca40e070314a48e07030ca50e070308a56e070304a5ee070300a64e0702fca6ae0702fca70e0702f8a74e0702fca7ae0702fca7ee070300a82e070304a84e07030ca88e070318a8ae070324a8ce070330a8ee07033ca90e070348a90e070354a90e070364a8ee070370a8ee01a3394688ea1a13bc680f519ebec67302199c3064b1d10000000000000078381c0da6d350df0e070361b0cf37f381c0d66b345a2cb482381c0d46a3399cc8484b81c0d369b3198c5487381c0d168b2994c2489b81c0c028c381c0bd28e381c0bb290b81c0b8293381c0b6295b81c0b4297b81c0b229a381c0b029cb81c0af29f381c0ad2a1b81c0ab2a4381c0a92a6b81c0a72a9381c0a62ab381c0a42adb81c0a22afb81c0a02b1b81c09f2b3b81c09e2b5b81c09d2b7381c09c2b8b81c09c2ba381c09c2bbb81c09c2bd381c09c2beb81c09d2bfb81c09e2c1381c09f2c2381c0a02c3381c0a12c4381c0a32c5381c0a52c6381c0a72c7381c0a92c7b81c0ab2c8b81c0ae2c9381c0b22c9b81c0b52ca381c0b92cab81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨40,48,240,256,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 26477 :=
  Segment.checked (readColumns 256 0x1fae0700ac9f0e0702150a2a378b81c085428a8dd0e07032994b359a150a2956e8a45d0e0700a49dee0700a49eae0700a49f4e0700a49fee0700a8a06e0700aca0ee0700aca16e0700b0a1ce0700b4a22e0700bca28e0700c0a2ce0700c4a30e0700cca34e0700d4a38e0700dca3ae0700e4a3ee0700eca40e0700f4a40e0700fca42e070108a42e070110a42e07011ca42e070128a42e070134a42e070140a40e07014ca3ce07015ca3ae07016ca36e07017ca34e07018ca30e07019ca2ce0701aca28e0701c0a26e0701d4a22e0701e4a1ee0701f8a1ce07020ca18e070220a16e070234a12e07024ca0ee070260a0ae070274a04e070288a00e07029c9fcfa7d3d9ecef77b81c0ad57dbd1e8ed76b81c0b347c3c9e4ec76381c0b947abbddeea75381c0bf478ba1d0e07031cdd6e572b81c0d0300000000000000000000005c29458a9c166a5c5a69416ca485bc91171b81c090273b81c090275381c090277381c090278b81c09027a381c09127bb81c09227d381c09427e381c09527fb81c097280381c099281381c09c281381c09e281381c0a1281381c0a5280381c0a827f381c0ac27cb81c0b027ab81c0b5279381c0ba277381c0c0275b81c0c7273b81c0d020000823a460ee3184380614e07036ca16e070360a18e070354a1ae070348a1ae070340a1ae070334a1ce07032ca1ce070320a1ce070318a1ce07030ca1ce070304a1ce0702fca1ae0702f4a1ae0702e8a18e0702e0a18e0702d8a16e0702d0a14e0702cca12e0702c4a10e0702bca0ee0702b8a0ce0702b0a08e0702aca06e0702a8a02e0702a49fee0702a49f8e0702a09f4e0702a09f0e0702a09ece0702a09e6e0702a09e2e0702a09dce0702a09d8e0702a09d2e0702a49cce0702a49c6e0702a89c0ab16e2b45b0ae1692c4590b6100072b81c0dd27a381c0d627f381c0d3282b81c0cf286381c0cd289381c0ca28bb81c0c728e381c0c4290b81c0c1292b81c0be294b81c0bc296b81c0ba298b81c0b929a381c0b829bb81c0b729d381c0b729e381c0b829fb81c0b92a0b81c0ba2a1b81c0bb2a2b81c0bd2a3b81c0c02a4381c0c22a5381c0c52a5b81c0c82a6381c0cb2a6381c0ce2a6381c0d22a6381c0d52a6381c0d92a5b81c0dd2a5384692e51a43a868cef1a1bd4680fc19e40c66d0c1964644000000000001e0e070369b4d437bb81c0d76bb38dfae070355aaca381381c0d46a31ce0ee07034da6cc66315218e070345a2ca65309220e070341a0c86430122ae0702f8a32e0703399cc562b0180bb58f381c0b9291381c0b7293b81c0b5296381c0b3298381c0b129ab81c0b029db81c0af2a0381c0ad2a2b81c0ac2a5381c0ab2a7b81c0a92aa381c0a82ac381c0a62aeb81c0a52b0b81c0a42b2b81c0a22b4b81c0a12b6381c0a12b7b81c0a02b9b81c0a02bab81c0a02bc381c0a02bdb81c0a02bf381c0a12c0381c0a12c1b81c0a22c2b81c0a42c3b81c0a52c4b81c0a62c5b81c0a82c6381c0aa2c7381c0ad2c8381c0b02c8b81c0b32c9381c0b62c9b81c0ba2ca381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨32,48,192,256,32768,98304⟩ := (cutF 65536 (cutF 49152 (cutB 224 b0_ok (cutF 40960 b1_ok b2_ok)) (cutB 224 (cutF 57344 b3_ok b4_ok) (cutA 40 b5_ok b6_ok))) (cutF 81920 (cutB 224 (cutF 73728 (cutA 40 b7_ok b8_ok) (cutA 40 b9_ok b10_ok)) (cutF 73728 (cutA 40 b11_ok b12_ok) (cutA 40 b13_ok b14_ok))) (cutB 224 (cutF 90112 (cutA 40 b15_ok b16_ok) (cutA 40 (cutF 94208 b17_ok b18_ok) (cutF 94208 b19_ok b20_ok))) (cutF 90112 (cutA 40 (cutB 240 b21_ok b22_ok) (cutB 240 b23_ok b24_ok)) (cutA 40 (cutB 240 b25_ok b26_ok) (cutB 240 b27_ok b28_ok))))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
