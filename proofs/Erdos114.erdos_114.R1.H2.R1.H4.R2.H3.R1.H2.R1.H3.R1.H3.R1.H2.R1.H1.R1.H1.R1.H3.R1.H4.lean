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
def b0 : Box := ⟨32,40,256,272,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26950 :=
  Segment.checked (readColumns 256 0x1f0e0700bc9e4e070221102f375381c0b45a21d0e2e46f0b85cce0700b89dce0700b89e8e0700b89f4e0700b89fee0700bca06e0700bca10e0700c0a16e0700c4a1ee0700c8a24e0700cca2ae0700d0a30e0700d8a34e0700dca3ae0700e4a3ee0700e8a40e0700f0a44e0700f8a48e070100a4ae07010ca4ce070114a4ee070120a50e070128a50e070134a50e070140a52e07014ca50e070158a4ee070164a4ce070174a48e070184a44e070194a3ee0701a4a3ae0701b4a34e0701c4a30e0701d8a2ae0701e8a24e0701fca20e070210a1ae070224a16e070238a12e07024ca0ee070260a0ae070274a04e070288a00e07029c9fae0702b49f4e0702c89eee0702e09e8ef77ba9d4e0702fd1e0ec763a1d0e0703191d6e874395cae07033d000000000000000000000000184a21662705a69916ca5c5bc96171381c095273381c094275381c094277381c095278b81c09527a381c09627bb81c09727cb81c09927e381c09a27eb81c09c27fb81c09e27fb81c0a127fb81c0a427fb81c0a727eb81c0aa27db81c0ae27c381c0b227ab81c0b6278b81c0bb277381c0c0275b81c0c7274381c0cf271381c0dc200813d060ee8185388618e070378a1ae070368a1ee07035ca20e070350a22e070344a24e070338a24e07032ca26e070320a26e070318a26e07030ca26e070304a28e0702f8a26e0702f0a26e0702e4a26e0702dca26e0702d4a24e0702cca24e0702c0a22e0702b8a20e0702b0a1ee0702aca1ce0702a4a1ae0702a0a18e070298a14e070294a10e070290a0ee07028ca0ae070288a06e070284a02e0702809fee0702809f8e0702809f4e07027c9eee07027c9eae07027c9e4e07027c9dee07027c9dae0702809d4e0702809cce0702809c6e0702849bea216d28c5a6a416429457ea715baa85e2e0703609f6e070350a06e07033ca14e07032ca20e070318a2ae0702e0a34e0702c4a3ee0702b8a46e0702b0a4ee0702aca56e0702aca5ce0702aca62e0702b0a68e0702b4a6ee0702b8a74e0702bca7ae0702c4a7ee0702c8a82e0702d0a86e0702dca8ae0702e4a8ce0702f0a8ee0702f8a92e070304a94e070310a94e07031ca96e07032ca96e070338a96e070348a94e070354a94e070364a92e070374a8ee11a3398688eb1a0bc467cf719d3f866b0719644c400000000001dae07036db6d537a381c0d86c340df4e070359accc37fb81c0d56ab24e06e070351a8ce6731d20ee070349a4cb65b11216e070345a2ca65309220e070341a0c86431188c058a381c0be28c381c0bc28eb81c0ba290b81c0b8293381c0b6295381c0b5297b81c0b329a381c0b229d381c0b129fb81c0b02a2381c0ae2a4b81c0ad2a7381c0ab2a9b81c0a92abb81c0a82adb81c0a62afb81c0a42b1b81c0a32b3b81c0a32b5381c0a22b6b81c0a12b8381c0a12b9b81c0a12bab81c0a12bc381c0a22bd381c0a22beb81c0a32bfb81c0a42c0b81c0a52c1b81c0a72c2b81c0a92c3b81c0ab2c4b81c0ad2c5381c0b02c5b81c0b32c6b81c0b62c7381c0ba2c7b81c0be2c8381c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨32,40,272,288,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27378 :=
  Segment.checked (readColumns 256 0x1f0e0700c49e4e0702211030375381c0b45a221102f46f0bc5cce0700bc9dce0700b89e8e0700bc9f4e0700bc9fce0700bca06e0700c0a0ee0700c0a16e0700c4a1ee0700c8a24e0700cca2ce0700d0a30e0700d4a36e0700dca3ce0700e0a40e0700e8a44e0700f0a48e0700f8a4ae070100a4ee070108a50e070110a52e07011ca54e070124a56e070130a56e07013ca58e070148a58e070154a56e070160a54e070170a52e07017ca4ee07018ca4ae07019ca44e0701aca3ee0701c0a38e0701d0a32e0701e0a2ce0701f4a26e070208a20e07021ca1ae070230a16e070244a10e070258a0ce07026ca06e070280a00e0702949fce0702ac9f4e0702c49eee0702dc9e8e0702f89e0ec763a1d0e0703151d6e874395cae07033926b2619bc7c66f1b19b45c66d1419ac446690e199c306650a19842465f08196c1c65707194c1c64f071924206450918fc286370d100000005faa4592a2168a7c5ae9d16e26c5c09a172b81c09a274381c09a276381c09b277b81c09b278b81c09c27a381c09e27ab81c09f27b381c0a127b381c0a427b381c0a627b381c0a927ab81c0ac27a381c0af279381c0b3278b81c0b7277b81c0bc276b81c0c1275381c0c8273b81c0cf271381c0dc200007eba8604e3182b8060ee07036ca10e070360a14e070354a16e070348a18e07033ca1ae070330a1ce070328a1ce07031ca1ee070310a1ee070308a1ee0702fca20e0702f0a20e0702e8a20e0702e0a1ee0702d4a1ee0702cca1ee0702c4a1ce0702bca1ae0702b4a18e0702aca16e0702a4a14e0702a0a12e070298a0ee070294a0ce070290a08e07028ca04e070288a02e0702849fee0702809fae07027c9f6e0702789f0e0702789ece0702789e6e0702789e2e0702749dce0702749d6e0702789d0e0702789c8e0702789c09f16e27c5aaa0165a80584a115e28c5e4e0703616aa637e381c0d3282381c0cf285381c0c9288381c0c964af57ab75bad168b168b381c0c6632ace36e0702a0a40e07029ca48e070294a50e070294a58e070294a60e07030d86a5399b81c0c361a98e6ce07029ca72e0702a4a78e0702a8a7ee0702b0a82e0702b4a86e0702bca8ae0702c4a8ee0702d0a92e0702d8a94e0702e4a98e0702f0a9ae0702f8a9ce070308a9ce070314a9ee070320a9ee07032ca9ee07033ca9ce070348a9ce070358a9ae070368a98e070378a96e21a4b9c68eec1a23c8682f819ebfc6710719844c4000000001dae07036db6d5379b81c0d86c33cdf2e070359accb37eb81c0d46a320e02e07034da6c6382b81c0d269310e10e070345a2c2386381c0d06832190c0488381c0cf67b1d8ebe48a381c0ce673158abc48c381c0bb28e381c0b9290381c0b7292b81c0b6295381c0b5297b81c0b329a381c0b229d381c0b22a0381c0b12a2b81c0b02a5381c0af2a7b81c0ae2aa381c0ac2ac381c0ab2aeb81c0aa2b0b81c0a92b2381c0a82b3b81c0a72b5b81c0a62b7381c0a62b8b81c0a62b9b81c0a62bb381c0a62bcb81c0a62bdb81c0a72beb81c0a72bfb81c0a82c1381c0aa2c1b81c0ab2c2b81c0ad2c3b81c0af2c4b81c0b12c5381c0b42c5b81c0b72c6b81c0bb2c7381c0bf2c7b81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨40,48,256,272,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 26922 :=
  Segment.checked (readColumns 256 0x1fae0700c49eee0700c09e2e070221102f374381c0ca652d16888440bd5ba2e174381c02e277b81c02e27ab81c02e27d381c02e27fb81c02f282381c02f284381c030286381c031287b81c032289381c03328ab81c03428c381c03628db81c03728eb81c03928fb81c03b290b81c03c291381c03e292381c041292b81c043293381c045293b81c048294381c04a294b81c04d294b81c050294b81c053294b81c056294381c05a293381c05d292381c061291381c065290381c06928eb81c06d28db81c07128c381c07628ab81c07a289381c07f288381c084286b81c089285b81c08e284b81c093283b81c098282381c09d281381c0a227fb81c0a827eb81c0ad27d381c0b327b381c0b9279b81c0c0277badd6e773b81c0c747539dcee572b81c0d14000000000000000000000000062a9059a9f16a2705b49a16fa605c8e0702609cee07025c9d6e0702609dce0702609e2e0702649e8e0702689eee07026c9f4e0702709f8e0702789fae0702809fce07028c9fce0702989fae0702a09f8e0702b09f4e0702bc9eee0702cc9e8e0702e09e0e0702f49dae0703089d4e0703249cee070344800200f1183398610e1185381c0dd286381c0d9286b81c0d6287381c0d3287b81c0d0288381c0cd288b81c0cb288b81c0c8289381c0c5289381c0c3289381c0c0289381c0be289381c0bb289381c0b9289381c0b6288b81c0b4288b81c0b2288381c0b0288381c0ae287b81c0ac287381c0aa286b81c0a8286381c0a7285381c0a5284b81c0a4283b81c0a3282b81c0a2282381c0a1281381c0a0280381c09f27f381c09f27db81c09f27cb81c09e27b381c09e27a381c09e278b81c09e277381c09e276381c09e274b81c09f272b81c09f271381c0a026f2845b0a216828c58ca415f2945cae0703756aa937a381c0d727eb81c0d3282b81c0cf285b81c0ca288b81c0c428bb81c0b728e381c0b0290381c0ad292b81c0ab294b81c0aa296381c0aa298381c0aa299b81c0ab29b381c0ab29cb81c0ad29e381c0ae29f381c0af2a0b81c0b12a1b81c0b32a2b81c0b52a3b81c0b82a4381c0ba2a5381c0bd2a5b81c0c02a6381c0c22a6b81c0c62a6b81c0c92a6b81c0cc2a6b81c0d02a6b81c0d32a6381c0d72a6381c0db2a5b80692e31a43a068aed1a1bcc680fa19dc0466d0a19645c40000000001dce070369b4d437ab81c0d86c33cdf4e070359accb37fb81c0d56ab24e06e07034da6c6383b81c0d26932d96c4485b81c0d168b2994c2487b81c0c0289b81c0be28bb81c0bc28e381c0ba290381c0b8292381c0b6294b81c0b5297381c0b3299b81c0b229c381c0b129f381c0b02a1b81c0ae2a4381c0ad2a6b81c0ab2a9381c0aa2ab381c0a82adb81c0a72afb81c0a52b1b81c0a42b3381c0a32b4b81c0a32b6381c0a22b7b81c0a22b9381c0a22bab81c0a22bc381c0a22bd381c0a32be381c0a42bfb81c0a52c0b81c0a62c1b81c0a82c2b81c0a92c3381c0ab2c4381c0ae2c5381c0b02c5b81c0b32c6381c0b72c7381c0ba2c7b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨40,48,272,288,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27455 :=
  Segment.checked (readColumns 256 0x7e381c03227bb81c031278b81c088440c0dd0e07032994b45a221103056e8bc5d0e0700bc9dee0700bc9eae0700bc9f4e0700bc9fee0700bca06e0700c0a0ee0700c0a16e0700c4a1ee0700c8a24e0700cca2ae0700d0a32e0700d4a36e0700dca3ce0700e0a40e0700e8a44e0700f0a48e0700f8a4ae070100a4ee070108a50e070110a52e07011ca54e070124a56e070130a58e07013ca58e070148a58e070154a58e070160a56e070170a52e070180a50e07018ca4ae07019ca46e0701aca40e0701c0a38e0701d0a32e0701e4a2ce0701f4a26e070208a20e07021ca1ae070230a14e070244a10e070258a0ae07026ca06e070280a00e0702989fae0702b09f4e0702c49eee0702e09e6e0702fc9dee07031c9d2e070344a712219c4706711919bc5466f1119b43866b0c19a42466708198c1866105197410659041954106510419341064905190c1863d0718d42462b0d100000060aac596a51692845b09f16ea785c4e0702749cce0702749d2e0702749d8e0702789dee07027c9e4e0702809e6e0702889e8e0702909eae0702989eae0702a09e8e0702ac9e8e0702b89e6e0702c49e2e0702d49e0e0702e49dce0702f89d8e07030c9d4e0703289cee070348800001f6e918038c606e070378a0ae07036ca0ee070360a10e070354a12e070348a14e07033ca16e070330a18e070324a1ae070318a1ae070310a1ce070304a1ce0702f8a1ce0702f0a1ce0702e4a1ce0702dca1ce0702d4a1ae0702cca1ae0702c0a18e0702b8a18e0702b0a16e0702a8a14e0702a4a12e07029ca0ee070298a0ce070294a08e07028ca06e070288a02e0702849fee0702809fae07027c9f6e0702789f2e0702789eee0702749eae0702749e4e0702749dee0702749dae0702749d4e0702749cee0702749c6e0702749be9e16d2785a49f164280580a0172b81c0dd5d288de8e07035d66a537f381c0d2282b81c0ce286381c0c8289381c0c8642f178b65b2cd66b068c381c0c562aa8e3ae07029ca42e070294a4ce070290a54e070290a5ce070290a62e07030984a439ab81c0c361a94e70e070298a76e0702a0a7ce0702a4a80e0702a8a86e0702b0a8ae0702b8a8ee0702c0a92e0702c8a96e0702d4a98e0702dca9ce0702e8a9ee0702f4aa0e070300aa2e07030caa2e070318aa2e070328aa2e070334aa2e070340aa2e070350aa0e070360a9ee070370a9ce01a6390696e91a43bc68cf41a13ec67d0219cc2c6611710000000077381c0da6d34cde8e07035daece37cb81c0d56ab28dfae070351a8c7380b81c0d369b14e08e070349a4c3384381c0d168b04e18e070341a0c8642fd21ee07033d9ec763af9226e0703399cc562af122ee0703359ac4622fd7eba58db81c0b928fb81c0b7291b81c0b6294381c0b4296b81c0b3299b81c0b229c381c0b229f381c0b12a2381c0b02a4b81c0af2a7381c0ae2a9b81c0ad2ac381c0ab2ae381c0aa2b0381c0a92b1b81c0a92b3b81c0a82b5381c0a72b6b81c0a72b8381c0a62b9b81c0a62bab81c0a62bc381c0a72bd381c0a72beb81c0a82bfb81c0a92c0b81c0aa2c1b81c0ac2c2b81c0ae2c3b81c0b02c4381c0b22c5381c0b52c5b81c0b82c6381c0bb2c6b81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨32,40,256,272,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26364 :=
  Segment.checked (readColumns 256 0x1f0e0700ac9e4e0702150a2a375381c0b359a150a2a46e8a45cce0700a49dce0700a49e8e0700a49f4e0700a49fee0700a8a06e0700a8a0ee0700aca16e0700b0a1ce0700b4a22e0700b8a28e0700bca2ee0700c4a32e0700c8a36e0700d0a3ae0700d8a3ee0700e0a40e0700e8a42e0700f0a44e0700f8a46e070104a48e07010ca48e070118a48e070124a48e070130a48e07013ca46e070148a44e070158a40e070164a3ee070174a3ae070184a36e070194a32e0701a8a2ee0701b8a2ae0701cca26e0701dca24e0701f0a20e070204a1ce070218a18e07022ca14e070240a10e070254a0ce07026ca08e070280a02e0702949fce0702ac9f8f87c3d5eaee77381c0b157cbc9e4ec76381c0b747abbddeea75381c0bd478bb1d8e874381c0c5476399cce070338c000000000000000000000001829f1652645a29616ba505b8931702485cae0702489d0e0702489d8e0702489dee07024c9e4e0702509eae0702549eee0702589f4e0702609f6e0702689f6e0702709f6e07027c9f6e0702889f4e0702949f2e0702a09eee0702b09eae0702c09e6e0702d49e0e0702e89dce0702fc9d6e0703189d0e0703389c4e07037080001f4ed180398606e1182b81c0de283381c0da284381c0d7284381c0d5284b81c0d2285381c0cf285381c0cc285b81c0ca285b81c0c7285b81c0c5285b81c0c2285b81c0c0285b81c0be285b81c0bc285381c0b9285381c0b7284b81c0b5284b81c0b3284381c0b1283b81c0b0283381c0ae282381c0ad281b81c0ac280b81c0ab280381c0aa27f381c0a927e381c0a827d381c0a827c381c0a727b381c0a7279b81c0a7278b81c0a7277381c0a7276381c0a7274b81c0a7273381c0a8271b81c0a82702a45b8aa16c2b05a2ae1632c44001e4e07035c9f8e07034ca08e070340a16e070330a22e070324a2ee070314a38e070304a42e0702f0a4ae0702e0a52e0702d0a5ae0702cca60e0702c8a68e0702c4a6ee0702c8a74e0702c8a7ae0702cca7ee0702d0a84e0702d4a88e0702dca8ce0702e4a8ee0702f0a92e0702f8a94e070304a98e070310a9ae07031ca9ae070328a9ce070334a9ce070344a9ce070350a9ae070360a9ae070370a98e01a5b90692e91a3bb868af41a0be867d0119c42865f1610000000000077381c0da6d350dece07035daece37db81c0d56ab28e00e070351a8c7382b81c0d269310e12e070345a2c2387381c0d06832190c0489381c0cf67b1d8ebe48b381c0ce673158abc48db81c0ba28fb81c0b8292381c0b6294381c0b4296b81c0b3299381c0b129bb81c0b029eb81c0af2a1381c0ae2a3b81c0ad2a6381c0ac2a8b81c0ab2ab381c0aa2adb81c0a92afb81c0a72b1b81c0a62b3b81c0a52b5b81c0a52b7381c0a42b8b81c0a42ba381c0a42bbb81c0a42bd381c0a42be381c0a42bfb81c0a42c0b81c0a52c2381c0a62c3381c0a72c4381c0a82c5381c0aa2c6381c0ac2c6b81c0ae2c7b81c0b02c8381c0b32c8b81c0b62c9b81c0ba2ca381c0be2cab81c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨32,40,272,288,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26474 :=
  Segment.checked (readColumns 256 0x1f0e0700b09e4e0702190c2b375381c0b359a150a2a46e8a85cce0700a89dce0700a89e8e0700a89f2e0700a89fce0700a8a06e0700aca0ee0700aca16e0700b0a1ce0700b4a24e0700b8a2ae0700bca2ee0700c4a34e0700c8a38e0700d0a3ce0700d4a40e0700dca42e0700e4a46e0700eca48e0700f8a4ae070100a4ce07010ca4ce070114a4ee070120a4ee07012ca4ee070138a4ee070144a4ce070150a48e070160a46e070170a42e070180a3ee070190a3ae0701a0a36e0701b0a30e0701c4a2ce0701d4a28e0701e8a24e0701fca20e070210a1ae070224a16e070238a12e07024ca0ee070264a08e070278a04e07028c9fee0702a49f8e0702bc9f2f57abc9e4ec76381c0b557abbddeea75381c0bc478bb1d8e874381c0c44763a5d2e673381c0cd400009648c65d1e19746865d17196c5465913195c486551119444064f0f192c3c6470f19044063b12100000000602905929e16826c5ac9916da605c097172381c097273b81c097275381c098276b81c099278381c09a279381c09b279b81c09d27a381c09f27a381c0a127a381c0a4279b81c0a7279b81c0aa279381c0ae278b81c0b2278381c0b6277381c0bb276b81c0c0275b81c0c7274381c0cf271381c0dc200000007cb985f8e117f381c0de280381c0da281381c0d7281b81c0d4282381c0d1282b81c0ce282b81c0cc283381c0c9283381c0c6283b81c0c4283b81c0c1283b81c0bf283b81c0bd283b81c0ba283381c0b8283381c0b6283381c0b4282b81c0b2282381c0b0281b81c0af280b81c0ae280381c0ac27fb81c0ab27eb81c0aa27db81c0a927d381c0a827c381c0a727b381c0a627a381c0a6279381c0a5277b81c0a5276b81c0a5275381c0a5274381c0a5272b81c0a6271381c0a626f29c5b4a816a2a4596aa1602b4401e4e07035c9fae07034ca0ae07033ca18e07032ca24e07031ca30e070304a3ae0702e0a44e0702c8a4ce0702b8a54e0702b4a5ce0702b0a64e0702aca6ae0702aca72e0702b0a78e0702b4a7ee0702b8a82e0702bca88e0702c0a8ce0702c8a90e0702d0a94e0702dca98e0702e4a9ae0702f0a9ee0702f8aa0e070304aa2e070310aa2e07031caa4e07032caa4e070338aa4e070344aa2e070354aa2e070364aa0e070374a9ee11a7394698ea1a53c068ef51a23f06810319dc2c66517100000000076b81c0da6d350deae07035daecd37d381c0d56ab24dfee07034da6c6381b81c0d26930ce0ee070345a2c1385b81c0d0682fce1ee07033d9ebd389b81c0ce673158abb48bb81c0cd66b1188ba48db81c0cc6630984b848fb81c0b7291b81c0b5294381c0b4296b81c0b2299381c0b129bb81c0b029eb81c0af2a1b81c0af2a4381c0ae2a7381c0ad2a9b81c0ad2ac381c0ac2ae381c0ab2b0b81c0aa2b2b81c0aa2b4381c0a92b6381c0a92b7b81c0a82b9381c0a82bab81c0a82bc381c0a82bdb81c0a82beb81c0a82c0381c0a82c1381c0a92c2381c0aa2c3381c0ab2c4381c0ac2c5381c0ae2c6381c0b02c6b81c0b22c7b81c0b52c8381c0b82c8b81c0bb2c9b81c0bf2ca381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨40,48,256,272,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26359 :=
  Segment.checked (readColumns 256 0x7eb81c02c27bb81c086430acde2e0702150a2a374381c0ca652cd6685428a95ba83418a49cee0700a49dee0700a49eae0700a49f4e0700a89fee0700a8a06e0700aca0ee0700aca16e0700b0a1ee0700b4a24e0700b8a28e0700c0a2ee0700c4a32e0700cca36e0700d0a3ae0700d8a3ee0700e0a40e0700e8a44e0700f0a46e0700f8a46e070104a48e07010ca48e070118a48e070124a48e070130a48e07013ca46e070148a44e070158a42e070164a3ee070174a3ae070184a36e070194a32e0701a8a2ee0701b8a2ae0701cca26e0701dca22e0701f0a1ee070204a1ce070218a18e07022ca14e070240a10e070254a0ce07026ca06e070280a02e0702989fce0702ac9f6e0702c49f0f2793b1d8e0702dd1eaef77ba9d4e0702f91e0ec763a1d0e0703191d4e070340800000000000000000000000166ad1622805989c169a645b29716f2585c4e0702549cce0702549d2e0702549dae0702549e0e0702589e6e07025c9eae0702649f0e0702689f2e0702709f4e0702789f4e0702849f4e0702909f2e07029c9eee0702a89ece0702b89e8e0702c89e4e0702d89dee0702ec9dae0703049d4e0703209cee070344800001f4ec17fb94602e0181b81c0dd282b81c0da283381c0d7283b81c0d4284381c0d1284381c0ce284b81c0cc284b81c0c9285381c0c7285381c0c4285381c0c2285381c0bf285381c0bd284b81c0bb284b81c0b9284b81c0b7284381c0b5283b81c0b3283b81c0b1282b81c0af282381c0ae281b81c0ac281381c0ab280381c0aa27f381c0a927eb81c0a827db81c0a727cb81c0a727bb81c0a627ab81c0a6279381c0a6278381c0a6276b81c0a6275b81c0a6274381c0a6272b81c0a7271381c0a726faa05b6a916b2ac59ead161ac4401cae0703749eae0703589fce070348a0ce07033ca1ae070330a26e070320a30e070310a3ae070300a44e0702eca4ee0702dca56e0702cca5ee0702c8a64e0702c4a6ce0702c0a72e0702c0a78e0702c4a7ce0702c8a82e0702cca88e0702d0a8ce0702d8a90e0702e0a94e0702e8a96e0702f4a9ae0702fca9ce070308a9ee070314aa0e070320aa0e07032caa0e07033caa0e070348aa0e070358aa0e070364a9ee070374a9ce11a6b98696eb1a4bc068cf61a1bf467f0419cc3465f1a1000000000078381c0da6d34cdeee07035daecd37e381c0d56ab24e02e07034da6c6382b81c0d269310e12e070345a2c2386b81c0d06832190bf488b81c0cf67b198cbd48b381c0ce673158abb48d381c0ba28f381c0b8291b81c0b6293b81c0b4296381c0b3298b81c0b129b381c0b029db81c0af2a0b81c0ae2a3381c0ad2a5b81c0ac2a8b81c0ab2aab81c0aa2ad381c0a92afb81c0a82b1b81c0a72b3b81c0a62b5381c0a52b6b81c0a52b8b81c0a42ba381c0a42bbb81c0a42bcb81c0a42be381c0a42bfb81c0a52c0b81c0a52c1b81c0a62c2b81c0a72c3b81c0a92c4b81c0aa2c5b81c0ac2c6b81c0ae2c7381c0b12c8381c0b42c8b81c0b72c9381c0bb2c9b81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨40,48,272,288,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26519 :=
  Segment.checked (readColumns 256 0x7e381c02d27bb81c086430b0de2e0702190c2b374381c0ca652cd6686430ad5ba2a173b81c02a277b81c02a27ab81c02a27d381c02a27f381c02b281b81c02b283b81c02c285b81c02c287381c02d288b81c02e28ab81c02f28c381c03128d381c03228e381c03428f381c036290381c037291381c039291b81c03c292381c03e292b81c040293381c043293b81c045293b81c048293b81c04b293b81c04e293b81c051293381c055292381c058291b81c05c290b81c06028fb81c06428eb81c06828db81c06c28c381c07128b381c07628a381c07a288b81c07f287b81c084286b81c089285b81c08e284b81c094283381c099282381c09e280b81c0a427f381c0aa27db81c0b027c381c0b627a381c0bd2783b1d8e874381c0c5475381c0d020009749065f1f19846866117197c5065f121974406590f195c346550d19443064d0c1924306450c19043063b0d18cc3c4000000184a6165a845a49e16c2705ba9b1702685cae0702689d0e07026c9d6e07026c9dce0702709e0e0702749e4e07027c9e4e0702849e4e07028c9e4e0702989e4e0702a49e4e0702b09e2e0702c09e0e0702cc9dee0702e09dce0702f49d8e0703089d4e0703249cee070344800000001ece617d3845f8e0703749fce070368a00e07035ca02e070350a04e070344a06e070338a08e07032ca08e070324a0ae070318a0ae07030ca0ae070304a0ae0702f8a0ae0702f0a0ae0702e8a0ae0702e0a08e0702d4a08e0702cca06e0702c8a04e0702c0a02e0702b8a00e0702b49fce0702b09fae0702ac9f8e0702a89f4e0702a09f0e0702a09eee07029c9eae0702989e6e0702949e2e0702949dce0702949d8e0702909d2e0702909cee0702949c8e0702949c0a516ea985b0a71692a0590aa15eab441cae0703749eae0703589fee070348a0ee070338a1ae070328a28e070318a32e070300a3ce0702dca46e0702c4a50e0702b8a58e0702b0a60e0702aca68e0702a8a6ee0702a8a74e0702aca7ae0702b0a80e0702b4a86e0702b8a8ce0702bca90e0702c4a94e0702cca98e0702d4a9ce0702e0a9ee0702e8aa2e0702f4aa4e070300aa6e07030caa6e070318aa8e070324aa8e070330aa8e070340aa8e07034caa8e07035caa6e07036caa4e01a8b8c69ee81a6bb4696f21a43e068afe1a0c186770f198c70400000001dee070365b2d237b381c0d66b330df6e070351a8c837fb81c0d369b14e06e070349a4c3383b81c0d068300e14e07033d9ebe387381c0cf67af4e24e0703399cc562aed22ce0703359ac361ae5234e07033198c2612e123ce07032d96c160af178b6591381c0b5293381c0b4295b81c0b2298381c0b129b381c0b029e381c0af2a0b81c0af2a3b81c0ae2a6b81c0ad2a9381c0ad2abb81c0ac2ae381c0ab2b0381c0ab2b2381c0aa2b4381c0aa2b5b81c0a92b7381c0a92b8b81c0a92ba381c0a82bbb81c0a82bd381c0a82beb81c0a92bfb81c0a92c0b81c0aa2c2381c0aa2c3381c0ac2c4381c0ad2c5381c0af2c5b81c0b02c6b81c0b32c7381c0b52c8381c0b82c8b81c0bc2c9381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨32,40,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26829 :=
  Segment.checked (readColumns 256 0x7b381c034278b81c08a450ccdd2e0702d56a89448c91bc31173381c031276b81c031279b81c03127c381c03127eb81c031280b81c031282b81c032284b81c032286b81c033288381c034289b81c03528bb81c03628d381c03728e381c03928fb81c03a291381c03c292381c03e293381c03f294381c042294b81c044295381c046295b81c049296381c04b296b81c04e297381c051297b81c054297381c058297381c05b296b81c05f296381c063295381c067294381c06b292b81c06f290b81c07328f381c07828d381c07d28b381c081289b81c086288381c08b286b81c090285381c095283b81c09b282381c0a0280b81c0a527f381c0ab27db81c0b127bb81c0b727a381c0be29ecb1e0e070314e812475381c0ce3a146c687151a1c446850d1a0c24683051a040867eff19f3f467afb19e3e8674f919cbe066ef719b3d8668f61993d8662f5197bd865af6195bd8652f71933dc648f81913e463efa18e3f062efe188c04400192b1168ab45aeab16e2a85c0aa171381c0aa272381c0ab273381c0ac274381c0ae274b81c0af275b81c0b1276381c0b4276381c0b7276b81c0ba276b81c0bd276381c0c1275b81c0c6275381c0cb273b81c0d2271381c0dc200000000007839c5ece017cb81c0db27e381c0d727f381c0d327fb81c0d0280b81c0cd281381c0ca281b81c0c7282381c0c4282b81c0c1282b81c0be283381c0bb283381c0b9283381c0b6283381c0b4283381c0b2282b81c0b0282381c0ae281b81c0ac281381c0aa280b81c0a9280381c0a727fb81c0a627eb81c0a427e381c0a327d381c0a227cb81c0a127bb81c0a027ab81c09f279b81c09e278381c09d277381c09d275b81c09d274381c09d272b81c09d271381c09d26ea745ac9d1662785889e15f27c5e4e07036170a137e381c0d359a90e08e07033962a6385b81c0c75e2dd6eb25929d622e07030d86b55aab95ca658b381c0c2612cd66ac56291636e07028ca40e070288a48e070284a52e07030582a1396381c0c160a84e60e07030582a139a381c0c160a88e6ee07028ca74e070294a7ae070298a80e0702a0a84e0702a4a8ae0702aca8ee0702b4a92e0702c0a96e0702c8a98e0702d0a9ce0702dca9ee0702e8aa2e0702f4aa2e070300aa4e07030caa4e070318aa4e070324aa4e070334aa4e070340aa4e070350aa2e070360aa0e070370a9ee01a6b90696e91a4bb868ef41a1be867f0119d428665151000000075b95cae070350de0e874381c0d76bb391eaea75381c0d56ab291f0ec76381c0d46a31d1f6ed76b81c0d369b151fcef77b81c0d26930d202f078381c0d168b05208f279381c0d06830120ef379b81c0cf67af9214e07033d9ec6632f5218e0703399cc562aed21ee0703359ac4622fd7eba589381c0b928ab81c0b828c381c0b728e381c0b5290b81c0b4293381c0b4296b81c0b329a381c0b229e381c0b22a1b81c0b22a5381c0b22a8381c0b22aab81c0b22ad381c0b22af381c0b22b1381c0b12b2b81c0b12b4381c0b12b5b81c0b12b7381c0b12b8b81c0b02ba381c0b02bb381c0b02bcb81c0b12bdb81c0b12beb81c0b22bfb81c0b32c0b81c0b42c1b81c0b52c2b81c0b72c3381c0b92c4381c0bc2c4b81c0be2c5381c0c22c5b81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨40,48,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26863 :=
  Segment.checked (readColumns 256 0x7d381c03527ab81c08a450d0ddee0702291433374381c0cb65ad56a8a450cd5ba32173b81c032277381c031279b81c03127c381c03127eb81c031280b81c032282b81c032284b81c033286381c034288381c034289b81c03528b381c03628cb81c03828e381c03928fb81c03b290b81c03c292381c03e293381c040294381c042294b81c044295381c046296381c049296b81c04c296b81c04e297381c051297b81c054297381c058297381c05b296b81c05f296381c063295381c067294381c06b292b81c06f291381c07428f381c07828d381c07d28b381c082289b81c086287b81c08b286381c091284b81c096283381c09b282381c0a0280b81c0a627f381c0ab27d381c0b127bb81c0b829bcd5e6e0702fce7d2977b81c0c63a0c85d2e070340e87191a1c4c6870f1a142c685071a0c0c6810019fbf467cfb19ebe4678f819d3dc672f619c3d466cf419a3d0666f3198bcc65ef3196bcc656f4194bd064ef5192bd4644f61903dc63af818c3e8628fc187400400194b51692c45b0af16e2b85c0ad171381c0ae272381c0af273381c0b0274381c0b2275381c0b4275b81c0b6276381c0b9276381c0bc276381c0bf275b81c0c3275381c0c7274b81c0cd273381c0d4200000000000078b845ece0703709f2e0703609f6e0703509fae0703409fce070334a00e070328a02e07031ca04e070310a06e070304a06e0702f8a08e0702eca08e0702e4a08e0702d8a08e0702d0a08e0702c8a06e0702c0a04e0702b8a04e0702b0a02e0702a8a00e0702a49fce07029c9fae0702989f8e0702909f4e07028c9f2e0702889eee0702849eae0702809e6e07027c9e2e0702789dee0702749dae0702749d4e0702709cee0702709c8e0702709c09c16da705a89d1652745849d172b81c0dd5e278de8e07035d6ca137f381c0d25928ce0ce07033560a6386381c0c55e2dd6eb158a99624e07030d86b45a2b55aa558c381c0c2612cd66ac562a150a468eb81c0a2291381c0a1293381c0a0295381c0a0297381c0c060280e64e07030180a039ab81c0c160a84e70e070288a78e070290a7ee070294a82e07029ca88e0702a0a8ce0702a8a92e0702b0a96e0702b8a9ae0702c4a9ce0702ccaa0e0702d8aa4e0702e0aa6e0702ecaa6e0702f8aa8e070308aa8e070314aaae070320aaae07032caaae07033caa8e070348aa8e070358aa6e070368aa4e070378aa0e21a7b9869aeb1a53c4690f71a23f46810519dc386651a100000076399cce070348de2e874381c0d76bb351eaea75381c0d56ab251f0ec76381c0d46a31d1f6ed76b81c0d2693111fcef77b81c0d168b09202f078381c0d168b05206f178b81c0d0682fd20cf379b81c0cf67af9212f47a381c0ce673158abc585b81c0ce673158abb487381c0cd66b1188ba488b81c0b9289b81c0b828bb81c0b628d381c0b528f381c0b4291b81c0b3294b81c0b3298b81c0b229cb81c0b22a0b81c0b22a4381c0b22a7b81c0b22aa381c0b22acb81c0b22aeb81c0b22b0b81c0b22b2381c0b22b3b81c0b22b5381c0b22b6b81c0b12b8381c0b12b9b81c0b12bb381c0b12bc381c0b22bd381c0b22beb81c0b32bfb81c0b42c0b81c0b52c1381c0b62c2381c0b82c3381c0ba2c3b81c0bc2c4b81c0bf2c5381c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨32,40,288,320,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26059 :=
  Segment.checked (readColumns 256 0x7b381c02f278b81c087438b8dd2e0702d16887438b51ba85428b09cce0700b09dae0700b09e6e0700b09f0e0700b09f8e0700b0a02e0700b0a0ae0700b4a10e0700b8a18e0700b8a1ee0700bca24e0700c0a2ae0700c4a30e0700cca36e0700d0a3ae0700d8a40e0700dca44e0700e4a48e0700eca4ae0700f4a4ce070100a4ee070108a50e070114a50e07011ca52e070128a52e070134a52e070140a50e070150a4ee07015ca4ce07016ca48e07017ca44e07018ca40e07019ca3ce0701b0a36e0701c0a32e0701d4a2ce0701e8a28e0701fca22e070210a1ee070224a18e070238a14e07024ca10e070260a0ae070278a04e07028c9fee0702a49f8e0702bc9f2f77bbd5eaf2793b1d8e0702d59eae0702f09e2ee773b1d8e874381c0c4575b81c0cd29ec9467f1e19fc6467f1519fc4467d0d19f42867b0719ec146790319dc04674ff19cbf866efd19b3f066afb199bec664fa1983e865cfa196be8656fa194be864efa192bec646fb1903f0638fd18c3f862701186418582b0165aac5a4a816ba9c5b8a616fa985c4e0702989c8e07029c9cce0702a49cee0702ac9d2e0702b49d6e0702bc9d8e0702c89dae0702d49dae0702e09dae0702f09dae0703009d8e0703149d4e0703289d0e0703449c4e0703708000000000000001d4e3178381c0db27a381c0d727b381c0d227c381c0cf27cb81c0cb27d381c0c827db81c0c527e381c0c227e381c0bf27eb81c0bc27e381c0ba27e381c0b827e381c0b627db81c0b427d381c0b327cb81c0b127c381c0af27bb81c0ae27b381c0ac27ab81c0ab279b81c0aa279381c0a9278381c0a8277381c0a7276381c0a6275381c0a5274381c0a5273381c0a4271b81c0a526fa945b6a516b29859ca7161aa4574ab1079381c0d727eb81c0d3282b81c0cf286381c0ca289381c0c528c381c0b828eb81c0af291381c0ab293381c0a9295b81c0a7297b81c0a7299381c0a629b381c0c46229ce72e07029ca78e0702a0a7ee0702a8a84e0702aca8ae0702b0a8ee0702b8a92e0702c0a98e0702c8a9ae0702d4a9ee0702dcaa2e0702e8aa4e0702f4aa6e070300aa8e07030caaae070318aaae070324aaae070330aaae070340aaae07034caa8e07035caa8e07036caa6e01a938c6a0e81a73b4698f21a4be068cfe1a0c186790f199c6c40000001d8e673381c0d33793a5d2e07035daecd47bbadd6e070351a8c847d3b5dae07034da6c547f3bddee070349a4c3480bc1e0e070341a0c04823c9e4e070341a0bf483bcde6e07033d9ebd4853d5eae0703399cbb486b81c0cd66ae8e20e07033198c2612e1226e07033198c2612dd22ae07032d96c160ad9232e07032d96c0602ed76b558e381c0b4290381c0b3292381c0b2295381c0b1298381c0b029c381c0b02a0381c0af2a3b81c0af2a7381c0b02aa381c0b02ad381c0b02afb81c0b02b1381c0b12b3381c0b12b4b81c0b12b6b81c0b12b8381c0b12b9b81c0b12bb381c0b12bc381c0b12bdb81c0b22bf381c0b22c0381c0b22c1381c0b32c2381c0b42c3381c0b52c4381c0b62c5381c0b82c5b81c0ba2c6b81c0bc2c7381c0bf2c7b81c0c22c8381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨40,48,288,320,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 26071 :=
  Segment.checked (readColumns 256 0x1f4e0700c09eae070221102f377b81c0b45a21d0e2e474381c0ca652d16887438b95ba2d173b81c02d277381c02c279b81c02c27c381c02c27eb81c02d280b81c02d282b81c02d284381c02e286381c02f287b81c030289381c03128ab81c03228c381c03328db81c03428eb81c03628fb81c038291381c039292381c03b292b81c03d293381c040293b81c042294381c045294381c048294b81c04a294b81c04d294b81c050294381c054293b81c057293381c05b292381c05f291381c063290381c06728f381c06c28db81c07028cb81c07528b381c07a289b81c07f288b81c084287381c089286381c08e285381c093283b81c099282b81c09e281381c0a427fb81c0aa27db81c0b027c381c0b627a381c0bd2783b1d8e874381c0c549c4bdd4e070340e7d2219fc7067f1719fc4c67f0f19fc2c67d0819ec1467b0319e404676ff19d3f4672fc19bbec66cfa19abe4666f91993e0660f81973e065af7195bdc652f8193be064af8191be0640f918ebe8632fb18abf46210010612d0598ae169aac5b0aa16eaa85c0aa171381c0aa272381c0ac273381c0ad274381c0af275381c0b1275b81c0b4276381c0b7276381c0ba276381c0be276381c0c2275b81c0c6274b81c0cc273b81c0d320000000000000000075b81c0de278381c0d8279b81c0d427ab81c0d027b381c0cc27c381c0c927cb81c0c527cb81c0c227d381c0bf27d381c0bd27d381c0ba27d381c0b827d381c0b627cb81c0b427c381c0b327bb81c0b127b381c0af27ab81c0ae27a381c0ad279b81c0ab279381c0aa278381c0a9277381c0a8276b81c0a7275b81c0a6274b81c0a5273b81c0a5272381c0a42702905bca416ca945a8a6165a9c580a815baac5cae0703749eae0703589fee070348a0ee070338a1ce070324a28e070310a32e0702e0a3ee0702b8a46e0702a8a50e0702a0a58e07029ca60e070298a68e070298a6ee070298a76e07029ca7ce0702a0a82e0702a4a88e0702a8a8ee0702aca92e0702b4a96e0702bca9ae0702c4a9ee0702ccaa2e0702d8aa6e0702e0aa8e0702ecaace0702f8aace070304aaee070310aaee07031cab0e07032cab0e070338aaee070348aaee070354aaee070364aace070374aaae11a9b946a2ea1a7bbc69af51a53ec68f021a142467913198c844000001dae673381c0d1379ba5d2e070359accb47bbadd6e070351a8c747d3b5dae070349a4c447f3bddee070345a2c2480bc1e0e070341a0c04823c9e4e07033d9ebe4833cde6e0703399cbc484bd1e8e0703399cbb4863d9ece0703359ab9487b81c0cc6630984b8488b81c0cc6630984b748a381c0cb65b0582b648bb81c0b528d381c0b428f381c0b3291381c0b2293b81c0b1296b81c0b029a381c0b029eb81c0af2a2b81c0af2a6381c0af2a9b81c0b02acb81c0b02af381c0b12b1381c0b12b2b81c0b12b4b81c0b22b6381c0b22b7b81c0b22b9381c0b22bab81c0b22bc381c0b22bd381c0b22beb81c0b32bfb81c0b32c0b81c0b42c2381c0b52c3381c0b62c3b81c0b72c4b81c0b82c5b81c0ba2c6381c0bd2c7381c0bf2c7b81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨32,40,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 27917 :=
  Segment.checked (readColumns 256 0x1e8e0702311838377b81c08c460dcdd2e0702d96c8b458d91ba35172b81c035276381c034279381c03427b381c03427db81c03427fb81c034281b81c034283381c035285381c035286b81c036288381c037289b81c03828b381c03928cb81c03a28e381c03c28f381c03d290b81c03f291b81c040293381c042294381c044295381c046296381c049297381c04b297b81c04e298b81c050299381c053299b81c056299b81c059299b81c05d299b81c061299b81c064299b81c068299b81c06c299b81c071299b81c07529c4ca652d96c8a450c86381c07a69d4ba44e0701f8e71308db81c08338b381c088289381c08d29ece61ae070248e853685381c0973a2cce0ce070274e913181b81c0a23a54b5fee0702a0e972b7e381c0ae3a649df0e0702d4e9d237a381c0bc3a7c79e0e070310ea11875b81c0ce3a84446a30b1a84186a1011a7bf069ef71a73d069cf01a6bb8698eb1a5ba4694e81a4b98690e51a338c68ae21a1b84684e01a038067ee019eb80676e070378a72e070378a6ee070378a6ae070378a66e0198b8065ce0195b80650e1192b84644e218fb8c636e518c398628e8187ba8614ee1813d45c8e07037190c3373381c0db68af8dcee070371b8da6d361b0cf67af99d2e070361b0cf67af91d4e070361b0cf67af91d6e0703009d6e0703089d6e0703109d6e07031c9d4e0703289d2e0703389cee0703509c4e07037480000000000000000001d0e0703749dee0703549e4e0703409eae07032c9eee07031c9f0e07030c9f2e0703009f4e0702f49f4e0702e89f6e0702e09f4e0702d89f4e0702cc9f4e0702c49f2e0702bc9f2e0702b49f0e0702b09eee0702a89ece0702a09e8e07029c9e6e0702949e4e0702909e0e07028c9dce0702889d8e0702849d4e0702809cee07027c9c8e0702789c09d16ea745ae9c16726c58a9b1602685e4e070361789b37e381c0d35ca6ce0ae070335769c386381c0be5f2b55a9c489381c0be5f2b55a9c48c381c0be5f2b55aa552a7163ae0702f97cad56a91489b591381c0bd5eab158a351a7d3e9d4ea69e4ce0702f57a9a395b81c0bd5ea68e5ee0702f57a9a399381c0be5f26ce6ce070270a74e070274a7ae070278a80e07027ca86e070284a8ae070288a90e070290a94e070298a9ae0702a0a9ee0702a8aa2e0702b4aa6e0702bcaa8e0702c4aace0702d0aaee0702dcab0e0702e8ab0e0702f4ab2e070300ab2e07030cab2e07031cab2e070328ab2e070334ab2e070344ab0e070350ab0e070360aaee070370aaae01aa3906a4e91a83b869cf41a5be8691011a242467f1119bc744001d2e07034c9dee773b81c0cc379ba5d2e07031cdeceb75b81c0c437cbb1d8e070304df6ed76b81c0bf37f3bddee0702f4e00f078381c0ce672ed204f178b81c0cd66ae9208f279381c0cd66ae520cf379b81c0cc662e1210f47a381c0cc662e1214f57ab81c0cc662dd216f57ab81c0cc662dd21af67b381c0cb65b0582b6587bddeee07032d96c160ad9622f87c381c0cb65b0180b558a381c0b528bb81c0b428db81c0b4290381c0b3294b81c0b329bb81c0b32a1b81c0b32a5b81c0b42a9381c0b52ab381c0b62ad381c0b72af381c0b82b0b81c0b92b2b81c0b92b4381c0b92b5b81c0ba2b7381c0ba2b8381c0ba2b9b81c0ba2bab81c0ba2bc381c0ba2bd381c0ba2be381c0bb2bf381c0bc2c0381c0bd2c1381c0be2c1b81c0c02c2b81c0c22c3381c0c52c3b81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨40,48,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 27903 :=
  Segment.checked (readColumns 256 0x1eee0702351a39379b81c08c460e0ddce0702d96c8c460dd1cee07032d96b65b22d163656e8d85cce0700d49dae0700d49e4e0700d49eee0700d09f6e0700d09fee0700d4a06e0700d4a0ce0700d4a14e0700d8a1ae0700dca20e0700dca26e0700e0a2ce0700e8a32e0700eca36e0700f0a3ce0700f8a40e0700fca46e070104a4ae07010ca4ee070114a52e07011ca56e070124a5ae07012ca5ee070138a60e070144a64e07014ca64e070158a66e070168a66e070174a66e070184a66e070194a66e0701a4a66e0701b4a66e0701c4a68e0701d4a712d96c8a450c86381c07a59ccb642e0701fce6f308db81c08338b381c088288b81c08d29f4e21ae07024ce853584b81c0983a2cca0ce070274e913081381c0a33a54b5fee0702a4e97297db81c0af3a6499f0e0702d8e9d2279b81c0bd3a7c75dee070314e9f1774b81c0d03a84406a10a1a84146a0ff1a7be869ef61a73c869aef1a6bb0698ea1a5ba0694e61a439468ee31a338868ae11a1b80684e01a0381c0de29f381c0de29eb81c0dd29db81c0dd29cb81c0dd29bb81c0dd29ab81c0dd299b81c0dd298b81c0dd297381c0de295b81c0de29438064ae019138063ee118db88630e418a394620e7185ba860cef171b81c0dd272b81c0db273b81c0da67b14dd0e070365b2d26930d1d2e070365b2d168b091d4e070365b2d26930d1d6e0703109d6e0703189d4e0703249d4e0703309d0e0703409cce0703548000000000000000000001d0e0703649dae0703489e2e0703349e6e0703249eae0703149ece0703049eee0702f89f0e0702ec9f0e0702e49f0e0702d89f0e0702d09eee0702c89eee0702c09ece0702b89ece0702b09eae0702a89e8e0702a49e4e07029c9e2e0702989e0e0702909dce07028c9d8e0702889d4e0702849d0e0702809cae07027c9c6e0702789be9e16da745a89c165a705869b172b81c0dd5f268deae070359749b37f381c0d25c26ce0ce07032d749c386b81c0be5f2b55a9c48a381c0be5f2b55a9b48cb81c0be5f2b55aa45226d63ce0702f57aac5628d469a591b81c0bd5ea68e50e0702f57a99396381c0bd5ea64e60e0702f57a9939a381c0bd5ea68e70e07026ca76e070270a7ce070274a82e07027ca88e070280a8ee070284a94e07028ca98e070294a9ce07029caa2e0702a4aa6e0702b0aa8e0702b8aace0702c0aaee0702ccab2e0702d8ab4e0702e4ab4e0702f0ab6e0702fcab6e070308ab8e070314ab8e070324ab8e070330ab6e07033cab6e07034cab4e07035cab2e070368ab0e070378aaee21aab9c6a6ec1a8bc469ef71a63f8691051a243467f1619ac8c401d6e572b81c0d13783a1d0e07032cde6ee773a5d2e0703191ecf0783add6e07030d1f2f2793b1d8e0703011f6f47a3b5dae0702f91fcf67b3bddee0702f1200f87c3c1e0e0702e9204f178b81c0cd66ae5208f279381c0cc662e120cf379b81c0cc662dd20ef379b81c0cc662dd212f47a381c0cb65ad9216f57ab81c0cb65ad9218f67b381c0cb65ad921cf77bb81c0cb65b0180b55883e1f0e07032d96c0602d5624f97cb81c0b538ab81c0b428c381c0b428e381c0b3291381c0b3297b81c0b329fb81c0b32a4b81c0b32a8381c0b42aa381c0b62acb81c0b72ae381c0b82b0381c0b92b2381c0ba2b3b81c0ba2b5381c0ba2b6b81c0ba2b7b81c0ba2b9381c0bb2bab81c0bb2bbb81c0bb2bcb81c0bb2bdb81c0bc2beb81c0bd2bfb81c0be2c0b81c0bf2c1b81c0c12c2381c0c32c2b81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨32,40,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 27083 :=
  Segment.checked (readColumns 256 0x1e8e0702251232377b81c089448c4dd2e07032d96b55aa25123156e8c05cae0700bc9d8e0700bc9e2e0700bc9ece0700bc9f4e0700bc9fce0700bca04e0700bca0ce0700c0a12e0700c4a18e0700c4a1ee0700c8a24e0700cca2ae0700d0a30e0700d8a34e0700dca3ae0700e4a3ee0700e8a42e0700f0a46e0700f8a4ae070100a4ee070108a50e070114a54e07011ca56e070128a58e070130a5ae07013ca58e070148a58e070158a56e070164a54e070174a52e070184a4ee070194a48e0701a4a44e0701b8a3ee0701c8a38e0701dca32e0701f0a2ae070200a24e070214a1ee07022ca18e070240a12e070254a0ee07026ca08e070280a00e070298a87387eb81c0ad3a3cc5f2e0702cce952b7ab81c0ba3a6495e2e07030ce9b1f75b81c0cd3a745c69f111a7c3069f071a740869cfe1a73e869af71a6bd0698f11a5bbc694ed1a4bac690ea1a3ba068ce71a2398686e51a1390680e319fb8c67ae219db88672e119c38466ce1199b84662e1197388656e219438c64ae319139063ee518e398630e718a3a4620ec1853c194ba280be1c8e0703719eb9473381c0da6a2e0dd0e070371b8da6d35daecd66ae59d2e07035daecd66ae91d4e07035daece672ed1d6e0702f49d8e0702fc9d8e0703089d8e0703149d6e0703249d4e0703349cee07034c9c4e0703708000000000000000000000001c6e0703609d2e0703409d6e07032c9dae07031c9dce0703109dee0703049dee0702f89dee0702f09dee0702e89dee0702dc9dee0702d49dce0702cc9dae0702c49dae0702c09d6e0702b89d4e0702b49d2e0702ac9cee0702a89cce0702a49c8e0702a09c0a716fa9c5b6a616b29859ea516329457ca515c2945e6e07035d60a837eb81c0d3283381c0ce286b81c0c8289b81c0c763aed76b55aab9632e07031188b65b2bd5ea758fb81c0c2612cd66ac562a150a4692381c0a2294381c0a1296b81c0a0298b81c0c06027ce6ae070301809f39c381c0c060280e78e070284a7ee070288a84e07028ca8ae070290a90e070298a96e07029ca9ae0702a4a9ee0702acaa2e0702b4aa6e0702c0aaae0702c8aaee0702d0ab0e0702dcab2e0702e8ab4e0702f4ab6e070300ab6e07030cab8e070318ab8e070328ab8e070334ab8e070340ab6e070350ab6e070360ab4e070370ab2e01ac3906ace81aa3b46a4f31a83e069aff1a4c1868b0e19fc6066726100075395cae070348de0e874381c0cb37aba9d4e070318df0ec76381c0c237dbb5dae0702fcdfcef77b81c0bc3803c1e0e0702e8e06f178b81c0cc662e120af279381c0cc662dd20ef379b81c0cb65ad9212f47a381c0cb65ad5216f57ab81c0ca652d121af67b381c0ca652cd21ef77bb81c0ca652cd222f87c381c0ca652cd226f97cb81c0c964af97cb258b3edf6e07032592be5f2c9630e07032592be5f2c9236e07032592bd5eadd6eb158fb81c0b1292b81c0b1297b81c0b029eb81c0b02a4381c0b02a8381c0b12ab381c0b22adb81c0b32afb81c0b52b1b81c0b62b3381c0b72b5381c0b82b6b81c0b92b8381c0b92b9b81c0b92bb381c0ba2bc381c0ba2bdb81c0ba2beb81c0bb2bfb81c0bb2c0b81c0bc2c1b81c0bd2c2b81c0be2c3b81c0bf2c4381c0c12c5381c0c32c5b81c0c52c6b81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨40,48,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 27004 :=
  Segment.checked (readColumns 256 0x1eee0702291434379b81c08a450ccddce0702d56a89448c91cee07032d96b55aa25123156e0c45cce0700c09d8e0700c09e4e0700bc9ece0700bc9f4e0700bc9fce0700c0a04e0700c0a0ae0700c0a12e0700c4a18e0700c8a1ee0700cca24e0700d0a2ae0700d4a2ee0700d8a34e0700dca38e0700e4a3ce0700eca40e0700f0a44e0700f8a48e070100a4ce07010ca4ee070114a52e07011ca54e070128a56e070134a58e070140a58e07014ca56e070158a56e070168a54e070174a50e070184a4ce070194a48e0701a4a42e0701b8a3ce0701c8a36e0701dca30e0701f0a2ae070204a24e070218a1ee07022ca18e070240a12e070258a0ce07026ca06e070284a00e07029ca89367e381c0ad3a3cc1f0e0702d0e952a7a381c0bc3a6491e0e070310e9b1d75381c0cf3a745869f101a742c69d061a740469cfc1a6be469af51a63cc696f01a5bb8694ec1a4ba8690e91a339c68ae61a2394686e41a0b8c680e219f384678e119db80672e019bb8066ae0199b80660e0197380656e019438464ae119138863ee318e390630e518a398620e8185bb060af171b81c0dd372b81c0db672f8dcee070365a8bd374b81c0d86c33d9ebe475381c0d86c33d9ebe475b81c0d86c341a0c0475b81c0c2275b81c0c4275b81c0c7275381c0cb274b81c0cf273381c0d520000000000000000000000000071381c0d5273381c0ce274b81c0ca275b81c0c6275b81c0c3276381c0c0276381c0bd276381c0bb276381c0b8276381c0b6276381c0b4275b81c0b2275381c0b0274b81c0af274381c0ad273b81c0ac272b81c0ab271b81c0aa2702a45bea816e29c5b0a7169a98596a6161298576a6172b81c0dd5aa98deae0703589fee070348a10e070334a1ee070320a2ae07032994bf5fae572b65aacda36e07031188b65b2bd5ea7590381c0c2612cd66ac562a150a4692b81c0a2295381c0a0297381c09f299381c09f29b381c0c06027ce74e070301809f39eb81c0a02a0b81c0a12a2381c0a22a3b81c0a32a5381c0a52a6381c0a62a7b81c0a82a8b81c0aa2a9b81c0ac2aab81c0af2abb81c0b12acb81c0b32ad381c0b62adb81c0b92ae381c0bc2aeb81c0bf2af381c0c22af381c0c52af381c0c82af381c0cc2af381c0cf2af381c0d32aeb81c0d62aeb81c0da2ae381c0de2ad3886b2e61abbac6aaf01a9bd86a2fc1a6c0c6950a1a2c4c67d1d100076399cce070340de2e874381c0c937aba9d4e070314df0ec76381c0c137dbb5dae0702f8dfcef77b81c0bb3803c1e0e0702e4e06f178b81c0b7382bc9e4e07032d96b6483bcde6e07032d96b5484bd1e8e07032994b4485bd5eae07032994b3486bd9ece07032994b34873ddeee07032592b24883e1f0e07032592b24893e5f2e07032592b248a3e9f4e07032592be5f2c962cfb7db81c0c964af57ab158cb81c0b128e381c0b1290b81c0b0294381c0b029b381c0b02a2b81c0b02a7381c0b02aab81c0b12acb81c0b32af381c0b42b0b81c0b62b2b81c0b72b4b81c0b82b6381c0b92b7b81c0b92b9381c0ba2bab81c0ba2bbb81c0bb2bd381c0bb2be381c0bc2bf381c0bc2c0b81c0bd2c1b81c0bd2c2381c0be2c3381c0c02c4381c0c12c4b81c0c32c5b81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨32,48,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 26069 :=
  Segment.checked (readColumns 256 0x1dee070241203f376381c0b85c23d1e3e473b81c0cc662e1708f478f55b63c16d8ec5cae0700e89d6e0700e89dee0700e49e6e0700e49eee0700e49f4e0700e49fce0700e8a02e0700e8a08e0700eca0ee0700eca14e0700f0a18e0700f4a1ee0700f8a22e0700fca28e070104a2ce070108a32e070110a36e070114a3ae07011ca3ee070124a42e07012ca46e070134a48e070140a4ce070148a50e070154a52e070160a52e07016ca54e070178a54e070184a54e070194a54e0701a0a54e0701b0a52e0701bca4ee0701cca48e0701e0a40e0701f0a38e070204a6f358bb81c08639f4ce26e07022ce873287b81c0903a34c616e070254e933083b81c09b3a64ba06e070284e9d2b80381c0a63a84a5f8e0702b4ea3277c381c0b43a9491e8e0702ecea72078381c0c33aa46dd4e070338eab161aac446ab0b1aac146aaff1aabe46a8f41aa3bc6a6eb1a93a06a4e51a8b886a0e01a7b81c0de2a7381c0dc2a6381c0db2a5b81c0d92a5381c0d82a4b81c0d62a3b81c0d52a3381c0d42a2381c0d32a1381c0d32a0b81c0d229fb81c0d229eb81c0d129db81c0d129c381c0d129ab81c0d1299381c0d2297b81c0d2296381c0d3294b81c0d3293381c0d4291b81c0d5290381c0d628e381c0d728cb81c0d828ab81c0da288b81c0dc286b81c0de284381c0dc2813c5e2e874391c8e07036d5f4ed76b99cce0703651d0e673391c8e0703651d0e0703609d0e0703609d0e0703609d0e0703609cee0703649cce0703689c4e07037880000000000000000000000000000001bad01703285c6e0703189c8e0703089cae0702fc9cae0702f49cae0702e89cae0702e09c8e0702d89c6e0702d49c4e0702cc9c0b216fac45b8b116c2c05a4b01642c840001c8e0703789e8e0703609fce07034ca0ce070338a1ae07031d7ab359ab95ca8589b81c0c160ac964aa55289632e0702fd7eaf57a9d4ea351a79a3ee0702f97c9c392381c0be5f26ce52e0702f57a9a396b81c0bd5ea68e62e0702f57a9a39ab81c09a29cb81c09b29e381c09c2a0381c09d2a1b81c09e2a3381c09f2a4b81c0a02a5b81c0a22a7381c0a42a8381c0a62a9381c0a82aa381c0aa2ab381c0ac2ac381c0ae2acb81c0b12adb81c0b42ae381c0b72aeb81c0ba2aeb81c0bd2af381c0c02af381c0c32af381c0c62afb81c0c92af381c0cd2af381c0d02af381c0d42aeb81c0d82ae381c0dc2adb806b4e41ac3a46aeef1aabd46a4fc1a840c69b0b1a4c4868b1a19ec9c41d4e0703449dce07032c9e4e0703189eae0703089f0e0702f89f4e0702ec9fae0702e49fee0702dca02e0702d4a06e0702d0a08e0702cca0ae0702c8a0ce0702c8a0ee0702c8a10e07032994b3384381c0ca652cce12e07032994b338541208ff7fbd5eae07032994b4685381c0cb65ad4e1700803d5eae07032d96c0602d5a1700803d5eae07032d96c0602d5a18f67b381c0b63863d9ece0702d8e1cf77bb81c0b6387bddeee0702d8e22f87c381c0b839fcc226e0702e4e952f97c8a45158ab81c0ba5a846230e0702f0eab1a8d381c0be3acc7238e0702fcebb1e8f381c0c13b0c8240e07030cec92291381c0c43b3c8e46e070314ed52592b81c0c63b6c9a4ce07031cee12894381c0c73b94a652e070320ee8e070320aeee070320af2e070324af6e070328af92e97381c0cb3bf4be5ee070330f013098381c0ce3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨32,40,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27616 :=
  Segment.checked (readColumns 256 0x78b81c08c460dcddae0702d96c8b458d91d0e07032d96b65b22d163556e8d05c8e0700d09d6e0700cc9dee0700cc9e8e0700cc9f0e0700cc9f6e0700cc9fee0700cca04e0700cca0ae0700d0a10e0700d0a16e0700d4a1ce0700d8a20e0700dca26e0700e0a2ae0700e4a30e0700eca34e0700f0a38e0700f8a3ce070100a40e070108a44e070110a48e070118a4ce070120a4ee07012ca50e070134a54e070140a54e07014ca54e070158a56e070168a56e070174a54e070180a54e070190a52e0701a0a4ee0701b0a48e0701c0a42e0701d4a3ae0701e4a32e0701f8a2ce07020ca24e070220a1ee070234a8d3a85b81c0933a54d610e070260e9b3282b81c09e3a84ba02e070290ea32b7f381c0ab3a9c9df4e0702c8ea9237ab81c0b93aac79e2e070308ead1875b81c0cc3abc446b10b1ac4146b0ff1ac3e86aef51abbc46aeed1ab3a86ace71aab946a8e21a9b806a4e070378aa2e070374aa0e07036ca9ee070368a9ce070360a98e07035ca96e070358a92e070354a90e070350a8ce07034ca88e07034ca84e070348a82e070348a7ce070344a78e070344a72e070344a6ce070344a68e070348a62e070348a5ce07034ca56e07034ca50e070350a48e070354a42e070358a3ce070360a34e070368a2ce07036ca24e070364a1ae070360a12f47a3a9d4e572b81c0d7581bc5e2e874381c0d647ebb9dce773b81c0d547aba9d4e070354ddee773b81c0da6d35daed3576b99cce070365b2d2476399cce070365b2d147539dcee572b81c0da6d34d5d0e472381c0db6db591c4e07037480000000000000000000000000000000001b6cb16f3185c0c21702f85c0bb1702e45c0b71702d05beb316f2c45b8b016d2bc5acae168ab4594ad1602b0570ac1079b81c0d727eb81c0d3283381c0ce286b81c0c828a381c0c361ad56aa648d381c0c160ac964aa55289640e07030180b0582a1509f592b81c09e295381c0be5f2b55aa552a85429f4fa71e5ce0702f97c9c399381c0be5f26ce6ce0702f97c9b39d381c0be5f270e7ce070270a82e070274a88e070278a8ee070280a94e070284a9ae070288aa0e070290aa4e070298aa8e0702a0aace0702a8ab0e0702b0ab4e0702bcab8e0702c4abae0702d0abce0702dcabee0702e4ac0e0702f0ac2e0702fcac2e070308ac4e070318ac4e070324ac4e070330ac4e070340ac2e07034cac2e07035cac0e07036cabee070378abce31aeb9c6b6ec1acbc46aef71aabf46a5041a7c2c697131a347067b29175395cae070344ddee0703249e8ef77ba9d4e07030d1eef178badd6e0702fd1f4f379bb5dae0702ed1faf57abb9dce0702e11fef77bbbddee0702d5202e0702c8a06e0702c0a0afb7dbc9e4e0702bd20efd7ebcde6e0702b5210e0702b0a14ff7fbd5eae0702b121700803d5eae0702ad2190180bd9ece0702ad21b0180bd9ece0703198cab58740a04f77bb81c0c6632b161f0381bddeee0703198cac5883e1f0e07031d8ead488be1f0e07031d8eae489be5f2e07031d8eae48a3e9f4e07032190bc5e2bd62cfb7db81c0c8642f178b058cbf1f8e07032190bc5e2d96cb069040200e0702c4e91148a381c0b13a7c5e2ee0702c8eab1a8d381c0b43acc7238e0702d4ebd1f8fb81c0b73b148642e0702e4ecb2291381c0bb3b4c9248e0702f4ed92693381c0be3b7c9e4ee070300ee32894381c0c13ba4aa54e070308eef2b95b81c0c33bcb81c0c32bdb81c0c42beb81c0c42bfb81c0c52c0b81c0c62c1b81c0c72c2b81c0c82c34ce66e070328f0f3399b81c0cc3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨40,48,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27531 :=
  Segment.checked (readColumns 256 0x1e6e0702351a39378381c08c460e0dd8e0702d96c8c460dd1cce070359accb65ad96c8b458d99b835172b81c035275b81c034278381c03427a381c03327c381c03327db81c03327f381c034281381c034282b81c034284381c035285381c036286b81c037288381c038289381c03928ab81c03a28bb81c03b28cb81c03d28db81c03e28eb81c04028fb81c042290b81c044291b81c046292381c049293381c04b293b81c04e294381c051294b81c054294b81c057294b81c05a294b81c05e294b81c061294381c065293b81c068292b81c06c291b81c070290381c07528e381c07a28cb81c07e28ab81c083288b81c089287381c08e2a2cea16e07024ce953583b81c0993a6cc608e07027ce9f2e80b81c0a53a8ca9fae0702b0ea5267cb81c0b33aa489eae0702e8eab1d78381c0c33ab45dd4e07033ceaf101abc286af041abbf86aef91abbd06acf01ab3b06ace91aab9c6a8e41a9b886a6e01a9381c0de2a8b81c0dc2a7b81c0da2a7381c0d92a6b81c0d72a6381c0d62a5381c0d52a4b81c0d42a3b81c0d32a2b81c0d22a2381c0d12a1381c0d12a0381c0d029f381c0d029db81c0d029c381c0d029b381c0d0299b81c0d0298381c0d1296b81c0d1295381c0d2293b81c0d3292381c0d3290b81c0d528eb81c0d628cb81c0d828b381c0da289381c0da286b81c0d8284b81c0d72823c9e4e974b81c0d647f3bddee773b81c0d647bbadd6e572b81c0d5478ba1d0e070354ddae673381c0da6d3511d6e572b81c0da6d3511d4e572b81c0db6db551cee572b8dc6e070371b8d750000000000000000000000000000000000006b3345b4c616e3085babe16f2ec5bcb916eadc5b8b516dacc5b2b216b2c45a6b0166abc588b015cac441cae0703749eae0703589fee070348a0ee070334a1ee070320a2ae07031d8eba5d2d168ad58db81c0c2612cd66ac56291642e07030180b0582a150a0593381c09e295b81c09c298381c0be5f26ce68e0702f97c9b39c381c0be5f26ce78e0702f97c9b39fb81c09c2a1b81c09d2a3381c09e2a4b81c09f2a6381c0a02a7b81c0a22a8b81c0a32aa381c0a52ab381c0a72ac381c0a92ad381c0ab2ae381c0ae2af381c0b02afb81c0b32b0381c0b62b0b81c0b92b1381c0bc2b1b81c0be2b1b81c0c22b2381c0c52b2381c0c82b2381c0cb2b2381c0cf2b2381c0d22b1b81c0d62b1381c0d92b1381c0dd2b03846bee61af3a86b8f01ad3d46b0fb1ab4086a7091a7c44697181a2c905d6e874395cae07033d1e0ec763a1d0e0703211e8ef77ba9d4e0703091eee0702f89f4e0702e89faf97cbd5eaee77381c0b757fb81c0b42813f5faf97cbc5e2e0702c9608ff7fbedf6f279381c0af58340602fc7e3cde6e0702b960ee0702b0a130381bf9fcf47a381c0ab58541208ff7fbd5eae0702ad61700803d5eae0702a92190180bd9ece0702a921b0180bd9ece0702a921d02813ddeee0703198cab587c0e06f77bb81c0c6632ad62104823e1f0e0703198cac588be1f0e07031d8ead4893e5f2e07031d8ead489be5f2e07031d8eae48a3e9f4e07032190bc5e2bd62cfb7db81c0b038cbf1f8e0702c0e7f329040200e0702c5299168b381c0b23a946632e0702cceb11c8e381c0b53ae47a3ce0702dcec12090381c0b83b248a44e0702e8ecf2391b81c0bc3b54964ae0702f8edb2693381c0c03b84a250e070304ee72994b81c0c23bb4ae56e07030cef12c96381c0c43bd4b65ae070310ef8e070314afce070318b00e070318b053198b81c0c73c24ca64e070324f0b3299381c0ca3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨32,48,384,416,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 26122 :=
  Segment.checked (readColumns 256 0x1d6e0702e97493499191d2e0703359ab95ca492444572b81c0d76bb359ab95ca49244366d1085b441172381c040274b81c03f276b81c03f278381c03f279b81c03e27b381c03e27cb81c03f27e381c03f27f381c03f280b81c040282381c040283381c041284b81c042285b81c043286b81c044288381c045289381c04728a381c04828b381c04a28c381c04c28d381c04e28e381c05028f381c052290381c054290b81c057291381c05a291b81c05d291b81c060292381c063292381c067291b81c06a291b81c06e291381c072290b81c075290381c07928f381c07d28db81c08129e4c230e070218e89389c4b228e070229293399ccaa20e07023d29b2986b81c0943a84a212e070264ea52782b81c09f3aa49602e070294ead237eb81c0ab3abc85f2e0702c8eb11f7ab81c0ba3acc71e0e070308eb51875381c0cd3ad44c6b70d1adc206b7021adbec6b6f41adbb86b4e91ad3946b2e21acb81c0de2ac381c0dc2abb81c0d92ab381c0d72aab81c0d52aa381c0d32a9b81c0d12a9381c0cf2a8381c0cd2a7b81c0cc2a7381c0ca2a6381c0c92a5381c0c82a4b81c0c72a3b81c0c62a2b81c0c52a1b81c0c42a0381c0c429f381c0c429db81c0c429c381c0c429ab81c0c4299381c0c5297b81c0c5296381c0c6294b81c0c6292b81c0c7291381c0c828f381c0ca28d381c0ce28b381c0d1289381c0d4287381c0d6285381c0d8282b81c0d8280381c0d727db81c0d727b381c0d7278b81c0d8276381c0d9274391c8e070368dc4e07037880000000000000000000000000000000000000000000000000001c8e0703789e6e0703609fae070350a0ae07033ca18e070328a24e07031d8ec160ae974ad58c381c0c361a94e3ae07030582a1391b81c0bf5fa78e50e0702f97c9c396381c0be5f26ce62e0702f57a9a39ab81c09a29cb81c09a29eb81c09b2a0b81c09b2a2381c09b2a4381c09c2a5b81c09d2a6b81c09f2a8381c0a02a9381c0a22aab81c0a42abb81c0a62acb81c0a82adb81c0aa2ae381c0ad2af381c0af2afb81c0b22b0381c0b52b0b81c0b82b1381c0ba2b1381c0bd2b1b81c0c12b1b81c0c42b1b81c0c72b1b81c0ca2b1b81c0ce2b1b81c0d12b1b81c0d52b1381c0d92b0b81c0dd2b03846bee61af3b06baf21adbe46b3001abc1c6ab0e1a945869b1f1a34a9d4e070344ddce0703249e4e07030c9ece0702f89f2e0702e89f6e0702d89fce0702cca00e0702c4a04e0702b8a08e0702b0a0ce0702a8a0ee0702a4a10e0702a0a12e07029ca12e07029ca14e07029ca14e07029ca14e0702a0a16e0702a0a16e0702a8a16e0702aca16e0702b4a14e07032190af385381c0c964ac4e14e07032994b3384b81c0cb65ad4e10e07033198c2612dd20ce0702e4a0ae0702eca08e0702f0a8d3581b81c0be3a7caa04f97cbc5e2e0703016ab2380bc1e0e0703092b31c80bc1e0e0703112bb1680b81c0c63b0c3e02e070320ec92291446230180b81c0ca5b3c8e470180b81c0cc4b54964b0281381c0ce4b649a4d0381b81c0cf4b7c9e4f0381b81c0d04b8ca2510482381c0d04b9ca6530482381c0d14bacaa550582b81c0d24bbcae570582b81c0d24bccb2590683381c0d34) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨32,40,384,416,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 28243 :=
  Segment.checked (readColumns 256 0x27b3477381c0b85c23d1e3d575b81c0b75ba391c3c473381c0cc662dd6e8e470ed5b83a171b81c039274b81c039276b81c038278b81c03827a381c03727bb81c03727d381c03727eb81c038280381c038281b81c038282b81c039284381c03a285381c03b286b81c03c287b81c03d288b81c03e28a381c03f28b381c04128c381c04228d381c04428e381c04628f381c04828fb81c04a290b81c04d291381c04f292381c052292381c055292b81c058292b81c05b292b81c05f292b81c062292381c066292381c069291381c06d290b81c07128fb81c07528eb81c07928d381c07e28bb81c0822a2ce628e07021ce973388381c08c3a7cc21ae070244ea52e84b81c0963aa4ae0ce070270ead2881381c0a23abc99fce0702a4eb3237d381c0b03ad47dece0702e0eb71a78b81c0c13ae455d6e070330ebb0e1aec206bb011aebec6bcf51aebc06baeb1aeba06bae41ae3846b8e070378ab6e070370ab4e070368ab2e07035cab2e070354aaee07034caace070344aaae070340aa8e070338aa4e070334aa2e07032ca9ee070328a9ce070324a98e070320a94e07031ca90e070318a8ce070314a88e070314a82e070314a7ce070310a78e070310a72e070310a6ce070314a66e070314a60e070318a58e070318a52e07031ca4ce070320a44e07032ca3ce07033ca34e070348a2ce070350a24e070354a1ae070350a12e070350a08e0703509fee0703509f4e0703509eae0703549e0e07035c9d6e0703649c6e07037880000000000000000000000000000000000000000000000000001e4e07035c9f8e07034ca0ae07033ca18e070328a26e07030ca32e0703198cac38f381c0c361ad168ad56aa552a5692381c0a1294b81c09f297381c0bf5fa74e64e0702f97c9b39b381c0be5f26ce76e07026ca7ee07026ca84e07026ca8ce070270a92e070274a98e070278a9ee07027caa2e070284aa8e07028caace070290ab2e070298ab6e0702a0abae0702acabce0702b4ac0e0702bcac2e0702c8ac4e0702d4ac8e0702dcac8e0702e8acae0702f4acce070300acce07030cacee07031cacee070328acee070334acee070344acce070350acce070360acae070370ac8e01b1b906c4e81b0bb46bef31aebe46b7001acc1c6ad0e1a9c5c69d2174b81c0d13a34b5dee070320de6e0703049eee0702f09f4e0702dc9fae0702cc9fee0702c0a04e0702b0a08e0702a8a0ce07029ca10e070294a12e07028ca14e070284a18e070280a18e07027ca1ae070278a1ce070278a1ce070274a1ee070274a1ee070278a1ee070278a1ee07027ca210d86c2a1504823e1f0e070285a210a8541208f87c381c0c26128da210a8541208f87c381c0c361a99a1ee0703158aa9387c0e06f77bb81c0c763ab561d02813ddeee07032190b05a2ce61d02813ddeee07032994bf5facdea12d873ddeee0702d52ad2487bddeee0702dd007e5adc6a22f87c381c0b9429e56bf1f8fbfdfee0702ed0e765b1c86430080381c0bd449d56cd2391c0602e0702fd16735b4c92490281381c0c2469cd6d9269340e06e0703111e725b7c9e4ee07031920724b8ca250e07032122724ba4aa54e07032924724bb4ae56e07032d24734bc4b258e07033124744bd4b65ae07033524754be4ba5ce07033924764bf4be5ee07033924784c04c260e07033d227b4c0cc260e070345207e4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨40,48,384,416,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 28324 :=
  Segment.checked (readColumns 256 0x28f2c77b81c0b85c24120405a24b5dae0702e1708f478f96812f75381c0cc662e1708f478f5a733672b81c0db6db59accc662dd6e8e470f21b63b172381c03a274b81c039276b81c039278381c03927a381c03827bb81c03827d381c03827eb81c03827fb81c039281381c039282381c03a283b81c03a284b81c03b286381c03c287381c03d288381c03f289381c04028ab81c04128bb81c04328cb81c04528d381c04728e381c04928f381c04b28fb81c04d290b81c050291381c053291b81c056291b81c059291b81c05c291b81c05f291b81c063291381c067291381c06a290381c06e28fb81c07228eb81c07628db81c07a28c381c07f28ab81c083289381c0882a44da1ee070234e9b3186381c0923a8cba10e07025cea72b82b81c09d3aaca202e07028cead257eb81c0aa3ac489f2e0702c4eb31e7ab81c0b93ad465e0e07030ceb71475381c0ce3ae4346b9071ae4006bafa1aebd06baef1ae3ac6b8e71ae38c6b6e01adb81c0de2ad381c0db2acb81c0d92acb81c0d72ac381c0d52abb81c0d32aab81c0d12aa381c0cf2a9b81c0cd2a9381c0cc2a8381c0ca2a7b81c0c92a6b81c0c82a5b81c0c72a4b81c0c62a3b81c0c52a2b81c0c42a1b81c0c42a0381c0c329eb81c0c329db81c0c329c381c0c329ab81c0c3299381c0c4297b81c0c4296381c0c5294381c0c6292b81c0c7290b81c0c928eb81c0cc28d381c0d028b381c0d2288b81c0d4286b81c0d5284b81c0d4282381c0d427fb81c0d427d381c0d527a381c0d6277b81c0d7275381c0dd6eb6db6d94000000000000000000000000000000000000000000000000000072b81c0dd27a381c0d627f381c0d2283381c0ce286b81c0ca28a381c0c328d381c0b0290381c0a7292b81c0a3295381c09f297b81c09d299b81c0be5f270e70e0702f97c9b39e381c0be5f26ce80e07026ca86e07026ca8ee070270a94e070274a9ae070278aa0e07027caa6e070280aaae070288ab0e070290ab4e070298ab8e0702a0abce0702a8ac0e0702b0ac2e0702bcac6e0702c4ac8e0702d0acae0702dcacce0702e8acee0702f4ad0e070300ad0e07030cad2e070318ad2e070324ad2e070330ad2e070340ad0e07034cad0e07035cacee07036cacce01b2b8c6c8e71b1bb46c4f21b03e06bcff1ae41c6b30d1ab4586a52075ba1d0e572b81c0cf5a64a9e0e070318de8e0703009eee0702ec9f6e0702d89fae0702c8a00e0702bca04e0702aca0ae0702a4a0ee070298a10e070290a14e070288a16e070280a18e07027ca1ae070278a1ce070274a1ce070270a1ee070270a1ee070270a20e070270a20e070270a20e070274a20e070278a20e070280a20e07030984a3387b81c0c46229ce1ce0703198cab3874221102813ddeee07032190af686c0602f67b381c0c964af97cb26a5cd6190180bd9ece0702d5067c6a9cb218f67b381c0b7431e16b124863d9ece0702e510765aec7218f67b381c0bb449d16c3209046231148a442210080381c0bd459ca2c9229140602e0702fd1a715b4492490281381c0c147a0100706b5c964b0281381c0c4481c16dd2793c0e06e07031922705b84a2510482381c0c8491c16e72994c1208e07032926705bacaa550582b81c0cb499c16ef2b95c160ae07033128715bccb2590683381c0cd4a1c96f72d96c1a0ce07033928745becba5d0783b81c0cf4a9d56ff2f97c1e0ee0703412a775) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨32,48,416,448,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27408 :=
  Segment.checked (readColumns 256 0xa647dcce0703659a8e471396951f72b81c0db681352912071b81c0de6a12d28b216b928a83256ca45224839dca9c047273381c046274b81c046275b81c045277381c045278381c045279b81c04527ab81c04527bb81c04527d381c04527e381c04627f381c046280b81c047281b81c048282b81c049283b81c04a284b81c04b286381c04c287381c04e288381c050289381c051289b81c05328ab81c05528bb81c05728cb81c05a28d381c05d28db81c06028db81c06328db81c06728db81c06a28db81c06d28db81c07128d381c07528cb81c07828c381c07c28bb81c08028ab81c084289b81c088288381c08d286b81c0912a24ce14e070258e972e83b81c09b3a7caa08e070280ea52780b81c0a53aac91fae0702aceaf217cb81c0b23acc79eae0702e4eb71a78381c0c23ae455d4e070334ebb111af4306bd061af3fc6bef81afbc46bceb1af3986bce11af381c0de2aeb81c0da2aeb81c0d72ae381c0d52adb81c0d22ad381c0d02acb81c0cd2ac381c0cb2abb81c0c92ab381c0c72aab81c0c52a9b81c0c32a9381c0c22a8381c0c02a7b81c0bf2a6b81c0bd2a5b81c0bc2a4b81c0bb2a3b81c0ba2a2381c0ba2a0b81c0b929f381c0b929e381c0b929cb81c0b929b381c0b9299381c0b9297b81c0ba296381c0ba294381c0bb292b81c0bc290b81c0be28eb81c0c128cb81c0c628ab81c0cb288381c0ce286381c0d2283b81c0d4281381c0d627eb81c0d727bb81c0d7279381c0d8275b81c0da271b81c0de2000000000000000000000000000000000000000000000000000072381c0de279381c0d827db81c0d5281b81c0d1285381c0cd288381c0c828b381c0bf28e381c0c6632b0e42e07030d86a6393381c0c26128ce54e07030180a0397b81c0c06027ce66e0702fd7e9e39c381c09e29e381c09e29fb81c09e2a1b81c09e2a3b81c09e2a5381c09e2a6b81c09f2a8381c0a02a9b81c0a12aab81c0a32ac381c0a42ad381c0a62ae381c0a82af381c0aa2afb81c0ac2b0b81c0af2b1381c0b12b1b81c0b42b2381c0b72b2b81c0ba2b3381c0bd2b3b81c0c02b3b81c0c32b3b81c0c62b3b81c0c92b4381c0cd2b3b81c0d02b3b81c0d42b3b81c0d82b3381c0dc2b33806cae51b23ac6c6f21b0be86c1011af4206b90f1ad4586ad1e75381c0d03a9495dee07031ce9b2d79b81c0c13a1ce5ece0702ecdf2e0702d89f8e0702c89fee0702b8a04e0702aca08e07029ca0ce070290a10e070288a12e07027ca14e070274a14e07026ca16e070264a16e070260a18e070258a18e070254a18e07024ca18e070244a18e07023ca16e070230a16e07021ca14e070208a12e0702b95c7c384381c0ac561dce0ee0702ad5675383381c0aa551d0e08e0702a5528e471c9206e0702c93e70380b81c0cc662e1386f480381c0cf67af5346e47f381c0c04c9b8dfae070309326d3a54c5f6e070311326c4a8ca5f2e070319346c4ab489f0e070325366c4adc75ece07032d386c4af45de8e0703353a6c4b0c49e4e07033d3c6c4b2435e0e0703453e6d4b3c25dee07034d406e4b5411dae070355426e4b6401d6e07035d42704b73edd4e07036142714b83ddd2e07036542724) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨32,48,416,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 27885 :=
  Segment.checked (readColumns 256 0x2b31973381c0d9659212af1872b81c0db679192ad1871b81c0de699152ab186b10caa7196c108aa11b70104a9d359ac75cce070101295369b489d2e070101289369b4a5d6e0700fd1dae0700fc9e0e0700fc9e4e0700fc9e8e0700fc9ece0700fc9f2e0701009f6e0701009fae0701049fee070108a02e07010ca08e070110a0ce070114a10e070118a14e070120a18e070124a1ce07012ca1ee070134a22e07013ca26e070144a28e07014ca2ce070158a2ee070164a2ee070170a30e070180a30e07018ca30e070198a30e0701a8a2ee0701b8a2ee0701c8a2ce0701d4a2ae0701e4a26e0701f4a24e070208a20e070218a1ce070228a18e07023ca12e070250a0ee070264a8d3b82381c09e3a6cce02e07028cea52d7f381c0aa3aaca5f4e0702c0eaf257ab81c0b83acc81e2e070304eb71b75b81c0cc3ae4586bb111af42c6bd051af3f86bcf71af3c06bceb1af39c6bce31aeb806bae070370ab8e070364ab8e070358ab6e070350ab4e070344ab2e07033cab0e070334aaee07032caace070324aaae07031caa6e070314aa4e070310aa0e070308a9ce070304a9ae070300a96e0702fca90e0702f8a8ce0702f4a86e0702f4a80e0702f0a7ce0702f0a76e0702f0a70e0702f0a6ae0702f0a62e0702f0a5ce0702f4a56e0702f4a4ee0702f8a46e070304a3ee070314a36e070324a2ee070334a24e070340a1ce07034ca12e070354a08e0703589fce0703589f2e07035c9e6e0703609d8e0703689c6e07037880000000000000000000000000000000000000000000000000001c8e0703789e6e0703609f8e070350a08e070344a16e070338a24e070328a30e070318a3ae0702fca46e0702d4a50e0703198cac396b81c0c4622a0e62e07030d86a539b381c0a429d381c0a229f381c0a22a1381c0a12a2b81c0a12a4b81c0a12a6381c0a22a8381c0a22a9b81c0a32aab81c0a42ac381c0a62ad381c0a72aeb81c0a92afb81c0ab2b0381c0ad2b1381c0af2b1b81c0b22b2381c0b52b3381c0b72b3b81c0ba2b4381c0bd2b4381c0c02b4b81c0c32b4b81c0c62b4b81c0ca2b5381c0cd2b4b81c0d02b4b81c0d42b4b81c0d82b4381c0dc2b43806cee51b33a86caf01b23dc6c4fe1b0c186bf0c1aec506b51b1ab491d4e07033cea32c77b81c0c63a4cdde8e0702fcdeee0702e89f6e0702d49fce0702c0a00e0702b0a06e0702a4a0ae070294a10e070288a12e07027ca16e070274a18e07026ca1ae070264a1ae07025ca1ce070254a1ce07024ca1ce070248a1ce070240a1ce070238a1ce07022ca1ce07021ca1ae07020ca1ae0701f4a18e0702ad5676385b81c0a9549c8e12e0702a15070384381c0a7539b8e0ee0702994c6c382b81c0ae4f9a8e08e07032d96b54d9a1204e0703359aba4d19d200e07033d9ec6632f532665a6ce1fee07030132654aacbdfae07030932654ad4a1f6e07031534644af489f2e07031d36644b1475eee0703253a634b3461eae07032d3c634b4c4de6e0703393e634b5c39e2e07034142634b7429e0ec763a1d0e07034944646b8415dce07035146644b9c05d8e07035948654babf5d4e0703614a654bbbe5d2e0703654c664) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨32,48,448,480,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 26214 :=
  Segment.checked (readColumns 256 0xaf42dc8e0703717e594aec29c6e07037588574ae42192552adc1d9c532ad41da6522ac421b4502ab4be5f097013cea70d71b81c04e3a84c6631372b81c04d4a64ca651873381c04d4a3481d0e070130e7d2975381c04c376381c04c277381c04c278381c04c279381c04d27a381c04d27b381c04e27c381c04f27d381c05027e381c05127f381c05227fb81c053280b81c055281b81c057282381c059283381c05b283b81c05d284b81c05f285381c062285b81c065286381c069286381c06c286381c070286381c074286381c077286381c07b286381c07f285b81c082285381c086284b81c08a284381c08e283b81c092282b81c096282381c09a281381c09e280381c0a227eb81c0a727db81c0ac27c381c0b227ab81c0b8279381c0be2a4cc5dce070318e9d2874b81c0d03a94806a91a1ab4506af0c1acc106b4fb1adbc86b6eb1ae3946b8e01ae381c0dd2ae381c0d92adb81c0d62adb81c0d32ad381c0d12ad381c0ce2acb81c0cb2ac381c0c92abb81c0c72ab381c0c42aab81c0c22aa381c0c02a9381c0be2a8b81c0bd2a7b81c0bb2a7381c0b92a6381c0b82a4b81c0b72a3b81c0b62a2381c0b52a1381c0b429fb81c0b429e381c0b329cb81c0b329b381c0b3299b81c0b3298381c0b3296381c0b3294b81c0b3292b81c0b5290b81c0b728eb81c0ba28c381c0bf28a381c0c5287b81c0cb285381c0cf282b81c0d2280381c0d527d381c0d7279b81c0d9276381c0db271381c0de2000000000000000000000000000000000000000000000000000071b81c0de277b81c0d927c381c0d627fb81c0d4283381c0d1286381c0cf289381c0cb28bb81c0c728eb81c0c3291381c0bd293b81c0b6295b81c0b0298381c0ac29a381c0a929c381c0a829e381c0a62a0381c0a62a1b81c0a52a3b81c0a52a5381c0a52a6b81c0a62a8381c0a72a9b81c0a82ab381c0a92ac381c0ab2adb81c0ac2aeb81c0ae2af381c0b02b0381c0b22b1381c0b42b1b81c0b62b2b81c0b82b3381c0bb2b3b81c0be2b3b81c0c12b4381c0c42b4381c0c72b4b81c0ca2b4b81c0cd2b4b81c0d12b4381c0d52b4381c0d82b3b81c0dc2b3b846cce71b2bb46c8f61b1bfc6c3081afc3c6bb161adc746af2574b81c0d13a94b9dae070324e953878b81c0c237a381c0bd27bb81c0b827d381c0b327e381c0af27f381c0ab280381c0a8281381c0a4282381c0a1282b81c09f283381c09c283b81c09a284381c098284381c096284381c094284b81c092284b81c08f284381c08d284381c08a284381c087283b81c083283381c07f282b81c07a282381c076281b81c073281381c0a8541c0e00e07029d4e6e37fb81c0a6531b0dfae0702954a6937e381c0a45219cdf4e07030984a3519991f2e0702d5586437bb81c0be5418cdece07030d4e6237a381c0c753984de6e07032d5060378b81c0d76bb3550604a5cb9e0e07033d525f4a9495dce070345565f4abc79d8e07034d5a5f4adc61d6e0703555c5f4af449d2e07035d60604b1431cee07036564604b241dcce07036968614) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨32,48,480,512,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26777 :=
  Segment.checked (readColumns 256 0x2d6fd72381c0dc571a12d4fb71b81c0dd5a1952d53198be574623b4bdd805f2b3bd58a5d2b33d1945b2b2cb258f467968ec72d96bdd9e593b0cba5cfc67160ebd2f97c05c4e0703799a575adc1dc6e0703759a564ac431cae07036d9e554aacce671273381c0cf67af97c9b4d955ea3359ac65d0e0702f97c9b4d955a99369b481d2e07026d36555a2ca5d6e070154ddae0701549dee0701589e0e0701589e4e07015c9e8e0701609ece0701649f0e0701689f4e0701709f6e0701749fae07017c9fee070184a00e07018ca04e070194a06e0701a0a08e0701b0a0ae0701c0a0ce0701cca0ce0701dca0ee0701eca0ee0701fca0ee070208a0ee070218a0ee070224a0ce070234a0ce070240a0ae070250a08e07025ca06e07026ca02e070278a00e0702889fce0702989f8e0702a89f4e0702bc9f0e0702d09eae0702e49e4e0703009dce07031ca833474b81c0d03a549c69d1f1a8c5c6a7101aac206acfe1ac3d46b2ed1ad39c6b6e21adb81c0dd2adb81c0da2ae381c0d62ae381c0d32ae381c0cf2adb81c0cc2adb81c0c92ad381c0c62acb81c0c42acb81c0c12abb81c0bf2ab381c0bd2aab81c0bb2aa381c0b92a9381c0b72a8b81c0b52a7b81c0b32a6b81c0b22a5381c0b12a4381c0b02a2b81c0af2a1b81c0ae2a0381c0ad29eb81c0ac29d381c0ac29bb81c0ab29a381c0ab298381c0ab296b81c0ab294b81c0ac292b81c0ad290b81c0c763ab8e38e07032190b038c381c0ca652d0e26e0703359aba387381c0c5284b81c0cc281b81c0d127eb81c0d527b381c0d8277381c0da271b81c0de2000000000000000000000000000000000000000000000000000071b81c0de277381c0d927b381c0d627eb81c0d5281b81c0d3284b81c0d1287b81c0cf28a381c0cd28cb81c0ca28f381c0c6291b81c0c2294381c0bd296381c0b8298b81c0b429ab81c0b029cb81c0ae29eb81c0ad2a0381c0ac2a2381c0ab2a3b81c0ab2a5b81c0ab2a7381c0ac2a8381c0ac2a9b81c0ad2ab381c0ae2ac381c0b02ad381c0b12ae381c0b32af381c0b52b0381c0b62b1381c0b82b1b81c0ba2b2381c0bd2b3381c0bf2b3b81c0c12b4381c0c42b4b81c0c72b4b81c0c92b5381c0cc2b5381c0cf2b5381c0d32b5381c0d72b5381c0da2b53806d2e41b43a86d0f21b3bf06cd051b24306c7131b0c646bd1f74b81c0d13adc99dce070320eb12c78b81c0c13a9ccdeae0702ece993b7c381c0b537d381c0b027eb81c0ac280381c0a7281381c0a3282b81c09f283b81c09c284381c098285381c095285b81c092286381c08f286b81c08c286b81c089286b81c086287381c083287381c080286b81c07c286b81c079286b81c075286381c071285b81c06d285381c06a284381c067283b81c065282b81c063282381c061281381c05f280381c05d27f381c09e4f16cdf8e0702753a5a37d381c09c4e160df0e070271385737b381c09b4d958de8e07026d3655379381c0be5f26d3655478381c0bd5ea693454477381c0cf67b198cbd5ea693454676b81c0cc5f150dd6e0703457c543a54a1d2e0703557c544a8481cee0703617e544aa465cce07036982544) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨32,48,256,512,81920,98304⟩ := (cutB 384 (cutB 320 (cutB 288 (cutF 90112 (cutA 40 (cutB 272 b0_ok b1_ok) (cutB 272 b2_ok b3_ok)) (cutA 40 (cutB 272 b4_ok b5_ok) (cutB 272 b6_ok b7_ok))) (cutF 90112 (cutA 40 b8_ok b9_ok) (cutA 40 b10_ok b11_ok))) (cutB 352 (cutF 90112 (cutA 40 b12_ok b13_ok) (cutA 40 b14_ok b15_ok)) (cutF 90112 b16_ok (cutA 40 b17_ok b18_ok)))) (cutB 448 (cutB 416 (cutF 90112 b19_ok (cutA 40 b20_ok b21_ok)) (cutF 90112 b22_ok b23_ok)) (cutB 480 b24_ok b25_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
