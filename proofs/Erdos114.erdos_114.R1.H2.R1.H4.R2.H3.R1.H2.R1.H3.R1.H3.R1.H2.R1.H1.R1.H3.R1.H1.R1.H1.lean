import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
def b0 : Box := ⟨128,144,0,48,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26241 :=
  Segment.checked (readColumns 256 0x8a381c066288b81c065286b81c065285381c064283381c064281381c06427fb81c06427db81c06427bb81c0a251190de6e0702894464377b81c0c26128d4665475381c0d168b0984a3519995c6e070379ae6636b19c5b068171b81c06a273b81c06b274b81c06d275b81c06e276b81c070277381c072277b81c074277b81c076277b81c078277381c07b276b81c07d276381c080275381c083274381c086273381c08a272b81c08e273381c0dc6e35daecd66ae97493673b81c0d860268dd0e07035c9d2e0703589d4e0703589d6e0703549d8e0703509d8e0703509dae07034c9dae07034c9dae0703489dce0703489dce0703489dce0703489dce0703449dce0703449dce0703449e0e874381c0d1379381c0d127a381c0d127b381c0d127bb81c0d127c381c0d227c381c0d227c381c0d227c381c0d327bb81c0d327ab81c0d427a381c0d5278b81c0d6277381c0d8275b81c0da272b81c0dd20058a6857495162a445a88e16fa305c8e0702289d0e0702209d6e07021c9dee0702149e4e0702109ece07020c9f2e0702089f8e070204a00e070204a06e070204a0ce070200a12e070200a18e070200a1ee070200a24e070204a2ae070204a30e070208a36e070208a3ae07020ca40e070210a46e070218a4ae070220a4ee070224a52e07022ca54e070234a58e07023ca5ce070244a60e07024ca62e070258a66e070260a68e07026ca6ce070274a6ee070280a70e070290a72e07029ca72e0702aca74e0702bca76e0702cca76e0702e0a76e0702f4a770d86b81c0c239dc361ae070320e770d86b81c0ce39d4361af67b3add6e070359672e419c39c66ee070370a6ae070354a68e070340a66e07032ca62e070320a5ee070310a5ce070304a58e0702fca56e0702f0a52e0702e8a4ee0702e0a4ae0702d8a46e0702d0a42e0702cca3ee0702c8a38e0702c4a34e0702c0a2ee0702bca2ae0702bca24e0702b8a1ee0702b8a18e0702b8a12e0702bca0ce0702bca04e0702c09fce0702c49f4e0702d09ece0702dc9e2e0702e89d6e0702fc9cae070314800000000000000000001c6e0703749cae07036c9cce0703689cee0703689cee0703649d0e0703649d0e0703609d2e0703609d2e07036db6d6374b81c0d2274b81c0cd274b81c0c8275381c0c2275b81c0bd277381c0b7278b81c0b227ab81c0ad27cb81c0a827f381c0a2281b81c09e283381c099284b81c094285b81c08f286b81c08b286b81c087286381c083286381c081285b81c07e285b81c07c285381c07a284b81c077284b81c075284381c073283b81c071283381c070282381c06e281b81c06c280b81c06b27fb81c06927f381c06827db81c06627cb81c06527b381c06427a381c063278b81c062276b81c061274b81c060272381c05f26c97c59c5e1659785cae0703799a964b1791dee07035d9a5e37b381c0d06832190c06027d3e5e67e381c0c06027d3e5e481381c0c06027d3e5e483b81c0a05017ce18e070281405f388b81c0a050180e2ae070285426138d381c06328f381c064291381c065293381c067295381c069296b81c06b298381c06d299b81c06f29b381c07129cb81c07429e381c07629f381c0782a0b81c07a2a1b81c07d2a3381c07f2a4381c0822a5b81c0852a6b81c0882a7381c08b2a8381c08e2a8b81c0912a9b81c0952aa381c0982aab81c09b2abb81c09e2ac381c0a22acb81c0a52acb81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨128,144,0,48,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27776 :=
  Segment.checked (readColumns 256 0x22ae07016ca24e070168a1ce070164a16e070164a0ee070160a06e070160a00e0701609f8e070271385837c381c09c4e160de8e0702f97c9c4e1611e0e0702fd7e9d4e9651d6e070361b0d0682fd7e9d4e9659c8e070379aa5a36a16c5ae5b1701745cce0701789d2e07017c9d6e0701809d8e0701889dae0701909dce0701949dce07019c9dce0701a49dae0701ac9d8e0701b49d6e0701c09d2e0701c89d0e0701d49cee0701e09d0e0701ec9d4e070351a8c8642bd5e7e575b81c0d56ab2592b158a095dae0703458e86377381c0d05e22cde0e07033d6491378b81c0ce51a70de6e0703349e8e0703309eae07032c9eae07032c9ece0703289ece0703289ece0703249ece0703249eef178badd6e0703251f2ec76381c0c837dbb5dae070320dfcef77b81c0c8380381c0c8280b81c0c8281381c0c8281b81c0c9281b81c0c9281b81c0c9281381c0ca280b81c0cb27fb81c0cc27eb81c0cd27db81c0cf27c381c0d127a381c0d3278381c0d6274b81c0da2005a25c57892162a3c59c8c16b2245b8871702145cae0702109d2e0702089dae0702049e0e0702009e8e0701fc9eee0701f89f6e0701f89fce0701f4a02e0701f4a08e0701f4a0ee0701f4a14e0701f4a1ae0701f4a20e0701f8a26e0701f8a2ce0701fca32e070200a36e070204a3ce07020ca40e070210a44e070218a48e070220a4ce070228a4ee070230a52e070238a56e070240a58e07024ca5ce070254a5ee070260a62e07026ca64e070278a66e070284a68e070294a6ae0702a4a6ae0702b4a6ce0702c4a6ce0702d8a6ce0702eca6d0b85b81c0c039b42e16e070318e6d0b85bd5eae07033526b0a853d5eaea75381c0d559a3946670d86ba0a64e070374a60e070358a5ee070344a5ae070334a56e070324a54e070318a50e07030ca4ce070300a4ae0702f8a46e0702f0a42e0702e8a3ee0702e0a3ae0702dca34e0702d4a30e0702d0a2ce0702cca26e0702cca20e0702c8a1ce0702c8a16e0702c8a10e0702c8a08e0702c8a02e0702cc9fae0702d09f2e0702d49eae0702dc9dee0702e89d4e0702f89c4e07031480000000000000000000001c8e0703709cee0703649d2e07035c9d4e0703589d8e0703549d8e070369b4d76bb511dae070365b2d2377381c0d86c340ddce070359accc377381c0c7277381c0c2277381c0bc277381c0b7277381c0b1277381c0ac278381c0a6279b81c0a127b381c09c27cb81c09727eb81c093280b81c08e282381c08a283b81c086284b81c082284b81c07e284b81c07a284b81c078284381c075284381c073283b81c071283b81c06f283381c06d282b81c06b282381c069281b81c067281381c066280381c06427fb81c06227eb81c06127db81c06027cb81c05e27b381c05d27a381c05c278b81c05b277381c05a275381c059273381c0592701605ac5716695c59057173b81c0dc63a3d1e57479381c0d664241205747cb81c0cf67b2d96c763af97c9c4e15de00e0702f97c9c4e1e8f457583381c0be5f2713858486381c0be5f2713858488b81c09d4e964e2ce0702753a5938db81c09d4e968e40e0702793c5b392381c05c294b81c05e296b81c05f298b81c06129a381c06329c381c06529db81c06729f381c06a2a0b81c06c2a2381c06f2a3b81c0712a5381c0742a6381c0762a7b81c0792a9381c07c2aa381c07f2ab381c0832ac381c0862ad381c08a2ae381c08e2aeb81c0912afb81c0952b0381c0992b0b81c09c2b1b81c0a02b2381c0a32b2b81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨128,144,0,48,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27641 :=
  Segment.checked (readColumns 256 0x8ab81c056288b81c055287381c054285381c054283b81c053281b81c053280381c09a4d14cdf8e070269345337c381c09a4d14cde8e0702f57a9a4d14d1e0e07033d9ebd5ea693453575b81c0d769150dc8e070379a4543691545ac5616f9585cae0701609d0e0701649d4e0701689d6e07016c9d8e0701749dae0701789dae0701809dae0701889d8e0701909d6e0701989d4e0701a09d2e0701ac9cee0701b49d0e0701c09d2e0701cc9d6e07034da6c6632ad5676576b81c0d46a31d8ead569e55dce070351a8c8642bd5e7d578381c0ce60a04de4e0703356e86379b81c0cc5722cdeae07032d429637b381c0ca27bb81c0c927c381c0c827c381c0c827c381c0c727cb81c0c727d3cde6ed76b81c0c647e3b9dce070318dfcef77b81c0c6380bc1e0e070318e06f178b81c0c5382b81c0c5283381c0c6283b81c0c6283b81c0c6283b81c0c7283381c0c7282b81c0c8282381c0c9281381c0ca280381c0cc27eb81c0cd27d381c0d027b381c0d2278b81c0d5274b81c0da200056278570961612445968e169a2c5b28816f2185c6e0702109cee07020c9d6e0702089dce0702009e4e0702009eae0701fc9f2e0701f89f8e0701f89fee0701f4a04e0701f4a0ae0701f4a10e0701f8a16e0701f8a1ce0701f8a22e0701fca28e070200a2ce070204a32e070208a36e070210a3ae070214a3ee07021ca42e070224a46e07022ca48e070234a4ce07023ca50e070248a52e070250a56e07025ca58e070268a5ce070274a5ee070280a5ee070290a60e0702a0a62e0702b0a62e0702c0a62e0702d4a650984b81c0ba39942612e0702fce630884381c0c539842210f47a381c0cc497c1e0ef379ba5d2e07035565ce7196ba8658e0195381c0d7294b81c0d2293b81c0ce292b81c0cb292381c0c7291381c0c5290381c0c228f381c0c028e381c0be28d381c0bc28c381c0bb28b381c0b9289b81c0b8288b81c0b7287381c0b7286381c0b6284b81c0b6283381c0b6281381c0b627fb81c0b727db81c0b827bb81c0b9279b81c0bb277381c0be274381c0c226fb244000000000000000000000001cae07036c9d0e0703609d4e0703589d8e070369b4d76bb511dae070369b4d3377381c0d96cb44ddce070361b0cf377b81c0d66b330ddee070351a8c8378381c0c3278381c0bd278381c0b8278381c0b2277b81c0ac277b81c0a7277b81c0a1278b81c09c279b81c09727b381c09327cb81c08e27eb81c08a280381c085281b81c081282b81c07d283381c079283381c076283381c073282b81c071282b81c06f282b81c06d282381c06b281b81c069281381c067280b81c065280381c06327fb81c06227eb81c06027e381c05f27d381c05d27c381c05c27b381c05b279b81c05a278b81c059277381c058275b81c057273b81c056271b81c05626e1545a45516515058a54173b81c0dc61150de4e070359828b459511f4e070341868c46155202e07033d9ec763b0d86be5f26d3655783b81c0be5f26d36793c95961ae0702f97c9b4d9e4f256589381c0be5f271385748bb81c09c4e160e38e0702713858390b81c09d4e964e4ce0702793c5b395381c05c297b81c05e299b81c05f29b381c06229d381c06429eb81c0662a0381c0692a1b81c06b2a3381c06e2a4b81c0712a6381c0742a7b81c0762a9381c0792aab81c07c2ac381c0802ad381c0842ae381c0872af381c08b2afb81c08f2b0b81c0932b1b81c0962b2381c09a2b3381c09d2b3b81c0a12b4381c0a42b4b81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨128,144,48,96,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26395 :=
  Segment.checked (readColumns 256 0x8e381c05e28cb81c05d28ab81c05c288b81c05c286b81c05b284b81c05b282b81c05a280b81c05a27e381c05a27c381c09d4e964de4e0702753a5a376381c0bf5fa753a5a472381c0dc6d168db25b16c96c5cce0701709d6e0701749dee07017c9e4e0701809e8e0701849eee07018c9f2e0701909f4e0701989f8e07019c9fae0701a49fce0701ac9fce0701b89fce0701c09fce0701c89fce0701d49fae0701dc9fae0701e89f6e0701f49f4e0702009f0e07020c9ece07021c9e8e07022c9e4e07023c9e0e0702509dce0702749dce0702ac9dce0702f49dce0703249dce070361b0d0377b81c0d2277b81c0d2277b81c0d2277b81c0d2277b81c0d2277381c0d2277381c0d2277381c0d2277381c0d2276b81c0d3276b81c0d3276381c0d3276381c0d4275b81c0d4275381c0d5275395cae070358dd4e572b81c0d7374b81c0d8273b81c0da272381c0dd200000000068ab45b8a4171381c09e273b81c09a275b81c097277381c095279381c09227b381c09127cb81c08f27e381c08e280381c08d281b81c08c283381c08c284b81c08c286b81c08b288381c08b289b81c08c28b381c08c28cb81c08e28db81c08f28f381c090290381c092291381c093292381c095293381c097294381c099295381c09b296381c09d297381c09f298381c0a1299381c0a4299b81c0a729ab81c0aa29b381c0ad29c381c0b029cb81c0b429d381c0b829db81c0bd29e43a1ce070304e7b0e87381c0c739f43e1ee070334e7d0f87bddeeeb75b81c0d559f39067ce619eb81c0db29e381c0d329db81c0ce29d381c0c929cb81c0c529c381c0c129bb81c0bd29b381c0ba29ab81c0b7299b81c0b4299381c0b2298b81c0af297b81c0ad296b81c0ab296381c0a9295381c0a7294381c0a6293381c0a4292381c0a3291381c0a2290381c0a128f381c0a028db81c09f28cb81c09e28b381c09e289b81c09d288381c09e286b81c09e285381c09f283b81c0a0281b81c0a1280381c0a227eb81c0a427cb81c0a627b381c0a8279381c0ab277381c0ae275381c0b2273381c0b82702fc400000000001c6e0703749cce07036c9cee0703689cee371b81c0d9373b81c0d8273b81c0d8274381c0d8274381c0d8274381c0d7274381c0d8274381c0d8274381c0d8274381c0d8274381c0d8273b81c0d9273b81c0d9273b81c0da273381c0da273381c0db272b81c0dc272381c0de6f371b8d86c33d9ebd671b81c0b0273381c0a7275381c0a0276b81c09a278381c094279381c091279b81c08e27ab81c08c27b381c08927bb81c08727bb81c08427c381c08227c381c08027c381c07e27bb81c07c27bb81c07a27b381c07827ab81c07627a381c074279b81c073278b81c071277b81c070276b81c06e275b81c06d274381c06c272381c06b26f9a85a6691659a059067172381c0de642613067476b81c0d96419cde6e07034d92984c1fcfe6657cb81c0d168b0984a3519995fce07030984a351999206e07030984a351999210e07028d4666386381c0a45219ce22e070291486738ab81c06828cb81c06928eb81c06a290b81c06c292b81c06d294b81c06e296b81c070298b81c07129ab81c07229cb81c07429e381c0752a0381c0772a1b81c0792a3381c07a2a4b81c07c2a6381c07d2a7b81c0802a8b81c0822a9b81c0852aab81c0882ab381c08a2ac381c08d2ad381c0902adb81c0932aeb81c0962af381c09a2b0381c09d2b0b81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨128,144,48,72,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27816 :=
  Segment.checked (readColumns 256 0x8eb81c05528cb81c05428b381c053289381c052287381c051285381c051283381c050281381c0984c13cdfae070261304f37cb81c0984c13cde6e0702f178984c13d1dae0703399cbc5e261304f572b81c0dd6b13cdaa5016b9405c8e0701449d2e0701489dae07014c9e2e0701509e8e0701549ece0701589f0e0701609f4e0701649f6e07016c9f8e0701749fae0701789fae0701809fae07018c9fae0701949f8e07019c9f8e0701a89f4e0701b09f2e0701bc9eee0701c89ece0701d49e8e0701e49e6e0701f09e4e0702009e2e0702109e4e07022c9e6e07024c9e6e0702789e8e0702c49e8e0703009e8e07034da6c637ab81c0d56ab24deae070359acd168b2d1e8e070359acd168b399ccb57a381c0cc27a381c0cc27a381c0cc27aba9d4e070330deceb75b81c0cc37b3add6e070334deee0703349eee0703389eee07033c9eee0703409ece0703449e8e0703489e4e07034c9e0e0703549d8e0703609cee07036c80000000180a81682745b29816fa505c8e0702449d0e0702389d8e0702309dee07022c9e6e0702249ece0702209f4e07021c9fae070218a00e070218a08e070214a0ee070214a14e070214a1ae070218a20e070218a26e07021ca2ae070220a2ee070224a34e070228a38e070230a3ce070234a40e07023ca44e070244a48e07024ca4ae070254a4ee070260a52e070268a54e070274a58e070280a5ae07028ca5ee070298a60e0702a4a64e0702b4a66e0702c4a68e0702d4a6ae0702e8a6b0a85381c0bf39b42e16e070314e6d0b85bd5eae07033126b0a853d5eaea75381c0d559ab986690f87ba8a66e070378a64e070354a62e070340a60e07032ca5ce07031ca5ae070310a58e070300a56e0702f4a54e0702e8a50e0702dca4ee0702d4a4ce0702cca48e0702c4a44e0702bca42e0702b4a3ee0702b0a3ae0702a8a36e0702a4a32e0702a0a2ce07029ca28e07029ca24e070298a1ee070298a1ae070294a14e070294a0ee070298a08e070298a00e0702a09fae0702a49f2e0702a89ece0702b09e4e0702bc9dce0702c89d2e0702d49c8e0702e89bac1100000000000000072b81c0dc274b81c0d9275b81c0d8276b81c0d6276b99cce070358ddae673381c0d5376399cce070354dd8e0703509d8e0703509d8e0703509d8e0703509d8e070369b4d76bb511d8e070365b2d2375b81c0da6d34da6c5475b81c0b9275b81c0b1275381c0aa274b81c0a4275381c09e276381c099277b81c094279381c09027b381c08b27cb81c08727db81c08327e381c08027eb81c07d27eb81c07b27eb81c07927eb81c07727eb81c07427eb81c07227eb81c07027e381c06f27db81c06d27d381c06b27cb81c06a27c381c06827b381c06727a381c065279381c064278381c063277381c062275b81c061274381c060272b81c05f2701785b05e16697458c5d1609705cae0703757e5c377b81c0d85f2391c5d47b381c0d45f2391c5d47eb81c0ce5f2391c5d481381c0c75f178e10e07030180b05827d3e5e586b81c0c0602c160a05017d622e070281405f38b381c0a050180e36e070285426138fb81c0a150988e46e0702894464393b81c066296381c068298381c06a29a381c06b29c381c06d29db81c06f29fb81c0722a1b81c0742a3381c0762a4b81c0782a6381c07a2a7b81c07c2a9381c07e2aa381c0812abb81c0832acb81c0862adb81c0882aeb81c08b2afb81c08e2b0b81c0912b1b81c0942b2b81c0972b3381c09a2b4381c09d2b4b81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨128,144,72,96,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27677 :=
  Segment.checked (readColumns 256 0x8fb81c05328e381c05228c381c05128a381c050288b81c04f286b81c04e284381c04d282381c04c27fb81c0964b130df4e0702592c4b37ab81c0bb5da592c4b477381c0ce672ed76964b12d5cae070375b04b36b1305b04c172b81c04d275b81c04d277b81c04e279b81c04f27b381c05027cb81c05127e381c05327f381c054280381c056280b81c057281b81c059281b81c05b282381c05d282b81c05f282b81c061282b81c064282381c066281b81c069281381c06c280b81c06e280381c07127f381c07527e381c07827d381c07b27cb81c08027bb81c08627b381c08c27ab81c09227ab81c09a27ab81c0a327ab81c0ac27ab81c0b527ab81c0bc27ab81c0c127ab81c0c527a381c0d46a320de8e070355aaca37a381c0d66b32cde6e0703349e4e07035daed2693351e4e0703389e4e974b81c0cf378ba1d0e070340de2e874381c0d13783a1d0e070348ddee0703509dae0703549d6e0703609cce07036c8000000000018caf16a2905b89e171381c099273381c096275381c093277381c091279381c08f27b381c08e27cb81c08d27eb81c08c280381c08b281b81c08b283381c08b285381c08b286b81c08b287b81c08c289381c08d28a381c08e28bb81c08f28cb81c09128db81c09228eb81c09428fb81c096290b81c098291b81c09a292b81c09c293b81c09f294b81c0a1295381c0a4296381c0a7297381c0ab297b81c0ae298381c0b2299381c0b6299c2612e0702ece690a85381c0c039a42a14e070314e6b0a853d5eae07033126b0a853d5eaea75381c0d559ac86430d86b98e68e919a381c0de299b81c0d5299b81c0cf299381c0cb298b81c0c6298381c0c3297b81c0bf297381c0bc296b81c0b9296381c0b6295b81c0b3294b81c0b1294381c0ae293b81c0ac292b81c0aa291b81c0a9291381c0a7290381c0a528f381c0a428e381c0a328d381c0a228c381c0a128b381c0a028a381c09f288b81c09f287381c09f286381c09f284b81c09f283381c0a0281381c0a127fb81c0a227e381c0a327cb81c0a427ab81c0a6279381c0a8277381c0ab275381c0ae272b81c0b22702e05b0c110000000000073381c0dc275b81c0d9277b81c0d8279381c0d627a381c0d527b381c0d527bb81c0d427bb81c0d427bb81c0d427b381c0d4279ba5d2e070350ddce773b81c0d4375b81c0d4275b81c0d5275381c0d5275381c0d6274b81c0d7274b81c0d8274381c0d9692c4dcee070375bad96cb49a4c46229d9cae0702809c8e0702689cce0702549d2e0702409d8e07022c9dce0702209e0e0702149e2e07020c9e4e0702009e6e0701f89e6e0701f09e8e0701e89e8e0701e09e8e0701d89e6e0701d09e6e0701c89e4e0701c09e2e0701bc9e0e0701b49dee0701b09dae0701a89d6e0701a49d2e0701a09cee07019c9c8e0701989c06516e1905a66316518c5886215f9885cae0703757862377381c0d95d188deae070355748e471891f6e070341748e47189200e07032d748e4718920ae07030d76b65b2c160a552a3d1e793c98a214e07030582b2592894463587b81c0c160a89446348a381c0a251190e30e07028d466538e381c0a351998e42e0702914867392b81c069294b81c06b296b81c06c298b81c06e29ab81c07029cb81c07229eb81c0742a0b81c0762a2381c0772a4381c0792a5b81c07b2a7b81c07d2a9381c07e2aab81c0802abb81c0822ad381c0842ae381c0872afb81c0892b0b81c08c2b1b81c08f2b2b81c0912b3b81c0942b4381c0972b5381c09a2b6381c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨128,144,0,48,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27494 :=
  Segment.checked (readColumns 256 0x8a381c051288b81c051286b81c050285381c04f283381c04e281b81c0974b938dfee07025d2e4e37e381c0974b934df0e0702f178974b9351e8e0702f178974b9351e0e0703399cbc5e25d2e4e575b81c0d867938dc8e070379a04f368241204f26a1405ba51171b81c052273b81c053274b81c054275b81c055276381c056276381c058276b81c05a276381c05b276381c05d275b81c05f274b81c061274381c064273b81c066274b81c069275381c06b276381c0d26931188a7539b95dce07034da6c562aa55271578381c0d369b198cab559d55e4e07034da6c6632b1587857a381c0cb5e9f4deae070329688137bb81c0c955a1cdf0e07031d3e9137d381c0c627d381c0c627d381c0c527db81c0c527ebd5eaee77381c0c447fbbddee070310e02f078381c0c43823c9e4e07030ce0ef379b81c0c3384bd1e8e07030ce14e07030ca16e07030ca16e070310a16e070310a14e070314a12e070314a10e070318a0ee07031ca0ae070324a04e0703289fee0703309f8e0703389f0e0703449e4e0703509d4e070364800001669b15fa50590901682305ac8916da1c5c085172381c084274381c082276381c081278381c080279b81c07f27b381c07f27d381c07e27eb81c07e280381c07e281b81c07e283381c07e284b81c07e286381c07f287b81c080289381c08128a381c08228b381c08328c381c08528d381c08728e381c08928f381c08a290381c08d291381c08f291b81c091292b81c094293381c096294381c099294b81c09c295381c09f295b81c0a3296381c0a7296381c0ab296b81c0af296b81c0b4296c1a0ce0702e4e5b0683381c0bf39641a0ce070314e570582bc9e4e0703312550582bc9e4e974b81c0d4594c2210e82943b064ce4192381c0d9291b81c0d4290b81c0d028fb81c0cc28eb81c0c928db81c0c728d381c0c428c381c0c228b381c0c028a381c0bf288b81c0be287b81c0bd286381c0bc285381c0bb283b81c0bb282381c0bb280381c0bb27eb81c0bc27cb81c0bd27ab81c0be278381c0c0275b81c0c3272381c0c726b34c400000000000000000000000001cae07036c9d2e07035c9d6e070369b4d4376b81c0d96cb48ddce070361b0d0377b81c0d76bb38de0e070359accc378381c0d46a320de2e070349a4c4378b81c0be278b81c0b9278b81c0b3278b81c0ad278381c0a7278381c0a2277b81c09d278381c098278b81c09327a381c08e27b381c08927cb81c08527eb81c08127fb81c07d281381c079281b81c075281b81c072281b81c06f281b81c06d281381c06b281381c069280b81c067280b81c065280381c06327fb81c06127f381c06027e381c05e27db81c05d27cb81c05b27bb81c05a27ab81c059279b81c058278b81c057277381c056275b81c055274381c054272381c05326f94c5b05216794858e521609485cee0703717a52379b81c0d65d948df6e070345768743949204e07032d78884414d210e07033d9ec66330984c0602f57a9a4d15221ce0702f57a9a4d1dcee54589b81c0be5f26d36783c155630e0702f97c9b4d95923ae0702713857391381c09c4e160e4ee0702753a59396381c09d4e968e60e0702793c5c39ab81c05e29c381c06029e381c06329fb81c0652a1b81c0682a3381c06b2a4b81c06e2a6381c0712a7b81c0742a9381c0772aab81c07a2ac381c07d2adb81c0812aeb81c0852afb81c0892b0b81c08d2b1b81c0912b2b81c0942b3381c0982b4381c09b2b5381c09f2b5b81c0a22b6381c0a52b7381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨128,144,0,48,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 27352 :=
  Segment.checked (readColumns 256 0x89b81c04d288381c04c286b81c04b284b81c0954a928e0ce0702552a4a381b81c0954a924dfee0702552a4937e381c0ba5d251284847c381c0ba5d251284847a381c0cd66ae974944a1215e0e070345988a451a4d248575b81c0d966124dc8e0703799a8b4592519c491699285b64b171381c04c273381c04d274381c04e275381c04f275b81c050276381c052276381c053276381c055275b81c057275381c059274b81c05b274381c05d274381c05f274b81c062275b81c064276b81c0d168b0984a45219d5dee070349a4c361a954a6a578b81c0d26931188a7539b55e6e07034da6c562aa5527157ab81c0d369b359ac6632ad567567bb81c0d46a3399ccb65b1d747967cb81c0d369b359aca65319607d67d381c0c55420cdf8e0703109f8e0703109fae07030c9fef77bbbddee07030d204f178b81c0c2382bc9e4e070308e10f47a381c0c1385bd5eae070304e1af67b381c0c1387bddeee070304e1ee070304a20e070304a1ee070308a1ee070308a1ce07030ca1ae070310a16e070310a12e070318a0ee07031ca0ae070324a04e07032c9fce0703349f2e0703409e8e0703509d6e070364800000017697162a485988e169a2c5b08816ea185c4e0702109cce07020c9d4e0702049dae0702009e2e0702009e8e0701fc9f0e0701f89f6e0701f89fce0701f8a02e0701f8a08e0701f8a0ee0701fca14e0701fca1ae070200a1ee070208a24e07020ca28e070214a2ce070218a30e070220a34e070228a36e070230a3ae070238a3ee070240a40e07024ca44e070254a46e070260a4ae07026ca4ce070278a4ee070288a4ee070298a50e0702a8a52e0702bca52e0702cca530482381c0b939441208e0702f8e510482381c0c439340e06f178b81c0cb492c0a04f178ba1d0e0703516490783ba8a44ef1903a063ce07036ca3ae070354a36e070344a32e070338a2ee07032ca2ae070324a26e07031ca22e070314a1ee07030ca1ae070308a14e070304a0ee070300a0ae070300a04e0703009fce0703009f6e0703009eee0703049e4e07030c9dae0703149cee0703249bad010000000000000000000000000000073381c0da27539dcee572b81c0db6db595d8e070369b4d3377381c0d86c340ddee07035daece378381c0d66b32cde2e070351a8c8378b81c0d269310de4e070341a0bf379381c0ba279381c0b4279381c0ae279381c0a8278b81c0a3278b81c09d278381c098277b81c093278381c08e279381c08927a381c08527bb81c08127d381c07c27e381c07827fb81c075280381c071280b81c06e280b81c06b280381c069280381c067280381c06527fb81c06327f381c06127eb81c05f27e381c05d27db81c05c27d381c05a27c381c05927b381c05827ab81c056279381c055278381c054277381c053275b81c052274381c052272381c0512701405b65016a13c5964f16213c57c4f174381c0db5c93cde6e0703556c5037db81c0d15a140e04e070331688341945212e0703196a844214921ce0702f96e8542949228e0702f57a9a4d1dcee5358cb81c0bd5ea6934773b95163ce0702f97c9b4d9e0f055591b81c09b4d9e4f26834159650e0702713858396b81c09d4e964e64e0702793c5b39b381c09f4f974e74e070281405f39f381c0622a0b81c0642a2b81c0672a4381c06b2a5b81c06e2a7381c0722a8b81c0752aab81c0782ac381c07c2adb81c07f2af381c0832b0381c0882b1381c08c2b2381c0902b3381c0932b4381c0972b5381c09a2b6381c09d2b7381c0a02b7b81c0a42b8b81c0a72b9381c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨128,144,48,96,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27371 :=
  Segment.checked (readColumns 256 0x8eb81c04b28cb81c04a28b381c049289381c048287381c047285381c046283381c09349918e04e07024d264537eb81c09349914df2e0702e97493499151e6e0702e97493499151dae0703359aba5d24d2645572b81c0dd6a114da68c461149ac46171381c046274381c047276381c048277b81c049279381c04a27a381c04b27b381c04d27c381c04e27cb81c05027d381c05127d381c05327d381c05527d381c05727d381c05927cb81c05b27c381c05e27bb81c06027b381c06327b381c06527ab81c06827a381c06b27ab81c06e27b381c07127c381c07527d381c07b27db81c08127db81c08927e381c09327e381c0d168b0582a247e381c0ca652ccdfae0703399cbb37eb81c0d0682fcdf8e070345a2c137e381c0d26932d96c347e381c0d26932d96c447db81c0d26932d96c447db81c0c527dbd1e8ed76b81c0c647d3cde6ed76b81c0c647d3b5dae07031cdf4ed76b81c0c837d3b5dae070324df4ed76b81c0ca37cbb1d8e07032cdf0ec76381c0cd37b381c0cf27a381c0d2278381c0d5274b81c0da2000000000005d2b0592a0168a685b09616ea4c5c4e0702409cee0702389d6e0702349dee07022c9e6e0702289ece0702249f4e0702249fae070220a00e070220a08e070220a0ee070224a14e070224a18e07022ca1ee070230a22e070234a28e07023ca2ce070240a30e070248a34e070250a38e070258a3ce070260a40e070268a44e070274a46e07027ca4ae070288a4ee070294a50e0702a4a54e0702b0a56e0702c0a5ae0702d0a5d0783b81c0b939741e0ee0702f8e5f0783b81c0c4397c1e0ef379b81c0cb497c1e0ef379ba5d2e07035165f0b85ba0a5ceb196b84658e07035ca56e070348a54e070334a50e070324a4ee070318a4ce070308a4ae0702fca46e0702f4a44e0702e8a40e0702e0a3ee0702d8a3ae0702d0a36e0702c8a32e0702c4a2ee0702bca2ae0702b8a26e0702b4a22e0702b0a1ee0702aca18e0702aca14e0702a8a0ee0702a8a08e0702a8a04e0702a89fce0702ac9f4e0702b09eee0702b49e6e0702bc9dee0702c49d4e0702d09cae0702e09bebc16ab14400000000000000001d0e07036c9dae07035c9e0e0703549e4e07034c9e6e974b81c0d2379ba5d2e070344de6e974b81c0d03793a5d2e070340de0ec763a1d0e0703411e0ee773b1d8e874381c0d0577b81c0d0277b81c0d1277b81c0d1277b81c0d2277381c0d2276b81c0d3276b81c0d4276381c0d5672b8dd4e070365b2d168b0984a4574b81c0d86c33d9ebe5f2715cee070371b8d76bb399cbb5da599cae0702409c8e07022c9cee0702189d2e0702089d6e0701f89dae0701ec9dce0701e49dee0701dc9e0e0701d49e0e0701cc9e0e0701c49e0e0701bc9e0e0701b49e0e0701ac9dee0701a49dee0701a09dce0701989d8e0701949d6e07018c9d2e0701889d0e0701849cce0701809c6e07017c9c05e16e1745b05c16896c5945b16216857a5a173b81c0dc5c968de2e0703596a5a37c381c0d25a168dfce07033968884416d208e0703256a884416d212e0703096e894496d21ce0702fd7eaf57a793c7d3e971a26e0702fd7e9e4f1f4fa6d36971a30e070301809f4f97523ae07027d3e5e391381c09f4f978e4ce070281405f395b81c0a050180e5ee070285426239a381c06429c381c06529eb81c0672a0b81c0692a2b81c06b2a4b81c06d2a6b81c0702a8b81c0722aa381c0742ac381c0762adb81c0782af381c07b2b0381c07e2b1b81c0812b2b81c0852b3b81c0882b4b81c08b2b5b81c08e2b6b81c0922b7b81c0952b8381c0992b9381c09c2b9b81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨128,144,48,96,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27169 :=
  Segment.checked (readColumns 256 0x238e07011ca32e070118a2ae070114a22e070110a1ce07010ca14e070108a0ce0702452241381381c09048100dfae070241204037cb81c0b85c241204047a381c0cc662e17090481015dae070359accc662e17090481019cae070375a440369225124026a9045c041173b81c042275b81c043277381c044278b81c045279b81c04627ab81c04727bb81c04827c381c04a27cb81c04c27cb81c04d27cb81c04f27cb81c05127c381c05327c381c05627bb81c05827b381c05a27ab81c05d27ab81c06027a381c06227ab81c06527b381c06827c381c06b27d381c06f27e381c07427eb81c07b27f381c08227f381c08b27f381c0ce672f1789747fb81c0c4622a0dfee07032994b337fb81c0cd66ae4dfee0703399cbc37f381c0cf67af8dfce070341a0c037f3e9f4f67b3bddee070345a2c964b05dfcf67b3bddee070345a2ca653099fcf67b3bddee070349a4cb65b0d9fcef77b81c0c437f3bddee070314dfcef77b81c0c637ebb9dce07031cdfaee77381c0c837e3b9dce070328df4ed76b81c0d66b345a2ce6732d9f0e0703389ece070361b0d46a3411e2e0703509d4e0703648000000000000188a116726c5aa9616da4c5c090172b81c08e274b81c08c276b81c08b278b81c08a27a381c08927c381c08827db81c08827fb81c088281381c088282b81c089284381c08a285381c08b286b81c08d287b81c08e288b81c08f28a381c09128b381c09328c381c09528d381c09728db81c09928eb81c09c28fb81c09f290b81c0a1291b81c0a5292381c0a8293381c0ab293b81c0af294381c0b4294c1208e0702e0e550582b81c0be3954160ae07030ce550582bc9e4e0703292550582bc9e4e974b81c0d459542612e9294bb4650e6193b81c0d9292b81c0d3292381c0cf291b81c0cb290b81c0c7290381c0c428fb81c0c128eb81c0bf28e381c0bd28d381c0ba28cb81c0b928bb81c0b728ab81c0b5289b81c0b4288b81c0b3287b81c0b2286381c0b1285381c0b0283b81c0b0282b81c0b0281381c0b027fb81c0b027e381c0b027cb81c0b027ab81c0b2278b81c0b4276381c0b6273b81c0b92702f85b0c510000000000000000000074b81c0da277381c0d6279381c0d427a381c0d227b3add6e070344deceb75b81c0d037b3add6e07033cdeaea75381c0cf37a3a9d4e07033cde4ed76ba5d2e07033d1e2e07033c9e2e07033c9e0e0703409e0e0703409dee0703449dee0703489dce070365b2d66b351a8d2652bd9dae070365b2d56ab45a2c2612919d6e070361b0cf67af97c9c575381c0d76bb399cbb5da555d0e07036db6d66b33198b85c23d9cce0702289c8e0702149cce0702049d0e0701f49d4e0701e49d8e0701d89dae0701d09dae0701c89dce0701c09dce0701b89dce0701b09dce0701a89dce0701a09dae07019c9dae0701949d8e0701909d6e0701889d4e0701849d0e0701809cce0701789c8e0701749c4e0701709c05b16e1685b05a16996459a581631605825715d15c5cee07036d6a58379381c0d658160df2e0703455c5837fb81c0cd56164e0ae070325588341965214e0703115a844216921ee0702fd5c8442169228e0702d964ad56aa1509d4ea1d0e5b78cb81c0bf5fabd5e9e4f17163ce0702fd7e9e4f1f4fa6d36971a46e07027d3e5d393b81c09f4f978e58e070281405f398b81c0a150984e6ce070289446339d381c06529fb81c0662a1b81c0692a3b81c06b2a6381c06e2a7b81c0702a9b81c0732abb81c0752adb81c0772af381c0792b0b81c07c2b1b81c0802b3381c0832b4381c0862b5b81c0892b6b81c08d2b7b81c0902b8b81c0932b9b81c0962ba381c09a2bb381c09d2bc381c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨128,144,0,48,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27470 :=
  Segment.checked (readColumns 256 0x89381c049287b81c0944a120e18e07024d2646384b81c09349918e0ce07024d2645381381c09249110dfee0702e57292491111f8e0702e572924910d1f0e0703359ab95ca49244357a381c0cd66ae572924910d5e0e07034d9043375b81c0d964a190c43472381c0dd65910d98441691105b4451701185c8e07011c9cee0701209d2e0701249d4e0701289d6e0701309d6e0701349d6e07013c9d4e0701409d2e0701489d0e0701509cee07015c9d0e0701649d4e07016ca6b2e76381c05e39ccaddee070341a0c060281406069dca5e2e070345a2c160a89446369eca5e6e070345a2c26128d466669eca1eae070349a4c361a954a6a69f49deee070349a4c46229d4e6d69f499f2e07034da6cc663158aa9549c5e7b257db81c0d168b2592c15c1d5a7b247e381c0d168b2994c6633095c7a79d491fce070309468247fbedf6f77bbbddee070309602f87c3c1e0e07030520af279381c0c1384bd1e8e070300e1af67b381c0c03883e1f0e0702fce24f97cb81c0bf38a3e9f4e0702fce28fa7d381c0bf38ab81c0bf28a381c0bf28a381c0c0289b81c0c0289381c0c1288381c0c2287381c0c3286381c0c4285381c0c6283b81c0c7282381c0c9280381c0cc27db81c0cf27ab81c0d3276381c0d92000000005b26c58294164a3c5a08c16b2245b6871702145c8e07020c9d0e0702089d6e0702049dee0702009e6e0701fc9ece0701fc9f2e0701fc9f8e0701fca00e0701fca06e0701fca0ce0701fca10e070200a16e070204a1ae07020ca1ee070210a22e070218a26e07021ca2ae070224a2ee07022ca32e070234a36e070240a38e070248a3ce070254a3ee07025ca42e070268a44e070278a46e070284a46e070294a48e0702a4a4ae0702b8a4b0281381c0b3392c0a04e0702e0e490281381c0bd391c0602e070310e451d8ec66331188c0602f078381c0cb7904422100803c1e0e874381c0d468f4160aec28ebc4634ec18c381c0dd28b381c0d728a381c0d4289381c0d0288381c0ce287381c0cb286381c0ca285381c0c8284381c0c7282b81c0c6281381c0c527fb81c0c527e381c0c527c381c0c527a381c0c6277b81c0c8275381c0cb270344400000000000000000000000000000001cce0703689d6e874395cae070369b4d4576b81c0d96cb44ddee07035daece378381c0d66b32cde2e070351a8c8379381c0d369b14de6e070341a0c0379b81c0bb279b81c0b5279b81c0b0279b81c0aa279b81c0a4279381c09e279381c099278b81c094278381c08e278381c08a278b81c085279381c08127ab81c07c27bb81c07827d381c07427e381c07027f381c06d27fb81c06a27f381c06727f381c06527f381c06327eb81c06127eb81c05f27e381c05d27db81c05b27d381c05a27cb81c05827bb81c05727b381c05527a381c054279381c053278381c052276b81c051275b81c050274381c04f272b81c04f2701385ba4d16b9345a04d1641305824c15d9305d0e07036d6c4d37a381c0d558934df8e0703415c4e381b81c0cc5693ce14e07031d5850387b81c0c2569fcfe5148ab81c0bb57a01005148d381c0bd5eab1589a4d1dcee53690381c0bd5eab1589a4d1dcee54692b81c09b4d9e0f055495381c09b4d9e4f2683415965ee0702713858399b81c09d4e968e70e0702793c5c39e381c09f4f978e7ee07028542613a1b81c0a251190e8ee07029148673a5381c06b2a6b81c06f2a8b81c0732aa381c0782abb81c07c2ad381c07f2af381c0832b0b81c0872b1b81c08b2b3381c08f2b4381c0922b5381c0962b6381c0992b7381c09c2b8381c09f2b9381c0a22b9b81c0a52bab81c0a82bb381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨128,144,0,48,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27841 :=
  Segment.checked (readColumns 256 0x88b81c09249110e1ce0702492443385b81c09148908e10e0702452241382b81c09048100e04e0702e17090480fd1fee0702e17090480fd1f6e0702e1708f478f91f0e07033198b85c23d1e3e57a381c0cd62af57ab55aa914882410f9de0e0703518a3e375b81c0d963a0d063e472381c0dd6420d063e4650fc5a23f16c1005be40171b81c041273381c042274381c043275381c044275381c046275b81c047275381c04929bcbdd4e070128e7f2874b81c04c3a1491d0e070138e8b2273b81c0503a3c85d2e07014ce912175b81c0553a4c85dae07015ce952178381c0d0682fd7e9d4e969a952179381c0d068301809f4f975a95217a381c0d06830180a050181a95217b381c0d168b0582a25118da95217cb81c0d168b0984a351999a93207db81c0d26932d96c361a954a6a7a447df8e07031188a7539b968f1d7f381c0c562ae170aa551cda8b1c80bf1f8f87c3c1e0e07033d9ec6632f5567999f47a08fb7dbc9e4e07033d9ec763af93287899c8e10f47a381c0cf67b1d8ec361af9e1cf77bb81c0cf67b1d8ec361af9a2afa7d381c0be38c3f1f8e0702f8e32fc7e381c0bd38d3f5fae0702f4e34fd7eb81c0bd38d3f5fae0702f4e34e0702f4a32e0702f4a30e0702f8a2ee0702f8a2ae0702fca28e070300a22e070304a1ee07030ca1ae070310a12e070318a0ce070320a04e07032c9fae0703389ece0703489dae07036080000000015ea115ea5858c90166a345a68a16c21c5ba85171381c083273381c082275381c081276b81c080278b81c08027a381c07f27c381c07f27db81c07f27f381c07f280b81c07f282381c080283381c081284b81c083285b81c084286b81c085287b81c087288b81c089289b81c08b28ab81c08d28bb81c08f28c381c09128d381c09428db81c09728eb81c09928f381c09d28fb81c0a0290381c0a4290b81c0a8290b81c0ad290c0200e0702c8e430080381c0b739040200e0702f4e3eff7fb81c0c338ebf9fcef77b81c0ca48dc3a1d02813a5cee07035163304823bca2ef418a3c0622e1187b81c0da286b81c0d6285b81c0d3284b81c0d0283b81c0ce282b81c0cd281b81c0cc280381c0cb27eb81c0ca27d381c0ca27b381c0cb279381c0cc276381c0ce272b81c0d220000000000000000000000000000000000073b8dc6e070375bad9476399cce070369b4d3477b9dcee070361b0cf4783b1d8e874381c0d66b3315e4ed76ba5d2e070355aac9579381c0d369b14de6e070345a2c137a381c0cf67af4de8e0702dc9e8e0702c49e8e0702ac9e8e0702949e8e07027c9e6e0702689e6e0702509e4e07023c9e2e0702289dee0702149e0e0702049e2e0701f09e6e0701e09eae0701d09f0e0701c09f4e0701b09f8e0701a49fae0701989f8e07018c9f8e0701849f8e07017c9f6e0701749f6e07016c9f4e0701649f2e0701609f0e0701589ece0701549eae07014c9e6e0701489e2e0701449dee0701409dae07013c9d4e0701389d0e0701349cae0701309c4e07012c9bc4b16c92c5a64a16612858a4a15f1285704a174381c0db5912cde8e0703515a4b37eb81c0cf55130e08e07032d4e4d385381c0c752938e20e070309484f38b381c0bd529ecf65048db81c0b8531f0f851490b81c0b0542994ca351a793c93499f4fa52893381c0bd5eab1589a4d1dcee54695b81c0be5f26d36783c155660e070271385739ab81c09d4e964e72e0702793c5b39eb81c09f4f978e82e07028542613a2b81c0a251190e92e07029148683a6381c0a7539b4e9ee0701c8aa6e0701dcaace0701f4ab4e070204abae070210ac0e070220ac8e07022cacce07023cad2e070248ad6e070254adae070260ae0e07026cae4e070278ae8e070284aeae07028caeee070298af2e0702a4af52d96b81c0ac3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨128,144,48,96,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26967 :=
  Segment.checked (readColumns 256 0x236e07010ca30e070104a28e070100a22e0700fca1ae0700f8a14e07023d1e3d383381c08e470f0e04e0702391c3c37eb81c0b75ba391c3b47cb81c0b75ba391c3b479b81c0cc662dd6e8e470ed5dae0703599e3b372b81c0dd682190c3b4682190c3b26a0ec5be3c173381c03d275381c03d277381c03e278381c03f279b81c04027a381c04227b381c04327bb81c04427c381c04627c381c04827c381c04a27c381c04c27bb81c04e27b381c05027b381c05227ab81c05527ab81c05727a381c05a27ab81c05d27b381c06027c381c06327d381c06627e381c06927f381c06f27fb81c074280381c07b280381c083280b81c0cc662dd6e8d480b81c0cf67af97c9c480b81c0c562aa8e02e07032592b2380b81c0cc662dce02fe7f3f1f8f87c3c1e0e0703359ab9780bf1f8f87c3c1e0e0703399cbb680be1f0f078381c0cf67af5602f87c3c1e0e07033d9ebe580bc1e0e070341a0c8642fd602f078381c0d168b2592c1580bc1e0e070345a2ca65309602f078381c0d26932d96c3580bc1e0e070349a4cb65b11600f078381c0d369b359ac657fbbddee070320dfaee77381c0ca37db81c0d66b345a2cc47c381c0d86c351a8cf479b81c0d3275b81c0d920000000000000060a885969b1692585b09316f2405c6e0702389cee0702309d6e07022c9dee0702289e6e0702249ece0702209f4e0702209fae070220a00e070224a06e070228a0ce07022ca10e070230a16e070234a1ae07023ca1ee070240a22e070248a28e070250a2ce070258a2ee070264a32e07026ca36e070278a3ae070284a3ee070290a40e07029ca44e0702aca46e0702b8a490281381c0b3392c0a04e0702e0e4d0381b81c0bd39340e06e07030ce4b02813c5e2e07032924b1389c0a04f178ba1d0e07034da4b08843aca48ef1913a4642e07036ca3ee070354a3ce070340a38e070334a36e070324a34e070318a30e070310a2ee070304a2ae0702fca28e0702f4a24e0702f0a20e0702e8a1ce0702e4a18e0702e0a14e0702dca0ee0702d8a0ae0702d8a04e0702d49fee0702d49f8e0702d49f2e0702d89ece0702d89e4e0702dc9dce0702e49d2e0702ec9c6e0702fc9b6c610000000000000000000000074b81c0da278381c0d627a381c0d327bb81c0d127c3b1d8e070340df2ec76381c0cf37cbb1d8e070338df2ec76381c0ce37bbadd6e070338deaef77ba9d4e0703391e6ee773a5d2e0703391e4e0703389e2e07033c9e2e07033c9e0e0703409e0e070361b0d46a33d90b1577b81c0d96cb55aad168b0984a4676b81c0d86c33d9ebe5f26d5d8e07035daece672ed7695575381c0db6db59accc662e1708f674381c0db6db59accb65ad56a89673381c085272381c080272b81c07c273b81c078274b81c074275381c072275b81c06f276381c06d276381c06b276381c069276381c068276381c066276381c064275b81c063275381c061274b81c060274381c05e273b81c05d272b81c05c271b81c05b2701685be5916e1605b25716a15859e561649545865515e95456c55174381c0db58954de4e070355585637d381c0d154158e00e0703354c57383381c0c95215ce16e0703154858388381c0c0529fcfe5948ab81c0bb53201005a48d381c0b553a05025b48fb81c0bf5fabd5e9e4f1f4fa6c3616de48e0702fd7e9e4f1f4fa6d36971a52e07027d3e5e396b81c0a05017ce64e070281406039bb81c0a150988e78e07028944643a0b81c0a351998e8ae0702954a693a5381c06c2a7381c06f2a9381c0722ab381c0742ad381c0772aeb81c0792b0b81c07c2b2381c07f2b3b81c0822b4b81c0852b6381c0882b7381c08c2b8381c08f2b9381c0922ba381c0952bb381c0982bc381c09b2bd381c09e2be381c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨128,144,48,96,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26813 :=
  Segment.checked (readColumns 256 0x8d381c03f28bb81c03d28a381c03c288381c08e470ece1ae0702351a3a384b81c08d468e4e0ae0702311838380b81c0b65b231183747eb81c0b65b231183747cb81c0b65b22d1661308d95e6e07032d96b65b22d1636576b81c0d7662050236472b81c0dd66a0904364670d85a63716f0dc5cae0700e09d2e0700e09dae0700e49e0e0700e89e4e0700ec9e8e0700f09eae0700f89ece0700fc9eee0701049eee0701089eee0701109ece0701189ece0701209eae07012c9eae0701349e8e07013c9e8e0701489e8e0701509eae07015c9f0e0701689f4e0701749f8e0701809fce0701909fee0701a4a02e0701bca02e0701d4a04e0701f0a04e07032994b359a15206e0703359ab95ca45206e07030180a0381b81c0c6632ace06e07032592b1381be9f4f178b81c0ca652d1608fb7dbc9e4e07033198b75823edf6f279381c0cd66ae560af279381c0cd66ae920af279381c0ce672f120af279381c0cf67af520af279381c0d06832190bf582bc9e4e070341a0c864301608f279381c0d168b2994c2581bc5e2e070349a4cb65b0d604f178b81c0d369b3198c55803c1e0e070351a8ce6731d5fae070355aad0683291f2e07035daed2693351e8e070365b2d56ab451d8e07036080000000000000017ca316426c5a09616b2485b8901702345cce0702309d4e0702289dce0702249e4e0702249eae0702209f2e0702209f8e0702249fee070228a02e07022ca08e070230a0ee070234a12e070238a16e070240a1ce070248a20e07024ca24e070258a28e070260a2ae070268a2ee070274a32e070280a36e07028ca3ae070298a3ce0702a8a40e0702b8a430080381c0b2390c0200e0702dce430080381c0bc390c0200e070308e43188c4422100803c1e0e070329a41108840200f0783a1d0e07034da3f06833b4a3cf218ebb4636e070374a32e07035ca30e070348a2ce07033ca2ae070330a26e070324a24e070318a22e070310a1ee070308a1ae070300a16e0702fca12e0702f8a0ee0702f4a0ae0702f0a04e0702ec9fee0702ec9f8e0702ec9f2e0702ec9ece0702f09e4e0702f49dce0702f89d4e0703009cae07030c9bcc710000000000000000000000000075381c0da278b81c0d527ab81c0d227cb81c0d027dbb5dae07033cdf8ee77381c0ce37ebb9dce070334dfaee77381c0cd37e3b9dce070330df4ed76b81c0cc37bbc5e2eb75b81c0d66b345a2cf67b31de8ef77ba9d4e070359acd168b3d9ecc779b81c0d76bb49a4d0683355e4e070359acd168b311e2e070355aad06832994b3578b81c0d26930d86a5477b81c0d86c351a8cf67af97c9c677381c0d76bb399cbb5da555dae070359accc662e1708f575b81c0d66b32d96b55aa255d2e07036db6d56ab2592b2592119cce0701fc9c8e0701ec9cae0701dc9cee0701cc9d2e0701bc9d4e0701b49d4e0701ac9d6e0701a49d6e07019c9d6e0701949d6e07018c9d4e0701889d4e0701809d2e0701789d0e0701749cee0701709cce0701689c8e0701649c4e0701609c05716f1585b85516c1545aa5416894c598531631485805215d14856652174381c0db5694cde6e070351505337db81c0d052150e02e0703314055383b81c0c84f158e18e0703113856388b81c0c04d95ce2ce0702f1387a3d161236e0702dd387b3d969240e0702c93a7c3e16d24ae0702ad3e9b4da5d2e8f479f8fc6d36972254e070301809f4f97525ee070281405f39a381c0a050180e70e070285426239eb81c0a251190e84e07028d46663a3b81c0a5529a8e98e07029d4e6d3a8381c0712aa381c0752ac381c0782ae381c07b2b0381c07d2b2381c07f2b3b81c0822b5381c0852b6381c0882b7b81c08b2b8b81c08e2ba381c0912bb381c0942bc381c0972bd381c09a2be381c09d2bf381c0a02c0381c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨128,144,96,120,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 28052 :=
  Segment.checked (readColumns 256 0x244e070168a3ce070164a34e070160a2ee07015ca26e070158a1ce070154a14e070150a0ae07014ca00e07014c9f6e070265325237ab81c0994c948ddce0702f57a994c9491cae070361b0cf67af57a994c9499b45216d14c5d0e07014c9dce0701509e4e0701549ece0701589f4e07015c9fae070160a00e070164a06e07016ca0ae070170a10e070178a14e070180a16e070188a1ae07018ca1ce070198a1ee0701a0a20e0701a8a22e0701b0a22e0701bca24e0701c4a24e0701d0a22e0701dca22e0701e4a20e0701f0a1ee070200a1ce070210a16e070220a0ee070234a08e070248a00e07025c9fae0702749f2e0702889ece0702a09e8e0702b89e4e0702d09e0e0702e89dee0702fc9dee0703109dee0703209dce0703309dce07033c9dae0703449d8e070369b4d3376381c0da6d350dd6e0703549d4e0703589d2e07035c9cee0703649cce0703689c6e0703748000000000001a2b716eaac5c6e0702949d0e0702809d8e0702749e0e0702689e8e0702609f0e0702589f6e0702549fee07024ca04e07024ca0ce070248a12e070244a18e070244a20e070248a26e070248a2ae07024ca30e070250a34e070254a3ae070258a3ee070260a42e070264a48e07026ca4ce070274a50e07027ca54e070284a58e07028ca5ce070298a60e0702a0a62e0702aca66e0702b8a6ae0702c4a6ce0702d4a70e0702e4a72e0702f4a750d86b81c0c239dc361ae07031ce790e87381c0ce39e43a1cf77bbadd6e07035967ae419eb9c67ae07036ca7ae07034ca78e070338a78e070320a78e070310a76e070300a76e0702eca76e0702e0a74e0702d0a72e0702c4a70e0702b8a6ee0702aca6ce0702a0a6ae070298a66e070290a64e070284a60e07027ca5ee070274a5ae070270a56e070268a54e070260a50e07025ca4ce070258a48e070250a44e07024ca3ee070248a3ae070248a34e070248a2ee070244a28e070244a24e070244a1ee070244a18e070248a12e070248a0ce07024ca04e0702509fee0702549f8e0702589f2e07025c9eae0702649e4e07026c9dce0702749d6e07027c9cee0702889c4e0702989b6aa1602d440001cae0703749d6e07036c9e0e0703649e6e07035c9ece0703589f2e0703549f6e0703549fae0703509fce070350a00e070354a00e070354a00e070358a00e07035c9fee07035c9fae0703609f2e0703609cee572b8dc6e0703651cce0703689cae0703689cae07036c9c8e0703709c6e0703749c4e07037881a2aa16d2885be9e171b81c09a273381c097274381c094275381c091276381c08f276b81c08c277381c08a277b81c087277b81c085277b81c083277b81c081277b81c07f277381c07d276b81c07b276381c079275b81c077274b81c076273b81c074272381c0732701c85b2701679bc5926e1629b45c8e0703798a994c9b51d8e0703698a994c9b11e4e0703558a6c37c381c0ce6331188c160aed76b058265326c87eb81c0c361a994c6b481381c0c361a994c6b483381c0a6531ace16e0702994c6b387b81c0a6531b0e26e0702994c6c38bb81c06d28db81c06e290381c06f292381c070294381c071295b81c073297b81c074299b81c07529bb81c07629d381c07829f381c0792a0b81c07a2a2b81c07c2a4381c07d2a5b81c07f2a7381c0802a8381c0822a9b81c0842aab81c0872ac381c0892ad381c08b2ae381c08d2af381c08f2b0381c0922b1381c0952b1b81c0982b2b81c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨128,144,120,144,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 27783 :=
  Segment.checked (readColumns 256 0x244e070168a3ee070160a38e07015ca30e070154a28e070150a20e07014ca16e070148a0ce070148a02e0701449f8e070261305037b381c0984c140ddee0702f178984c1411cae07035daece672f178984c1419b45016d9405d0e0701449dce0701449e6e0701489f0e07014c9f8e0701509fee070154a06e070158a0ce07015ca10e070164a16e070168a1ae070170a1ee070174a22e07017ca26e070184a28e07018ca2ce070194a2ee07019ca30e0701a8a32e0701b0a34e0701bca34e0701c4a36e0701d0a36e0701dca36e0701e8a36e0701f8a32e070204a2ee070218a28e070228a22e070238a1ae07024ca12e070260a08e070274a00e0702889f8e07029c9f2e0702b09ece0702c49e8e0702d49e2e0702e89e0e0702fc9dce07030c9dce07031c9dae07032c9d8e0703389d6e0703449d4e07034c9d2e0703549d0e07035c9cce070375bad9371b81c0de6f370c0000000000000001a8ba1702c05cae0702a89d4e0702949dee0702889e6e07027c9eee0702749f6e0702709fee070268a04e070264a0ce070264a12e070264a18e070268a1ee070268a24e07026ca2ae070270a2ee070274a34e070278a38e07027ca3ee070284a42e070288a46e070290a4ce070298a50e0702a4a54e0702aca58e0702b8a5ce0702c0a60e0702cca62e0702dca66e0702e8a68e0702fca6d0b85b81c0c339bc2e16e070320e710c863d9ece0703392730c863d9eceb75b81c0d659cb90675108839ca74e07036ca74e070350a74e070338a74e070324a72e070314a72e070300a72e0702f0a72e0702e4a72e0702d4a70e0702c4a70e0702b8a6ee0702aca6ee0702a0a6ce070294a6ae070288a68e070280a64e070278a62e070270a5ee070268a5ce070260a58e070258a56e070254a52e07024ca4ee070248a4ae070240a46e07023ca40e070238a3ce070238a36e070234a30e070234a2ce070234a26e070230a20e070230a1ae070230a14e070234a0ee070234a08e070238a02e0702389fae07023c9f4e0702409eee0702449e6e0702489e0e0702509d8e0702549d0e07025c9c6e0702649b89b165274580a015d29041cce0703749dae0703689e4e07035c9eee0703549f6e0703489fce070340a02e070338a08e070334a0ce070330a12e070330a14e07032ca18e070330a1ce070330a1ee070334a20e07033ca22e070340a24e070348a24e070350a26e070358a26e070364a26e070370a26e070374a24e871381c0de388bc4620f9100005e2d0590a9167a8c5aa9e16ca685ba971702505c091171381c08e271b81c08c272381c089272381c087271b81c085271b81c083271381c0812701fc5ba7d16b9f059e7a1649e458a771609d85c8e0703797e76375b81c0da5fa693475478381c0d75fa69347447ab81c0d25f9d0df4e070335807337fb81c0c562ae170aa551cd606e0703158ab75baa55272583b81c0a9549c8e16e0702a55272387b81c0a9549c8e26e0702a9547338c381c07428e381c075290381c076292381c077294381c078296381c078297b81c07a299b81c07b29bb81c07c29db81c07d29f381c07e2a1381c07f2a2b81c0802a4b81c0812a6381c0832a7381c0852a8b81c0872aa381c0892ab381c08b2ac381c08d2adb81c08f2aeb81c0912afb81c0932b0b81c0962b1b81c0982b2b81c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨128,144,96,120,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27395 :=
  Segment.checked (readColumns 256 0x242e070148a3ce070140a34e07013ca2ce070138a24e070134a1ce070130a14e07012ca0ae070128a02e0702552a4937db81c0954a924dece0702e974944a1211dee0703359aba5d2512848572b81c0dd6c120dae90481209b049173381c049276381c04a278b81c04b27ab81c04b27c381c04c27e381c04d27f381c04f280b81c050281b81c051282b81c053283b81c055284381c056285381c058285b81c05a285b81c05d286381c05f286381c061286381c064286381c066285b81c069285381c06c284b81c06f284381c072283381c075282381c079280b81c07e27fb81c08327eb81c08827db81c08d27cb81c09327bb81c09927b381c0a027b381c0a727b381c0ad27ab81c0b327ab81c0b827ab81c0bd27a381c0c127a381c0c5279b81c0c7279381c0ca278b81c0d66b330de0e07035daece377b81c0d86c340ddce070365b2d1376ba5d2e673381c0da6d34d5d6e572b81c0db6db61b0d5574b91c8e070360dcae07036c8000000000000001a6ab16e2905c4e07027c9cee0702709d6e0702649dee07025c9e6e0702549eee0702509f6e0702489fce070248a04e070244a0ae070244a10e070248a16e070248a1ae07024ca20e070250a26e070254a2ae070258a2ee070260a34e070264a38e07026ca3ce070274a40e07027ca44e070284a48e070290a4ce070298a50e0702a4a54e0702b0a56e0702c0a5ae0702cca5ce0702dca5f0783b81c0bc39842210e070304e630884381c0c639942612f47a381c0cd49942612f47a3a9d4e070355664e619943a1cea299381c0de299381c0d6298b81c0d0298b81c0cb298381c0c7298381c0c2298381c0bf297b81c0bb297b81c0b8297381c0b5296b81c0b2296381c0af295b81c0ad294b81c0aa294381c0a8293b81c0a6292b81c0a4291b81c0a3291381c0a1290381c0a028f381c09e28e381c09d28db81c09c28cb81c09b28b381c09a28a381c09a288b81c099287381c099286381c09a284b81c09a283381c09a281b81c09b280381c09b27eb81c09c27d381c09e27b381c09f279b81c0a1277b81c0a3276381c0a6274381c0a9271b81c0ad26facc5acbc10000000073381c0dc276b81c0d9279381c0d727b381c0d627d381c0d527eb81c0d4280381c0d4281381c0d3282381c0d3283381c0d3283b81c0d3284b81c0d3285381c0d4285b81c0d4285b81c0d5285b81c0d62853d5eaea75395cae070359610ef74b9dcce472381c0d7573b81c0d8273381c0da272b81c0db272381c0dc271381c0de64294da29d16ba5c5b89216fa3c5c08d171b81c08a272b81c088273381c085273b81c083274381c081274b81c07f274b81c07d274b81c07b274b81c079274b81c077274381c076273b81c074273381c073272b81c071271b81c0702701bc5be6d16d9b05a86b1669a858a6a1601a457668172b81c0dd5c1a0ddae0703656a68379b81c0d55a1a0df2e070349688e471a11fce070339688e471a1206e070325688e471ecf668584381c0c25a1a4e18e07030d86b45a2954a69588b81c0c361a954a6948ab81c0a5529a8e32e0702994c6b38eb81c0a6531b0e44e07029d4e6d393381c06f295381c071297381c072299381c07429b381c07629d381c07729f381c0792a1381c07b2a3381c07c2a4b81c07e2a6b81c07f2a8381c0802a9b81c0822ab381c0842acb81c0862adb81c0882af381c08a2b0b81c08c2b1b81c08e2b2b81c0902b3b81c0932b4b81c0952b5b81c0982b6b81c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨128,144,120,144,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27081 :=
  Segment.checked (readColumns 256 0x244e070144a3ee070140a36e070138a30e070134a28e07012ca20e070128a16e070124a0ee070120a04e070251284837e381c0944a11cdece0702e974944a11d1dee0703359aba5d24d2646572b81c0dc6c918dae4616c1185cee07011c9dae07011c9e4e0701209ece0701249f4e0701249fce070128a02e07012ca08e070134a0ce070138a12e07013ca16e070144a18e07014ca1ce070154a20e07015ca22e070164a24e07016ca26e070174a26e07017ca26e070188a28e070190a26e07019ca26e0701a8a24e0701b4a22e0701c0a1ee0701d0a1ae0701e0a14e0701f0a0ee070204a0ae070214a04e0702289fee0702409fae0702549f6e0702689f2e0702809f0e0702949ece0702ac9eae0702c09eae0702d49e8e0702e49e6e0702f89e6e0703089e4e0703149e2e0703209dee07032c9dce0703389d8e0703409d6e07034c9d0e07036db6d6372b81c0db2000000000000000000662dc5b2ac1702985cce0702889d4e07027c9dee0702749e6e07026c9eee0702689f6e0702649fce070264a04e070264a0ae070264a10e070268a14e070268a1ae07026ca20e070270a24e070274a2ae07027ca2ee070284a32e070288a38e070290a3ce07029ca40e0702a4a44e0702b0a48e0702b8a4ce0702c8a50e0702d4a52e0702e4a570582b81c0bd39641a0ce070308e5b0683381c0c739741e0ef379b81c0cd49741e0ef379ba5d2e07035565ce71973a865d0783b80a5ce070358a5ce070344a5ce070330a5ce07031ca5ce07030ca5ce0702fca5ae0702f0a5ae0702e0a5ae0702d4a5ae0702c8a58e0702bca56e0702b0a56e0702a4a54e07029ca50e070294a4ee07028ca4ce070284a48e07027ca46e070274a42e070270a40e070268a3ce070264a38e070260a34e07025ca30e070258a2ae070258a26e070254a20e070254a1ae070254a16e070254a10e070254a0ae070254a04e0702589fee0702589f8e07025c9f2e0702609ece0702689e4e07026c9dee0702749d6e07027c9cee0702889c6e0702949bca916aac04000001cee0703709dee0703649eae07035c9f4e0703549fce070350a04e070348a0ae070344a10e070340a16e070340a1ce070340a22e070340a26e070340a2ae070340a2ee070344a32e070348a36e07034ca3ae070350a3ce070358a40e070360a42e070364a46e07036ca48e070370a4ae471381c0de3933a864cee192bc96aaf290be97ca528cc1588a026426c59698167a505a49116a2385ac8c16c2245b48716da145b68316e2045b67f16d9f45b47c16c1e85ac791699e059e761651d45887415f9cc5767215b1c45cae0703756471376381c0d9571c4de4e070359587137bb81c0d3559c4df6e070341588f479c5200e070331588f479c5208e0703215871384381c0c3561c4e1ae0702f55871388b81c0c562add6ea9549c562ae0702a5527238cb81c0aa551cce3ae0702a9548f479d1242e0702ad5676393381c077295381c079297381c07a299381c07c29b381c07d29d381c07e29f381c0802a1381c0812a3381c0822a5381c0832a7381c0842a8b81c0862aa381c0872abb81c0892ad381c08b2ae381c08d2afb81c08e2b1381c0902b2381c0922b3381c0952b4b81c0972b5b81c0992b6b81c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨128,144,144,168,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27620 :=
  Segment.checked (readColumns 256 0x240e07016ca3ae070164a34e070160a2ee070158a26e070154a1ee070150a16e070148a0ee070144a04e0701409fae07013c9eee070261304f377b81c0bc5e25d2e4e472b81c0d76bb399cbc5e25d2e4e66d1385b64e174b81c04f277b81c04f27a381c05027cb81c05027eb81c051280b81c052282381c053284381c054285b81c056286b81c057288381c059289381c05a28a381c05c28bb81c05e28c381c06028d381c06228e381c06428eb81c06628f381c068290381c06b290b81c06d291381c070291381c072291b81c075292381c079292381c07c291b81c080291381c084290b81c08828fb81c08c28e381c09128c381c095289b81c09a286b81c09e283b81c0a3281381c0a727eb81c0ac27d381c0b027b381c0b5279b81c0b9278b81c0be277b81c0c2276b81c0c6276381c0ca275381c0ce274b81c0d1274381c0d4273381c0d8271b81c0dc20000000000000000000068b085beb5173381c0af275b81c0ab278381c0a727ab81c0a527cb81c0a427eb81c0a3280381c0a2282381c0a2283b81c0a2285381c0a3286b81c0a3288381c0a4289b81c0a528b381c0a628c381c0a728db81c0a928f381c0aa290381c0ac291381c0ae292b81c0b1293b81c0b3294b81c0b6295b81c0b9296b81c0bc297b81c0c029842210e070310e630884381c0c9399c2612f47a381c0cf49a42a14f57aba9d4e070359668e519ac3a1ce729ab81c0dc29ab81c0d529b381c0cf29b381c0ca29b381c0c629b381c0c229b381c0be29b381c0ba29b381c0b629b381c0b329b381c0af29ab81c0ac29ab81c0a929a381c0a629a381c0a3299b81c0a1299381c09e298b81c09c298381c099297b81c097297381c095296381c093295b81c091294b81c090293b81c08e292b81c08d291b81c08c290381c08b28f381c08b28db81c08a28cb81c08928b381c089289b81c089288381c088286b81c088285381c088283b81c088282381c089280b81c08927f381c08a27d381c08a27bb81c08b279b81c08c278381c08c276381c08d273b81c08e271381c08f26b24459292161a4c58095173b81c0dd5fa60ddee07036580ad56a691eae07035582af57a994c9c57d381c0d161278dfce070331869f381381c0d168b0582a1483381c0c26128ce12e07030d86a5386381c0c4622a0e1ee0703198cb95caad222e07031d8ebb5dab9226e0702cca2ce0702dca30e0702e8a34e0702f0a36e0702f4a3ae0702fca3ce070304a40e070310a42e070318a44e070320a48e07032ca4ae070338a4ce070344a4ce070350a4ee070360a4ae070370a44e218fba8630f51000000005daa8584a2163274592991652585969316524058e8d16222c5828915fa1c5788515c2105c6e0703796c83374b81c0db5a208ddce0703616a9b4da051e4e0703556c9b4d9fd1eee0703496c7e37db81c0ce5b9f4dfee0703256e7c381b81c0c05dab1589c4e1f160ee07031d8eae571ed216e0702b95c7b387381c0ae571ece24e0702b95c7c38b381c07c28d381c07d28fb81c07e291b81c07e293b81c07f295b81c080297b81c081299b81c08129b381c08229d381c08329f381c0842a1381c0842a2b81c0862a4b81c0872a6381c0892a7381c08a2a8b81c08c2aa381c08e2ab381c0902ac381c0922adb81c0942aeb81c0962afb81c0982b0b81c09a2b1b81c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨128,144,168,192,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27087 :=
  Segment.checked (readColumns 256 0x8f381c05d28db81c05b28c381c05a28ab81c058289381c057287381c055285381c054283381c052280b81c05127e381c0984c140dece070261304f377b81c0bc5e261304f473381c0d76bb399cbc5e25d2e4e66d1385b64d174b81c04e278381c04e27ab81c04e27d381c04f27f381c050281381c050283381c051284b81c052286381c054287b81c055289381c05628ab81c05828bb81c05928cb81c05b28e381c05d28f381c05f28fb81c061290b81c063291b81c065292381c067293381c06a293b81c06c294381c06f294b81c071295b81c075295b81c078295b81c07c295b81c07f295b81c083295b81c087295381c08b294b81c08f294381c094293b81c098293381c09c291b81c0a128f43a1cff7fb81c0a5483b81c0aa280b81c0ae27db81c0b327bb81c0b727a381c0bb278b81c0c0277381c0c4276381c0c8275381c0cd274381c0d1273381c0d6271b81c0db200000000000000000000000006e2f05cae0702d89d4e0702c89dee0702c09e8e0702b89f0e0702b49f8e0702b0a00e0702b0a06e0702b0a0ee0702b0a14e0702b4a1ae0702b4a20e0702b8a26e0702bca2ce0702c4a32e0702cca36e0702d0a3ce0702dca40e0702e4a46e0702f0a4ae0702fca4f0381b81c0c2394c1208e070318e550582b81c0cb39641a0cf379b81c0d0496c1a0cf379ba5d2e07035d65ce51973a065ee070374a60e070358a60e070340a60e070330a62e07031ca62e07030ca62e0702fca64e0702f0a64e0702e0a64e0702d4a64e0702c4a64e0702b8a64e0702aca62e0702a0a62e070294a60e070288a60e070280a5ee070274a5ce07026ca5ae070260a5ae070258a56e070250a54e070248a52e070240a50e070238a4ce070230a48e07022ca44e070228a40e070224a3ae070220a36e07021ca30e070218a2ae070218a26e070214a20e070214a1ae070214a14e070214a0ee070214a08e070214a00e0702149fae0702149f4e0702149ece0702189e4e0702189dce07021c9d4e07021c9cae0702209ba88166a2458e8a162a2c5cee0703758ca954a311e0e07036190ab55a391ece070349928f37e381c0cc6631d8ec2612e17090680b81c0cd66b0d86b95ca4560ae0702e57292384b81c0ba5d250e1ae0702ed7695388381c0bc5e25ce26e0702f57a9938b381c0be5f26ce32e0702fd7e9d38db81c0c060280e3ce07028ca40e070298a44e0702a0a48e0702aca4ce0702b8a50e0702c0a54e0702cca58e0702d4a5ae0702e0a5ee0702eca60e0702f8a62e070304a64e070314a64e070324a62e070334a60e070344a5ce070354a58e070364a54e070378a4ce4190bb8632fc1000000000000000071b81c0de273b81c0db275b81c0d9277b81c0d7279381c0d527b381c0d35124cdf2e0703414a8f37eb81c0cc53a30e02e070321528b382381c0c3552a150a653289449a4d225e10e0702f158a45226d3689586381c0b55aa7d3e89488381c0b55aa24e28e0702d56a8938c381c08928e381c089290381c089292381c089294381c08a296b81c08a298b81c08a29ab81c08a29cb81c08a29eb81c08b2a0b81c08b2a2b81c08c2a4381c08e2a5b81c08f2a6b81c0912a8381c0922a9b81c0942aab81c0952ac381c0972ad381c0992ae381c09b2afb81c09d2b0b81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨128,144,144,168,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 26046 :=
  Segment.checked (readColumns 256 0x90381c05328eb81c05128d381c04f28bb81c04d289b81c04c288381c04a286381c049283b81c048281381c0944a11cdfae07024d264637bb81c0ba5d24d2645478381c0cd66ae97493499155cce070371b24536b9145b245173b81c045277381c045279b81c04627bb81c04627db81c04727fb81c048281b81c049283381c04a284b81c04b285b81c04d287381c04e288381c050289381c052289b81c05328ab81c05528b381c05728c381c05a28cb81c05c28d381c05e28d381c06128db81c06328db81c06628db81c06928d381c06c28d381c06f28c381c07328b381c077289b81c07b288381c080286b81c084284b81c089283381c08e281b81c092280381c09727f381c09c27db81c0a227cb81c0a627bb81c0ab27b381c0b027a381c0b5279b81c0b9279381c0be278b81c0c2278381c0c6277381c0c9276b81c0cd275b81c0d1274381c0d5272b81c0da2000000000000000000000068ae05b8af171b81c0aa274381c0a6276b81c0a4278b81c0a327ab81c0a227cb81c0a127e381c0a1280381c0a1281b81c0a2283381c0a2284b81c0a3286381c0a4287381c0a5288b81c0a7289b81c0a828b381c0aa28c381c0ac28db81c0af28eb81c0b128fb81c0b4290b81c0b7291b81c0bb292c0a04e0702fce4d0381b81c0c3393c0e06e070320e5104823c9e4e07033925104823c9e4e974b81c0d6594b9c652eb195384654e07035ca54e070348a54e070334a54e070324a54e070314a54e070304a54e0702f4a54e0702e8a54e0702d8a54e0702cca54e0702c0a52e0702b4a52e0702aca50e0702a0a50e070294a4ee07028ca4ce070284a4ae070278a48e070270a46e070268a42e070264a40e07025ca3ce070258a38e070254a34e070250a30e07024ca2ce070248a26e070248a22e070244a1ce070244a18e070244a12e070244a0ce070244a06e070244a00e0702489fae0702489f4e07024c9eee0702509e6e0702549e0e0702589d8e0702609d2e0702689c8e0702709c09e16ba8858aa71000074381c0dc278381c0d927bb81c0d627e381c0d4280b81c0d1282b81c0cf284b81c0cd286b81c0cb288b81c0ca28a381c0c928bb81c0c828d381c0c828e381c0c728fb81c0c7290b81c0c8292381c0c8293381c0c9294381c0ca295381c0cb296381c0cd296b81c0ce297b81c0d0298b81c0d2299381c0d5299b81c0d729a381c0da299b81c0de298b8865ee81963bc650f7190c08400164a415ca7457a981602505829216123c5868d16122c5828915fa1c57a8515d20c56e8215a2045627f1561fc5c8e070375507f375b81c0d9519fcde0e07035d407f37a381c0d44f1fcdf0e0703493a7f37e381c0cf4e9fce00e0703313c7f382381c0c94f9f8e10e0703153e7d386381c0c14f9f4e20e0702f13e7d38a381c0b64fa5d2e8f479f9630e0702ad4892491fd238e0702c56281390381c0b158a08e48e0702c96484394b81c085296b81c086298b81c08629b381c08729d381c08729f381c0882a1381c0882a3381c0892a5381c0892a7381c08b2a8b81c08c2aa381c08d2abb81c08f2ad381c0902aeb81c0922afb81c0942b1381c0952b2b81c0972b3b81c0992b4b81c09b2b5b81c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨128,144,168,192,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 28336 :=
  Segment.checked (readColumns 256 0x240e07014ca3ae070144a34e07013ca2ee070138a26e070130a20e07012ca18e070124a0ee070120a06e07011c9fae07024d264637bb81c09349914de0e0702e97493499151cce070371b8da6d35daecd66ae57292491121b24416d1105d0e0701109dee0701109e8e0701109f2e0701149fae070118a02e070118a0ae07011ca12e070120a18e070124a1ee07012ca24e070130a28e070138a2ee07013ca32e070144a36e07014ca3ae070154a3ee07015ca42e070164a44e07016ca48e070174a4ae07017ca4ee070188a50e070194a52e07019ca54e0701a8a54e0701b8a54e0701c4a54e0701d4a52e0701e4a50e0701f4a4ee070204a4ae070214a46e070224a3ce070238a2ce070248a1ee07025ca12e07026ca08e070280a00e0702949fae0702a49f4e0702b89eee0702cc9eae0702e09e6e0702f09e2e0703049dee0703189dae07032c9d4e0703409cae07036080000000000000000000000001a8b716f2c45c8e0702b49d2e0702ac9dce0702a49e6e0702a09eee0702a09f6e0702a09fce0702a0a04e0702a0a0ae0702a4a10e0702a8a16e0702aca1ce0702b0a22e0702b8a26e0702bca2ce0702c4a32e0702d0a36e0702d8a3ce0702e4a40e0702f4a450180b81c0c0391c0602e070310e4b0281381c0c939340e06f178b81c0cf493c0e06f178ba1d0e070359650e6194ba8652e0195381c0d7295381c0d2295b81c0cd295b81c0c9296381c0c5296381c0c1296381c0bd296381c0ba296381c0b7296381c0b3296381c0b0296381c0ad296381c0aa295b81c0a7295b81c0a4295381c0a2295381c09f294b81c09d294381c09a293b81c098293381c096292b81c094292381c092291b81c090290b81c08e28fb81c08d28eb81c08c28d381c08b28c381c08a28b381c089289b81c088288b81c088287381c087285b81c087284381c087282b81c087281381c08727fb81c08727e381c08727c381c08727ab81c088278b81c088277381c089275381c089272b81c08a26fa2c5aa8c165a345888e15fa405d4e07036d7892379b81c0d75da54df6e0703497aaa5525d202e07033582ae57291489a583381c0cf67b1d8ec361af97cad56a954a9c885b81c0bf5fa74e1ee0702fd7e9e389b81c0c06027ce2ee07030582a138d381c0c26128ce3ae07030d86a5390381c0c46229ce46e0703158aa9393381c0ac294b81c0af295b81c0b1296b81c0b3298381c0b5299381c0b729a381c0b929ab81c0bb29bb81c0bd29cb81c0bf29d381c0c129e381c0c529eb81c0c829e381c0cc29e381c0cf29db81c0d329db81c0d729cb81c0db29c38066ce5199bac65ef21953ec645071000000057a6c56496159a485688f159a3056489156a245cae0703755288375b81c0d852220de0e070355448737a381c0d350218df0e0703413e8537db81c0ce50210dfee07032d449349a0d206e0703214a81383b81c0c4539fce16e070301527e387b81c0ba559f4e26e0702b95ca2512552a7c58bb81c0ae571f0e36e0702b95c7c390381c0ae571f0e48e0702bd5e7d394b81c07e296b81c07e299381c07f29b381c08029db81c08129fb81c0822a1b81c0832a3b81c0842a5b81c0852a7b81c0872a9381c0892aab81c08b2ac381c08d2adb81c08e2aeb81c0902b0381c0922b1381c0942b2b81c0962b3b81c0992b4b81c09b2b5b81c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨128,144,168,192,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27339 :=
  Segment.checked (readColumns 256 0x240e07013ca3ae070134a34e07012ca2ee070124a26e070120a20e070118a18e070114a10e070110a06e070245224237f381c09148904df0e0702e57291489051e0e07033198b85c2412040573381c0dc6c359acd168b1d8eb45a2351a3f86c0fc5b23f173b81c03f277381c03f279b81c04027c381c04027eb81c041280b81c042282381c042284381c043285b81c045287381c046288b81c047289b81c04928ab81c04a28c381c04c28d381c04e28db81c05028eb81c05228fb81c054290381c056290b81c058291381c05b291b81c05d292381c060292b81c063292b81c066292b81c069292381c06d291b81c071290b81c07528f381c07928db81c07d28bb81c081289b81c086287381c08a285b81c08f283b81c094282381c098280b81c09d27f381c0a227e381c0a727d381c0ac27cb81c0b027bb81c0b527ab81c0ba279b81c0bf278b81c0c4277381c0c9275b81c0cf273381c0d720000000000000000000000000632fc5acb316f2b85c8e0702ac9d2e0702a49dce0702a09e4e07029c9ece07029c9f4e07029c9fae07029ca00e0702a0a06e0702a0a0ce0702a8a12e0702aca18e0702b0a1ee0702b8a22e0702c0a28e0702cca2ee0702d4a32e0702e0a36fd7eb81c0bc38ebf9fce0702fce3cff7fb81c0c438fbfdfee070320e4100803c1e0e07033924300803c1e0e874381c0d65914160ae8291bb0646e4192381c0d8292381c0d3292b81c0cf292b81c0ca292b81c0c7293381c0c3293381c0bf293381c0bc293381c0b9293381c0b5293381c0b2293381c0af293381c0ac293381c0aa292b81c0a7292b81c0a4292381c0a2291b81c09f291381c09d291381c09b290b81c099290381c09728f381c09528eb81c09328db81c09128d381c09028bb81c08f28ab81c08e289b81c08d288381c08d287381c08c285b81c08c284b81c08b283381c08b281b81c08b280381c08b27eb81c08b27d381c08c27bb81c08c279b81c08d278381c08d276381c08e274381c08f272381c09026fa445ae921662505869515e25c56a9a175381c0db56a80de8e07035c9f8e07034ca04e070340a0ee070330a18e070324a22e070314a2ae070308a32e0702fca3ae0702f0a40e0702eca46e0702e8a4ce0702e4a52e0702e4a58e0702e4a5ee0702e8a62e0702eca68e0702f0a6ce0702f4a70e0702f8a74e0702fca78e070304a7ae07030ca7ee070314a80e07031ca84e070328a84e070338a82e070344a82e070354a80e070360a7ee070370a7ce119e398674ec19bbc8666fa196c0c647101000005625c55e9215823c5608c15822855e8815721855085172b81c0dc51a14dd8e07035d3c86378b81c0d44ca1cdeae0703452a8737cb81c0cf49a20dfae0703312288380b81c0ca4921ce08e07031d2885384381c0c44ba351a83486381c0c14d204e20e0702f53a7f38a381c0b94f9f8e30e0702cd407d38e381c0af57a8d46964b1f5642e0702bd5e964b1f524ce0702bd5e7e395381c0b0581fce5ee0702c1608039a381c08129c381c08229eb81c0832a0b81c0842a3381c0852a5381c0862a7381c0872a9381c0892ab381c08a2acb81c08c2adb81c08e2af381c0902b0b81c0922b2381c0932b3381c0952b4b81c0972b5b81c0992b6b81c09b2b7b81c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨128,144,96,144,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 26757 :=
  Segment.checked (readColumns 256 0x91b81c04828fb81c04628e381c04528c381c044289b81c043287b81c042285b81c041283381c09048100e02e070241204037e381c090480fcdece0702e17090480fd1dee07033198b85c241203f573381c0dd6b8fcdaa3f16b8fc5cae0700fc9d6e0701009e0e0701049e6e0701089eee0701089f4e07010c9fae0701149fee070118a02e07011ca06e070124a0ae070128a0ce070130a0ee070138a10e070140a10e070148a12e070150a12e070158a10e070164a10e07016ca0ee070178a0ee070184a0ce07018ca0ae070198a06e0701a4a04e0701b8a02e0701c8a00e0701dc9fee0701f49fce0702089fce0702209fce07023c9fce0702549fce0702709fce0702889fce0702a49fae0702b89fae0702cc9f8e0702dc9f6e0702ec9f4e0702f89f2e070341a0c037bb81c0d26930cdece07034da6c637a381c0d46a320de6e070355aaca378b81c0d76bb34ddeeb75b9dcee070361b0d0576399cce070369b4d4473b95cae371b81c0dd6eb65400000000000000000019aaa16b2905ba9f171b81c09c274381c09a276381c098278381c09727a381c09627c381c09627db81c09627fb81c097281381c097282b81c098284381c099285381c09a286b81c09c287b81c09d289381c09f28a381c0a128b381c0a328c381c0a528db81c0a828eb81c0aa28fb81c0ad290b81c0b0291b81c0b4292381c0b829340e06e0702f0e4f0381b81c0c1393c0e06e070318e5104823c9e4e07033125104823c9e4e974b81c0d55943a0652ec194b8c650e070360a50e070348a50e070338a50e070324a50e070314a4ee070308a4ee0702f8a4ee0702eca4ee0702e0a4ce0702d0a4ae0702c8a48e0702bca46e0702b4a42e0702aca40e0702a4a3ce0702a0a3ae070298a36e070290a32e07028ca30e070288a2ce070284a28e07027ca24e070278a1ee070278a1ae070274a14e070274a0ee070274a08e070274a02e0702789fce0702789f6e07027c9f0e0702809eae0702849e2e0702889dce0702909d4e0702989cce0702a49c0ac16e2c05aab61000000000074b81c0db278b81c0d727b381c0d427d381c0d227f381c0d1280b81c0d0282381c0cf283b81c0cf284b81c0ce285b81c0ce286b81c0cf287b81c0cf288b81c0cf289381c0d028a381c0d128abe9f4ed76b99cce07034962cfb7dbb5dae673381c0d358bbedf6ed76ba5d2e673381c0d468c3c5d2e070358e34f874381c0d738dbf5cee070364e3b0172b81c0db38fc11c6e070374e430559298a45065fa64a3b0d62a509909116523859a8b167a245a286169a0c5a88116a9fc5ae7d16b9ec5b07916c1dc5b07616c1d05ae7216b1c45aa701699b85a26d1671b05946b1631a85826915e9a056c68173381c0dc581a0ddee070359586837ab81c0d3549a0df4e07033d4e6937fb81c0cc531a4e08e0703214e88441a5210e0703155089449a5218e0703015289449e4f269588b81c0ba559a4e2ae07030d86b45a2b55aa5529a5a32e07030d86a5529a523ce0702954a69391381c0a5529a8e4ee0702994c6b395b81c0a6531b0e60e07029d4e6e39ab81c06f29cb81c07129f381c0732a1381c0752a3b81c0772a5b81c0792a7b81c07a2aa381c07c2abb81c07e2adb81c0802af381c0832b0b81c0852b2381c0872b3381c08a2b4b81c08c2b5b81c08e2b7381c0902b8381c0922b9381c0952ba381c0972bb381c09a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨128,144,96,144,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 26661 :=
  Segment.checked (readColumns 256 0x91381c04428fb81c04228db81c04128bb81c040289b81c03e287b81c03d285b81c08e470f0e0ce0702391c3c380b81c08e470ecdf8e0702dd6e8e470ed1ece0702dd6e8d468e91dee07033198b75ba351a3a573381c0dd6a8e8da687438e89ac3a172381c03b275381c03b277b81c03c279b81c03d27b381c03d27cb81c03e27e381c03f27f381c041280381c042281381c044281b81c045282b81c047282b81c049283381c04b283381c04d283381c04f283381c051283381c054283381c056282b81c059282381c05b281b81c05e281381c061281381c064280b81c069280381c06d27fb81c07227fb81c078280381c07d280381c083280381c08a280381c090280381c097280381c09e280381c0a427fb81c0aa27fb81c0af27f381c0b327eb81c0b727e381c0ba27db81c0bd27cb81c0d068300df0e070345a2c237b381c0d369b14deaef77ba9d4e070351a8c8579bb9dce974b81c0d66b32d5e2e874381c0d76bb391dae673381c0d96cb491d0e472381c0dc6e36100000000000000000000198a816aa885b89e171381c09b273b81c099275b81c097277b81c096279b81c09627bb81c09627d381c09627eb81c097280381c098281b81c099283381c09a284b81c09b285b81c09c286b81c09e288381c0a0289381c0a228a381c0a428b381c0a728cb81c0a928db81c0ac28eb81c0af28fb81c0b329040200e0702dce430080381c0bb39140602e070300e470180b81c0c5391c0602f078381c0cc491c4a250180bc1e0e874381c0d4691c1a0cea291bb8646e8191b81c0da291381c0d4291381c0cf291381c0cb291381c0c7291381c0c4290b81c0c0290b81c0bd290b81c0ba290381c0b728fb81c0b428f381c0b228eb81c0b028db81c0ae28d381c0ac28c381c0ab28bb81c0a928ab81c0a8289b81c0a7288b81c0a5287b81c0a4286b81c0a4285b81c0a3284b81c0a2283381c0a2281b81c0a2280381c0a227eb81c0a327d381c0a427bb81c0a4279b81c0a6278381c0a7276381c0a8274381c0ab272381c0ae26fac45b2b6167af84000000000001d4e0703689e4e0703589eee07034c9f8e070344a00e070340a08e07033ca0ee070338a14e070338a1ae070334a1ee070334a22e070334a28e070338a2ce070338a30e07033ca34e070340a38fe7f3bddee773b81c0d158f3fdfeef77b9dcee07034964100803c1e0e874381c0d359140602f0783b1d8ea753a1d0e070355e48f374b81c0d73933ddcee070360e50fb72b81c0db3953f5c6e07037562a34963f97a97296bfd8890295c0d928c29342d9689266a1c59c841682085a27f1699f45a87b16a9e45aa7716b1d85ac7416b1c85aa7116a9bc5a86e1699b45a26b1679a859a691651a058c6716119857a6615c99456465173b81c0db56194de0e0703594e6637b381c0d251998df6e0703394067380381c0cb4f19ce0ae0703213a68384b81c0c44ea0d0668487381c0c14f20d0668489381c0bd4f9a4e2ce0702e1426938db81c0b2511a4e3ee07030d86b45a2954a964b21d0e69791b81c0a5529a8e50e0702994c6b396b81c0a6531b0e64e07029d4e6e39b381c0a8541bce76e0702a552723a0381c0742a2b81c0772a4b81c0792a7381c07b2a9381c07d2ab381c07e2ad381c0802af381c0832b0b81c0852b2381c0872b3b81c0892b5381c08b2b6381c08d2b7b81c08f2b9381c0912ba381c0942bb381c0962bc381c0982bd381c09a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨128,144,96,144,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26512 :=
  Segment.checked (readColumns 256 0x91381c04028f381c03e28d381c03d28bb81c03b289b81c03a287b81c039285381c08c460e0e0ce0702311837380b81c08c460dcdf8e0702d96c8b458d91ece07032d96b65b22d1636577b81c0d66b32d96b65b22d1635673381c0dd692110835469211083526a8d45c4e0700d89d2e0700d89dce0700dc9e4e0700e09eae0700e09f0e0700e49f6e0700e89fae0700f09fee0700f4a02e0700f8a04e070100a06e070108a08e070110a08e070118a0ae070120a0ae070128a08e070130a08e07013ca06e070144a06e070150a04e070158a02e070164a02e070170a00e070180a00e070190a00e0701a0a00e0701b4a02e0701cca04e0701e0a04e0701f8a04e070214a04e07022ca04e070248a04e070264a04e07027ca02e070294a00e0702a8a00e0702bc9fee0702cc9fce0702d89f8e0702e49f6e0703399cbc37d3cde6ed76b81c0d0682fd5f2f2793b1d8e070345a2c257bbc5e2eb75b81c0d369b155eaea75381c0d46a3211e4e974b81c0d66b3311dee773b81c0d86c3411d0e472381c0dc6e35d0000000000000000000017ab21662985a8a016da705c09a173381c098275381c097277381c096279381c09627b381c09627cb81c09727e381c09727fb81c098281381c099282b81c09a283b81c09c285381c09d286381c09f287381c0a1288381c0a3289b81c0a628ab81c0a828bb81c0ab28cb81c0ae28db81c0b228e3f9fce0702d8e3afe7f381c0ba38f3fdfee0702fce3cff7fb81c0c538f3fdfeef77b81c0cb48ebf9fcef77badd6e974b9dcee070351e3b0582bb4a3af118ebac63ae070370a38e070358a38e070344a38e070334a38e070324a36e070318a36e070308a36e0702fca36e0702f0a34e0702e4a32e0702dca30e0702d4a2ee0702cca2ae0702c4a28e0702c0a24e0702b8a20e0702b4a1ce0702b0a18e0702aca14e0702a8a10e0702a4a0ce0702a0a08e0702a0a02e07029c9fce0702a09f6e0702a09f0e0702a49eae0702a89e2e0702ac9dce0702b09d4e0702b89cce0702c09c0b316dadc5a6be100000000000000075381c0da279b81c0d527cb81c0d327f381c0d1281381c0cf283381c0ce284b81c0cd286b81c0cd288381c0cc289b81c0cc28ab81c0cc28c381c0cd28db81c0cd28eb81c0ce290381c0cf29140602f0783a1d0e07034164902813c5e2e874381c0d1593c0e06f178ba1d0e07034d65304823c9e4e974b81c0d45963bdd4e070358e5cf474381c0d83983ddcce07036960a14993e5c6e070375769549a3e9848e29b3ed908829abf996852994119a82296c319c80291465a07e2689f05a4791699dc5a87516a1d05a87216a1c05a86f16a1b45a66c1691ac5a2691681a059c67166198592651631945846415f18c5746315a98855c62173b81c0db5418cde2e070355446337bb81c0d14f190df8e0703353465380b81c0ca4b998e0ce07031d2a67385381c0c44999ce1ee0703012668389b81c0bd4a1fcfe6948bb81c0b94a9fcfe6948e381c0b54b1a8e40e0702c12e6a392b81c0aa4c1ace52e0702994c9f4fa613089449ada5ce07029d4e8a451b5266e07029d4e8b459b9270e0702a5527139eb81c0aa551d0e84e0702b158773a3b81c07b2a5b81c07d2a8381c07f2aab81c0812acb81c0822aeb81c0842b0b81c0862b2381c0882b3b81c08a2b5381c08c2b6b81c08e2b8381c08f2b9b81c0912bab81c0932bc381c0952bd381c0972be381c0992bf381c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨128,144,96,144,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 26252 :=
  Segment.checked (readColumns 256 0x90b81c03c28eb81c03a28d381c03928b381c037289381c036287381c08b458d4e14e0702291434383381c08a450cce02e0702d56a89448c91f8e0702d56a89448c91ece07032d96b55aa251231577b81c0d368b3198c763af57aa954a050231873381c0dd680c4da03116a0c45c031174381c031276b81c032278b81c03327a381c03427bb81c03427d381c03527eb81c03727f381c038280381c039280b81c03b281381c03d281381c03f281b81c041281b81c043281b81c045281381c047281381c04a280b81c04c280b81c04f280381c052280381c055280381c058280381c05b280381c05f280b81c064281381c069281b81c06e281b81c073282381c079282381c080282381c086282381c08d282381c094282381c09b281b81c0a1281381c0a6280b81c0ab280bf9fcfc7e3e1f0f078381c0af6803f1f8f87c3c1e0e0702c95fef77bbbddee0702d91fcf67b3bddee0703359ab957e3d5eaee77381c0ce672f15f6f47a3b5dae070341a0bf57cbb1d8e070345a2c247bbadd6e07034da6c647a3a9d4e070355aaca4783a1d0e070361b0cf474b91c8e070371b8d74000000000000000000000602b4598a316a2785b69b1702605cce07025c9d4e0702589dce0702589e2e0702589eae0702589f0e07025c9f6e07025c9fce070260a02e070264a06e07026ca0ce070270a10e070278a16e070280a1ae070288a1ee070294a22e07029ca26e0702a8a2ae0702b4a2ee0702c4a30fc7e381c0b538cbf1f8e0702e4e32fc7e381c0be38cbf1f8e070310e32fc7e3b9dce07032d2310c8640602ea73381c0d458c41208f028bbd062eef18b38062ce070360a2ce07034ca2ce07033ca2ae07032ca2ae070320a2ae070314a2ae070308a28e0702fca28e0702f0a26e0702e8a24e0702e0a20e0702d8a1ee0702d4a1ae0702d0a16e0702c8a12e0702c4a0ee0702c0a0ae0702bca06e0702bca02e0702b89fce0702b89f8e0702b89f2e0702b89ece0702b89e4e0702bc9dce0702c49d4e0702c89cce0702d09c0b716e2ec5a6c1100000000000000000075b81c0da27a381c0d527d381c0d227fb81c0d0282381c0ce284381c0cd286381c0cc287b81c0cb289b81c0cb28b381c0cb28cb81c0cb28e381c0cc28fb81c0cc291381c0cd292b81c0ce29441208f2793a5d2e07033d6550582bc9e4e974b81c0d0596c1a0cf379ba5d2e07034966108843d1e8ea75381c0d35993b1d0e572b81c0d549abc5d0e07035d5e9f49bbd1cce070369749349cbd9c8e070371808c49dbdd8c8729ebe1948229e3ed9a7e29d4019e7c29bc15a07a299c35a278295c5da4762691d05a6721699c05a66e1699b45a66b1699a85a46916899c5a06616799459a6416598c592621631885866115f9805766015b17c5645f15597c5d0e07036d4860378b81c0d54f184df0e070341326237eb81c0cd4a18ce04e0703252264383b81c0c646998e18e0703091667388381c0bf449a4e28e0702f1106a38cb81c0b9441ace3ae0702d5127b3d9b1242e0702c5146d393381c0ad451b4e56e0702a1166e397b81c0a3451bce68e070271167f3f9c9274e0702ad5690481d527ee0702b95c7c3a2381c0852a4b81c0872a6b81c0882a9381c0882abb81c0882ae381c0882b0381c0892b2381c08a2b3b81c08c2b5381c08d2b7381c08f2b8b81c0902b9b81c0922bb381c0932bcb81c0952bdb81c0972bf381c0992c0381c09b2c1381c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨128,144,144,168,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 28063 :=
  Segment.checked (readColumns 256 0x244e070124a3ee07011ca38e070114a32e07010ca2ae070108a22e070100a1ae0700fca12e07023d1e3e382381c08f478f4dfce0702391c3c37c381c0b75ba391c3c478b81c0cc662dd6e8e470ed5cce070371b03b36b0ec5b03b173381c03b276b81c03b279381c03c27bb81c03d27db81c03d27f381c03e281381c03f282b81c040284381c041285b81c043286b81c044287b81c046288b81c047289b81c04928a381c04b28b381c04d28bb81c04f28c381c05228c381c05428cb81c05628cb81c05928cb81c05b28cb81c05e28c381c06128bb81c06528b381c068289b81c06c288b81c070287381c074286381c079284b81c07d283b81c082282b81c087281b81c08b280b81c091280381c09627fb81c09b27f381c0a027eb81c0a527e381c0aa27db81c0ae27cb81c0b327c381c0b827b381c0bc27a381c0c0278b81c0c5277b81c0c9275b81c0cf273381c0d62000000000000000000000064acc5a8aa16e2945c4e0702889d0e0702809d8e07027c9e0e0702789e8e0702749f0e0702749f6e0702749fce070278a02e070278a08e07027ca0ee070280a14e070288a18e07028ca1ee070294a22e07029ca28e0702a4a2ce0702b0a32e0702b8a36e0702c4a3ae0702d4a3eff7fb81c0b839040200e0702f4e430080381c0c139140602e070318e470180bc1e0e0703352470180bc1e0e874381c0d559241a0ce92923b4648e5192381c0d9292381c0d3292b81c0ce292b81c0ca292b81c0c6292b81c0c3292b81c0bf292b81c0bc292b81c0b9292381c0b5292381c0b3292381c0b0291b81c0ad291b81c0aa291381c0a8290b81c0a5290381c0a328fb81c0a128f381c09f28eb81c09d28e381c09b28d381c09a28c381c09828bb81c09728ab81c096289381c095288381c095286b81c094285b81c094284381c094283381c093281b81c093280381c09327eb81c09427d381c09427bb81c09527a381c096278b81c097276b81c098274b81c099273381c09b271381c09d26e27c5aca216629857aad1000075381c0db27a381c0d627db81c0d3281381c0d1283b81c0cf286381c0cd288381c0cc28a381c0cb28c381c0ca28e381c0c928fb81c0c9291381c0c8292b81c0c9294381c0c9295b81c0c9296b81c0ca298381c0cb299381c0cc29a381c0cd29b381c0cf29c381c0d029d381c0d229e381c0d429eb81c0d629f381c0d829fb81c0db29fb81c0de29f38867ae719dbb15ea129cbc56a9b29b3e172962993fd78922964217c8f260a305868916221c58c84163a08590801641f85907c1639ec58c791629e0586761601d457a7415d1cc56e721589c45cce0703715871377381c0d7539c4de8e07034d467137cb81c0d0501c4dfce0703353c72381381c0ca4e9c8e0ce07031d3872385b81c0c44ea211072487b81c0c04fa251272489b81c0bc501c8e2ee0702dd447138db81c0b0522793c984c22d1671690381c0a954a6d368d469c5648e0702a5528e471c9252e0702a9548f479cd25ce0702a95474399381c0ab559d8e6ee0702b1587739e381c0792a0381c07b2a2381c07d2a4b81c07e2a6b81c07f2a8b81c0812aab81c0822acb81c0842ae381c0862afb81c0882b1381c08a2b2b81c08c2b3b81c08e2b5381c0902b6381c0922b7b81c0942b8b81c0972b9b81c0992bab81c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨128,144,144,168,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 27777 :=
  Segment.checked (readColumns 256 0x242e070110a3ce07010ca36e070104a30e0700fca2ae0700f8a22e0700f0a1ae0700eca12e0702351a3a382381c08c460e0dfce070231183837c381c0b65b2311837478b81c0cb65ad96c8c460dd5cce070375ac86430d91a885428d89ae36172b81c036276381c037278b81c03727b381c03827d381c03827f381c039280b81c03a282381c03b283b81c03c285381c03e286381c03f287381c041288381c043288b81c044289381c04628a381c04828a381c04b28ab81c04d28ab81c04f28b381c05228ab81c05428ab81c05728a381c05a28a381c05d289381c060288b81c064287b81c068286b81c06c285b81c070284b81c074283b81c079283381c07e282381c083281b81c088281381c08d281381c092280b81c097280381c09d27fb81c0a227f381c0a727e381c0ac27db81c0b027cb81c0b527bb81c0b927ab81c0be279b81c0c3278381c0c8276ba5d2e673381c0cd473b81c0d520000000000000000000000065ab85aaa716e28c5c4e0702809cee07027c9d6e0702789dee0702749e6e0702749eee0702749f4e0702749fae070278a00e07027ca06e070280a0ce070284a10e070288a16e070290a1ae070298a20e0702a0a24e0702aca2ae0702b4a2ee0702c0a32e0702d0a36fd7eb81c0b838e3f9fce0702f0e3afe7f381c0c038ebf9fce070318e3afe7f3bddee07033123d0e873fdfeef77b9dcee070355a3d04823aca3cef18f3a463ce07036ca3ce070354a3ce070340a3ee070330a3ee070320a3ee070314a3ee070304a3ee0702f8a3ee0702eca3ce0702e0a3ce0702d4a3ce0702c8a3ae0702c0a3ae0702b4a38e0702aca36e0702a4a34e070298a32e070290a30e070288a2ee070280a2ce07027ca28e070278a24e070270a22e07026ca1ce070268a18e070268a14e070264a0ee070264a0ae070264a04e0702609fee0702609fae0702649f4e0702649eee0702649e8e0702689e0e07026c9dae0702709d2e0702789cce0702809c4e0702889baa416baa059eac15fae04000001d6e0703689eae0703589fae07034ca06e070340a12e07033ca1ce070334a24e070330a2ee07032ca36e070328a3ce070328a44e070328a4ae070328a52e070328a58e070328a5ee07032ca62e070330a68e070334a6ce070338a72e07033ca76e070340a7ae070348a7ee07034ca80e070354a84e07035ca86e070364a88e07036d52a63a2381629e2a238968992a1b9d6e952a0bad749229fbc1788f29ebd97c8c29d3f17e8929b4118287298435848426220858a801631f858c7c1631e858c791629dc588761619d05827315f9c85787115c9c056c6f1599b855a6e173b81c0dc539b8ddee070359446f37ab81c0d24e9bcdf4e07033d347037fb81c0cc4b9c0e06e0703252871384381c0c6499c8e18e07030d2472388381c0c0491cce28e0702f12683419cd230e0702e12a7338eb81c0b44b1cce42e0702bd2e73393381c0a84ca412086431cd654e0702a9548f479d125ee0702ad5690481d5268e0702b1587739cb81c0ad569e8e7ae0702bd5e7d3a1381c07f2a3b81c0812a5b81c0822a8381c0832aa381c0842ac381c0852ae381c0872afb81c0892b1381c08b2b2b81c08d2b4381c08e2b5b81c0902b7381c0922b8381c0942b9b81c0962bab81c0982bbb81c09a2bd381c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨128,144,168,192,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 26604 :=
  Segment.checked (readColumns 256 0x8fb81c04a28e381c04828d381c04728bb81c045289b81c043288381c042286381c040284381c090480fce06e07023d1e3e37f381c08f478f4df0e0702dd6e8e470f11e0e07033198b75ba391c3b573381c0dc6c0ecdac88440e89b03a173381c03a276b81c03a279b81c03b27bb81c03b27e381c03c280381c03d281b81c03e283b81c03e285381c040286b81c041287b81c042289381c04428a381c04528b381c04728c381c04928cb81c04b28db81c04d28e381c04f28eb81c05128f381c05428fb81c056290381c059290381c05b290381c05e290381c06228fb81c06528eb81c06928db81c06d28c381c07128ab81c075289381c079287b81c07d286381c082285381c087283b81c08b282b81c090281381c095280381c09a27fb81c09f27eb81c0a427e381c0a927d381c0ae27c381c0b327b381c0b827a381c0bd279381c0c2277b81c0c7276381c0cd273b81c0d620000000000000000000000000066ad85aeaf16fab05c8e0702a49d2e0702a09dae07029c9e2e0702989eae0702989f2e0702989f8e07029c9fee07029ca04e0702a0a0ae0702a8a10e0702aca14e0702b4a1ae0702bca20e0702c8a24e0702d0a2ae0702dca2efb7db81c0bb38c3f1f8e0702f8e32fc7e381c0c338d3f5fae070320e36fd7ebb9dce070339236fd7ebb9dce773b81c0d558e40e06ea28ebb863ae818f381c0da28f381c0d528f381c0d028fb81c0cc28fb81c0c8290381c0c5290381c0c1290381c0be290381c0bb290381c0b8290381c0b5290381c0b2290381c0af290381c0ac28fb81c0aa28fb81c0a728f381c0a528eb81c0a328eb81c0a028e381c09e28db81c09c28d381c09a28cb81c09828bb81c09628b381c09528a381c094289381c093288381c092286b81c092285b81c091284381c091283381c090281b81c090280381c09027eb81c09027d381c09027bb81c09127a381c091278b81c092277381c093275381c094273381c095271381c09626ea605ac9a1662705809f15b28c401d6e0703689eae0703589fae07034ca06e070340a12e070334a1ce07032ca26e070324a2ee070318a36e070310a3ee07030ca46e070308a4ce070304a54e070300a5ae0702fca60e0702fca64e0702fca6ae070300a70e070300a74e070304a78e070308a7ce07030ca80e070314a84e070318a88e070320a8ae070328a8ce070330a8ee070340a8ce07034ca8ce070358a8ae070368a8ae070378a86e21a139c680ec19f3c8674f919b40465f0a100053a5c55692156a3855e8b157a2455c87156a145568315520854882173381c0dc4f20cddae07035d2e85379381c0d347a20dece0703409f4e0703349fce07032ca04e070320a0ce070318a14e07030ca1ae070300a22e0702f4a2ae0702e8a32e0702d91e8338f381c0b148a08e44e0702b1248e472291481593b81c0a44aa0ce58e0702c9649b4da11262e0702cd668639ab81c08829d381c08929fb81c0892a2381c0892a4b81c0892a6b81c0892a8b81c08a2aab81c08c2acb81c08d2ae381c08f2afb81c0902b1381c0922b2b81c0932b3b81c0952b5381c0972b6b81c0982b7b81c09a2b8b81c09c2b9b81c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨128,144,168,192,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 26094 :=
  Segment.checked (readColumns 256 0x23ce070118a38e070110a32e070108a2ce070104a26e0700fca1ee0700f4a18e0702391c3c384381c08e470ece06e0702351a3937f381c08c460e0df0e0702d96c8c460e11e2e07032d96b65b2311837573381c0dd6b2190c3646a8d85ae35172b81c036276381c036279381c03627b381c03727db81c03727fb81c038281381c039283381c03a284b81c03b286381c03c287381c03d288381c03f289381c04128a381c04228b381c04428bb81c04628cb81c04828d381c04a28db81c04d28db81c04f28e381c05228e381c05428e381c05728db81c05a28db81c05d28cb81c06128bb81c06528ab81c068289381c06c288381c071287381c075285b81c07a284b81c07e283b81c083283381c088282381c08d281b81c092280b81c097280381c09c27fb81c0a127eb81c0a627e381c0ab27d381c0b127c381c0b627b381c0bb279b81c0c0278381c0c6276381c0cc273b81c0d52000000000000000000000000000682c45b2ac1702a45cae07029c9d2e0702989dce0702949e2e0702949eae0702949f0e0702989f6e0702989fce07029ca02e0702a4a08e0702a8a0ee0702b0a12e0702b8a18e0702c0a1ee0702cca22e0702d8a26f97cb81c0ba38a3e9f4e0702f8e2afa7d381c0c238abe9f4e07031ce2cfb7dbb5dae07033522d0a853fdfee973381c0d558b40602ed28bbc462eec18bb81c0dd28c381c0d728c381c0d228c381c0ce28cb81c0ca28cb81c0c728d381c0c428d381c0c028d381c0bd28d381c0ba28d381c0b728d381c0b528d381c0b228cb81c0af28cb81c0ad28cb81c0aa28c381c0a828bb81c0a628bb81c0a428b381c0a228ab81c0a028a381c09e289b81c09c288b81c09a288381c099287381c098286381c097284b81c097283b81c096282b81c096281381c095280381c09527eb81c09527d381c09527bb81c09627a381c096278b81c097277381c098275381c099273b81c09a271b81c09c26fa745b2a016928c58ea710000075b81c0da27b381c0d527f381c0d2282b81c0d0285b81c0ce288381c0cc28ab81c0ca28d381c0c828f381c0c7291381c0c6293381c0c5294b81c0c4296b81c0c3298381c0c3299b81c0c329b381c0c329cb81c0c329db81c0c429f381c0c52a0381c0c52a1b81c0c62a2b81c0c72a3381c0c92a4381c0ca2a5381c0cc2a5b81c0ce2a5b81c0d12a5b81c0d42a5b81c0d82a5b81c0db2a5380692e31a43a068ced1a23c8682f819ebfc67108198c4d409c253a5055290155a3055a8915721c55c85156a0c558821552005507f1531f853e7f173381c0dc4ca00ddce0703592084379b81c0d227c381c0cf27e381c0cc280381c0c9281b81c0c7283b81c0c4285b81c0c2287b81c0bf289b81c0bc28bb81c0b928db81c0b628fb81c0b3292381c0af294381c0ab296b81c0a6299381c0a129bb81c09c29e381c0982a0b81c0952a3381c0922a5b81c0912a8381c08f2aa381c08f2ac381c0902ae381c0912afb81c0922b1381c0932b2b81c0942b4381c0952b5b81c0972b7381c0982b8381c09a2b9b81c09b2bab81c09d2bc381c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨128,136,144,192,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 26237 :=
  Segment.checked (readColumns 256 0x240e0700fca3ae0700f8a36e0700f0a30e0700e8a2ae0700e4a22e0700dca1ae07022d1636384b81c08b458d4e0ae070229143437fb81c0b55aa29143347cb81c0b55aa251232479381c0cb65ad56a89448c55cee070371ae84420c51ae31172381c031275b81c031278381c03227ab81c03227cb81c03327e381c033280381c034281b81c035283381c036284381c038285b81c039286b81c03a287b81c03c288381c03e288b81c03f289381c041289b81c04328a381c04628a381c04828ab81c04a28ab81c04d28a381c05028a381c052289b81c055289b81c058288b81c05c288381c060287381c064286b81c068285b81c06d285381c072284b81c076284381c07b284381c081283b81c086283381c08b283381c091282b81c096281b81c09c281381c0a1280b81c0a627fb81c0ab27eb81c0af27db81c0b427cb81c0b827bb81c0bd27abbddeea75381c0c14793b5dae974b81c0c6477b9dcee070330dd0e0703508000000000000000000000000188b41682ac5b0a716fa945c8e07028c9d0e0702889dae0702889e2e0702849e8e0702889f0e0702889f6e07028c9fce070290a02e070294a06e07029ca0ce0702a0a10e0702a8a16e0702b4a1ae0702bca1ee0702c8a22e0702d4a24f97cb81c0b9389be5f2e0702f4e28fa7d381c0c138a3e9f4e07031ce26f97cbb1d8e070335228fe7f3a5cee07035522aef18b3a062ee070374a2ee07035ca2ee07034ca30e07033ca30e070330a30e070324a30e070314a30e070308a30e070300a30e0702f4a30e0702e8a30e0702dca2ee0702d4a2ee0702c8a2ce0702c0a2ae0702b8a2ae0702b0a28e0702a8a26e0702a0a24e070298a22e070290a1ee070288a1ce070284a18e070280a14e07027ca10e070278a0ae070278a06e070278a00e0702749fce0702749f6e0702749f0e0702789ece0702789e6e0702789e0e07027c9dae0702809d2e0702849cce07028c9c6e0702909bea616daa45acac167ac058ab9100000074b81c0db27ab81c0d527e381c0d2281b81c0cf284b81c0cd287381c0cb289b81c0c928bb81c0c828db81c0c828fb81c0c7291b81c0c7293381c0c7295381c0c7296b81c0c8298381c0c8299b81c0c929b381c0ca29c381c0cc29db81c0cd29eb81c0cf2a0381c0d02a1381c0d22a2381c0d42a3381c0d62a3b81c0d82a4b81c0da2a4b81c0dd2a4b80692e31a439c68eec1a2bc150992a1bd558952a0bed5c9129ec05608e29cc25648b29944d668925aa1856a8415b20856e8015b9f856e7d15b9ec56c7a15a9e4568781591dc55e761569d455474172381c0dd511d4ddee070359347737a381c0d2491e8df2e070339127e37eb81c0cb280b81c0c8282b81c0c5284b81c0c2286b81c0bf288381c0bd28a381c0ba28c381c0b728e381c0b4290381c0b1292381c0ae294b81c0ab297381c0a7299b81c0a329c381c09f29eb81c09b2a1b81c0972a4381c0942a6b81c0922a9b81c0902ac381c08f2ae381c08e2b0381c08f2b1b81c0902b3b81c0912b5381c0922b6b81c0932b8381c0952b9b81c0962bab81c0972bc381c0992bd381c09a2be381c09c2bfb81c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨136,144,144,192,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 26170 :=
  Segment.checked (readColumns 256 0x90b81c04228fb81c04028eb81c03e28d381c03c28bb81c03b28a381c039288381c038286b81c08b458d8e10e07022d1635382381c08a450d0dfce0702d56a8a450cd1f0e07032d96b55aa251232578381c0d66b32d96b55aa251232671b81c0de6aa0d063146c0c45cae0700c49d6e0700c89e2e0700c89eae0700c89f2e0700cc9fae0700d0a00e0700d0a06e0700d4a0ce0700d8a12e0700e0a16e0700e4a1ae0700e8a1ee0700f0a22e0700f8a24e070100a26e070108a28e070110a2ae070118a2ae070120a2ce070128a2ce070134a2ae070140a2ae070148a28e070154a28e070160a24e070170a22e070180a1ee070190a1ae0701a0a18e0701b4a14e0701c4a12e0701d8a10e0701eca10e070200a0ee070218a0ce07022ca0ae070240a08e070258a06e07026ca04e070280a00e0702949fee0702a89fae0702bc9f6e0702d09f2e0702e09eef47a3c5e2eb75b81c0bd57a381c0c2278bb1d8e874381c0c7476ba5d2e673381c0cd473381c0d7200000000000000000000000000632d85a4ae16d2a85c0a8172b81c0a6275381c0a5277381c0a5279381c0a527ab81c0a527cb81c0a527e381c0a627fb81c0a8280b81c0a9282381c0ab283b81c0ad284b81c0af285b81c0b1287381c0b4287b81c0b7288b81c0bb2893e5f2e0702fce24f97cb81c0c33893e5f2e070320e24f97cbb1d8e070339226fe7f3a5cae07035d228ee18ab9062ce07036ca2ce070358a2ce070348a2ee070338a2ee07032ca2ee070320a2ee070310a2ee070304a30e0702f8a2ee0702f0a2ee0702e4a2ee0702d8a2ce0702d0a2ce0702c4a2ae0702bca2ae0702b4a28e0702aca26e0702a4a24e07029ca22e070294a20e07028ca1ee070284a1ae070280a18e070278a14e070274a0ee070274a0ae070270a06e070270a00e0702709fce0702709f6e0702709f0e0702709ece0702709e6e0702709e0e0702749dae0702789d2e07027c9cce0702809c6e0702889bea416da985aca91682b4590b3100000076381c0d927bb81c0d427f381c0d1282b81c0ce285381c0cc288381c0ca28a381c0c928cb81c0c828eb81c0c7290b81c0c6292381c0c6294381c0c6295b81c0c6297b81c0c7299381c0c729ab81c0c829c381c0c929d381c0ca29eb81c0cc29fb81c0cd2a1381c0cf2a2381c0d02a3381c0d22a4381c0d42a5381c0d62a5b81c0d82a6381c0da2a6381c0dd2a5b80696e41a53a0690ed1a3bc54c992a2bdd54942a13f1589029fc0d5c8d29d42d608a299c5562882592185668315a2045688015a1f85687c15a1ec566791591e0560771571d8556761541d45d0e07036d4076378381c0d54b9e0deae0703451e7c37cb81c0ce27eb81c0ca280b81c0c7282b81c0c5284381c0c2286381c0bf287b81c0bc289b81c0ba28bb81c0b728db81c0b428fb81c0b2291b81c0ae293b81c0ab296381c0a7298b81c0a329b381c09f29e381c09c2a0b81c0982a3b81c0952a6b81c0922a9381c0902abb81c08f2ae381c08f2afb81c0902b1b81c0912b3381c0922b4b81c0932b6381c0942b7b81c0952b9381c0962bab81c0982bbb81c0992bd381c09b2be381c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨128,136,144,192,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 26243 :=
  Segment.checked (readColumns 256 0x8fb81c03b28eb81c03928d381c03828bb81c03628a381c034288b81c08a450cce1ae0702251231384b81c088440c0e0ae070221102f380381c0b45a21d0e2e47cb81c0b45a21d0e2e479381c0ca652d16887438b55cee070371aa2d36b0b45c6e0700b49d4e0700b49dee0700b49e8e0700b89f0e0700b89f8e0700bc9fee0700c0a04e0700c0a0ae0700c8a0ee0700cca14e0700d0a18e0700d8a1ae0700dca1ee0700e4a20e0700eca22e0700f4a22e0700fca24e070104a24e07010ca24e070118a24e070120a22e07012ca22e070138a20e070144a20e070150a1ee070160a1ce070170a1ae070180a18e070190a16e0701a4a14e0701b4a14e0701c8a14e0701e0a12e0701f4a12e070208a10e070220a0ee070234a0ce07024ca0ae070260a08e070278a04e07028ca02e0702a09fee0702b09fae0702c49f6e0702d89f2f2793b1d8e0702e91eef178badd6e0702fd1e8ea75381c0c43783a1d0e07032cdd2e472381c0d3300000000000000000000000000652b45a6a816d2945c0a3172b81c0a2274b81c0a1276b81c0a1278b81c0a127ab81c0a127c381c0a227db81c0a327f381c0a4280381c0a5281b81c0a7282b81c0a9284381c0ac285381c0ae286381c0b1287381c0b4287bddeee0702e0e1ef77bb81c0bc387bddeee070304e1ef77bb81c0c63873ddeeeb75b81c0cc4873f5faed73381c0d44883c4622eb188b80622e070364a24e070354a24e070344a24e070338a24e07032ca24e070320a24e070314a24e070308a24e0702fca24e0702f4a24e0702e8a22e0702e0a20e0702d8a20e0702d0a1ee0702c8a1ce0702c0a1ae0702b8a18e0702b0a16e0702a8a14e0702a0a10e07029ca0ee070298a0ae070294a06e070290a00e0702909fce0702909f6e0702909f2e0702909ece0702909e6e0702909e0e0702949dae0702949d4e0702989cee07029c9c6e0702a49c0ab16dab45aeb0168ad458cbd100000000074b81c0db27ab81c0d527f381c0d1282381c0ce285381c0cc288381c0ca28ab81c0c928cb81c0c828f381c0c7291381c0c6293381c0c6294b81c0c6296b81c0c7298381c0c7299b81c0c829bb81c0c929cb81c0ca29e381c0cb29fb81c0cd2a1381c0cf2a2381c0d12a3381c0d32a4381c0d52a5381c0d72a6381c0d82a7381c0da52284e9ce070375549a3a73815a962a738d5e932a6b9d60902a63ad648d2a5bc1668b2a4bd168882a3be96a862a2bfd6a842a0c196c8229e4396e8029ac616e7e25b9f456e7b15b9e856e7815b9dc56c7615a9d4566741589cc55e721569c8554711539c45cae0703753e72378381c0d54b1d0dece0703451a7837db81c0cd27fb81c0ca281b81c0c7283b81c0c3285b81c0c1287381c0be289381c0bb28b381c0b828d381c0b628eb81c0b3291381c0b0293381c0ae295381c0ab297b81c0a829a381c0a529d381c0a229fb81c09f2a2b81c09d2a5381c09a2a8381c0982aab81c0962ad381c0942afb81c0932b1b81c0932b3b81c0942b5381c0942b6b81c0952b8381c0962b9b81c0972bb381c0982bcb81c0992be381c09a2bf381c09b2c0381c09d2c1b81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨136,144,144,192,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 26222 :=
  Segment.checked (readColumns 256 0x242e0700f8a3ee0700f0a38e0700e8a34e0700e0a2ee0700d8a28e0700d4a20e0702291433386b81c089448c8e10e0702251231382381c0b45a221103047f381c0b45a221102f47c381c0ca652d16887438b95e0e070355aaca652d16887438b59c8e070379a881408b51ae2d172381c02d275b81c02d278381c02d27a381c02e27c381c02e27e381c02f27fb81c030281b81c031282b81c032284381c033285381c034286381c036287381c037287b81c039288381c03b288b81c03d289381c03f289381c041289b81c043289b81c046289b81c048289381c04b289381c04e288b81c051288381c054287b81c058287381c05c286b81c060286381c064285b81c069285381c06d285381c072285381c077284b81c07d284b81c082284381c087283b81c08d283381c092282b81c098281b81c09d281381c0a2280381c0a727f381c0ac27ebe5f2f57abb9dce0702c55f6f47a3b5dae0702d91f2f2793b1d8e0702ed1ecf0783add6e0703011e6e974b81c0c5377b9dcee070330dcee371b81c0d63000000000000000000000000000662c05aaab16e2a05c4e0702989cce0702949d6e0702909dee0702909e4e0702909ece0702949f2e0702949f8e0702989fce0702a0a02e0702a8a08e0702aca0ce0702b8a10e0702c0a16e0702cca18e0702d8a1af67b381c0ba3873ddeee0702f8e1cf77bb81c0c23873ddeee070320e1af67b3add6e07033921cfd7ebb1c8e07035d21ef018839c620e070374a20e070360a22e070350a22e070340a22e070334a24e070328a24e07031ca24e070310a24e070304a22e0702f8a22e0702f0a22e0702e4a20e0702dca20e0702d4a1ee0702cca1ce0702c0a1ae0702b8a18e0702b0a16e0702aca14e0702a4a12e07029ca10e070298a0ce070290a0ae07028ca06e070288a00e0702889fce0702889f6e0702889f2e0702889ece0702889e6e0702889e0e0702889dae07028c9d4e0702909cee0702949c8e0702989c0a816e2a85aead1692c4596b7100000000076b81c0d927c381c0d427fb81c0d0283381c0cd286381c0cb288b81c0c928b381c0c828db81c0c728fb81c0c6291b81c0c6293b81c0c5295b81c0c5297b81c0c6299381c0c629ab81c0c729cb81c0c829e381c0c929f381c0cb2a0b81c0cc2a2381c0ce2a3381c0d02a4381c0d12a5b81c0d32a6b81c0d52a7381c0d72a8381c0d82a8381c0db2a8381c0dd54264ea0e155a54aa0e456a44a9ee857238a9cec58230a9af158a24a96f65921ca92fb59a14a8d015a20ca85085a204a7b105a9fca6b1b5a9f496a7c15a9e856a7915a9dc568761599d4564741581cc55c731559c8552711529c45d0e07036d3a73378b81c0d44a1d4dece070341167937db81c0cd27fb81c0c9281b81c0c6283381c0c3285381c0c0287381c0bd288b81c0bb28ab81c0b828cb81c0b528e381c0b3290381c0b0292381c0ae294b81c0ab297381c0a8299b81c0a529c381c0a229eb81c09f2a1b81c09d2a4b81c09a2a7b81c0982aa381c0962ad381c0942afb81c0932b1b81c0942b3381c0942b4b81c0952b6b81c0952b8381c0962b9b81c0972bb381c0982bc381c0992bdb81c09a2beb81c09c2c0381c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨128,144,0,192,32768,98304⟩ := (cutB 96 (cutF 65536 (cutB 48 (cutF 49152 b0_ok (cutF 57344 b1_ok b2_ok)) (cutF 49152 b3_ok (cutB 72 b4_ok b5_ok))) (cutF 81920 (cutB 48 (cutF 73728 b6_ok b7_ok) (cutF 73728 b8_ok b9_ok)) (cutB 48 (cutF 90112 b10_ok b11_ok) (cutF 90112 b12_ok b13_ok)))) (cutF 65536 (cutB 144 (cutF 49152 (cutB 120 b14_ok b15_ok) (cutB 120 b16_ok b17_ok)) (cutF 49152 (cutB 168 b18_ok b19_ok) (cutB 168 b20_ok (cutF 57344 b21_ok b22_ok)))) (cutB 144 (cutF 81920 (cutF 73728 b23_ok b24_ok) (cutF 90112 b25_ok b26_ok)) (cutF 81920 (cutB 168 (cutF 73728 b27_ok b28_ok) (cutF 73728 b29_ok b30_ok)) (cutF 90112 (cutA 136 b31_ok b32_ok) (cutA 136 b33_ok b34_ok))))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
