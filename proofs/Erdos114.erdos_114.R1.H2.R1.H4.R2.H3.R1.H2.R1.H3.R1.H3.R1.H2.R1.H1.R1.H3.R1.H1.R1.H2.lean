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
def b0 : Box := ⟨128,144,192,224,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26271 :=
  Segment.checked (readColumns 256 0x8cb81c06228bb81c06028a381c05e288b81c05c287381c05a285b81c059284381c057282381c056280381c05427db81c09a4d14cdeae0702653252377b81c0bd5ea653251472b81c0d76bb399cbc5e261305066d1405b64f174b81c04f277b81c04f27ab81c04f27d381c04f27f381c050281381c050283381c051285381c051287381c052288b81c05428a381c05528b381c05628cb81c05828db81c05928f381c05b290381c05d291381c05f292381c061293381c063293b81c065294b81c067295b81c06a296381c06c297381c06f297b81c072298381c075298b81c079298b81c07c299381c080299381c084299381c088299b81c08c299b81c090299b81c09429a381c09829a381c09d29a42a14e070284e690a85381c0a539a42a14e0702a8e671e8f44e270984b81c0ae598c3604e0702cce5f107db81c0b7395c51ece0702f0e4b1a79381c0c0377381c0c5275b81c0ca274b81c0cf273381c0d4272381c0da200000000000000000000000000000006d3285c8e0703089d2e0702fc9dee0702f09e6e0702ec9f0e0702e89f8e0702e89fee0702e8a06e0702e8a0ee0702eca14e0702f0a1ae0702f8a22e0702fca26e070304a2ce070310a30fc7e381c0c638dbf5fae070328e3afe7f381c0cd38f3fdfeef77b81c0d249040200f0783a1d0e070361642e61913a46470180b80a48e070360a4ae07034ca4ce07033ca4ee07032ca50e07031ca52e07030ca52e0702fca54e0702f0a56e0702e4a56e0702d4a56e0702c8a56e0702bca58e0702b0a56e0702a4a56e070298a56e07028ca56e070284a54e070278a54e070270a52e070264a50e07025ca4ee070250a4ce070248a4ae070240a48e070238a44e070234a40e07022ca3ee070228a3ae070220a36e07021ca32e070218a2ee070214a28e070210a22e07020ca1ce07020ca16e07020ca10e070208a0ae070208a04e0702089fee0702089f6e0702089f0e0702089e8e0702089e0e0702089d8e0702089cee07020c9c083167a0c592841642105d0e07037594a8542151e2e07035d98a954a191eee070355aaca652d1688757eb81c0ca652d16888481381c0ca652d16888483b81c0b55aa24e16e0702d96c8b387b81c0b65b230e26e0702dd6e8d38b381c0b85c23ce32e0702e5729138e381c0ba5d24ce3ee070258a44e070260a48e070268a4ee070274a52e07027ca56e070288a5ce070290a60e070298a64e0702a4a68e0702aca6ae0702b8a6ee0702c4a72e0702d0a74e0702e0a74e0702f0a74e070300a74e07030ca72e07031ca70e070328a6ee070338a6ce070344a68e070354a64e070364a5ee070374a56e3193bb463efa100000000000071381c0de272b81c0db273b81c0da274b81c0d8275b81c0d7276b81c0d5278381c0d4279b81c0d327ab81c0d127c381c0cf27e381c0cd27fb81c0ca281b81c0c7283381c0c3285381c0be287381c0b9289381c0b228bb81c0ac28db81c0a5290381c0a1292b81c09d295381c09b297b81c099299b81c09829c381c09729eb81c0982a0381c0982a2381c0992a3b81c09a2a5381c09b2a6b81c09c2a7b81c09d2a9381c09e2aab81c0a02abb81c0a12ad381c0a32ae381c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨128,144,224,256,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26767 :=
  Segment.checked (readColumns 256 0x89b81c068288b81c066287b81c064286b81c061285381c05f284381c05e282b81c05c280b81c05a27eb81c05927cb81c09c4e15cde8e07026d3656377381c0be5f26d3655472b81c0dc6e361b0cf67af57a9a4d151db45316d1485d0e0701489dce0701489e8e0701489f0e0701489fae070148a02e070148a0ae070148a12e07014ca18e07014ca20e070150a26e070154a2ee070158a34e07015ca3ae070160a40e070168a44e07016ca4ae070174a4ee07017ca52e070184a56e07018ca5ae070194a5ce07019ca60e0701a8a64e0701b0a68e0701bca6ae0701c8a6ce0701d4a6ee0701e0a70e0701f0a72e0701fca74e07020ca74e07021ca76e07022ca78e07023ca7ae07024ca7ce07025ca7ee070270a811088381c0a03a0c4220e070290e831088381c0a93a0c4220e0702b8e811088381c0b239fc3e1f0381bddeee0702dd67d047cb81c0bc39ec19e6e070304e770877381c0c639d48a450a75381c0cc49cc31cee070348e710c72381c0da39bc2c66b07199c1466102196bf4654f61933bc646eb1903a063ae718cb9862ae7188ba0618ea1833b8400000000000000000000001c4e0703349d0e0703289d8e0703209e2e07031c9eae07031c9f4e0703209fcef77b81c0c9380bc1e0e070328e08f279381c0cc3833cde6e070338e12f47a381c0d1385bd5eaea75381c0d4486bd9eceb75ba1d0e672b81c0d96873a4620ec1893a0628e07036ca2ce070358a2ee070348a32e07033ca36e07032ca38e070320a3ae070310a3ee070304a40e0702f8a42e0702e8a44e0702dca44e0702d0a46e0702c4a46e0702b8a48e0702aca48e0702a4a48e070298a48e07028ca48e070280a46e070278a46e07026ca44e070264a44e070258a42e070250a40e070248a3ce070240a3ae07023ca36e070234a34e07022ca30e070228a2ce070224a28e07021ca24e070218a20e070214a1ce070210a16e07020ca12e070208a0ce070204a06e070200a00e0701fc9fae0701fc9f2e0701fc9ece0701f89e4e0701f89dae0701f89d0e0701f89c4e0701f89a47e1659f85947e174381c0dc66a994c7f479381c0d567a9d4e7f47cb81c0c8642c1608047fb81c0c8642c16080482381c0c964ac56281484b81c0b158a04e1ce0702c56282389381c0b25920ce2ce0702cd668538d381c0b359a18e3ae0702d16888390b81c08a292381c08c293b81c08e295381c090296381c092297b81c094299381c09629a381c09929b381c09b29cb81c09d29db81c09f29eb81c0a229fb81c0a42a0b81c0a72a1381c0ab2a1b81c0ae2a1b81c0b22a2381c0b52a2381c0b92a2381c0bc2a1b81c0bf2a1b81c0c32a1381c0c62a0b81c0c92a0381c0cc29fb81c0cf29eb81c0d329db81c0d729cb81c0db29b380664e61973c0650fd18d4444000001c4e0703789cae07036c9cce0703689d0e0703609d2e07035c9d4e0703589d6e0703549d8e0703509dae673381c0d3377381c0d2278381c0d1278b81c0d027a381c0cf27b381c0ce27cb81c0cd27eb81c0cb280381c0c9282381c0c6284381c0c3286b81c0bf288b81c0bc28bb81c0b828eb81c0b3291b81c0af295381c0ac298381c0aa29ab81c0a929cb81c0a829eb81c0a82a0381c0a72a2381c0a72a3b81c0a72a5381c0a82a6b81c0a82a8381c0a92a9b81c0aa2ab381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨128,144,192,224,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27081 :=
  Segment.checked (readColumns 256 0x8db81c05728c381c05528b381c053289b81c051288381c050286b81c04e284b81c04c282b81c04b280b81c0954a928df8e0702552a4937b381c0ba5d2512848478381c0cd66ae974944a11d5cce070371b8da6d35daecd66ae974934991a1b24616d1145d0e0701149dce0701149e8e0701149f2e0701149fae070118a04e070118a0ce07011ca14e07011ca1ae070120a20e070128a26e07012ca2ce070130a32e070138a36e07013ca3ae070144a40e07014ca44e070154a48e07015ca4ae070164a4ee07016ca52e070174a54e070180a58e070188a5ce070194a5ee0701a0a60e0701aca60e0701bca62e0701c8a62e0701d8a62e0701e8a62e0701f8a62e070208a64e070218a64e07022ca650984b81c08f39942612e07024ce630884381c098398472390884381c09d496c6633148a43e1f0683381c0a1693c6a0ae070298e00e0702ac9f6e0702bc9f0e0702d09eae0702e49e4e0702f89e0e07030c9dae0703249d4e07033c9cce07035c80000000000000000000000000000001aac316faf45cae0702e89d4e0702e09dee0702d89e6e0702d89eee0702d89f6e0702d89fce0702dca04e0702e0a0ae0702e4a10e0702e8a18e0702f0a1ee0702fca22f87c381c0c1389be5f2e070310e2afa7d381c0c838bbedf6e070330e30fc7e3b9dce070345232fc7e3b9dce773b81c0d758dc3a1d0180ba0e38ec18eb9063ce070364a3ee070350a40e070340a42e070330a44e070320a46e070314a46e070304a48e0702f8a48e0702eca4ae0702dca4ae0702d0a4ae0702c4a4ce0702b8a4ae0702aca4ae0702a0a4ae070298a4ae07028ca48e070280a48e070278a46e07026ca46e070264a44e070258a42e070250a40e070248a3ce070240a3ae07023ca36e070234a34e070230a30e070228a2ce070224a28e070220a24e07021ca1ee070218a1ae070214a14e070214a0ee070210a08e070210a02e0702109fce0702109f4e0702109eee0702109e6e0702109e0e0702149d8e0702149cee0702149c4e0702189b286166a1c58c871612245d4e07036d828a37a381c0d661aa1508c47e381c0d0632a9548d481381c0cc662e170a45223d60ee07033198b85c291489a4d241a18e0702e57291388b81c0b95ca48e2ae0702e9749338cb81c0ba5d250e3ae0702ed7696390381c0bc5e260e46e0702f57a99393381c0be5f270e52e070278a58e070280a5ee07028ca62e070294a68e07029ca6ce0702a4a70e0702aca76e0702b8a7ae0702c0a7ce0702c8a80e0702d0a84e0702e0a86e0702eca88e0702fca88e07030ca88e070318a86e070324a86e070334a84e070340a82e070350a80e07035ca7ee070370a7ae019d39866eec19a3cc65efb19441840000000001c8e271381c0dd374b81c0d8276381c0d6277b81c0d3279381c0d127a381c0cf27bb81c0cd27d381c0cb27eb81c0c9280381c0c7281b81c0c5283b81c0c3285381c0c0287381c0bd289381c0b928b381c0b428db81c0ad290381c0a5292b81c09c295381c097297b81c09529ab81c09329d381c09229fb81c0912a2381c0912a4381c0932a6381c0942a7b81c0952a9381c0972aab81c0982ac381c0992adb81c09b2aeb81c09c2b0381c09e2b1381c09f2b2b81c0a12b3b81c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨128,144,192,224,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26304 :=
  Segment.checked (readColumns 256 0x234e07014ca30e070140a2ce07013ca26e070134a20e07012ca1ae070124a12e070120a0ae070118a02e07024d264537e381c09249110dece0702e572924910d1e0e0703359ab95ca452242573381c0dc6ca351a4146b9045b240173b81c040277381c040279b81c04027c381c04027eb81c041280b81c041282b81c042284b81c042286381c043287b81c045289381c04628ab81c04728bb81c04928d381c04a28e381c04c28f381c04e290381c050291381c052291b81c054292b81c056293381c059294381c05b294b81c05e295381c060295b81c064296381c067296381c06a295b81c06e295b81c072295381c076294b81c07a293b81c07e292b81c083290381c08728d381c08c289b81c090286b81c095284381c09a282381c09e280381c0a327eb81c0a827db81c0ad27c381c0b227b381c0b727a381c0bc278b81c0c2277381c0c7275b81c0ce273381c0d62000000000000000000000000000000065b245b4bd1702e45cee0702dc9d6e0702d49e0e0702d49e6e0702d09eee0702d49f4e0702d49fce0702d8a02e0702e0a08e0702e4a0ee0702eca14e0702f4a18f67b381c0c03873ddeee07030ce20f87c381c0c7388be1f0e07032ce24f97cbb1d8e070341226f97cbb1d8e974b9dcce07035da28ff7fbaca2cee18bba4630e07036ca32e070358a32e070348a34e070338a36e070328a38e07031ca3ae07030ca3ce070300a3ce0702f4a3ee0702e8a3ee0702dca3ee0702d0a3ee0702c4a3ee0702b8a3ee0702aca3ee0702a0a3ee070298a3ee07028ca3ce070284a3ce070278a3ae070270a38e070268a36e07025ca34e070254a32e070250a2ee070248a2ce070244a28e07023ca24e070238a22e070234a1ee070230a1ae07022ca14e070228a10e070224a0ae070224a04e0702249fee0702249f8e0702249f2e0702249eae0702249e4e0702249dee0702289d6e0702289cee07022c9c4e07022c9b68c16823458e8e16023c57690175b81c0db5ba4cdeae070359689637eb81c0d259a64e06e07033570aa55271212e0703217aad56a954a9d587381c0bf5fa78e26e0702fd7e9e38bb81c0bf5fa78e36e070301809f38fb81c0c060280e46e07030582a1393381c0c26128ce52e07030984a4396b81c0a7298381c0a8299381c0aa29ab81c0ac29c381c0ad29d381c0af29e381c0b129fb81c0b22a0b81c0b42a1b81c0b62a2b81c0b82a3381c0bb2a4381c0be2a4381c0c22a4381c0c52a4381c0c82a4381c0cc2a4381c0cf2a3b81c0d22a3381c0d62a2b81c0da2a2381c0de2a138c680e819f3b8674f419b3f0663051934504000000001cae271381c0dc375381c0d8277381c0d5278b81c0d227a381c0d027b381c0cd27cb81c0cb27e381c0c927fb81c0c7281381c0c5282b81c0c3284381c0c1286381c0bf288381c0bc28a381c0b928c381c0b628e381c0b2290b81c0ae293381c0aa295b81c0a5298b81c0a129bb81c09d29e381c09a2a1381c0972a3b81c0962a6381c0972a7b81c0982a9b81c0992ab381c0992acb81c09a2ae381c09b2afb81c09c2b0b81c09d2b2381c09f2b3b81c0a02b4b81c0a22b5b81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨128,144,224,256,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27655 :=
  Segment.checked (readColumns 256 0x228e070170a26e070168a22e070160a1ce070158a18e070150a12e070148a0ce070144a04e07013c9fee07025d2e4e37d381c0964b130deae0702ed76964b12d1dee0703399cbb5da552a4a572b81c0dc6d249244946c1245b448173b81c048277381c048279b81c04727c381c04727e381c048280381c048282381c048284381c049286381c049288381c04a289b81c04b28b381c04c28d381c04d28eb81c04e290381c050291381c051292b81c053293b81c055294b81c057295b81c059296b81c05b297381c05e298381c060299381c06229a381c06529ab81c06829b381c06c29bb81c06f29c381c07229cb81c07629cb81c07a29d381c07e29db81c08229e381c08629eb81c08a29f43e1ee07023ce7f0f87b81c09339fc3e1ee070260e7f0f87b81c09c39f43e1ee070284e7b0e87381c0a639e4da6d30984964b0e8740a04f77bb81c0ab89d4ba5d2291429fee0702c1673249243df2e0702d52712693451eae0702ed26f1878b81c0c039bc61dce070318e6f1675381c0cd39bc49cce070358e6f0e19b42066904199400660fc196be4656f51943cc64af21913c463ef118dbc862ef4189bd8618fb100000000000000000000006bb3c5c0c8172b81c0c5275381c0c4277381c0c4279381c0c427b381c0c427d3b5dae070314df8ee77381c0c737fbbddee070324e02f078381c0cc3813c5e2e07033ce08f2793a5d2e07034d20ae972381c0d83833fdfef97cbb4e12f0185bac61ae070378a1ee070360a22e070350a24e070344a28e070334a2ae070328a2ee070318a30e07030ca32e070300a34e0702f4a36e0702e8a38e0702dca38e0702d0a3ae0702c4a3ae0702b8a3ae0702aca3ce0702a0a3ce070294a3ce07028ca3ae070280a3ae070274a3ae07026ca38e070264a36e070258a34e070250a32e070248a30e070244a2ce07023ca2ae070234a26e070230a22e070228a1ee070224a1ae070220a16e07021ca12e070218a0ee070214a08e070210a04e07020c9fee0702089f8e0702089f2e0702049eae0702049e2e0702049dae0702049d2e0702049c8e0702049b881167a0459081162a085d4e07036d8a8337ab81c0d5642994c8447eb81c0d56ab2994b359a713885682381c0ca652cd669d4ea19612e07032994b45a21d21ee0702d16888389b81c0b45a220e30e0702d56a8938e381c0b55aa28e40e0702d96c8c392381c0b75ba34e4ee0702e1708f395b81c091297381c093298b81c09529a381c09729bb81c09929cb81c09b29e381c09d29f381c09f2a0b81c0a12a1b81c0a32a2b81c0a62a3b81c0a82a4b81c0ab2a5381c0ae2a5b81c0b22a6381c0b52a6381c0b82a6b81c0bc2a6b81c0bf2a6b81c0c22a6381c0c52a6381c0c82a5b81c0cc2a5b81c0cf2a5381c0d22a4381c0d62a3b81c0da2a2b81c0de2a1b8c680e919ebbc674f719b3fc6610819245c40001c6e0703749cee070371b8da6d3611d4e0703589d8e0703509dce0703489e0ec763a1d0e0703411e4e974b81c0ce379ba5d2e070334deaea75381c0cb37bb81c0c927cb81c0c827db81c0c627f381c0c5280381c0c3281b81c0c2283b81c0c0285381c0bf287381c0bd289381c0bb28bb81c0b828eb81c0b5291b81c0b2295381c0af299381c0ab29cb81c0a829fb81c0a72a1b81c0a62a3b81c0a62a5381c0a52a7381c0a52a8b81c0a52aa381c0a62abb81c0a62ad381c0a72ae381c0a82afb81c0a92b0b81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨128,144,224,256,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26432 :=
  Segment.checked (readColumns 256 0x228e070160a24e070158a20e07014ca1ce070144a18e07013ca12e070138a0ce070130a04e0702552a4a37fb81c0954a924df4e070251284837ab81c0ba5d24d2646477b81c0cd66ae97493499155cae070375b08e471111ae4416c90c5cce07010c9dae07010c9e4e0701089eee0701089f6e07010c9fee07010ca06e07010ca0ee070110a16e070110a1ce070114a24e070118a2ae07011ca30e070120a36e070128a3ce07012ca42e070134a46e070138a4ae070140a4ee070148a52e070150a54e07015ca58e070164a5ae070170a5ee070178a60e070184a62e070190a64e07019ca66e0701aca66e0701bca68e0701c8a68e0701d8a6ae0701e8a6ae0701f8a6ce07020ca6f0b85b81c08739bc2e16e070230e6f0b85b81c09039bc2e16e070254e6b1f8fc52290a85381c09a599c5618e07027ce5f1c82b81c0a4380381c0a927e381c0ae27c381c0b327ab81c0b9279381c0bf277b81c0c5275b81c0cc294c91cce070358e5d1a197c4865b0f1954346510a192c1c6450518fc0c6370318bc0c623061000000000000000000000000006a3385bcc6172381c0c4274381c0c2276381c0c2277b81c0c2279b81c0c327bbadd6e070310df0ec76381c0c637d3b5dae070320df6ed76b81c0cb37e3b9dce070338df6eb75381c0d237d3c1c6e070360c0202f218238c60ce07036ca10e07035ca16e07034ca18e07033ca1ce070330a20e070324a22e070318a24e07030ca26e0702fca28e0702f0a2ae0702e4a2ce0702dca2ce0702d0a2ee0702c4a2ee0702b8a2ee0702aca2ee0702a4a2ee070298a2ee07028ca2ee070284a2ee07027ca2ce070270a2ae070268a28e070260a26e070258a24e070250a22e07024ca1ee070244a1ae070240a18e07023ca14e070234a10e070230a0ce07022ca08e070228a04e0702249fee0702209fae0702209f4e07021c9eee0702189e8e0702189e0e0702189dae0702189d2e0702189c8e07021c9bc8716a21c59287161a2057e88175b81c0db5e228dece070359788b37f381c0d0602994c8c482b81c0c862aa9548e485b81c0cc662e170a45223d620e0702e1709038ab81c0b85c240e34e0702e5729138f381c0b95ca44e46e0702e57292393381c0ba5d24ce54e0702ed7695397381c0bb5da58e62e070260a68e070268a6ee070270a74e070278a7ae070280a80e070288a84e070290a88e070294a8ee07029ca92e0702a4a96e0702aca9ae0702b8a9ce0702c4a9ee0702d4aa0e0702e0aa2e0702ecaa2e0702f8aa2e070308aa2e070314aa2e070320aa0e07032caa0e070338a9ee070348a9ce070354a9ae070364a96e070374a94e21a439c68aed1a13cc67efa19dc0866b0b19645c40001c8e0703709d0e070371b8d7375b81c0d52773a9d4e773b81c0d96cb59acd26783b1d8e874381c0d04793a5d2e070338de8ea75381c0cc37b3add6e070328df0ec76381c0c937d381c0c727e381c0c527fb81c0c3280b81c0c2282381c0c0283381c0bf284b81c0bd286b81c0bc288381c0ba28a381c0b928c381c0b728f381c0b5292381c0b3296381c0b129a381c0ae29db81c0ac2a1381c0ab2a3b81c0aa2a5381c0a92a7381c0a82a9381c0a82aab81c0a82ac381c0a82adb81c0a82af381c0a82b0b81c0a92b1b81c0aa2b3381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨128,136,192,224,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27301 :=
  Segment.checked (readColumns 256 0x23ae07012ca36e070124a30e07011ca2ae070114a24e070110a1ee070108a16e070104a0ee0702412040381b81c08f478f8dfce07023d1e3e37c381c0b85c23d1e3d478b81c0cc662dd6e8e470f15cee07036db48b458ed1b03b173381c03b276381c03a279381c03a27bb81c03a27e381c03b280381c03b282381c03c284381c03c285b81c03d287b81c03e289381c03f28a381c04128bb81c04228cb81c04428e381c04528f381c047290381c049291381c04b291b81c04d292b81c04f293381c051293b81c054294b81c056295381c059295b81c05c295b81c05f295b81c062295b81c066295381c06a294b81c06d294381c071292b81c075290b81c07a28eb81c07e28bb81c082289381c087287381c08c285381c091283b81c095282381c09a280b81c09f27fb81c0a427eb81c0aa27d381c0af27c381c0b427b381c0b9279b81c0bf278381c0c5276381c0cc273b81c0d520000000000000000000000000000006aae05bab3171b81c0b1274381c0af276b81c0ae278b81c0ae27a381c0ae27c381c0ae27db81c0af27f381c0b0280b81c0b2282381c0b3283b81c0b5285381c0b8286381c0ba286b81c0bd287bddeee070304e20f87c381c0c5388be1f0e070324e250b85c160af97cbb1d8e07033da2706833e5f2ec763a5d2e773381c0d678a3b062ce618bb81c0dc28c381c0d728cb81c0d328cb81c0cf28d381c0cb28db81c0c828e381c0c528e381c0c128eb81c0be28eb81c0bb28eb81c0b828eb81c0b528eb81c0b328eb81c0b028eb81c0ad28eb81c0ab28e381c0a828e381c0a628db81c0a428db81c0a128d381c09f28cb81c09d28c381c09b28bb81c09928b381c09728a381c096289b81c094288b81c093287b81c091287381c090286381c08f285381c08e284381c08d282b81c08d281b81c08c280381c08c27eb81c08c27d381c08c27c381c08c27ab81c08c279381c08c277381c08d275b81c08d274381c08e272381c08e27023c5b49016924459092160a4c5d2e07036d749537ab81c0d659a64dfae0703495a9d382381c0ce285381c0ca288381c0c528ab81c0bd5c2c4e32e0703158aa938f381c0c46229ce44e07030d86a6393381c0a6294b81c0a6296b81c0a7298381c0a8299b81c0a929b381c0aa29cb81c0ac29e381c0ad29f381c0af2a0b81c0b02a1b81c0b22a2b81c0b42a3b81c0b62a4b81c0b82a5b81c0ba2a6381c0bd2a6b81c0c02a6b81c0c42a7381c0c72a7381c0ca2a7381c0cd2a6b81c0d12a6b81c0d42a6381c0d82a5b81c0db2a5380690e41a33a4688ef1a0bd467cfb19cc0c6650d10000000072381c0de276381c0d7278381c0da6d35daed347a381c0d127bb81c0ce27d381c0cb27eb81c0c9280381c0c7282381c0c4283b81c0c2285381c0c0286b81c0be288b81c0bc28ab81c0ba28cb81c0b728eb81c0b4291381c0b1293b81c0ad296381c0aa298b81c0a629b381c0a229e381c09e2a0b81c09a2a3b81c0972a6381c0952a8381c0942aa381c0942ac381c0952adb81c0952af381c0962b0b81c0972b2381c0982b3b81c0992b4b81c09a2b6381c09c2b7381c09d2b8b81c09f2b9b81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨136,144,192,224,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 27342 :=
  Segment.checked (readColumns 256 0x8fb81c04e28e381c04c28d381c04a28bb81c04828ab81c046289381c044287381c043285381c041283381c09048100e04e070241203f37eb81c0b85c23d1e3e47bb81c0b85c23d1e3d477b81c0cc662dd6e8e470f15c6e070379b03c36d0ec5cee0700ec9dae0700ec9e4e0700ec9eee0700ec9f8e0700eca00e0700f0a08e0700f0a10e0700f4a18e0700f4a1ee0700f8a24e070100a2ae070104a2ee070108a34e070110a38e070114a3ce07011ca40e070124a44e07012ca48e070134a4ae07013ca4ee070148a50e070150a52e07015ca54e070164a58e070170a58e07017ca58e07018ca58e070198a58e0701a8a56e0701b8a52e0701c4a4ee0701d8a48e0701e8a3ee0701f8a32e07020ca28e07021ca1ee070230a16e070244a0ee070258a08e070268a02e07027c9fee0702949f8e0702a89f4e0702bc9f0e0702d09eae0702e89e4e0703009dee0703189d6e0703349cae07036080000000000000000000000000000001aeba16fad85c8e0702cc9d2e0702c89dce0702c49e4e0702c49eae0702c49f2e0702c89f8e0702cc9fee0702d0a04e0702d4a0ae0702dca0ee0702e4a14e0702f0a18e0702fca1af67b381c0c23873ddeee070318e1ef77bb81c0cb3883e1f0ec76381c0d0488bf1f8e872b81c0d8489bb0628e218ab81c0da28b381c0d628bb81c0d228c381c0ce28cb81c0ca28d381c0c728d381c0c428db81c0c128db81c0be28e381c0ba28e381c0b828e381c0b528e381c0b228e381c0af28e381c0ad28e381c0aa28db81c0a828db81c0a528d381c0a328cb81c0a128cb81c09e28c381c09c28bb81c09a28b381c09828ab81c096289b81c095289381c093288381c092287381c091286b81c08f285b81c08e284b81c08d283b81c08c282b81c08c281381c08b27fb81c08b27eb81c08b27d381c08b27bb81c08b27a381c08b278b81c08b277381c08b275381c08c273b81c08c271b81c08d26fa385b28e16823c58e9015fa445d8e070369709437bb81c0d55925cdfee0703455a9b383381c0cd53a84e18e070320a22e07030ca2ce0703158aa938db81c0c361a98e3ee07030984a4391b81c0c26128ce4ee07028ca56e070290a5ce070290a64e070294a6ae07029ca70e0702a0a76e0702a8a7ae0702aca80e0702b4a84e0702b8a8ae0702c0a8ee0702c8a92e0702d0a96e0702d8a9ae0702e0a9ce0702eca9ee0702fca9ee070308aa0e070314aa0e070320aa0e07032caa0e070338a9ee070348a9ee070354a9ce070364a9ae070374a96e11a4b9868eeb1a2bc4684f719f3f46730619944040000001cce070379badb376381c0db6db65b2d6478381c0d327a381c0d027bb81c0ce27d381c0cb27eb81c0c9280381c0c7281b81c0c4283381c0c2284b81c0c0286381c0be288381c0bc289b81c0ba28bb81c0b728db81c0b5290381c0b2292381c0ae295381c0ab297b81c0a729ab81c0a329d381c09f2a0381c09c2a3381c0982a5b81c0962a8381c0952a9b81c0962abb81c0962ad381c0972aeb81c0972b0381c0982b1b81c0992b3381c09a2b4b81c09b2b5b81c09c2b7381c09e2b8381c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨128,136,192,224,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26736 :=
  Segment.checked (readColumns 256 0x8eb81c04728d381c04528c381c04328ab81c041289381c03f287b81c03e285b81c03c283b81c08e470ece06e0702351a3a37f381c0b75ba351a3947c381c0b65b2311838478b81c0cb65ad96c8c460dd5cee070371b03736c0d85cae0700d89d8e0700d89e2e0700d89ece0700d89f6e0700d89fee0700d8a06e0700dca0ee0700dca14e0700e0a1ce0700e4a20e0700eca26e0700f0a2ce0700f4a30e0700fca34e070100a38e070108a3ce070110a40e070118a42e070120a44e07012ca46e070134a48e07013ca4ae070148a4ce070154a4ce070160a4ce07016ca4ae070178a48e070188a44e070194a40e0701a4a3ae0701b4a34e0701c8a2ee0701d8a26e0701e8a20e0701fca1ae070210a16e070224a10e070234a0ce070248a08e070260a04e070274a00e0702889fce07029c9f8e0702b09f2e0702c89eee0702dc9e8e0702f49e2e07030c9dae07032c9cee0703508000000000000000000000000000001a2b816d2cc5c0b0172b81c0ae275381c0ad277381c0ad278b81c0ad27ab81c0ad27c381c0ae27db81c0af27f381c0b0280b81c0b2282381c0b4283381c0b6284381c0b92853d5eae0702f0e16f57ab81c0c0385bd5eae070310e18f67b381c0c838641a0d0180bd9eceb75b81c0ce686bf1f8eb73381c0d6487bbc620e9188b81c0de289381c0d8289b81c0d428a381c0d128a381c0cd28ab81c0ca28b381c0c728b381c0c428bb81c0c128bb81c0be28bb81c0bb28bb81c0b828bb81c0b628bb81c0b328bb81c0b028b381c0ae28b381c0ac28b381c0a928ab81c0a728a381c0a528a381c0a3289b81c0a1289381c09f288b81c09d288381c09b287381c09a286b81c098285b81c097284b81c096284381c095283381c094282381c093281381c09227fb81c09227eb81c09127d381c09127c381c09127ab81c091279381c092277b81c092276381c092274b81c093272b81c094271381c09426f2545b2971692605929916026c5709e174b81c0db27b381c0d527f381c0d1282b81c0ce286381c0cb288b81c0c828bb81c0c428e381c0c1290381c0be292381c0bb294381c0b9296381c0b7298381c0b5299b81c0b429b381c0b429d381c0b329e381c0b429fb81c0b42a1381c0b52a2381c0b52a3b81c0b72a4b81c0b82a5b81c0b92a6b81c0bb2a7b81c0bd2a8381c0c02a8b81c0c32a9381c0c62a9381c0c92a9381c0cc2a9381c0cf2a9381c0d22a9381c0d62a8b81c0da2a8381c0dd2a7b8469ae61a63ac692f01a3bd8688fc19fc0c6750c198c6040000001c8e0703749dae07036db6d6379381c0d96cb59acd247ab81c0d86c351a8cf47cb81c0cd27e381c0ca27fb81c0c7281b81c0c5283381c0c3284b81c0c0286381c0be288381c0bc289b81c0ba28bb81c0b828db81c0b528fb81c0b3291b81c0b1294381c0ae296b81c0ab299b81c0a929c381c0a629f381c0a32a2381c0a02a4b81c09d2a7b81c09b2aa381c0992ac381c0992adb81c0992afb81c0992b1381c0992b2b81c0992b4381c09a2b5b81c09b2b7381c09c2b8381c09d2b9b81c09e2bab81c0a02bbb81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨136,144,192,224,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26753 :=
  Segment.checked (readColumns 256 0x23ce070124a38e07011ca34e070114a2ee07010ca28e070108a22e070100a1ce0700f8a16e07023d1e3d383b81c08e470f0e04e0702351a3a37eb81c0b75ba351a63318e55eee0702dd6e8d468e51dee07032d96b65b2311838571b81c0de6ba1d0e3746c8dc5cce0700d89d8e0700d89e4e0700d89ece0700d89f6e0700d89fee0700dca06e0700dca0ee0700e0a16e0700e4a1ce0700e8a22e0700eca28e0700f0a2ce0700f8a30e0700fca36e070104a3ae070108a3ce070110a40e070118a42e070124a46e07012ca48e070134a4ae070140a4ce070148a4ee070154a4ee070160a4ee07016ca4ce070178a4ae070188a46e070198a42e0701a8a3ce0701b8a36e0701c8a30e0701d8a28e0701eca22e0701fca1ce070210a16e070224a10e070238a0ce07024ca08e070260a04e070274a00e0702889fce07029c9f6e0702b49f2e0702c89ece0702e09e6e0702f89e0e0703109d8e0703309cce07035c80000000000000000000000000000001a6ba16dad45c0b2173381c0b1275b81c0b0277b81c0b0279381c0b027b381c0b027cb81c0b127e381c0b327fb81c0b4280b81c0b6282381c0b8283381c0bb284381c0be284bd1e8e070304e14f57ab81c0c53853d5eae070328e14f57aba9d4e070341216fb7dbadc8e07036121aee187b9461ee070370a20e07035ca22e07034ca24e070340a26e070330a28e070324a28e070318a2ae07030ca2ae070300a2ce0702f4a2ce0702e8a2ce0702dca2ce0702d4a2ce0702c8a2ce0702c0a2ae0702b4a2ae0702aca28e0702a4a28e070298a26e070290a24e070288a24e070280a22e070278a20e070270a1ee070268a1ae070264a18e070260a14e070258a10e070254a0ee070250a0ae07024ca06e070248a02e0702449fee0702409f8e0702409f4e0702409eee0702409e8e0702409e2e0702409dce0702409d6e0702449d0e0702449cae0702489c09316ea505b095168a5858e9815fa6456e9c176381c0da54a90df0e070350a00e070344a0ee070334a1ae070328a26e07031ca30e07030ca3ae070300a44e0702f4a4ce0702e8a54e0702dca5ce0702d4a62e0702cca6ae0702c8a70e0702c8a76e0702c4a7ce0702c8a82e0702c8a88e0702cca8ce0702d0a92e0702d4a96e0702d8a9ae0702e0a9ee0702e4aa2e0702ecaa4e0702f8aa6e070304aa8e070310aa8e07031caa8e070328aa8e070334aa8e070340aa8e070350aa6e07035caa6e07036caa4e01a838c69ee81a6bb4694f21a43e0688fe1a04186750f1984704000001cee07036c9dce07036db6d5379381c0d227ab81c0cf27cb81c0cc27e381c0ca27fb81c0c7281381c0c5282b81c0c2284381c0c0285b81c0be287381c0bc289381c0ba28ab81c0b828cb81c0b628eb81c0b3290b81c0b1293381c0ae295b81c0ac298381c0a929b381c0a629e381c0a42a1381c0a12a4381c09e2a7381c09c2a9b81c09a2abb81c09a2ad381c09a2af381c09a2b0b81c09a2b2381c09a2b3b81c09b2b5381c09c2b6b81c09c2b7b81c09e2b9381c09f2ba381c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨128,136,224,256,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27445 :=
  Segment.checked (readColumns 256 0x22ee070140a2ae070134a26e07012ca22e070128a1ce070120a18e070118a10e070114a0ae0702492443380b81c09148908df8e070245224137bb81c0b85c2412040478381c0cc662e17090480fd5cce070371b23e36c0f45cae0700f49d8e0700f49e2e0700f09ece0700f09f4e0700f09fee0700f4a06e0700f4a0ee0700f4a14e0700f8a1ce0700fca22e0700fca2ae070100a30e070108a36e07010ca3ce070110a40e070118a44e07011ca4ae070124a4ce07012ca50e070134a54e070140a58e070148a5ae070150a5ee07015ca60e070168a62e070174a64e070180a64e07018ca66e07019ca66e0701a8a68e0701b8a68e0701c8a68e0701d8a6ae0701e8a6b0a85381c07e39ac2a14e07020ce670984b81c088398c72390884381c08c49548626e070244e18e070258a0ee07026ca06e070280a00e0702949f8e0702ac9f2e0702c09eee0702d89e8e0702f09e0e07030c9d8e0703289cee070350a5b1819645065311193c3864b0c19142463f0818e4206310910000000000000000000000000069b145b8bf171381c0bd273b81c0bb275b81c0bb277381c0bb279381c0bb27ab81c0bc27c381c0be27d3b5dae070300df8ee77381c0c237ebb9dce070314dfaee77381c0c837ebb9dce070330df8ee773a9d4e773b81c0d157c3cdc8e07035ce00f41823b060ce0184381c0db284b81c0d7285b81c0d4286381c0d0287381c0cd287b81c0ca288381c0c7288b81c0c4289381c0c1289b81c0be289b81c0bb28a381c0b828a381c0b628a381c0b328ab81c0b028ab81c0ae28a381c0ab28a381c0a928a381c0a628a381c0a4289b81c0a2289b81c0a0289381c09d288b81c09b288381c09a287b81c098286b81c096286381c095285b81c093284b81c092283b81c091283381c08f282381c08e281381c08d280381c08c27f381c08c27db81c08b27cb81c08a27b381c08a279b81c089278381c089276b81c089275381c089273381c08a271381c08a26ea285ac8b16622c5888c174b81c0db5f234deae070359728e37f381c0d15ba40e0ce0703317091386381c0cd66b1188ba5d29d4e93689381c0ba5d29d4e9448bb81c0bb5daa1509f4fa55638e0702ed7696390b81c0bb5da58e4ae070258a52e070258a5ae07025ca60e070260a68e070264a6ee070268a74e070270a7ae070278a80e070280a86e070288a8ce07028ca90e070294a94e07029ca9ae0702a4a9ee0702acaa2e0702b8aa4e0702c4aa8e0702d0aa8e0702dcaaae0702e8aace0702f4aace070304aace070310aace07031caace070328aace070334aaae070344aa8e070350aa6e070360aa4e070370aa2e01a7b9069ae91a5bb8690f41a2bec6830219e42c66b1510006fb745d4e572b81c0db6db591dce773b81c0d96cb491e2e874381c0d86c3411e6e974b81c0d76bb391eceb75b81c0cc37c3b1d8e070328df4ed76b81c0c837eb81c0c627fb81c0c4280b81c0c2282381c0c0283b81c0be284b81c0bd286381c0bb287b81c0ba289b81c0b828bb81c0b728db81c0b528fb81c0b4292b81c0b2295b81c0b0299b81c0ae29d381c0ac2a0b81c0aa2a4381c0a82a6381c0a62a8381c0a52aa381c0a52abb81c0a42adb81c0a42af381c0a42b0b81c0a42b2381c0a42b3b81c0a42b4b81c0a52b6381c0a62b7381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨136,144,224,256,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27577 :=
  Segment.checked (readColumns 256 0x8c381c05328b381c05028a381c04e289381c04c288381c04a287381c049285b81c047283b81c09349914e08e0702492444380381c0924910cdf6e0702e57291489051eae0702e17090481011dee07033198b85c241203f571b81c0de6c0fcdb43e173381c03e276381c03d278b81c03d27b381c03d27db81c03d27fb81c03d281b81c03d283b81c03e285381c03e287381c03f288b81c04028a381c04128c381c04228db81c04328f381c045290381c046291b81c048292b81c04a293b81c04c294b81c04e295381c050296381c052296b81c055297b81c057298381c05a298b81c05d299381c060299b81c063299b81c06729a381c06b29a381c06e29ab81c07229ab81c07629b381c07a29b42e16e0701fce6d0b85b81c08339ac2a14e070220e670984b81c08d397c6e37188c45a2d1188c1e0ee070245e1ae070258a0ee07026ca06e0702849fee0702989f8e0702ac9f2e0702c49ece0702dc9e6e0702f49dee0703109d6e070330a5b1d72b81c0d7397c5065d101964346550a193c1c64b04191c0c6410218ec046350218ac1061b0a10000000000000000000000006ab1c5bcc2171b81c0bf273b81c0be275b81c0be277b81c0be279381c0bf27ab81c0c027c3b1d8e070308df2ec76381c0c437dbb5dae07031cdf6ed76b81c0ca37dbb5dae070338df4ed76badd6e974b99cce0703499c6e0703649fcf21813a8608e0183381c0da283b81c0d6284b81c0d3285b81c0d0286381c0cc286b81c0c9287381c0c6287b81c0c3288381c0c0288b81c0be289381c0bb289381c0b8289b81c0b5289b81c0b3289b81c0b0289b81c0ad289b81c0ab289b81c0a8289b81c0a6289381c0a4289381c0a1288b81c09f288b81c09d288381c09b287b81c099286b81c097286381c096285b81c094284b81c093284381c091283381c090282b81c08f281b81c08e280b81c08d27fb81c08c27e381c08b27d381c08a27c381c08a27ab81c089279381c088278381c088276381c088274b81c088272b81c0892702245b88916a2245948a1612285d8e0703697a8c37c381c0d55ca34e00e0703416e8e383b81c0ca5c240e1ce0703359ab95ca954a91589b81c0b95ca994c9248c381c0ba5d29d4e9d4ea4d63ae0702e974a753a793c94591381c0ba5d250e4ce0702e97494395381c095297381c096299381c09629ab81c09829cb81c09929e381c09b29fb81c09d2a1381c09e2a2b81c0a02a3b81c0a22a5381c0a42a6381c0a62a7381c0a82a8381c0aa2a9381c0ac2aa381c0af2aab81c0b32ab381c0b62abb81c0b92abb81c0bc2ac381c0bf2ac381c0c22ac381c0c52ac381c0c82ac381c0cc2abb81c0cf2abb81c0d22ab381c0d62aab81c0da2a9b81c0dd2a93886a0e61a73b0698f11a4bdc68afe1a0c186790e19a464401cae271381c0da375395cae07036db6d547739dcee070365b2d1478ba1d0e070361b0cf479ba5d2e07035daecd47aba9d4e070359acd168b2d5f0ec76381c0ca37d3b5dae070320df8ee77381c0c637f381c0c4280b81c0c2281b81c0c0282b81c0be284381c0bd285b81c0bb286b81c0ba288b81c0b828a381c0b728c381c0b628e381c0b4290b81c0b3294381c0b1297b81c0af29c381c0ad29fb81c0ab2a3381c0a92a5b81c0a82a7b81c0a72a9b81c0a62ab381c0a52ad381c0a52aeb81c0a52b0381c0a52b1b81c0a52b3381c0a62b4381c0a62b5b81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨128,136,224,256,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26478 :=
  Segment.checked (readColumns 256 0x22ce07012ca2ae070124a26e07011ca22e070114a1ce07010ca16e070104a10e0702412040382b81c08f478f8e02e07023d1e3d37e381c0b75ba391c3c47bb81c0b75ba391c3b478381c0cc662dd6e8d468e95cce070371ae88440e51ae39172381c038275b81c038278381c03827ab81c03727d381c03827f381c038281381c038283381c039284b81c039286b81c03a288381c03b289b81c03c28bb81c03d28cb81c03e28e381c03f28fb81c041290b81c043291b81c045292381c047293381c049293b81c04b294b81c04e295381c050295b81c053296381c055296b81c058296b81c05c296b81c05f296381c063296381c066295381c06a294b81c06e293381c072291381c07728eb81c07b28c381c080289b81c084287b81c089286381c08e284381c093282b81c098281381c09e280381c0a327eb81c0a927d381c0ae27c381c0b427ab81c0bb278b81c0c1276b81c0c9273b81c0d420000000000000000000000000000000000068b0c5b6bd1702ec5cae0702e89d2e0702e49d8e0702e49e0e0702e89e6e0702ec9ece0702f09eeeb75b81c0bf37c3b1d8e070304df2ec76381c0c437c3b1d8e07031cdeceb75b81c0cb374b81c0d0272381c0d7207d3cc5fce5180381c0de281381c0da282381c0d6283381c0d3283b81c0d0284381c0cd284b81c0ca285381c0c7285b81c0c4286381c0c1286b81c0bf286b81c0bc286b81c0b9287381c0b7287381c0b4287381c0b2287381c0af287381c0ad286b81c0ab286b81c0a8286381c0a6286381c0a4285b81c0a2285b81c0a0284b81c09e284381c09c283b81c09b283381c099282381c098281b81c097280b81c096280381c09427f381c09327e381c09227d381c09227c381c09127b381c090279b81c090278b81c08f277381c08f275b81c08f274381c08f272b81c0902702405b89116ba4459c92162a4c57c93174b81c0db5ba54dece070355609837fb81c0d154a74e0ee070334a1ce070324a26e070310a32e0702f4a3ce07031188a7391b81c0c261290e4ee070288a56e070280a5ee070280a66e070280a6ee070280a74e070284a7ce070288a82e070290a88e070294a8ce070298a92e0702a0a98e0702a4a9ce0702acaa0e0702b4aa4e0702bcaa8e0702c4aace0702ccaaee0702dcab0e0702e8ab2e0702f4ab4e070300ab4e07030cab4e070318ab4e070324ab4e070330ab4e070340ab2e07034cab2e07035cab0e070368aaee070378aaae21aa39c6a4ec1a7bc469af71a53f868d051a0c3467716100071b81c0dd275b95cae070369b4d4477b9dcee070365b2d14793a5d2e07035daece47aba9d4e070359accc47c3b1d8e070355aaca47dbb5dae070351a8ce673215faee77381c0c6380381c0c4281381c0c2282381c0c0283b81c0be284b81c0bc286381c0ba287b81c0b8289381c0b728ab81c0b528cb81c0b428eb81c0b3290b81c0b2293381c0b1296b81c0af29ab81c0ae29eb81c0ac2a2381c0aa2a5b81c0a92a8381c0a82aa381c0a72ac381c0a62adb81c0a62afb81c0a62b1381c0a52b2b81c0a52b4381c0a52b5b81c0a62b7381c0a62b8381c0a72b9b81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨136,144,224,256,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26483 :=
  Segment.checked (readColumns 256 0x8bb81c04e28ab81c04c28a381c04a289381c048288381c046286b81c044285b81c09148908e0ee0702452241382381c090480fce00e07023d1e3e37db81c0b85c23d1e3d47b381c0cc662dd6e8e470f15dee070359accc662dd6e8e470ed9c6e070379ac88440e91b239172b81c039275b81c038278b81c03827ab81c03827d381c03827f381c038281381c039283381c039284b81c03a286b81c03a288381c03b289b81c03c28b381c03d28cb81c03f28e381c04028fb81c042290b81c043291b81c045292b81c047293381c049294381c04c294b81c04e295381c050296381c053296b81c056296b81c059296b81c05c296b81c05f296b81c063296381c067296381c06b295381c06f294381c073292381c07728f381c07b28cb81c08028a381c085288381c08a286381c08f284381c094282b81c099281381c09e27fb81c0a427eb81c0a927d381c0af27bb81c0b527a381c0bc278381c0c3276381c0cb273381c0d7200000000000000000000000000000000000069b145b8c0171381c0be273381c0bc275381c0bc276b81c0bd278381c0bd279b81c0bf27aba9d4e070304deceb75b81c0c337bbadd6e070318deceb75b81c0c9379ba5d2e070334dcee0703489c6e07036481eef217e38c5fee070374a02e070364a04e070354a08e070348a0ae07033ca0ee070330a10e070324a12e070318a14e07030ca14e070304a16e0702f8a16e0702eca18e0702e4a18e0702d8a18e0702d0a18e0702c4a18e0702bca18e0702b0a18e0702a8a16e0702a0a16e070298a16e07028ca14e070284a12e07027ca10e070278a0ee070270a0ce070268a0ae070264a06e070260a04e070258a00e0702549fee0702509fae07024c9f6e0702489f2e0702449eee0702409e8e0702409e4e07023c9e0e07023c9dae0702389d4e0702389cee0702389c8e07023c9c08f16da3c5aa901662445869115e2485dae0703656a9437c381c0d457a5ce02e070341529b384b81c0cc287b81c0c828ab81c0c228d381c0c8642f178b0490381c0c361a94e48e07030582a1394b81c0c060280e5ae07027ca62e070278a6ae070278a70e07027ca78e070280a7ee070284a84e070288a8ae070290a90e070294a96e070298a9ae0702a0aa0e0702a8aa4e0702acaa8e0702b4aace0702bcab0e0702c8ab2e0702d4ab4e0702e0ab6e0702ecab6e0702f8ab8e070304ab8e070310ab8e070320ab8e07032cab8e070338ab8e070344ab6e070354ab4e070360ab2e070370ab0e01ab3946aae91a9bbc6a0f41a73e8695011a34206831019d468401cae0703689d6e572b81c0da6d34d1dee773b81c0d86c3411e4e974b81c0d76bb351eaea75381c0d66b32d1f0ec76381c0d56ab251f4ed76b81c0d46a3399cc757ebb9dce070318dfeef77b81c0c4380b81c0c2282381c0c0283381c0be284381c0bc285b81c0ba287381c0b8288381c0b7289b81c0b528bb81c0b428d381c0b328f381c0b2291b81c0b1294b81c0b0298b81c0ae29cb81c0ad2a1381c0ab2a4b81c0aa2a7381c0a92a9381c0a82ab381c0a82ad381c0a72af381c0a72b0b81c0a62b2381c0a62b3b81c0a62b5381c0a72b6b81c0a72b7b81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨128,136,192,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26325 :=
  Segment.checked (readColumns 256 0x238e070108a34e070100a30e0700f8a2ae0700f0a24e0700eca1ee0700e4a16e0702311838384381c08b458d8e06e07022d163537f381c0b55aa29143447c381c0b55aa291433478b81c0cb65ad56a8a450cd5cee070371ac84420c91ae31172381c031275b81c031278381c03127ab81c03127d381c03127f381c032281381c032283381c033285381c034286b81c035287b81c036289381c03728a381c03928bb81c03a28cb81c03c28d381c03e28e381c04028eb81c04228fb81c044290381c046290381c048290b81c04b290b81c04e290b81c050290b81c053290b81c05728fb81c05a28eb81c05e28db81c06228cb81c06528bb81c06a28a381c06e289381c072288381c077287381c07c286381c080285381c085284381c08a283381c090282b81c095281b81c09a280b81c09f27fb81c0a527eb81c0aa27db81c0b027c381c0b527ab81c0bb279381c0c22773a9d4e773b81c0c9474381c0d32000000000000000000000000000000662e45acb216eabc5c4e0702b49cee0702b09d6e0702ac9dee0702ac9e4e0702b09ece0702b49f0e0702b89f6e0702bc9fce0702c4a02e0702cca06e0702d4a0af279381c0b83833cde6e0702ece0ef379b81c0bf383bcde6e07030ce0ef379b81c0c8382bc9e4e974b81c0ce4833edf6f072b81c0d54843cc614ec185b80618e07036ca1ae070358a1ae07034ca1ce070340a1ee070330a20e070324a20e070318a20e07030ca22e070304a22e0702f8a22e0702eca22e0702e4a22e0702d8a20e0702d0a20e0702c8a20e0702bca1ee0702b4a1ce0702aca1ce0702a4a1ae07029ca18e070294a16e07028ca14e070284a12e070280a10e070278a0ce070274a0ae070270a06e07026ca02e0702689fee0702649fce0702609f6e07025c9f2e07025c9ece07025c9e8e07025c9e2e07025c9dce0702609d6e0702609d0e0702649cae0702649c4e0702689be9b16da745ac9e167a8058ea315daa0401d4e07036c9ece0703549fee070344a0ee070338a1ae07032ca26e070320a32e070318a3ce070310a44e070308a4ee070300a56e0702f8a5ee0702f4a66e0702eca6ce0702e8a74e0702e8a7ae0702e4a80e0702e4a86e0702e4a8ae0702e8a90e0702e8a94e0702eca9ae0702f0a9ee0702f4aa2e0702f8aa6e070300aa8e070308aaae070314aace070320aace07032caaee070338aaee070344aace070350aace070360aace07036caaae01aa38c6a4e81a8bb469ef21a63dc692fd1a34106830c19d45840000001c8e0703749dce07036db6d5379b81c0d96cb44deee07035daed369b391f6e07032c9fce070351a8ce6732d96c8580b81c0c6282b81c0c3284381c0c1285b81c0be287381c0bc289381c0ba28ab81c0b828cb81c0b528eb81c0b3290b81c0b1292b81c0af295381c0ad297b81c0ab29a381c0a929d381c0a72a0381c0a52a3381c0a22a6381c0a02a9381c09e2abb81c09d2adb81c09c2afb81c09c2b1381c09b2b3381c09b2b4b81c09c2b6381c09c2b7b81c09d2b9381c09d2ba381c09e2bbb81c09f2bcb81c0a12be381c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨136,144,192,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 26348 :=
  Segment.checked (readColumns 256 0x23ae070114a36e07010ca32e070104a2ee0700fca28e0700f4a22e0700eca1ce0702351a3a385b81c08c460e0e0ee0702311837381381c08b458d8dfae0702d96c8b458d51eee07032d96b55aa291434578381c0d66b32d96b55aa291433671b81c0de6a8ccdb032172b81c032275b81c032278b81c03227b381c03227d381c03227f381c032281381c033283381c033285381c034286b81c035288381c036289381c03828ab81c03928bb81c03a28cb81c03c28db81c03e28e381c04028f381c04228fb81c044290381c046290b81c049291381c04b291381c04e291381c051291381c054290b81c057290381c05a28f381c05e28e381c06228d381c06628bb81c06a28ab81c06e289b81c072288381c077287381c07c286381c081285381c085284381c08b283381c090282b81c095281b81c09a280b81c0a027fb81c0a527eb81c0ab27d381c0b027bb81c0b627abc9e4ef77ba9d4e0702f15e2e07030c9dae07032c9cce070358800000000000000000000000000000019cbb16c2d45bcb2172381c0b0274381c0af276381c0ae278381c0af279b81c0af27b381c0b027cb81c0b127e381c0b327fb81c0b5280b81c0b7281bc5e2e0702e8e0af279381c0bd382bc9e4e070304e0cf379b81c0c5382bc9e4e070328e08f2793a5d2e07033d20afa7d3bdc8e07035d20ef1184ba4614e070378a14e070364a16e070354a18e070348a1ae070338a1ce07032ca1ce070320a1ee070314a1ee07030ca20e070300a20e0702f4a20e0702e8a20e0702e0a1ee0702d8a1ee0702cca1ee0702c4a1ce0702bca1ce0702b0a1ae0702a8a1ae0702a0a18e070298a16e070290a14e070288a12e070284a10e07027ca0ee070278a0ae070270a06e07026ca04e070268a00e0702649fce0702609fae07025c9f6e0702589f0e0702589ece0702589e6e0702589e2e0702589dce0702589d6e07025c9d0e07025c9cae0702609c4e0702649bc9a16d26c5aa9d16727858aa115d294401dae0703649f2e070350a02e070340a12e070334a1ee070328a2ae070320a34e070314a3ee07030ca48e070304a50e0702fca5ae0702f4a60e0702eca68e0702e8a70e0702e4a76e0702e0a7ce0702e0a84e0702e0a88e0702e0a8ee0702e0a94e0702e0a98e0702e4a9ee0702e8aa2e0702ecaa6e0702f0aaae0702f8aace070300aaee07030cab0e070318ab0e070324ab2e070330ab2e07033cab2e070348ab0e070358ab0e070364aaee070374aace11aab946a8ea1a93b86a0f41a6be4694ff1a34186830f19d4644000001cee070375bada377b81c0da6d350de6e070361b0d037bb81c0d76bb49a4cd47db81c0cb27f381c0c8280b81c0c6282381c0c3283b81c0c1285381c0be286b81c0bc288381c0ba28a381c0b728bb81c0b528db81c0b328fb81c0b2291b81c0af294381c0ad296381c0ab299381c0a929c381c0a729f381c0a52a2b81c0a32a5b81c0a12a8381c09f2ab381c09d2ad381c09d2af381c09c2b0b81c09c2b2b81c09c2b4381c09c2b5b81c09d2b7381c09d2b8b81c09e2b9b81c09f2bb381c0a02bcb81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨128,136,192,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27169 :=
  Segment.checked (readColumns 256 0x8f381c03d28e381c03b28cb81c03928b381c037289b81c036288381c08a450d0e1ae0702291433384b81c089448c8e08e070221103037fb81c0b45a221105c2e0bd5f2e0702d16888440bd1e4e07032994b45a21d0e2e573b81c0dc6b209042d46b8b45c8e0700b09d6e0700b09e0e0700b09eae0700b09f4e0700b49fce0700b4a04e0700b4a0ce0700b8a12e0700bca18e0700c0a1ee0700c4a24e0700cca28e0700d0a2ee0700d8a32e0700dca34e0700e4a38e0700eca3ae0700f4a3ee0700fca3ee070104a40e070110a42e070118a42e070124a42e070130a42e07013ca42e070148a3ee070154a3ce070164a38e070174a34e070180a30e070194a2ce0701a4a28e0701b4a26e0701c8a22e0701d8a20e0701eca1ce070200a1ae070214a16e070228a12e07023ca0ee070250a0ae070268a06e07027ca00e0702949fcfa7d3d9ecef77b81c0ab57dbddeef47a3b5dae0702c55f0f2793b1d8e0702dd1eaef77ba9d4e0702f91e2e874381c0c6374b99cce472381c0d14000000000000000000000000000000662d05aaaf16e2b05c0aa173381c0a9275381c0a9277381c0a9278b81c0aa27a381c0ab27bb81c0ac27d381c0ad27eb81c0af27fb81c0b1281381c0b4281bc5e2e0702dce08f279381c0ba382bc9e4e0702f8e0af279381c0c23823c9e4e07031ce04f178ba1d0e070335204f572b81c0d53833d0610ed184b88614e070370a14e070360a16e070350a18e070344a18e070338a1ae07032ca1ae070320a1ae070314a1ce070308a1ce070300a1ce0702f4a1ae0702eca1ae0702e0a1ae0702d8a1ae0702cca18e0702c4a18e0702bca16e0702b4a14e0702aca12e0702a4a12e07029ca10e070294a0ee07028ca0ae070288a08e070280a06e07027ca02e0702789fee0702749fce0702709f8e07026c9f4e0702689f0e0702649eae0702649e6e0702649e0e0702649dae0702649d6e0702649d0e0702689cae0702689c4e07026c9bc9c16da745ae9e16927c598a1162a8c576a710075b81c0da27cb81c0d4281381c0cf285381c0cc288381c0c928b381c0c628e381c0c4290b81c0c2293381c0c1295381c0bf297381c0be299b81c0bd29b381c0bc29d381c0bb29eb81c0bb2a0b81c0bb2a2381c0bb2a3b81c0bb2a4b81c0bb2a6381c0bc2a7381c0bc2a8b81c0bd2a9b81c0be2aab81c0bf2abb81c0c12ac381c0c32acb81c0c62ad381c0c92adb81c0cc2adb81c0cf2adb81c0d22adb81c0d52adb81c0d82ad381c0dc2ad3806b2e41ac3a06aced1aabc46a6f61a83ec69b011a542068b0f19fc60667261000049a285cae0703749e0e070369b4d337b381c0d76bb38df6e070359accb37fb81c0d46a3399cc8481381c0d369b3198c5483381c0d168b2994c2485381c0c0286b81c0bd288b81c0ba28a381c0b728c381c0b528e381c0b2290381c0af292381c0ac294b81c0aa297381c0a7299b81c0a529c381c0a329f381c0a12a2381c09f2a5381c09c2a8381c09a2aab81c0982ad381c0962af381c0952b1381c0952b3381c0962b4b81c0962b6381c0972b7b81c0982b9381c0982bab81c0992bbb81c09a2bd381c09c2be381c09d2bfb81c09f2c0b81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨128,136,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 26990 :=
  Segment.checked (readColumns 256 0x23ae0700eca36e0700e4a32e0700dca2ce0700d4a26e0700d0a20e0702251232386b81c089448c4e12e070221102f382381c087438b8dfee0702d16887438b51f2e07032994b359a190c2c579381c0ca652cd6686430b15cee070371aa80400ad1ac2a171b81c02a275381c02a278381c02a27ab81c02a27cb81c02a27f381c02b281381c02b283381c02c284b81c02d286381c02e287b81c02f288b81c03028a381c03228b381c03328c381c03528cb81c03728db81c03928e381c03b28eb81c03d28f381c03f28fb81c04228fb81c04428fb81c04728fb81c04a28fb81c04d28f381c05028eb81c05328db81c05728d381c05b28c381c05f28bb81c06328ab81c06728a381c06b289381c070288b81c074288381c079287381c07e286b81c083285b81c088285381c08e284381c093282b81c099281b81c09e280b81c0a427fbedf6f77bbbddee0702a95f8f57abb9dce0702c11f2f2793b1d8e0702d91ecf0783add6e0702f51e2e874381c0c5375395cae070344c00000000000000000000000000000194b5169abc5b4ac1702a85cae0702a49d2e0702a49dae0702a49e0e0702a49e6e0702a89ece0702ac9f2e0702b49f8e0702bc9fce0702c4a02e0702cca04f178b81c0b6381bc5e2e0702e4e06f178b81c0bd381bc5e2e070308e02f078381c0c737f3bddee773b81c0cd472b81c0d42813dc60aef182b9060ce070374a0ee070364a10e070354a12e070348a12e07033ca14e070330a14e070324a14e07031ca14e070310a14e070304a14e0702fca14e0702f0a14e0702e8a12e0702e0a12e0702d8a12e0702cca10e0702c4a0ee0702bca0ee0702b4a0ce0702aca0ae0702a4a08e0702a0a06e070298a04e070290a00e07028c9fee0702889fae0702849f8e0702809f4e07027c9f0e0702789ece0702749e8e0702709e4e0702709dee0702709d8e0702709d4e0702709cee0702749c8e0702749c09e16ea7c5b4a016b2845a2a316629458aa815d2b84001d6e0703689f2e07034ca06e07033ca14e070330a22e070324a2ee070318a3ae070310a44e07030ca4ee070304a56e070300a60e0702fca68e0702f8a70e0702f4a76e0702f4a7ee0702f4a84e0702f0a8ae0702f0a90e0702f4a96e0702f4a9ce0702f4aa0e0702f8aa4e0702fcaaae070300aaee070304ab2e070308ab4e070310ab6e07031cab8e070328abae070334abae07033cabae07034cabae070358abae070364ab8e070374ab8e11adb946b4e91acbb46aef21aabdc6a6fc1a8408699081a443c6871719cc8c401268a14a22052886172b81c0de6f370de2e070365b2d237bb81c0d76bb38df6e070355aaca380381c0d46a3399cc7481b81c0d26932d96c4483b81c0c2285b81c0bf287381c0bc289381c0b928ab81c0b728cb81c0b428eb81c0b1290b81c0ae292b81c0ac295381c0a9297b81c0a629a381c0a429d381c0a229fb81c0a12a2b81c09f2a5b81c09d2a8b81c09b2ab381c0992adb81c0982b0381c0972b2381c0972b3b81c0972b5b81c0972b7381c0982b8b81c0992ba381c0992bbb81c09a2bcb81c09b2be381c09c2bf381c09e2c0b81c09f2c1b81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨136,144,192,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27189 :=
  Segment.checked (readColumns 256 0x23ee070100a3ae0700f8a36e0700f0a30e0700e8a2ce0700e0a26e0700d8a20e07022d1635386381c08a450cce10e0702251232381b81c0b55aa25123147f381c0b45a221103047c381c0ca652d16888440bd5e0e070355aaca652d16887438b99c8e070379a881408b91b02d172b81c02d275b81c02d278381c02d27ab81c02d27d381c02d27f381c02e281381c02e283381c02f285381c02f286b81c030288381c032289381c03328ab81c03428bb81c03628cb81c03828db81c03928e381c03b28f381c03d28fb81c03f290381c042290b81c044290b81c047291381c049291381c04c291381c04f290b81c052290381c05628fb81c05928eb81c05d28db81c06128cb81c06528bb81c06928ab81c06d289b81c072288b81c076287b81c07b287381c080286381c085285b81c08a284b81c090283b81c095282381c09a281381c0a0280381c0a527eb81c0ab27d381c0b127c3c9e4ec76381c0b847a3bddeea75381c0bf477badd6e773b81c0c8473b95cae371b81c0d540000000000000000000000000000000672dc5aeb216eabc5c4e0702b89cee0702b49d6e0702b09dee0702b49e4e0702b49eae0702b89f0e0702c09f6e0702c49fae0702cca00e0702d8a04f178b81c0b9381bc5e2e0702f0e08f279381c0c03823c9e4e070310e06f178b81c0c9380bc1e0e874381c0cf480bd1c8e07035ce0af2183ba860ee0184381c0da284b81c0d6285381c0d3285381c0d0285b81c0cd286381c0ca286381c0c7286381c0c4286381c0c1286381c0bf286381c0bc286381c0ba286381c0b7286381c0b5285b81c0b3285b81c0b0285381c0ae285381c0ac284b81c0aa284381c0a8284381c0a6283b81c0a4283381c0a2282381c0a1281b81c09f281381c09e280381c09d27f381c09c27eb81c09b27db81c09a27cb81c09927bb81c09827ab81c097279381c097278381c097276b81c097275381c098273b81c098272381c0982702645bc9a16d26c5ac9c168a745969f162284576a410077b81c0d827db81c0d3282381c0ce285b81c0cb289381c0c828c381c0c628f381c0c3291b81c0c1293b81c0c0296381c0be298381c0bd29a381c0bc29c381c0bb29e381c0ba29fb81c0ba2a1381c0b92a2b81c0b92a4381c0b92a5b81c0ba2a7381c0ba2a8381c0bb2a9b81c0bc2aab81c0bd2abb81c0be2acb81c0bf2ad381c0c12adb81c0c42ae381c0c72aeb81c0ca2aeb81c0cd2aeb81c0d02aeb81c0d32aeb81c0d62aeb81c0da2ae381c0dd2adb846b4e51acba86b0ee1ab3cc6a8f81a8bf469d031a5c2868d111a04686652b1000074381c0dd6eb64de2e070365b2d237b381c0d76bb38df6e070355aaca37fb81c0d46a3399cc8481381c0d369b3198c5483381c0d168b2994c2484b81c0c0286381c0bd288381c0ba289b81c0b728bb81c0b528d381c0b228f381c0af291381c0ad293b81c0aa295b81c0a7298b81c0a529b381c0a329e381c0a12a1381c09f2a4b81c09d2a7381c09b2aa381c0982acb81c0972af381c0962b0b81c0962b2b81c0972b4381c0972b5b81c0982b7381c0982b8b81c0992ba381c09a2bbb81c09b2bcb81c09c2be381c09e2bf381c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨136,144,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 26998 :=
  Segment.checked (readColumns 256 0x8fb81c03e28eb81c03c28db81c03a28c381c03828b381c036289b81c08a450d0e1ee0702291433386381c089448c4e10e0702211030381b81c0b45a221102f47f381c0b45a21d0e2e47c381c0ca652d16887438b55e0e070355aaca652cd6686430b19c8e070379a62c36c0ac5c8e0700ac9d6e0700ac9e0e0700ac9eae0700ac9f2e0700ac9fce0700aca04e0700b0a0ce0700b0a12e0700b4a18e0700b8a1ee0700bca24e0700c4a28e0700c8a2ce0700d0a30e0700d4a34e0700dca36e0700e4a3ae0700eca3ce0700f4a3ee070100a3ee070108a40e070114a40e07011ca40e070128a40e070134a3ee070140a3ae070150a38e07015ca34e07016ca32e07017ca2ee07018ca2ae07019ca28e0701b0a24e0701c0a22e0701d4a1ee0701e8a1ce0701fca1ae070210a16e070224a12e070238a0ee07024ca0ae070264a06e07027ca00e0702909fcfa7d3d9ecef77b81c0aa57dbd1e8ed76b81c0b047c3c9e4ec76381c0b747abbddeea75381c0be4783a1d0e07031cdcee0703508000000000000000000000000000000196b816aac85b8af1702b45cce0702b09d4e0702b09dce0702b09e2e0702b49e8e0702b89eee0702bc9f4e0702c49f8e0702cc9fee0702d4a02f078381c0b8380bc1e0e0702ece04f178b81c0bf380bc1e0e07030ce00f078381c0c837ebb9dcea7539dcee0703395c8e07035ca02f4181bb0608e1182b81c0db283381c0d8283b81c0d4283b81c0d1284381c0ce284381c0cb284b81c0c8284b81c0c6284b81c0c3284b81c0c0284b81c0be284b81c0bb284b81c0b9284381c0b7284381c0b5283b81c0b2283b81c0b0283381c0ae283381c0ac282b81c0aa282381c0a8281b81c0a7281381c0a5280b81c0a327fb81c0a227f381c0a127e381c0a027db81c09f27cb81c09d27bb81c09d27ab81c09c279b81c09b278b81c09a277b81c09a276381c09b274b81c09b273381c09b271b81c09c2702705ba9d16ca785aa9f168a84596a3162298574ab100077b81c0d827db81c0d2282b81c0ce286381c0cb289b81c0c828cb81c0c628fb81c0c4292381c0c2294b81c0c0296b81c0bf298b81c0be29ab81c0bd29cb81c0bc29eb81c0bc2a0b81c0bb2a2381c0bb2a3b81c0bb2a5381c0bb2a6b81c0bc2a7b81c0bc2a9381c0bd2aa381c0bd2abb81c0be2acb81c0bf2ad381c0c02ae381c0c22aeb81c0c52af381c0c82afb81c0cb2afb81c0ce2afb81c0d12afb81c0d42afb81c0d72afb81c0db2af381c0de2af3886bae61ae3a86b4ef1ac3d06acf91aa3f86a3041a6c28693111a1c68673261000074b81c0dd6eb64de4e070365b2d137bb81c0d76bb34df8e070355aaca37fb81c0d46a3399cc7481b81c0d26932d96c4483b81c0d168b2592c1485381c0bf286b81c0bc288b81c0b928a381c0b628c381c0b428db81c0b128fb81c0ae291b81c0ac294381c0a9296b81c0a7299381c0a429c381c0a229eb81c0a12a2381c09f2a5381c09d2a8381c09b2aab81c0992adb81c0982afb81c0972b1b81c0972b3b81c0982b5381c0982b6b81c0982b8381c0992b9b81c09a2bb381c09b2bcb81c09c2bdb81c09d2bf381c09e2c0381c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨128,136,224,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27278 :=
  Segment.checked (readColumns 256 0x230e070114a2ce07010ca28e070104a24e070100a1ee0700f8a1ae0702391c3c384b81c08e470ece0ce0702351a39381381c08c460e0dfae0702d96c8c460dd1f0e0702d96c8b458d91e2e07032d96b65b22d1635573b81c0dc6ba190c3446b8d05c8e0700cc9d6e0700cc9e0e0700cc9eae0700cc9f2e0700cc9fce0700cca04e0700cca0ce0700d0a12e0700d0a1ae0700d4a20e0700d8a26e0700dca2ee0700e0a34e0700e4a38e0700eca3ee0700f0a42e0700f8a46e070100a4ae070108a4ce070110a50e07011ca52e070124a54e07012ca58e070138a5ae070144a5ae070150a5ce07015ca5ae070168a5ae070178a58e070188a56e070194a52e0701a4a4ee0701b4a46e0701c8a3ee0701d8a34e0701eca2ce0701fca24e070210a1ee070224a18e070238a12e07024ca0ce070264a08e070278a02e0702909fce0702a89f4e0702c09eee0702d89e6e0702f89deeb75b9dcee0703191d0e070348800000000000000000000000000000000001a4bf16d2e85c0b8172381c0b7274381c0b7276381c0b7277b81c0b8279381c0b927ab81c0bb27b3add6e0702f4deeeb75b81c0bf37bbadd6e070308deae0703189dce0703289d0e07033c9c8e070358801f6e817f380600e07036ca02e070360a06e070350a08e070344a0ae070338a0ce07032ca0ee070324a10e070318a12e07030ca12e070300a12e0702f8a14e0702eca14e0702e4a14e0702d8a14e0702d0a14e0702c4a14e0702bca14e0702b0a12e0702a8a12e0702a0a10e070298a10e070290a0ee070288a0ce070280a0ae070278a08e070274a04e07026ca02e070268a00e0702609fce07025c9f8e0702589f6e0702549f2e0702509eee07024c9eae0702489e4e0702449e0e0702449dce0702409d6e0702409d0e0702409cae0702409c4e0702409bc9116ca445a892166a4858a9315f2505d6e07036d6e9637c381c0d458264e04e07033d529e385381c0cb288381c0c728b381c0c328e381c0be290b81c0b5293381c0ad295b81c0a9297b81c0a6299b81c0a529bb81c0a429d381c0a429f381c0a52a0b81c0a62a2381c0a72a3b81c0a82a5381c0a92a6b81c0aa2a7b81c0ab2a9381c0ad2aa381c0ae2ab381c0b02ac381c0b22ad381c0b52adb81c0b82ae381c0bb2aeb81c0be2af381c0c12af381c0c42af381c0c72afb81c0ca2af381c0cd2af381c0d12af381c0d42aeb81c0d82aeb81c0db2ae3806b4e41acba06aeed1aabc46a6f61a8bf069d021a542068d0f1a045c66f231071b81c0dc276b99cce070365b2d24793a5d2e07035daece47b3add6e070359accb47cbb1d8e070351a8c847e3b9dce07034da6c647fbbddee070349a4c44813c5e2e070345a2ca6530960ae070300a10e0702f8a14e0703399cc562b0180bb586b81c0b9288381c0b7289b81c0b528b381c0b228d381c0b028f381c0ae291381c0ac293b81c0ab296381c0aa299b81c0a929d381c0a72a1381c0a62a4b81c0a52a7b81c0a32aa381c0a22ac381c0a22ae381c0a22afb81c0a22b1b81c0a22b3381c0a22b4b81c0a22b6381c0a22b7381c0a32b8b81c0a32ba381c0a42bb381c0a52bc381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨128,136,224,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26991 :=
  Segment.checked (readColumns 256 0x230e07010ca2ce070104a28e0700fca24e0700f4a1ee0700eca1ae0702351a3a384b81c08c460e0e0ce0702311837381381c08b458d8dfae0702d96c8b458d51f0e0702d56a8a450d11e2e07032d96b55aa291433573b81c0dc6b211083246b8c45c6e0700c49d4e0700c49dee0700c09e8e0700c09f2e0700c09fae0700c4a02e0700c4a0ae0700c4a12e0700c8a18e0700cca20e0700d0a26e0700d4a2ce0700d8a32e0700dca38e0700e4a3ce0700e8a40e0700f0a44e0700f8a46e070100a4ae070108a4ce070110a50e07011ca52e070124a54e070130a54e07013ca56e070148a56e070154a54e070160a52e070170a50e070180a4ce070190a46e0701a0a40e0701b0a3ae0701c0a34e0701d0a2ee0701e4a28e0701f8a22e07020ca1ce070220a18e070234a12e070248a0ee070260a08e070274a02e07028c9fce0702a49f6e0702bc9f0f57abc9e4ec76381c0b657a3c5e2ef77ba9d4e0702f55dee0703149d2e673391c8e070345000000000000000000000000000000000001a4be16d2e45beb7172381c0b6274381c0b6275b81c0b6277381c0b7278b81c0b827a381c0ba27aba9d4e0702f0deaea75381c0bf37a381c0c2279381c0c6276381c0ca274381c0cf272381c0d620007cb885f8e0703749fce0703649fee070358a02e07034ca04e070340a06e070334a08e070328a08e070320a0ae070314a0ae070308a0ce070300a0ce0702f4a0ce0702eca0ce0702e0a0ce0702d8a0ce0702cca0ce0702c4a0ce0702bca0ce0702b4a0ae0702a8a0ae0702a0a08e070298a06e070290a04e07028ca02e070284a00e07027c9fee0702789fce0702709f8e07026c9f6e0702689f2e0702649eee0702609eae07025c9e6e0702589e2e0702549dee0702549dae0702509d6e07024c9d0e07024c9cae07024c9c4e0702509bc9416d2505ac9516825859297160a5c57499175b81c0da59270df2e070350a04e07033ca14e07032ca22e070320a2ee070310a3ae070300a44e0702f0a4ee0702e0a58e0702cca60e0702bca68e0702b0a70e0702aca78e0702a8a7ee0702a8a86e0702a8a8ce0702a8a92e0702aca98e0702aca9ce0702b0aa2e0702b4aa6e0702bcaace0702c0ab0e0702c8ab4e0702d0ab8e0702d8abae0702e4abce0702f0abee0702fcac0e070308ac0e070314ac0e070320ac2e07032cac2e070338ac0e070348ac0e070354abee070364abee070374abce11ae3946b6e91acbb86b0f31aabe06a6fd1a840c699091a44406871819d48c41c8e271381c0dc37739dcee070365b2d2479ba5d2e07035daecd47bbadd6e070355aaca47d3b5dae070351a8c747ebb9dce07034da6c54803c1e0e070349a4c3481bc5e2e070345a2c964b0560ce07033d9ec763af9212e0703399cc562af1218e0703359ac4622fd7eba587b81c0b8288b81c0b628a381c0b328c381c0b128db81c0af28fb81c0ad291b81c0ab294381c0a9296b81c0a829a381c0a829e381c0a72a1b81c0a62a5381c0a42a8381c0a32ab381c0a22ad381c0a22af381c0a22b0b81c0a22b2b81c0a22b4381c0a22b5b81c0a22b7381c0a32b8381c0a32b9b81c0a42bb381c0a52bc381c0a62bdb81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨136,144,224,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27287 :=
  Segment.checked (readColumns 256 0x8cb81c04928bb81c04628ab81c044289b81c042288b81c040287b81c03f286381c08f478f4e12e0702391c3b382b81c08d468e8e02e0702351a3937e381c0b65b231183847b381c0cb65ad96c8c460dd5dee070359accb65ad96c8b458d99c6e070379aa85428d51b034172b81c034275b81c034278381c03327ab81c03327cb81c03327f381c034281381c034282b81c034284b81c035286b81c036288381c037289b81c03828b381c03928cb81c03a28e381c03b28fb81c03d290b81c03f291b81c041292b81c043293b81c045294381c047294b81c049295b81c04c296381c04e296b81c051297381c054297381c057297381c05b297381c05e296b81c062296381c066295b81c06a294381c06e292b81c072290381c07728db81c07b28b381c080289b81c085287b81c08a286381c08f284b81c094283381c099281b81c09f280381c0a527eb81c0ab27d381c0b127b381c0b8279381c0bf2773a9d4e773b81c0c8473381c0d52092c706431b10000000000000000000000000000000006a3045b8bd1702ec5cae0702e89d2e0702e89d8e0702ec9dee0702f09e4e0702f49e8ea75381c0bf37aba9d4e070304deaea75381c0c4379b81c0c8276381c0cc273b81c0d1271b81c0d82007cb945f8e0703789fce070368a00e07035ca02e070350a04e070344a08e070338a0ae07032ca0ae070320a0ce070314a0ee070308a0ee070300a10e0702f4a10e0702eca10e0702e0a12e0702d4a12e0702cca12e0702c4a10e0702b8a10e0702b0a10e0702a8a10e07029ca0ee070294a0ce07028ca0ce070284a0ae07027ca08e070278a04e070270a02e07026ca00e0702649fce0702609fae0702589f6e0702549f4e0702509f0e07024c9ece0702489e8e0702449e2e0702449dee0702409dae0702409d4e07023c9cee07023c9c8e07023c9c08f16ea405b0901692405969116224857a93177381c0d95b254df6e07034d5e97382381c0ce54a70e16e070328a24e070318a30e070308a3ce0702f0a46e0702c8a50e0702a8a58e070298a60e070290a68e07028ca70e07028ca78e07028ca7ee07028ca86e070290a8ce070294a92e070298a98e07029ca9ce0702a4aa2e0702a8aa6e0702acaace0702b4ab0e0702bcab4e0702c4ab8e0702d0abae0702dcabce0702e8abee0702f4abee070300ac0e07030cac0e070318ac2e070324ac2e070330ac0e07033cac0e070348ac0e070358abee070368abce070374abae11ae3986b4ea1ac3bc6acf41aa3e46a2fe1a74106970b1a34486811a19ac9c5cce371b81c0d837739dcee070365b2d14793a5d2e07035daecd47b3add6e070355aaca47cbb1d8e070351a8c747e3b9dce07034da6c547fbbddee070349a4c3480bc1e0e070345a2c964b05608f279381c0d06832190bf583b81c0cf67b198cbd484b81c0bb286381c0b9287b81c0b7289381c0b528ab81c0b228c381c0b028e381c0ae290381c0ac292381c0ab294b81c0aa297b81c0a929bb81c0a829fb81c0a72a3b81c0a52a6b81c0a42a9b81c0a32abb81c0a32adb81c0a32af381c0a32b0b81c0a32b2b81c0a32b4381c0a32b5b81c0a32b6b81c0a42b8381c0a42b9b81c0a52bab81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨136,144,224,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 27004 :=
  Segment.checked (readColumns 256 0x8c381c04628bb81c04428ab81c042289b81c040288b81c03e287b81c08e470f0e18e0702391c3b384b81c08d468e4e0ae0702311838380b81c0b65b22d1661308d95f8e0702d96c8b458d51eee07032d96b55aa291434577b81c0d66b32d96b55aa291433672381c0de6a0ccdb032172381c032275b81c031278381c03127a381c03127cb81c03127eb81c031280b81c032282b81c032284b81c033286381c033287b81c034289b81c03528b381c03628cb81c03828db81c03928f381c03b290381c03c291381c03e292381c040292b81c043293b81c045294381c047294b81c04a295381c04c295b81c04f295b81c052295b81c055295381c059295381c05c294381c060293381c064292381c068290b81c06c28f381c07028d381c07528bb81c07928a381c07e288b81c083287381c088285b81c08d284b81c093283381c098281b81c09e280b81c0a327eb81c0a927d381c0b027bb81c0b7279b81c0be277381c0c7273381c0d5200000000000000000000000000000000000069b005b6bc1702e85cae0702e49d0e0702e49d6e0702e89dce0702ec9e4e0702f09e6e974b81c0be37a3a9d4e070304de6e974b81c0c4378381c0c7275b81c0cc273b81c0d1272381c0d8200793b05f0e117d381c0dc27e381c0d927f381c0d527fb81c0d2280381c0cf280b81c0cd281381c0ca281b81c0c7281b81c0c4282381c0c2282381c0bf282381c0bd282b81c0ba282b81c0b8282b81c0b5282b81c0b3282b81c0b1282381c0ae282381c0ac282381c0aa281b81c0a8281b81c0a6281381c0a4280b81c0a2280381c0a027fb81c09f27f381c09d27e381c09c27db81c09b27cb81c09927c381c09827b381c09727a381c096279381c095278381c094277381c094276381c093274b81c093273b81c092272381c0922702485ba9316ca4c5aa94167a5058e9516025857297177b81c0d958a68df6e07034ca08e070338a18e070328a26e07031ca32e07030ca3ee0702fca48e0702eca52e0702d8a5ae0702c4a64e0702b4a6ce0702a8a74e0702a4a7ae0702a0a82e0702a0a88e0702a0a8ee0702a4a96e0702a4a9ae0702a8aa0e0702acaa6e0702b0aaae0702b4ab0e0702bcab4e0702c0ab8e0702c8abae0702d4abee0702e0ac0e0702ecac2e0702f8ac2e070304ac4e070310ac4e07031cac6e070328ac6e070334ac4e070340ac4e070350ac4e07035cac2e07036cac0e01afb8c6bce71ae3ac6b6f01acbd46acfa1aa4006a3061a6c30693131a1c6c67327173b8dc6e070360ddce773b81c0d86c3411e6e974b81c0d66b3311eeeb75b81c0d56ab251f4ed76b81c0d369b191faee77381c0d269311200f078381c0d168b09206f178b81c0d06830120af279381c0cf67b1d8ebe584381c0ce673158abc485b81c0ba286b81c0b8288381c0b6289b81c0b328b381c0b128cb81c0af28eb81c0ad290b81c0ab292b81c0a9295381c0a8298b81c0a729c381c0a72a0b81c0a62a4381c0a52a7b81c0a42aab81c0a32acb81c0a32aeb81c0a32b0381c0a32b1b81c0a32b3b81c0a32b5381c0a32b6b81c0a42b8381c0a42b9381c0a52bab81c0a52bbb81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨128,136,224,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 26760 :=
  Segment.checked (readColumns 256 0x8bb81c04128b381c03f28a381c03d289381c03b287b81c039286b81c08c460e0e12e07022d1636383381c08b458d4e04e070229143337eb81c0b55aa25123247c381c0cb65ad56a89448c55e2e070355aaca652d16888440c19cee070371aa3036b0bc5c6e0700bc9d4e0700b89dee0700b89e8e0700b89f0e0700b89fae0700b8a02e0700bca0ae0700bca10e0700c0a18e0700c4a1ee0700c4a24e0700c8a2ae0700d0a30e0700d4a36e0700d8a3ae0700e0a3ee0700e8a42e0700f0a44e0700f8a48e070100a4ae070108a4ce070114a4ee07011ca4ee070128a50e070134a50e070140a4ee07014ca4ce07015ca4ae070168a46e070178a42e070188a3ee070198a38e0701a8a34e0701b8a2ee0701cca2ae0701dca24e0701f0a20e070204a1ce070218a18e07022ca12e070244a0ee070258a08e070270a02e0702889fce0702a09f6e0702b89f0e0702d49eaef77ba9d4e0702f11e0ec763a1d0e0703151d2e070344800000000000000000000000000000000001a2bd16cae05beb6171b81c0b5273b81c0b5275381c0b5276b81c0b6278381c0b8279b81c0b927a3a9d4e0702f0de8ea75381c0be379381c0c1277b81c0c5275b81c0c9274381c0cf272381c0d620007a3985f0e017d381c0db27e381c0d827eb81c0d527f381c0d227fb81c0cf280381c0cd280b81c0ca280b81c0c7281381c0c5281381c0c2281381c0c0281381c0bd281381c0bb281381c0b8281381c0b6281381c0b4281381c0b1281381c0af280b81c0ad280b81c0ab280381c0a9280381c0a727fb81c0a527eb81c0a427e381c0a227db81c0a127d381c0a027c381c09e27bb81c09d27ab81c09c27a381c09b279381c09a278381c099277381c098276381c098274b81c097273b81c097272381c09727025c5bc9716da605ae981692645969a16226c5789d15aa7c5d6e0703689f2e07034ca06e07033ca16e07032ca24e070320a30e070314a3ce070308a46e0702f8a50e0702eca5ae0702e0a62e0702d4a6ae0702cca72e0702c4a7ae0702bca82e0702b8a88e0702b8a8ee0702b8a94e0702b8a9ae0702b8aa0e0702bcaa6e0702bcaaae0702c0ab0e0702c8ab4e0702ccab8e0702d4abce0702dcabee0702e8ac0e0702f4ac2e070300ac2e07030cac4e070318ac4e070324ac6e070330ac6e070340ac4e07034cac4e070358ac2e070368ac2e070378ac0e21afb986baea1ae3bc6b4f41ac3e46aafe1a941069f0a1a5c4468b1919ec8c41c8e271381c0dc37739dcee070365b2d1479ba5d2e070359accc47c3b1d8e070355aac947dbb5dae07034da6c647f3bddee070349a4c44813c5e2e070345a2c1482bc9e4e070341a0bf483b81c0cf67b198cbd485381c0ce673158abb486b81c0cd66b0d86b9488381c0b7289b81c0b528b381c0b228cb81c0b028eb81c0ae290b81c0ac292b81c0aa294b81c0a8297b81c0a729ab81c0a629eb81c0a62a2b81c0a52a6381c0a42a9381c0a32ac381c0a22ae381c0a22b0381c0a22b1b81c0a22b3b81c0a22b5381c0a32b6b81c0a32b8381c0a32b9b81c0a42bab81c0a42bc381c0a52bd381c0a62beb81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨128,136,224,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26512 :=
  Segment.checked (readColumns 256 0x8bb81c090480fce2ae07023d1e3d38a381c08e470ece24e0702351a39387b81c08c460dce18e07022d1635384b81c08a450d0e0ce0702251232381381c0b55aa25123147eb81c0b45a221103047c381c0ca652d16888440bd5e2e070355aaca652d16887438b99cee070371a881408b51ac2d171381c02c274b81c02c277b81c02c27a381c02c27c381c02c27e381c02c280381c02c282381c02d284381c02d285b81c02e287b81c02f289381c03028ab81c03128bb81c03328d381c03428e381c03628f381c038290381c03a290b81c03c291381c03e291b81c040292381c043292b81c045292b81c048292b81c04b292b81c04e292381c051291b81c055291381c058290381c05c28f381c06028e381c06428d381c06828c381c06d28b381c07128a381c076289381c07b288381c080287381c085286381c08a285381c08f283b81c095282b81c09b281381c0a127fb81c0a727e381c0ad27cbd5eaf2793b1d8e0702d15eaef77ba9d4e0702ed1e2ec763a1d0e0703111d2e070340800000000000000000000000000000000001a0bc16c2dc5bcb5171381c0b4273381c0b4275381c0b5276b81c0b6277b81c0b7279381c0b9279ba5d2e0702ecde4e0702f89e0e0703049dae0703149d4e0703249d0e0703389cae07035480001e4e317ab81c0de27bb81c0db27cb81c0d727d381c0d527db81c0d227e381c0cf27eb81c0cc27eb81c0ca27f381c0c727f381c0c527f381c0c227f381c0c027f381c0bd27f381c0bb27f381c0b927f381c0b727f381c0b427f381c0b227eb81c0b027eb81c0ae27e381c0ac27db81c0aa27d381c0a927cb81c0a727c381c0a627bb81c0a427b381c0a327a381c0a2279b81c0a0278b81c09f278381c09e277381c09d276381c09d275381c09c274381c09b273381c09b271b81c09b27026c5bc9b16d2705ac9c16927459a9e16328057ca215a29441d6e0703689f4e07034ca08e07033ca18e07032ca26e070320a32e070314a3ee070308a48e070300a52e0702f4a5ce0702eca66e0702e4a6ee0702d8a76e0702d4a7ee0702cca84e0702c8a8ce0702c4a92e0702c4a98e0702c4a9ee0702c4aa4e0702c4aa8e0702c4aaee0702c8ab2e0702ccab6e0702d4abae0702d8abee0702e4ac2e0702f0ac4e0702f8ac6e070304ac6e070310ac8e07031cac8e070328ac8e070334ac8e070344ac8e070350ac8e07035cac6e07036cac6e01b138c6c2e71afbac6bcf01ae3d46b4fa1abbfc6a9051a8c2c69b121a4468681241072389c4e07036cddee773b81c0d96cb451e8ea75381c0d66b3311f0ec76381c0d46a3211f8ee77381c0d369b151feef77b81c0d26930d206f178b81c0d06830120cf379b81c0cf67af9212e0703399cbc386381c0cd66b1188ba487381c0cc6630984b8488b81c0b628a381c0b428bb81c0b128db81c0af28f381c0ad291381c0aa293381c0a8295b81c0a7298381c0a629b381c0a529f381c0a42a3381c0a42a6b81c0a32aa381c0a22acb81c0a22af381c0a22b1381c0a22b2b81c0a22b4381c0a22b6381c0a32b7b81c0a32b9381c0a32bab81c0a42bbb81c0a52bd381c0a52beb81c0a62bfb81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨136,144,224,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 26763 :=
  Segment.checked (readColumns 256 0x8c381c09249110e2ee070245224238ab81c09048100e26e07023d1e3e388b81c08e470f0e1ee0702351a3a386381c08c460e0e12e0702311837382b81c08b458d4e02e0702d56a8a450d11f8e0702d56a8a450cd1eee07032d96b55aa251232578381c0d66b32d96b55aa251231672381c0de69a09043046c0c05c8e0700bc9d4e0700bc9dee0700bc9e8e0700bc9f0e0700bc9fae0700bca02e0700bca08e0700c0a10e0700c0a18e0700c4a1ee0700c8a24e0700cca2ae0700d0a30e0700d4a36e0700dca3ae0700e0a3ee0700e8a42e0700f0a46e0700f8a48e070100a4ae07010ca4ce070114a4ee070120a50e070128a50e070134a50e070140a50e070150a4ee07015ca4ae07016ca48e070178a44e070188a3ee070198a3ae0701a8a34e0701bca2ee0701cca2ae0701e0a24e0701f4a20e070208a1ce07021ca16e070230a12e070244a0ce07025ca08e070270a02e0702889fce0702a09f6e0702bc9eee0702d89e8ef77ba9d4e0702f91deeb75b9dcee07031d1cee0703508000000000000000000000000000000000001a6bf16d2ec5c0b9172381c0b9274381c0b9275b81c0b9277381c0ba278b81c0bc279381c0be2793a5d2e070300de2e07030c9dae07031c9d4e07032c9cee0703409c8e0703608001e4e417b381c0de27c381c0db27d381c0d727db81c0d427e381c0d127eb81c0cf27f381c0cc27fb81c0c927fb81c0c7280381c0c4280381c0c2280b81c0bf280b81c0bd280b81c0ba280b81c0b8280b81c0b5280b81c0b3280b81c0b1280381c0af280381c0ac27fb81c0aa27fb81c0a827f381c0a627eb81c0a527e381c0a327db81c0a227d381c0a027c381c09f27bb81c09e27b381c09c27a381c09b279381c09a278b81c099277b81c098276b81c098275b81c097274381c097273381c096271b81c0962702585ba9616d25c5aa97168260594991612685769b159a785dee0703609f8e070348a0ae070338a1ae070328a28e07031ca34e070310a40e070304a4ae0702f4a54e0702e8a5ce0702dca66e0702d0a6ee0702c8a76e0702c0a7ee0702b8a84e0702b4a8ce0702b0a92e0702b0a98e0702b0a9ee0702b4aa4e0702b4aa8e0702b8aaee0702bcab2e0702c0ab6e0702c8abae0702d0abee0702d8ac2e0702e4ac4e0702f0ac6e0702fcac6e070308ac8e070314ac8e070320acae07032cacae070338acae070344ac8e070354ac8e070360ac6e070370ac4e01b0b906c0e81af3b46baf11adbd86b2fb1ab4046a7071a7c34697141a347067b27173b8dc6e070360ddee773b81c0d86c3411e8ea75381c0d66b32d1eeeb75b81c0d46a3211f6ed76b81c0d369b151fcef77b81c0d26930d202f078381c0d168b05208f279381c0d0682fd20ef379b81c0cf67b198cbd585381c0ce673158abb486381c0b9287b81c0b7289381c0b528ab81c0b228c381c0b028db81c0ae28f381c0ac291381c0aa293b81c0a8296381c0a7299381c0a629d381c0a52a1381c0a52a5381c0a42a8b81c0a32abb81c0a32adb81c0a32afb81c0a32b1381c0a32b2b81c0a32b4b81c0a32b6381c0a32b7b81c0a42b9381c0a42ba381c0a52bbb81c0a62bcb81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨136,144,224,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 26509 :=
  Segment.checked (readColumns 256 0x8c381c09148908e2ce070241204038ab81c08f478f8e26e0702391c3b388b81c08d468e8e1ce0702311838386381c08b458d8e12e07022d1635382b81c0b55aa291433480b81c0b55aa25123247e381c0b55aa25123147bb81c0ca652d16888440c15e0e070355aaca652d16888440bd9c8e070379a480400b91ae2d171b81c02d275381c02d277b81c02c27a381c02c27c381c02c27e381c02d280381c02d282381c02d284381c02e285b81c02f287381c030288b81c03128a381c03228bb81c03328d381c03528e381c03628f381c038290381c03a290b81c03c291381c03e291b81c041292381c043292b81c046292b81c048293381c04b292b81c04e292381c052291b81c055291381c059290381c05c28f381c06028e381c06428d381c06928c381c06d28b381c072289b81c076288b81c07b288381c080287381c085285b81c08b284b81c090283b81c096282381c09b280b81c0a127f381c0a727db81c0ae27c3c9e4ec76381c0b547a3bddeea75381c0bd477badd6e773b81c0c6473b81c0d42000000000000000000000000000000000000692f85b4ba16fae05c6e0702e09cee0702e09d4e0702e09dae0702e49e0e0702ec9e2e0702f49e2e0703009dee07030c9d8e07031c9d2e07032c9cee0703409c8e07036080001e2e217a381c0dd27b381c0da27bb81c0d727c381c0d427cb81c0d127d381c0ce27db81c0cc27db81c0c927e381c0c727e381c0c427e381c0c227eb81c0bf27eb81c0bd27eb81c0bb27eb81c0b827eb81c0b627e381c0b427e381c0b227e381c0af27db81c0ad27db81c0ab27d381c0a927cb81c0a827c381c0a627bb81c0a527b381c0a327a381c0a2279b81c0a1279381c0a0278381c09e277b81c09d276b81c09d275b81c09c274b81c09b273b81c09b272381c09a271381c09a2702685ba9a16ca685aa9b168a705969d162278578a0159a8c41dee0703609f8e070348a0ce070338a1ce070328a28e07031ca36e070310a42e070304a4ce0702fca56e0702f0a60e0702e8a68e0702dca70e0702d4a78e0702d0a80e0702c8a88e0702c4a8ee0702c0a96e0702c0a9ce0702bcaa2e0702bcaa6e0702c0aace0702c0ab2e0702c4ab6e0702c8abae0702ccabee0702d4ac2e0702dcac4e0702e8ac8e0702f4ac8e070300acae07030cacce070318acce070324acee070330acee07033cacee070348acce070358acce070364acae070374ac8e11b1b946c4e91b0bb86bef21aebdc6b6fc1ac4086ab081a943869b151a447468128173b8dc6e070360ddee773b81c0d86c33d1e8ea75381c0d66b32d1f0ec76381c0d46a31d1f8ee77381c0d369b151feef77b81c0d168b09204f178b81c0d06830120af279381c0cf67af9210f47a381c0ce672f1216e0703359ac4622e921ce07033198c2612e1220e0702d8a26e07032994bf5fae572b358b381c0b128cb81c0af28e381c0ad290381c0aa292381c0a8294381c0a7296b81c0a6299b81c0a529db81c0a42a1b81c0a42a5b81c0a32a9381c0a22ac381c0a22aeb81c0a22b0381c0a32b2381c0a32b3b81c0a32b5b81c0a32b7381c0a42b8b81c0a42ba381c0a52bb381c0a52bccb258e070298ef92e97381c0a73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨128,144,192,256,32768,98304⟩ := (cutF 65536 (cutF 49152 (cutB 224 b0_ok b1_ok) (cutB 224 (cutF 57344 b2_ok b3_ok) (cutF 57344 b4_ok b5_ok))) (cutF 81920 (cutB 224 (cutF 73728 (cutA 136 b6_ok b7_ok) (cutA 136 b8_ok b9_ok)) (cutF 73728 (cutA 136 b10_ok b11_ok) (cutA 136 b12_ok b13_ok))) (cutB 224 (cutF 90112 (cutA 136 b14_ok b15_ok) (cutA 136 (cutF 94208 b16_ok b17_ok) (cutF 94208 b18_ok b19_ok))) (cutF 90112 (cutA 136 (cutF 86016 b20_ok b21_ok) (cutF 86016 b22_ok b23_ok)) (cutA 136 (cutF 94208 b24_ok b25_ok) (cutF 94208 b26_ok b27_ok))))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
