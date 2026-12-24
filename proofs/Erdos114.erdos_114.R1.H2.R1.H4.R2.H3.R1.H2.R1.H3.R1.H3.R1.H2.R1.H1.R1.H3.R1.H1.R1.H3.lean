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
def b0 : Box := ⟨128,144,256,288,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 28308 :=
  Segment.checked (readColumns 256 0x86381c06f285b81c06d285381c06a284381c068283381c066282381c064280b81c06227f381c06027db81c05e27bb81c09f4f974de4e0702793c5b376b81c0bf5fa753a5a472b81c0dc6e361b0d0682fd7e9d4e965db45816d95c5d0e0701589dae0701589e4e0701589eee0701549f6e0701549fee070154a06e070158a0ee070158a16e070158a1ce07015ca24e07015ca2ae070160a30e070164a38e070168a3ee07016ca44e070170a4ae070178a4ee07017ca54e070184a5ae070188a60e070190a64e070198a68e0701a0a6ee0701a8a70e0701b4a74e0701bca76e0701c8a7ae0701d4a7ce0701e4a80e0701f0a82e0701fca84e07020ca86e07021ca8ae070228a8ce070238a8ee070248a90e07025ca92e07026ca95158ab81c09f3a5c562ae070290e97158ab81c0a83a645a2ce0702b4e99168b381c0b23a5c562afa7d381c0b74a5c562afa7d381c0bd4a54562afa7d381c0c24a548642f977381c0c84a4c8a44fb74b81c0cf4a4c8e46fd72381c0d84a43f468efa1a33d4688eb1a1388680e070374a7ee070368a7ae070360a76e070358a72e070350a6ee07034ca6ae070348a66e070344a60e070340a5ce07033ca58e07033ca52e07033ca4ee07033ca48e07033ca44e070340a3ee070344a38e070348a32e070350a2ae070354a24e070360a1ce070368a10e070378a04e217c3ac4000000000000001bedb171b81c0d7272b81c0d5273381c0d5273381c0d6272381c0d8271381c0db20007db90600e07036ca08e07035ca10e070350a16e070344a1ae070334a20e070328a24e07031ca28e070310a2ce070304a2ee0702f4a32e0702e8a34e0702dca36e0702d0a38e0702c4a38e0702b8a3ae0702aca3ce0702a0a3ce070294a3ce07028ca3ce070280a3ce070274a3ce070268a3ae070260a38e070254a36e07024ca34e070244a32e070240a2ee070238a2ce070230a28e070228a26e070224a22e07021ca1ee070218a1ae070214a16e07020ca10e070208a0ce070204a06e070200a02e0701fc9fce0701f89f4e0701f49eee0701f09e6e0701ec9dee0701e89d6e0701e49cae0701e49b0781679dc59ea3519dc9d2e070371a4a5529e11e6e07034da6c6632b15892491e19f6e0703198cac562492478580b81c0c763ab55a79483b81c0ad569e4e18e0702b55a7a388b81c0ae571ece2ae0702b95c7c38cb81c0af579f4e3ae0701f8a42e070200a48e070208a50e07020ca56e070214a5ce07021ca62e070224a68e07022ca6ee070234a72e07023ca78e070244a7ce07024ca80e070254a86e07025ca8ae070268a8ee070270a90e070280a92e07028ca94e070298a96e0702a8a96e0702b4a98e0702c0a98e0702cca98e0702dca98e0702e8a98e0702f4a98e070300a96e07030ca96e070318a94e070328a92e070334a8ee070340a8ce070350a88e07035ca84e07036ca80e019f398676f019bbe866702196c2841c4e0703749cae0703649cee0703609d2e0703589d4e0703589d6e07036db6d5376381c0d4276b81c0d3277381c0d2277b81c0d1278381c0d0278381c0d0278b81c0cf279381c0ce279381c0cd279b81c0cc279b81c0cb27a381c0cb27b381c0ca27c381c0ca27db81c0ca27fb81c0c8281b81c0c6284b81c0c4288b81c0c128e381c0be292b81c0bc295b81c0b9298b81c0b729b381c0b629d381c0b429f381c0b32a1381c0b32a2b81c0b22a4381c0b22a5b81c0b22a7381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨128,144,256,288,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27311 :=
  Segment.checked (readColumns 256 0x216e0701a0a14e070194a12e07018ca0ee070180a0ae070178a06e070170a02e0701689fce070271385837db81c09b4d958deee07026d3655379b81c0bd5ea693453476b81c0cf67af57a994c9495cae070375b25136c1405b24f173381c04f276381c04e278b81c04e27b381c04e27d381c04d27f381c04e281381c04e283381c04e284b81c04e286b81c04f288381c050289b81c05128b381c05228cb81c05328e381c05428fb81c055291381c056292b81c058294381c05a295381c05b296b81c05d297b81c05f298b81c061299b81c06429ab81c06629b381c06929bb81c06c29cb81c06f29d381c07329db81c07629e381c07a29eb81c07e29fb81c0812a0381c0862a0b81c08a2a1b81c08e2a244a24e070248e8b1289381c0973a344e26e07026ce8d1389b81c0a03a344e26e070294e8d1389b81c0aa3a2c4a250582be5f2e0702bd68b349a49249047f381c0b55a24964b077b381c0ba4a249e4f0a78b81c0c04a2435dae07031ce890d74b81c0ce3a1c2dcae07035ce87081a140c682ff19fbe467af119e3a8674e519c38866ce019ab81c0de299b81c0dc298b81c0db297b81c0da296b81c0da295b81c0d9294381c0d9293381c0d9292381c0d9290b81c0da28fb81c0db28e381c0dc28cb81c0dd28b381c0de289b8061ee3185b9c608eb1000000000000000006fb5c5c4e0703509c8e07034c9c8e0703509c8e0703549c6e0703609c4e07036c800001e4e0703749f0e0703649fae070354a00e070348a06e070338a0ce07032ca10e070320a14e070314a18e070308a1ce0702fca1ee0702f0a20e0702e4a22e0702d8a24e0702cca26e0702c0a26e0702b4a28e0702aca28e0702a0a28e070294a2ae070288a28e070280a28e070274a26e07026ca26e070264a24e07025ca22e070254a1ee070250a1ce070248a1ae070240a16e07023ca14e070234a10e070230a0ce07022ca08e070228a04e0702249fee0702209fae07021c9f4e0702189eee0702149e8e0702109e2e07020c9dae07020c9d2e0702089c8e0702049ba81167a005907f1629fc5d4e0703718ea4522011e8e07035594a552a011f8e07032592b158a653281581b81c0c964ac562994ca05612e07032592b158a0921ee0702c5628238a381c0b25920ce30e0702c9648338eb81c0b259210e42e0702cd6685392b81c0b45a21ce50e0702d16888396381c08a297b81c08c299b81c08d29b381c08f29cb81c09129e381c09329f381c0952a0b81c0972a1b81c0992a3381c09b2a4381c09d2a5381c09f2a6381c0a22a7381c0a52a7b81c0a82a8381c0ab2a8b81c0ae2a8b81c0b22a9381c0b52a9381c0b82a9381c0bb2a9381c0be2a9381c0c12a9381c0c42a8b81c0c82a8b81c0cb2a8381c0ce2a7b81c0d22a7381c0d52a6381c0d92a5381c0dd2a438868ce81a1bc0680f919ec086710a19944c41c6e0703709cee0703609d2e0703549d6e0703509dae0703489dce070365b2d1378381c0d1278b81c0d0279381c0ce279b81c0cd27a381c0cc27ab81c0cb27b381c0ca27bb81c0c927c3d5eaf2793b1d8e0703215f0e07031c9f4ed76b81c0c637db81c0c527e381c0c427f381c0c4280381c0c4281b81c0c3283381c0c3285381c0c2287b81c0c028c381c0bf291b81c0bd296b81c0bc29ab81c0ba29db81c0b92a0381c0b82a2381c0b62a4381c0b62a6381c0b52a7b81c0b52a9381c0b52ab381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨128,144,288,320,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28464 :=
  Segment.checked (readColumns 256 0x80b81c07b280b81c078280381c075280381c07227fb81c07027eb81c06d27e381c06b27d381c0a5529a4deee07028d466637a381c0a351994de0e07030582a25118d1d6e070345a2c160a854261572381c0dd6d180db25f16d1785cce0701749d8e0701709e0e07016c9eae07016c9f2e07016c9f8e070168a00e070168a08e070168a0ee070168a16e07016ca1ce07016ca22e070170a2ae070170a30e070174a36e070178a3ce07017ca42e070180a48e070188a4ee07018ca54e070190a5ae070198a5ee0701a0a64e0701a4a6ae0701aca6ee0701b8a72e0701c0a76e0701cca7ae0701d4a7ee0701e0a82e0701eca86e0701f8a8ae070204a8ce070210a90e070220a92e070230a96e070240a98e070250a9ae070260a9f178bb81c09c3a846230e070284ea1188c381c0a63a8c6230e0702a8ea3188c381c0b03a8c6230fc7e381c0b54a8c6230fc7e381c0ba4a8c6230fc7e381c0c04a8cd269188c3f1f8f57abb9dce07031dea32391bd9d4e0703392a324923e1c8e0703612a0fa1a7bdc69cf01a6b90698e070374a94e070364a92e070354a8ee070348a8ce070340a88e070338a86e07032ca82e070328a7ee070320a7ae070318a78e070314a74e070310a70e07030ca6ce070308a68e070304a64e070304a5ee070304a5ae070300a56e070300a50e070300a4ce070304a46e070304a40e070308a3ae07030ca32e070314a2ae070318a24e070320a1ce07032ca14e070334a0ce070340a04e07034c9fce0703589f2e0703689e8e0703789dae310000000000713804000000001cce0178381c0d827ab81c0d427d381c0d027f381c0cc281381c0c9282381c0c6283b81c0c2284b81c0bf285b81c0bc286b81c0b9287381c0b6288381c0b2288b81c0af289381c0ac289b81c0a9289b81c0a628a381c0a328a381c0a0289b81c09e289b81c09c289381c099288b81c097288b81c095288381c093287381c091286b81c090286381c08e285381c08c284381c08b283b81c089282b81c088281b81c086280381c08527f381c08427db81c08227c381c08127ab81c080279381c07f277381c07e274b81c07d272381c07c26b9ec59c7a1672914879274b81c0dc68a954a79479b81c0d369b198cac56249247867db81c0c6632b15878481381c0c6632b15878484381c0ac561e0e1ae0702b15878389381c0ac561e0e2ee0702b55a7938db81c0ad569e8e3ee0701eca46e0701f4a4ee0701f8a54e070200a5ce070204a62e07020ca68e070210a6ee070218a74e070220a7ae070228a7ee070230a84e070234a88e07023ca8ee070248a92e070250a96e070258a9ae070264a9ce070270a9ee07027caa0e070288aa2e070294aa4e0702a4aa6e0702b0aa6e0702bcaa6e0702c8aa8e0702d4aa8e0702e0aa8e0702f0aa6e0702fcaa6e070308aa6e070314aa4e070324aa2e070330aa0e07033ca9ee07034ca9ce07035ca9ae07036ca96e01a4ba468ef31a2be86850119f419c4e070370e730c72b81c0d7399c49d0e070350e531d74b81c0d1375b81c0cf276381c0ce276b81c0ce277381c0cd277b81c0cd278381c0ce278b81c0ce278b81c0ce279381c0cf279b81c0cf279b81c0ce27a381c0cd27a381c0cd27a381c0cc27ab81c0cb27ab81c0cb27ab81c0cb27ab81c0cb27ab81c0ca27ab81c0ca27ab81c0ca27b381c0cb27bb81c0cc27cb81c0cc27e381c0cb280381c0ca283b81c0c8290c0200e07031ce5b0683381c0c539a381c0c329cb81c0c229f381c0c12a0b81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨128,144,288,320,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27614 :=
  Segment.checked (readColumns 256 0x7fb81c0aa551ccdfee0702a1506f37fb81c0a6531b0dfee0702954a6a37f381c06727eb81c0a251190df6e070285426237cb81c0a050180deee07027d3e5e37a381c0bf5fa793c5c478381c0bf5fa753a5a475b81c0d0682fd7e9d4e9655c8e070379ae5836b2592c5626c1545cae0701509d6e0701509dee07014c9e6e07014c9eee0701489f6e0701489fee070148a04e070148a0ce070148a12e07014ca18e07014ca1ee070150a26e070154a2ce070158a32e07015ca38e070160a3ce070164a42e070168a48e070170a4ee070174a52e07017ca58e070184a5ee07018ca62e070194a66e07019ca6ae0701a8a6ee0701b0a72e0701bca76e0701c8a7ae0701d4a7ce0701e0a80e0701eca84e0701fca86e07020ca8ae07021ca8ee07022ca91148a381c0903a54562ae070250e97158ab81c0993a5c562ae070274e99168b381c0a23a645a2ce07029ce99168b3edf6e0702b5299168b3edf6e0702c929b3198c5a2d088440602fb7db81c0b87a6c9e4f027a381c0be4a6ca6530577381c0c54a6c1dd4e070334e9b0672b81c0d73a640c698ff1a5be4694f11a43a068ee11a3381c0dd2a2381c0da2a1b81c0d82a0b81c0d52a0381c0d329f381c0d229eb81c0d029db81c0cf29d381c0cd29c381c0cc29b381c0cb29a381c0cb299381c0ca298381c0ca297381c0c9296381c0c9295381c0c9294381c0c9293381c0ca291b81c0ca290381c0cb28eb81c0cc28cb81c0cd28b381c0cf289381c0d1287b81c0d3285b81c0d5283b81c0d7282381c0d927fb81c0dc27db805ece217839c4000000001c4e0703789c4e0703789c4e0703788000000000001d8e07035c9e2e0703489eae0703389f0e0703289f6e0703189fce07030ca00e070300a04e0702f0a08e0702e4a0ae0702d8a0ce0702cca0ee0702c0a10e0702b4a12e0702a8a12e07029ca12e070290a12e070288a12e070280a10e070278a10e070270a0ee070268a0ce070260a0ae070258a08e070254a04e07024ca02e0702489fee0702409fae07023c9f6e0702389f2e0702349eee07022c9e8e0702289e4e0702249dee0702209d6e07021c9cee0702189c6e0702149b484166a0c58e82162a045d4e0703718ca4522051e8e07035994a6532051fae07032190b0582613080582381c0c8642c160984c201614e07032190b058201220e0702c1607f38ab81c0b0581fce34e0702c1608038fb81c0b158a04e46e0702c56282393b81c0b25920ce56e070210a5ee070218a64e07021ca6ae070224a72e070228a78e070230a7ee070238a84e07023ca88e070244a8ee07024ca94e070254a98e07025ca9ce070264aa0e07026caa4e070278aa8e070284aaae070290aace07029caaee0702a8ab0e0702b4ab0e0702c0ab2e0702ccab2e0702dcab2e0702e8ab2e0702f4ab2e070300ab2e07030cab2e070318ab0e070328ab0e070334aaee070344aace070350aaae070360aa6e070370aa4e11a83a469cf21a63e8693011a34246831171b81c0dc39dc65cee070358e5f2774b81c0d2375b81c0cf276b81c0cd277b81c0cc278381c0cb279381c0ca279b81c0ca27a381c0c927ab81c0c927b381c0c927bb81c0c927c381c0d56ab24df2e070351a8ce673211f2e0703209f4e07031c9f4e0703189f6e0703149f6e0703149f6e0703149f6e0703109f6e0703109f6e0703109f8e0703109f8e0703149fae0703189fce070318a00e07031ca04e07031ca0ae070318a12e070314a670984b81c0c439dc361ae070310e831088381c0c33a344e26e070308e95158ab81c0c13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨128,136,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27868 :=
  Segment.checked (readColumns 256 0x87381c05c286b81c059286381c057285381c055284381c053283381c051282381c0984c13ce02e07025d2e4d37eb81c0964b130df2e0702ed76964b12d1e8e0702ed76954a9251dce0703359aba5d2512848573381c0dd6ca41204746c1185cae0701189d6e0701149e0e0701149eae0701109f2e0701109fae070110a02e070110a0ae070114a10e070114a18e070118a1ee070118a24e07011ca2ae070120a30e070124a36e070128a3ce07012ca42e070134a46e070138a4ce070140a50e070148a56e070150a5ae070158a5ee070160a62e070168a64e070174a68e070180a6ae07018ca6ce070198a6ee0701a4a70e0701b4a72e0701c0a74e0701d0a76e0701e0a7ae0701f0a7ce070200a7f0f87b81c0843a044220e070224e811088381c08d3a044220e070248e811088381c09739fc3e1ee070270e7f3399c9e4f1b8dc562b128944216e07028627d2994c5606e07029927d2c96469fae0702b127d1d7cb81c0b139f479eae0702dce7d1d79381c0bd39fc69dce070310e7f1775b81c0cc3a0445cce070358e810b19fc1867b0019e3e8674f419cbbc670eb19b3a466ae7199b94662e419838865ce2196384654e119438464ce1192384642e218fb8c638e418cb9462ee6189ba0620eb1863b860cf210000000000000006fb385c6e0703309cae0703309cce0703309cee0703349cee07033c9cce0703449cae0703549c6e07036480001e2e017b381c0db27d381c0d827eb81c0d427fb81c0d1280b81c0ce281b81c0cb282b81c0c8283b81c0c5284381c0c2284b81c0bf285381c0bd285b81c0ba286381c0b7286381c0b4286b81c0b2286b81c0af287381c0ad287381c0aa287381c0a7287381c0a5286b81c0a3286b81c0a0286381c09e285b81c09d285b81c09b285381c099284b81c097283b81c096283381c094282b81c093281b81c092280b81c09027fb81c08f27f381c08e27db81c08d27cb81c08c27bb81c08b27a381c08b279381c08a277b81c089276381c089274b81c088272b81c08827021c5b487166a1c58c87174381c0dc60a1cde8e07035d7c8837eb81c0d15fa20e08e0703258ca854225216e07032d96b55aa7d3e89588b81c0cb65ad56aa05022962ce0702d56aa0502552a8a58db81c0b55aa28e40e0702d56a8a392381c0b65b22ce50e0702d96c8b396381c0b65b230e60e0702dd6e8d39a381c0b85c23ce6ee070240a74e070248a7ae070250a80e070254a86e07025ca8ce070264a92e07026ca96e070274a9ae07027caa0e070284aa4e07028caa8e070298aaae0702a4aace0702b0aaee0702bcab0e0702c8ab2e0702d8ab2e0702e4ab2e0702f0ab4e0702fcab4e070308ab2e070314ab2e070320ab0e07032cab0e07033caaee070348aace070358aaae070364aa6e070374aa2e21a7b9c69aed1a53d468efd1a1c1467f0e19c45c5c4e0703749d0e0703589d6e0703489dae0703409dee0703389e2e0703349e6e070359accc37a381c0d66b32cdece070355aaca37bb81c0c927c381c0d46a3399cc747d381c0c627db81c0c527e381c0c427f3bddee070308dfeef77b81c0c1380b81c0c0281381c0bf282381c0bf283381c0be284381c0be285b81c0bd287381c0bd289381c0bc28c381c0bb290381c0ba296b81c0b929bb81c0b829f381c0b72a2381c0b62a4b81c0b52a6b81c0b42a8b81c0b32aab81c0b22ac381c0b22ae381c0b12afb81c0b12b0b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨136,144,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27944 :=
  Segment.checked (readColumns 256 0x21ae070180a1ae070174a18e07016ca16e070160a12e070158a0ee070150a0ae0702653252381381c0984c140e00e07025d2e4e37e381c0974b934df0e0702ed76964b1c4e25e2f12d9e6e0702ed76954a9291dae0703399cbb5da552a49571b81ae9048120db247173381c047275b81c046278381c04627ab81c04527cb81c04527eb81c045280b81c045282b81c045284381c046286381c046287b81c047289381c04828ab81c04928c381c04a28db81c04b28f381c04c290b81c04e291b81c04f293381c051294381c053295381c054296b81c056297b81c059298b81c05b299b81c05d29a381c06029ab81c06329b381c06629bb81c06a29c381c06d29d381c07129db81c07429e381c07829eb81c07c29f381c0812a044220e070214e811088381c0893a0c4220e070238e831088381c0933a044220e07025ce811088381c09c3a04d2692894442210a8541208f87c381c0a289fca6531481381c0a749fcae57187eb81c0ac49fc71f0e0702c8e7f1c7ab81c0b839fc6de2e0702f8e811877381c0c53a0455d4e070338e810f72b81c0d83a042467f0419f3f8678f719dbc4674ec19c3a466ee719ab90668e3199384660e0197b8065ae0195b80652e070378a4ee070378a4ae0191380640e018f380636e118c38c62ae418939861ee91853b0608f01000000000000000703405c6e07033c9c8e07033c9cae07033c9cae0703449cae07034c9c8e0703589c4e07036c80001dce0179b81c0db27bb81c0d827d381c0d427eb81c0d127fb81c0ce280b81c0cb281b81c0c8282381c0c5283381c0c2283b81c0bf284381c0bd284b81c0ba285381c0b7285381c0b4285b81c0b2285b81c0af286381c0ad286381c0aa286381c0a7286381c0a5286381c0a3285b81c0a0285b81c09e285381c09d284b81c09b284381c099283b81c097283381c096282b81c094281b81c093281381c091280381c09027f381c08f27e381c08e27d381c08d27c381c08c27b381c08b279b81c08b278b81c08a277381c089275b81c089273b81c088272381c08726fa1c5ae87165a1858886175b81c0db60218dece0703597a8737fb81c0d05fa8d4687483381c0ca653158abf5fad16888686381c0ca652d1689e4f221624e07032d96b55aa7d3e8958bb81c0b55aa7d3e944a225638e0702d56a89390b81c0b55aa24e4ae0702d56a8a395381c0b55aa28e5ae0702d96c8b398b81c0b65b230e6ae0702dd6e8e39c381c08f29e381c09129fb81c0932a1381c0942a2b81c0962a3b81c0982a5381c09a2a6b81c09c2a7b81c09e2a8b81c0a02a9b81c0a22aab81c0a52ab381c0a82ac381c0ab2acb81c0ae2acb81c0b12ad381c0b42adb81c0b72adb81c0bb2adb81c0be2adb81c0c12adb81c0c42adb81c0c72ad381c0ca2ad381c0ce2acb81c0d12ac381c0d42abb81c0d82aab81c0dc2aa3806a4e51a83ac69af21a5be868f021a1c2867d13199c8dc8e07036cdd0e0703549d6e0703489dce07033c9e0e0703349e4e0703309e6e07032c9eae070355aaca37b381c0d56ab24df0e070351a8c837cb81c0d46a3399cc747d381c0c627db81c0c527e381c0c427eb81c0c227fbbddee070304e00f078381c0c0380b81c0bf281b81c0be282b81c0be283381c0be284b81c0bd285b81c0bd287381c0bc289b81c0bc28cb81c0bb291381c0ba297b81c0b929d381c0b82a0b81c0b72a3381c0b62a5b81c0b52a8381c0b42a9b81c0b32abb81c0b32ad381c0b32aeb81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨128,144,288,320,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26427 :=
  Segment.checked (readColumns 256 0x1fee0702954a6a37fb81c0a45219cdfee070289446437f381c0a150984dfae07027d3e5e37e381c09e4f170df6e0702fd7e9d4e9691f2e0702f97c9c4e1611eee0702f97c9b4d9591e8e0702f57a9a4d1511e0e07033d9ebd5ea653252575b81c0d669b3d9ecb65b0d86b359a492451872381c0de69a45224f469a45224e26b1345c6e0701309d2e0701309dce07012c9e4e07012c9ece0701289f4e0701289fae070128a02e070128a08e070128a0ee07012ca14e07012ca1ae070130a20e070134a26e070138a2ce07013ca32e070140a36e070148a3ce07014ca42e070154a46e070158a4ae070160a50e070168a54e070170a58e070178a5ce070184a60e070190a62e070198a66e0701a4a68e0701b0a6ce0701bca6ee0701cca72e0701d8a74e0701e8a78e0701f8a7ce07020ca811088381c0873a0c4220e07022ce851188b81c0903a1c4622e070254e871188b81c09a3a24f67b379bcae571289381c09f6a24da6d289446a351389c42210d84b81c0a48a24aa551180381c0aa4a2cb259147db81c0b04a2c5dece0702d8e8b1879381c0bc3a345ddce07030ce8d1575b81c0cb3a3c49cce070358e8f0d1a3c2068d031a2bf4688f51a1bb8682e91a039067ee119f38067ae070370a76e07036ca74e070364a70e070360a6ee070358a6ae070354a68e070350a64e070350a60e07034ca5ee07034ca5ae070348a56e070348a52e070348a4ee070348a4ae070348a46e07034ca40e07034ca3ae070350a32e070354a2ce07035ca26e070360a20e070368a18e07036ca12e070374a0ae0180b845fae317c3985e4ea10000000071381c0de271381c0de271381c0de271381c0de2000000000000000073381c0d5276381c0cf277b81c0ca279381c0c627ab81c0c327bb81c0bf27c381c0bc27d381c0b927db81c0b527eb81c0b227eb81c0af27f381c0ad27f381c0aa27f381c0a827eb81c0a627eb81c0a427eb81c0a227e381c0a027db81c09f27d381c09d27cb81c09b27c381c09a27b381c09927ab81c098279b81c097278b81c096277b81c095276381c094275381c093273b81c092271b81c09126fa445b09016623c5868e15ea345748c175381c0db5c230dece070359708c37f381c0d15ea91488b483381c0ca6129d4e8b486381c0cb65ad56aa050229624e0702d56a9f4fa51288958c381c0b55aa24e3ae0702d56a89391381c0b55aa24e4ce0702d56a8a395b81c0b55aa28e5ee0702d96c8b399b81c0b75ba34e6ce070238a74e07023ca7ae070244a80e070248a88e070250a8ee070254a92e07025ca98e070260a9ee070268aa2e070270aa8e070278aace070280ab0e07028cab2e070298ab4e0702a4ab6e0702b0ab8e0702bcabae0702c8abce0702d4abce0702e0abee0702ecabee0702f8abee070304abee070310abee07031cabce07032cabce070338abae070348ab8e070354ab6e070364ab4e070374ab2e21abba46aaf11a9be86a3011a7420695111a2c69c8e07036ce7b2574381c0d4375b81c0d0276b81c0cd278381c0cb279381c0c9279b81c0c827ab81c0c727bb81c0c627c381c0c527cb81c0c527d381c0c427e381c0c427eb81c0d269310dfae070349a4c337f381c0d168b2994c247fb81c0c2280381c0c1280381c0c0280381c0bf280b81c0bf280b81c0bf280b81c0bf280b81c0be2813c5e2e0702fce04e0702fca06e070300a06e070304a08e070308a0ae070308a0ce07030ca10e07030ca712985b81c0c33a1caa551d8ec4622e070309693148a381c0c23a745e2ee070308ea5198cb81c0c13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨128,136,256,288,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 28926 :=
  Segment.checked (readColumns 256 0x220e07014ca1ee070140a1ae070138a18e070130a14e070128a0ee0702512848382b81c0944a11ce04e07024d264537f381c09249110df4e0702e57291489a8d44257ab81c0b95ca452241477b81c0cc662e17090481015cce070371ae8b458fd1b03f172381c03e275381c03d277b81c03d27a381c03d27c381c03d27eb81c03d280381c03d282381c03d284381c03e285b81c03e287b81c03f289381c04028ab81c04128c381c04228db81c04328f381c044290b81c046292381c047293381c049294b81c04b295b81c04d296b81c04f298381c051298b81c053299b81c05629a381c05929b381c05c29bb81c05f29c381c06229cb81c06629d381c06929db81c06d29e381c07129f381c07529fc3e1ee0701e4e7f0f87b81c07e39fc3e1ee070208e7f0f87b81c08739fce6733399c9e4f0f87b81c08b69f4ca65269343e1ee07024167d269343e1ee07025527d2a9545a1ae07026d27d2083381c0a039f48a02e070298e7d227eb81c0ab39fc81f2e0702c8e811e7b381c0b83a0469e4e0702fce831576b81c0c83a1441cee07034ce85091a0c0c680fe19fbe867cf619e3c8676f019cbb4670ec19b3a866ae9199ba0662e719839c65ce719639c654e7193b9c64ae7191ba0640e918eba8636eb18c3b4628ef188bc4618f41823e840000000000001b2cd16fb245c6e0703209c8e0703209cce0703249cce07032c9cee0703349cce0703409cae07034c9c8e070360800001e0e017a381c0db27bb81c0d827cb81c0d427e381c0d127eb81c0ce27fb81c0cb280b81c0c8281381c0c5281b81c0c2282381c0c0282b81c0bd283381c0ba283b81c0b7283b81c0b5284381c0b2284381c0af284381c0ad284381c0aa284381c0a8284381c0a5284381c0a3283b81c0a1283381c09f283381c09d282b81c09b282381c09a281b81c098280b81c096280381c09527fb81c09427eb81c09227db81c09127cb81c09027bb81c08f27ab81c08e279b81c08d278b81c08c277381c08c275b81c08b274381c08a272b81c08a2702245ba8916b22059a88162a205d4e07036d808937bb81c0d55e228e00e070341748a384381c0c95ea2ce1ee07032d96b65b285428c58ab81c0b75ba89448d48d381c0b75ba8d468e48fb81c0b75ba8d46994ca39648e0702e170a452269348f594b81c0b85c291489a4d2552a8f696b81c090298b81c09029ab81c09129cb81c09229e381c09429fb81c0952a1b81c0972a3381c0982a4b81c09a2a5b81c09c2a7381c09e2a8381c09f2a9b81c0a12aab81c0a42abb81c0a62acb81c0a82ad381c0ab2ae381c0ae2aeb81c0b12af381c0b42af381c0b72afb81c0bb2afb81c0be2b0381c0c12b0381c0c42b0381c0c72afb81c0ca2afb81c0cd2af381c0d12af381c0d42aeb81c0d82ae381c0dc2ad3806b2e41abba46aaee1a9bd06a2fa1a7400697071a3c386811971b81c0dc37539dcee572b81c0d34773a9d4e773b81c0ce478bb1d8e874381c0cb479b81c0c927b3c1e0eb75b81c0c747c3c9e4ec76381c0d369b155f4f379bb5dae070349a4c457e3d5eaee77381c0d26930d5fcf67b3bddee070345a2c15803e1f0f078381c0d068301602f078381c0d06832190bf581bc5e2e0702f8e0af279381c0bc383bcde6e0702e8e12f47a381c0b9385b81c0b7286b81c0b6287b81c0b5289381c0b428ab81c0b328c381c0b228eb81c0b2292381c0b2298b81c0b229f381c0b12a2b81c0b12a5381c0b12a7381c0b02a9381c0b02ab381c0b02acb81c0af2aeb81c0af2b0381c0af2b1b81c0af2b3381c0af2b4381c0af2b5b81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨128,136,256,288,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28042 :=
  Segment.checked (readColumns 256 0x21ee070261304f387381c0974b934e1ae07012ca16e070124a14e07011ca0ee07024d2645382b81c0924910ce04e070245224137f381c09048100df4e0702e17090480fd1ece0702e1708f478f91dee07033198b85c23d1e3d573381c0dd6b0f0dae3b171b81c03a275381c03a277b81c039279b81c03927c381c03927e381c039280381c039282381c03a283b81c03a285b81c03b287381c03b288b81c03c28a381c03d28bb81c03e28d381c03f28eb81c041290381c042291381c044292b81c046293b81c048294b81c04a295b81c04c296b81c04e297b81c050298381c053299381c056299b81c059299b81c05c29a381c05f29ab81c06329ab81c06729b381c06a29bb81c06e29c43218e0701c8e730c86381c07739c43218e0701ece6f0b85b81c08039b4ce6730984ae57209042e16e070211e651d8ec2612e070225226e070238a1ae07024ca10e070264a08e070278a02e0702909fae0702a8a692f7d381c0b039c4a1ece0702dce772279381c0be39e471dce07031ce7d1574381c0d239fc3867d0919ec106790019dbf0672f919c3d866ef419abc8668f11993c0662ef197bb865aed195bb4652ed193bb464aed191bb8642ee18f3bc638f018cbc462cf31893d461cf71843f0400000000000001b4ca16fb1c5c4e0703189c8e07031c9cae0703209cce0703289cce0703309cce07033c9cae07034c9c8e0703608000001d2e4177b81c0dd279381c0d927ab81c0d527bb81c0d227cb81c0cf27d381c0cc27e381c0c927eb81c0c627f381c0c327fb81c0c1280381c0be280381c0bb280b81c0b9281381c0b6281381c0b3281381c0b1281381c0ae281381c0ac281381c0a9281381c0a7281381c0a5280b81c0a3280381c0a127fb81c0a027f381c09e27eb81c09c27e381c09b27db81c09927d381c09827c381c09627b381c09527ab81c094279b81c093278b81c092277b81c091276381c091275381c090273b81c08f272381c08f2702385ba8e16c2385a28d164a345828d175381c0db5e238df0e0703516e8f380b81c0d05a240e12e07032d6492388381c0c55a24ce2ce0702e974a753a51238e0702ed76a854255242e0702ed76a85427d3e95593381c0bb5daa552a050259654e070258a5ee070254a66e070254a6ee070258a76e070258a7ce07025ca84e070264a8ae070268a90e070270a96e070274a9ce07027caa0e070280aa6e070288aaae070290ab0e070298ab4e0702a0ab8e0702a8abae0702b4abce0702c0abee0702ccac0e0702d8ac2e0702e4ac4e0702f0ac4e0702fcac4e07030cac6e070318ac4e070324ac4e070330ac4e07033cac2e07034cac2e07035cac0e070368abee070378abae21ae39c6b4ec1ac3c46acf71aa3f46a3031a6c28695101a1c71c6e070370dd4e0703489dce0703349e4ed76ba5d2e0703291eaef77ba9d4e07031d1eef178badd6e0703151f2e070349a4c337e3d5eaee77381c0d168b095fcf67b3bddee070341a0c05803c1e0e070341a0bf4813c5e2e07033d9ebe4823c9e4e07033d9ebd4833cde6e0703399cc562aed610f47a381c0ba384bd1e8e0702e0e16f57ab81c0b7387381c0b5288381c0b3289381c0b228a381c0b128bb81c0b028db81c0b028fb81c0b0293381c0b0299b81c0af2a0381c0af2a445228e0702c0e9ae0702c0aa2e0702c0aace0702bcab2e0702bcabae0702bcac0e0702bcac6e0702bcacce0702bcad2e0702bcad8e0702bcadf2793b81c0b03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨136,144,256,288,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26030 :=
  Segment.checked (readColumns 256 0x218e0702753a59386381c09b4d958e16e0702693453385381c0994c944e10e070261304f383b81c0964b130e0ae0702552a4a381381c0954a924e00e070251284737e381c0ba5d24d264547c381c0b95ca492444479b81c0cd66ae572924910d5dae07035daed2693359ab95ca452242771b81c0de6a904db040172381c03f275381c03e277b81c03e279b81c03e27c381c03e27e381c03e27fb81c03e281b81c03e283b81c03e285381c03f286b81c040288381c040289b81c04128b381c04328cb81c04428db81c04528f381c047290381c048291b81c04a292b81c04c293b81c04e294b81c050295381c052296381c055296b81c057297381c05a297b81c05d297b81c061297b81c064297b81c067297b81c06b297b81c06f297381c073296b81c077295b81c07c293381c08028e381c08528a381c08a287b81c08f285381c094283381c099281381c09e27fb81c0a427db81c0aa27c381c0af27b381c0b6279b81c0bc277b81c0c4275b81c0cc29a481cae070360e6d1819ac4c6690e199c2066502198bf4660f9197bd865cf3196bc4658f01953b8652ed193bb464aec1923b0644ec1903b063cec18dbb4632ee18b3bc628f0188bc861af4184bdc40000000000000001b4d01703305c4e0703309c8e0703309cae0703349cae07033c9cae0703489c8e0703549c6e07036c80000001d6e0703789dee0703649e4e0703589e8e0703489ece07033c9f0e0703309f2e0703249f4e07031c9f8e0703109fae0703049fce0702f89fce0702f09fee0702e4a00e0702d8a00e0702d0a00e0702c4a00e0702bca02e0702b4a02e0702a8a00e0702a0a00e0702989fee0702909fee07028c9fce0702849fae07027c9f8e0702789f6e0702709f4e07026c9f0e0702689eee0702649eae0702609e6e07025c9e2e0702589dee0702549dae0702509d6e0702509d2e07024c9cce07024c9c6e0702489c09216da485a8921652445829115d2445d8e0703696a9237bb81c0d558250e00e0703455896384381c0cd55a5ce1ce07031d589838ab81c0c05c2a5529948d381c0bc5e2a954a150a6163ee0702f178aa55285429c4e25da48e0702ed76a954a81409b4da653296794b81c0bb5da58e5ae0702ed7695398b81c09529ab81c0bb5da54e72e0702ed769639eb81c0bc5e25ce80e070260a86e070264a8ee07026ca94e070270a98e070278a9ee07027caa4e070284aa8e07028caace070294ab2e07029cab6e0702a8ab8e0702b4abae0702c0abce0702c8abee0702d4ac0e0702e0ac0e0702ecac2e0702f8ac2e070304ac2e070310ac2e070320ac2e07032cac0e070338ac0e070348abee070354abce070364abae070374ab6e11ad3986b0eb1ab3c46a6f91a840069b081a4c406891919c4a9c8e070368dd2e07034c9dae07033c9dee0703349e4e0703289e8e0703249ece07031c9f0e07034da6c637cb81c0d369b14df6e070349a4c437ebd5eaee77381c0d26930d5fce070308a00f87c3c1e0e070305202f078381c0bf3813c5e2e0702f8e08f279381c0bd382bc9e4e0702ece0ee0702e8a10e0702e4a14e0702e4a18e0702e0a1ae0702e0a20e0702e0a24e0702e0a2ae0702e0a34e0702dca3ee0702dca54e0702dca790e87381c0b63a344e26e0702d8e99168b381c0b53a8c6230e0702d4ead1b8db81c0b43ad4763ae0702d0ebd1f8fb81c0b43b0c8240e0702d0ec92291381c0b43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨128,136,288,320,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26787 :=
  Segment.checked (readColumns 256 0x81b81c09f4f974e06e0702753a5a381b81c09c4e15ce04e07026d3655380b81c0994c948e00e070261305037f381c0bc5e25d2e4e47e381c0bb5da592c4c47cb81c0bb5da552a4a47b381c0bb5da552a49479381c0cd66ae974944a11d5dae07035daed2693359aba5d24d2646772b81c0dd6a114dac44171381c043274381c042276b81c042278b81c04127ab81c04127cb81c04127eb81c041280381c041282381c041283b81c041285381c042286b81c043288381c043289b81c04428ab81c04528c381c04728db81c04828eb81c04928fb81c04b291381c04d292381c04f293381c051294381c053295381c055295b81c057296b81c05a297381c05d297b81c060298381c063298b81c066299381c069299b81c06d29a381c07129ab81c07529b381c07929c48a450c86381c07e49cc8a450c86381c08249cc8a450c86381c08749c48a451f8fc7239178bc3218e070231e6f3198cb2592288b81c09159acba5d2885b81c096483381c09b29a4ca04e070284e712f7f381c0a639dcb1f4e0702b0e7b297bb81c0b339fc99e8e0702e4e832178381c0c13a1471d8e070324e871673b81c0d43a243c6890a1a1c10684fd1a13d8682f11a03b467ee919f39c67ae419e388676e019d380672e070374a6ee070370a6ce07036ca68e070368a66e070368a62e070364a60e070360a5ce070360a58e070360a54e070360a50e070360a4ce070360a48e070360a44e070360a3ee070364a38e070364a34e070368a2ee07036ca28e070370a22e070374a1ce070378a16e0183b80608e218038c5f8e517c39c5e2eb1000071381c0de271b81c0dd272381c0dc272381c0dc272381c0de6f36cdc6e0703708000000000000000001c8e0703489d0e0703349d6e0703249dae0703149dee0703049e2e0702f89e4e0702ec9e6e0702e09e8e0702d49e8e0702cc9eae0702c09eae0702b89eae0702b09eae0702a89e8e0702a09e8e0702989e6e0702909e4e07028c9e2e0702849e0e0702809dee07027c9dce0702749d8e0702709d4e07026c9d0e0702689cce0702689c8e0702649c4e0702609bc9816d25c5a8971652585829615d2545d0e07036d6a9537ab81c0d658254dfee0703495c96383381c0cd57254e1ce07031d649438a381c0cd66b1188ba5d29d4e9368d381c0ba5d29d4e9348fb81c0b95ca994c9c4e249648e0702e57292394b81c0b95ca44e5ce0702e57291399381c0b85c240e6ce0702e5729139d381c0b95ca44e7ce0702e572923a0b81c0932a2381c0952a4381c0962a5b81c0972a7381c0992a8b81c09a2a9b81c09c2ab381c09e2ac381c0a02adb81c0a22aeb81c0a42af381c0a72b0381c0aa2b0b81c0ad2b1381c0af2b1b81c0b22b2381c0b52b2381c0b82b2b81c0bb2b2b81c0be2b3381c0c12b3381c0c52b2b81c0c82b2b81c0cb2b2b81c0ce2b2381c0d22b1b81c0d62b1381c0d92b0b81c0dd2b03886bce71aebb46b6f41ac3f06ad041a9c2c69f1471381c0dc3a547dd2e07034ce832b76381c0ce377b81c0ca279381c0c727a381c0c527b381c0c327c381c0c227d381c0c027e381c0bf27eb81c0bf27fb81c0be280381c0bd280b81c0bd281381c0cf67af4e06e0703399cbc382381c0ce672f0e0ae0703399cc562aed20ae0702eca0ce0702e8a0efd7ebcde6e0702e520ee0702e4a10f47a381c0b93843d1e8e0702e0e12e0702e0a14e0702e4a16e0702e4a18e0702e8a1ae0702eca1ee0702f0a22e0702f0a7d2d8ab81c0bd3a4c5228e0702f4e9f178bb81c0bd3aa46a34e0702f4eb31c8e381c0bd3aec7a3ce0702f4ec12090381c0bd3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨136,144,288,320,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 26769 :=
  Segment.checked (readColumns 256 0x204e0702854262381381c0a05017ce04e0702793c5c381381c09d4e964e02e07026d3656380381c09a4d150dfee0702f57a994c9451fae0702f178984c13d1f6e0702f178974b9351f0e0702ed76964b1311eae0703399cbb5da552a4a578b81c0ce672ed76954a9255d8e070361a28c4611d1c6e070379a48c461191ae45171381c044274381c043276b81c043278b81c04227ab81c04227cb81c04227e381c042280381c042281b81c042283381c042284b81c043286381c043287b81c044289381c04528ab81c04628bb81c04728d381c04928e381c04a28fb81c04c290b81c04e291b81c04f292b81c051293b81c053294b81c056295b81c058296381c05b296b81c05e297b81c061298381c064298b81c067299381c06a299b81c06e29a381c07129ab81c07529bc86430b85b81c07a49c48a450c86381c07e49cc8a450c86381c08349cc8a450c86381c08749c48a451c8e45e2f0c86381c08c69bcc6632b95c8222e07024566d2e9749a14e07025926d2d83381c09c39c4ba02e070284e752d7eb81c0a739e4a9f4e0702b4e7d277b381c0b43a0491e6e0702ece832077b81c0c23a1469d6e07032ce871472b81c0d73a2438687081a1c04684fa1a0bd0682ef1a03ac67ee819f39467ae319e384676e019d381c0dd29c381c0dc29bb81c0db29b381c0da29a381c0d9299b81c0d8298b81c0d7298381c0d7297381c0d6296381c0d6295381c0d6294b81c0d6293b81c0d6292b81c0d6291381c0d628fb81c0d728eb81c0d728d381c0d828bb81c0d928a381c0da288b81c0db287381c0dc285b81c0dd284381c0de282b80602e017f3885f4e317b3945dee9100071381c0de271b81c0dd272381c0dc272381c0dc272381c0dc271b81bedd2000000000000000000071b81c0d0273b81c0cb275381c0c7276381c0c3277381c0bf277b81c0bc278381c0b9278b81c0b6279381c0b4279381c0b1279381c0af279381c0ad279381c0ab279381c0a9279381c0a7278b81c0a5278381c0a3277b81c0a2277381c0a0276b81c09f276381c09e275381c09d274b81c09c273b81c09b272b81c09a271381c0992702645b89816c25c5a297163a5857c9615c2545d8e070369649637bb81c0d557258e00e0703455896384381c0cc56258e1ee07031d609538ab81c0cd66b1188ba5d29d4e9468db81c0b95ca994c92490b81c0b95ca954a9b4da4564ce0702e57291395381c0b85c240e5ee0702e17090399b81c0b85c240e6ee0702e1709039db81c0b95ca44e7ee0702e572923a1381c0932a3381c0942a4b81c0952a6381c0972a7b81c0982a9381c09a2aab81c09b2abb81c09d2ad381c09f2ae381c0a12af381c0a32b0381c0a62b0b81c0a92b1381c0ac2b1b81c0af2b2381c0b12b2b81c0b42b3381c0b72b3b81c0ba2b3b81c0bd2b3b81c0c02b3b81c0c42b3b81c0c72b3b81c0ca2b3b81c0ce2b3381c0d12b2b81c0d52b2381c0d82b1b81c0dc2b13806c2e51afbb06baf31adbec6b3021ab4286a51372381c0d93a7471d4e070348e8f2676b81c0cd378381c0c9279381c0c627ab81c0c427bb81c0c227cb81c0c127db81c0c027e381c0bf27f381c0be27fb81c0bd280381c0bd280b81c0bc281b81c0bc281b81c0ce672f0e08e0703399cbb382b81c0ce672ece0ce0703359ac4622e920ce0702e8a0ee0702e4a0ee0702e4a0ee0702e0a10f47a381c0b8384bd1e8e0702e0e12e0702e0a14e0702e4a14e0702e8a16e0702eca18e0702f0a1ae0702f4a1ce0702f4a892b88b81c0bd3a64c6632391c5a2ce0702f56a5198cb81c0be3ab46e36e0702f8eb71d8eb81c0bd3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨128,144,320,352,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 28425 :=
  Segment.checked (readColumns 256 0x1e2e0703255e91379381c0c35da28de6e07032994b359a151e8e0702c5628137a381c0af579f4de8e0702b55a7a37a381c0ac561dcde6e0702a95474378b81c0a9549c8de0e07031188a8541bd1dae07031188a7539b51d2e070349a4c361a994c6b571b81c0de6c2854285429a55ae6816c9985cae0701949d2e0701909dce07018c9e2e0701889eae0701889f2e0701849f8e0701849fee070180a06e070180a0ce070180a12e070184a18e070184a20e070184a26e070188a2ce07018ca32e07018ca38e070190a3ee070194a44e070198a4ae0701a0a50e0701a4a56e0701aca5ce0701b0a62e0701b8a68e0701c0a6ce0701c8a70e0701d4a74e0701dca78e0701e8a7ce0701f4a82e070200a86e07020ca8ae070218a8ee070224a92e070230a96e070240a9ae07024ca9ee07025caa0e07026caa5198cb81c09f3a9c6632e070290ea91a8d381c0a93aac6a34e0702b8eab1a8d381c0b33aac6a34fd7eb81c0b94aac6a34fd7eb81c0bf4ab4e2711b8dbf5faf57abb9dce070315ead2592bd1d6e0703352ad26933d9c8e07035d2acf81aabd46a8ee1a9b806a4e070368aa2e070358aa0e070348a9ee07033ca9ae070330a98e070324a96e07031ca92e070310a90e070308a8ce070300a8ae0702f8a86e0702f4a82e0702eca7ee0702e8a7ce0702e0a78e0702dca74e0702d8a70e0702d4a6ce0702d0a68e0702d0a62e0702cca5ee0702cca58e0702c8a52e0702c8a4ce0702cca46e0702cca40e0702d0a38e0702d4a32e0702d8a2ce0702e0a26e0702e4a1ee0702eca18e0702f4a10e0702fca0ae070304a04e0703109fce07031c9f6e0703249eee0703349e8e0703409e0e0703509d8e0703689d0e0703789c6e01703785c0de100000000000000000074381c0d4277b81c0ce27a381c0c927c381c0c427db81c0c027f381c0bc280381c0b8281381c0b5282381c0b1282b81c0ae283381c0aa283381c0a8283381c0a5283381c0a3283381c0a0283381c09e283381c09c282b81c09a282381c098281b81c096281381c094280b81c09227fb81c09027eb81c08f27e381c08d27d381c08b27bb81c08a27ab81c088279381c087277b81c086276381c084273b81c083271381c08126a20059a7f1662954a7e274b81c0dc6829d4e7d479381c0d46a3399cc763ab95c954a9f1df4e07031d8eae571f1200e07031d8eae571ed20ce0702b95c7b386381c0ad569e8e22e0702b55a7a38b381c0ad569e8e36e0702b95c7b38fb81c07c291b81c07c294381c07d296381c07e298381c07f299b81c08029b381c08229cb81c08329e381c08529fb81c0872a1381c0882a2b81c08a2a3b81c08c2a5381c08e2a6381c0902a7381c0922a8381c0942a8b81c0972a9b81c09a2aa381c09d2aab81c0a02ab381c0a32abb81c0a62ac381c0a92acb81c0ac2acb81c0b02ad381c0b32ad381c0b62ad381c0b92ad381c0bc2ad381c0c02ad381c0c32acb81c0c72acb81c0ca2ac381c0ce2ac381c0d22abb81c0d62ab381c0da2aa3806a6ec1a93d06a0f91a73f1c4e070370e9724923f5cce070355290ff74b81c0d03a34d66b2492409d8e0703316873399c8e470477b81c0c959fc1de4e07031ce790b7a381c0c539bc41eae07030ce63167b381c0c237bb81c0c127bb81c0c127bb81c0c127bb81c0c127bb81c0c127bb81c0c227b381c0c327b381c0c527b381c0c727b381c0c827b381c0ca27b381c0cb27b381c0cb27b381c0cb27b381c0cb27ab81c0cb27ab81c0cb27ab81c0cb27a381c0cc27a381c0cc279b81c0cd279b81c0ce279381c0cf279381c0cf278b81c0d0279381c0d1279b81c0d127ab81c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨128,144,352,384,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 28312 :=
  Segment.checked (readColumns 256 0x76b81c0d2276381c0d3275b81c0d4275381c0d5274b81c0d5274b81c0d65724cdd2e07035d6e8c374b81c0d75ea1cdd2e07035d8683374b81c0d8639fcdd0e070365987c373381c0dc679e4dc4e0691dc9a8a4521d09ae721701c05cce0701bc9d4e0701b49dae0701b09e0e0701ac9e6e0701a89eee0701a49f4e0701a49fae0701a0a00e0701a0a06e0701a0a0ce0701a0a12e0701a0a18e0701a0a1ee0701a0a24e0701a4a2ae0701a8a30e0701a8a36e0701aca3ce0701b0a42e0701b4a4ae0701bca50e0701c0a56e0701c8a5ce0701d0a62e0701d8a66e0701e0a6ae0701eca70e0701f4a74e070200a78e07020ca7ce070218a82e070224a86e070230a8ae07023ca90e070248a94e070258a98e070264a9d178bb81c09d3a846230e070284ea5198cb81c0a53a9c6632e0702a4ea91a8d381c0ae3aac6a34e0702ccead1b8dbf5fae0702e12af1b8dbf5fae0702f92b13a9d47238fe7f3bddee070315ab12592bc9d8e0703352b326933d1c8e07035d2b2f61ac3d06b0ec1abb806ace070364aaae070350aa8e070340aa6e070330aa4e070324aa2e070318aa0e07030ca9ee070304a9ce0702f8a98e0702f0a96e0702e4a92e0702dca90e0702d4a8ce0702cca8ae0702c8a86e0702c0a82e0702bca7ee0702b4a7ae0702b0a76e0702aca72e0702a8a6ee0702a4a6ae0702a0a64e07029ca5ee07029ca58e07029ca52e07029ca4ce07029ca46e0702a0a40e0702a0a38e0702a4a32e0702a4a2ce0702a8a26e0702aca1ee0702b4a18e0702b8a12e0702bca0ae0702c4a04e0702cc9fce0702d09f6e0702dc9eee0703359ab937a381c0cf67af4de0e070345a2c1376381c0d46a320dd0e07036c9c8e070378800000000000000000000000001cce07032c9d6e0703109dee0702fc9e4e0702e89e8e0702d89ece0702cc9eee0702c09f0e0702b09f0e0702a89f2e07029c9f2e0702909f0e0702889f0e0702809eee0702749ece07026c9eae0702649e6e07025c9e4e0702549e0e07024c9dce0702449d6e0702409d0e0702389c8e0702309bc8a168a20596871652145d0e0703719aa954a111e2e070355a0aa5520d1f0e07032592b158a091fee07032592b158a0520ae07032190b058201214e0702c1607f387b81c0b0581fce28e0702c1607f38c381c0b0581fce3ae0701fca42e070200a4ce070200a54e070204a5ce070208a62e070208a6ae07020ca72e070210a78e070214a7ee070218a86e07021ca8ce070224a92e070228a96e070230a9ce070234aa0e07023caa4e070248aa8e070250aaae07025caaee070268ab0e070270ab2e07027cab4e070288ab6e070294ab8e0702a0abae0702acabce0702bcabce0702c8abee0702d4abee0702e0abee0702f0abee0702fcabee07030cabee070318abee070328abee070338abce070348abae07035cabae070370ab8e71adbc46b2f51ac49a4cf571b81c0db4ab49a4cf673b81c0d34aa3dddae070334ea5198cbf1f8f57abb9dce070325aa1188c3f1f8e07031529d178bbedf6e070305299168b42210fb7db81c0be5a4c5228e0702f0e8d1389b81c0b93a1c4622e0702dce811088381c0b639e43a1ce0702d0e6f2190c2e16e0702cd2610884381c0b2391446230180b81c0b1486b81c0b1285381c0b1283b81c0b1282b81c0b2281381c0b3280381c0b427f381c0b627e381c0b927d381c0bc27c381c0bf27b381c0c327ab81c0c727a381c0ca279b81c0cb279b81c0cc279381c0cd278b81c0ce278b81c0cf278381c0cf278381c0d0277b81c0d1277381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨128,144,320,352,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 27471 :=
  Segment.checked (readColumns 256 0x1e6e0703254a86379b81c0c856a00de8e070319687b37a381c0c45e1dcde8e0703158aaa551cd1e8e07031188a8541c11e8e07031188a7539b51e6e07030d86a5529a91e2e07030984a4521a11dee070345a2c26128d4666576b81c0d168b2592c160a894464674b81c0d969188dc6e070379a86036a17c5ae5d171b81c05c274381c05b276381c05a278381c05927a381c05927bb81c05827db81c05827f381c058280b81c058282381c058283b81c058285381c059286b81c059288381c05a289b81c05b28b381c05b28cb81c05d28e381c05e28fb81c05f291381c060292381c062293b81c064295381c065296b81c067297b81c069299381c06c29a381c06f29b381c07129c381c07429d381c07729e381c07a29f381c07d2a0381c0812a1381c0842a2b81c0872a3b81c08b2a4c5228e07023ce97158ab81c0933a6c5a2ce07025ce9d178bb81c09b3a7c5e2ee070280ea1188c381c0a53a846230fc7e381c0ab4a8cd269188c3f1f8e0702c16a3349a46230fc7e381c0b65a94a250fe7bb81c0bd4a94a6530077b81c0c44a94aa550275381c0cc4a940dcae070358ea5011a93f46a2f61a83b069ee31a7381c0dd2a6b81c0d92a6381c0d62a5b81c0d32a5381c0d02a4b81c0ce2a3b81c0cb2a3381c0c92a2b81c0c72a1b81c0c62a1381c0c42a0381c0c329f381c0c129eb81c0c029db81c0bf29cb81c0be29bb81c0bd29ab81c0bc299b81c0bc298b81c0bb297b81c0bb296b81c0bb295381c0bb293b81c0bb292381c0bc290b81c0bd28f381c0bd28db81c0bf28bb81c0c028a381c0c1288b81c0c3287381c0c4285381c0c6283b81c0c8282381c0ca280381c0cc27eb81c0cf27d381c0d127b381c0d4279381c0d8277381c0db275381c0de272b81c0de271381c0de271381c0de271381c0de200000000000000000000073381c0d0275b81c0c9277b81c0c4279b81c0bf27ab81c0bb27bb81c0b727cb81c0b427d381c0b127db81c0ae27db81c0ac27e381c0a927e381c0a727e381c0a427db81c0a227db81c0a027d381c09e27cb81c09c27c381c09b27bb81c09927ab81c09727a381c096279381c094278381c093277381c092275b81c090274381c08f272381c08e2702305ac8b165a2458a8816121c5d2e070371868637a381c0d663a9d4e8647e381c0cd6632994c86431188bb5daa55285881381c0c964ac9649b4da11612e07032592b25926d368f47a0da1ce0702c9648338a381c0b158a08e32e0702c5628238f381c0b158a08e46e0702c56282393b81c0b158a08e58e07020ca60e070210a68e070214a6ee070218a76e070220a7ce070224a82e07022ca88e070230a8ee070238a94e07023ca98e070244a9ee07024caa2e070254aa6e07025caaae070264aaee070270ab0e07027cab4e070288ab6e070294ab8e0702a0abae0702acabae0702b8abce0702c4abee0702d0abee0702dcabee0702e8abee0702f4abee070304abee070310abee07031cabee07032cabce07033cabae070348ab8e070358ab8e07036cab4e01acba46b0f31ab3e86a9011a8c19c6e07036ce9f0a73b81c0d43a5c39d4e07033ce912d96c49d8e07032d2892d96c59dee07032127f2c96469e2e0703152712179b81c0c337a381c0c227b381c0c027bb81c0bf27c381c0bf27cb81c0be27cb81c0be27d381c0bf27d381c0bf27db81c0c027db81c0c027e381c0c127e381c0c227e381c0c327e381c0c427e381c0c527e381c0c527e381c0c427e381c0c427db81c0c527db81c0c527d381c0c627d381c0c727cb81c0c727c381c0c827c381c0c927bb81c0ca27b381c0cb27b381c0cc27b381c0cd27bb81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨128,144,352,384,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 27086 :=
  Segment.checked (readColumns 256 0x1e2e0703389e0e07033c9dce0703409dae0703449d8e07034d448b375b81c0d455a10dd6e070355647f375381c0d65c1e8dd4e07035d7a77374b81c0d8609d0dd0e0703698c71373381c0dc649b8dc6e0703799a6c3679a85a86816e9985c8e0701949d0e07018c9d8e0701889dee0701849e4e0701809eae0701809f0e07017c9f6e07017c9fce07017ca02e07017ca08e07017ca0ce07017ca12e07017ca18e070180a1ee070184a24e070188a2ae070188a2ee07018ca34e070194a3ae070198a40e07019ca46e0701a4a4ce0701aca52e0701b4a56e0701bca5ae0701c8a60e0701d4a64e0701dca68e0701e8a6ce0701f4a72e070200a76e07020ca7ce07021ca82e070228a86e070238a8d1389b81c0913a445228e070254e95158ab81c0993a645a2ce070274e9b168b381c0a13a7c5e2ee070298ea1188c3f1f8e0702ad2a3349a46230fc7e381c0b05a94d66b198cbf1f8e0702d96a72793c4623068340200fd7ebedf2e0702f22a92994bf9e0e07030d2ab2a95401d4e07032d2ab0172b81c0d63ab3fc6aafb1aabd46a8e91aa3806a6e07036caa4e07035caa2e07034caa0e070340a9ee070334a9ce070328a9ae07031ca98e070314a96e07030ca94e070300a90e0702f8a8ee0702f0a8ce0702eca88e0702e4a84e0702e0a82e0702d8a7ee0702d4a7ae0702d0a76e0702c8a72e0702c4a6ee0702c0a6ae0702c0a64e0702bca60e0702bca5ae0702bca54e0702bca4ee0702bca48e0702c0a42e0702c0a3ce0702c4a36e0702c4a30e0702c8a28e0702cca22e0702d0a1ce0702d8a14e0702dca0ee0702e0a08e0702e8a00e0702f09fae0702f89f2e070345a2c137ab81c0d369b14de2e070359accb376b81c0d8274b81c0dc272b81c0de20000000000000000000000000000006e3345c6e0703149cce0702fc9d2e0702ec9d4e0702dc9d8e0702cc9d8e0702c09dae0702b89dae0702ac9d8e0702a49d8e07029c9d6e0702949d4e07028c9d2e0702849cee07027c9cae0702749c4e07026c9be9a16c26059a96162a505829215f2445d2e0703717a90379b81c0d760aa1508f47d381c0d1632a9548d480b81c0cb65ad96c8c483b81c0cb65ad56a8a486b81c0b55aa24e24e0702d1688838bb81c0b45a21ce38e0702cd6686390b81c0b359a18e4ae0702cd6686394b81c086297381c087299381c08829b381c08829d381c08929eb81c08a2a0b81c08b2a2381c08c2a3b81c08d2a5b81c08e2a7381c08f2a8381c0912a9b81c0922aab81c0942abb81c0962acb81c0992ad381c09c2ae381c09e2aeb81c0a12afb81c0a42b0381c0a72b0b81c0aa2b1381c0ad2b1381c0b02b1b81c0b32b2381c0b62b2381c0b92b2381c0bd2b2381c0c02b2381c0c32b2381c0c72b2381c0cb2b2381c0ce2b1b81c0d22b1b81c0d72b1381c0dc2b0b886c0ee1afbdc6bafc1ae401c6e07036ceb52e97409cee0703492af2d96c0dd6e0703312ab2d96c15dee07031d2a72d96c1de6e07030d2a1097b381c0c03a6c2df4e0702f4e950e7eb81c0ba3a3c49fee0702e0e871680b81c0b639fc6e06e0702d0e712282381c0b3382381c0b2282381c0b1282381c0b0282381c0b0282381c0af281b81c0b0281381c0b0280b81c0b2280381c0b327fb81c0b527f381c0b727eb81c0b927e381c0bc27db81c0bf27d381c0c127d381c0c427cb81c0c527c381c0c727c381c0c727bb81c0c827b381c0c927ab81c0ca27a381c0cc279b81c0cd279381c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨128,144,320,352,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 26208 :=
  Segment.checked (readColumns 256 0x7ab81c0c74f9ecdeae07031d4c7537ab81c0c7561c4deae07031d626d37ab81c0c85b241206a47a381c0c85da45226747a381c0c95faa55292491915e6e07032d86ab55a492461578b81c0ce632e974ad56a4d265f677b81c0d26430984bb5dab95c9349975ddae070359945b374b81c0da66964dc8e0703799e934995d1a05616a9505c053173b81c052275b81c051277b81c051279381c05027b381c05027cb81c04f27e381c04f280381c04f281381c050282b81c050284381c051285b81c051287381c052288b81c053289b81c05428b381c05528c381c05628db81c05828eb81c059290381c05b291381c05d292b81c05f293b81c061295381c063295b81c066296b81c069297381c06b298381c06e299381c072299b81c07529b381c07829c381c07b29db81c07f29f381c0832a044220e07021ce871188b81c08b3a2c4a24e07023ce8d1389b81c0933a4506833b9dcba5d148a381c0986a445228e070274e933b9dcba5d148a3e9f4e070289a952994c66331188c361b0983b81c0a87a5cb2590d7eb81c0ae4a5cb65b107c381c0b44a6449e6e0702ece9b1277b81c0c23a6c41d6e070328e9d0d73381c0d53a742869d051a6bfc698f81a63bc696e71a5388692e070378a90e07036ca8ee070360a8ce070358a8ae07034ca88e070344a86e07033ca82e070338a80e070330a7ee07032ca7ae070324a78e070320a74e07031ca70e070318a6ee070314a6ae070310a66e070310a62e07030ca5ee07030ca5ae07030ca54e07030ca4ee07030ca48e070310a44e070310a3ee070314a38e070318a32e07031ca2ce070320a26e070324a1ee070328a18e070330a12e070334a0ce07033ca06e0703449fee07034c9f8e0703509f2e0703589eae0703649e2e0703709d8e0703789cee0703789c4e0703789c4e0703789c4e070378800000000000000000000000001c6e0703249cce07030c9d2e0702fc9d6e0702f09d8e0702e09dae0702d49dce0702c89dee0702c09dee0702b49dee0702ac9dee0702a49dce07029c9dae0702949d8e0702909d6e0702889d4e0702849d0e0702809cce0702789c8e0702749c4e0702709bc9b16ca685a099162a6057c9715ca5456a94175381c0db59a50deae07035d649337eb81c0d25b248e08e0703317aa753a45216e07033198c2612e170a4522693490788b81c0b75ba8d46994ca3962ee0702dd6e8d38e381c0b65b22ce42e0702d96c8b393381c0b55aa28e56e0702d56a8a397b81c0b55aa28e68e0702d96c8b39c381c08c29e381c08d29fb81c08e2a1381c08f2a3381c0902a4b81c0922a6381c0932a7381c0952a8b81c0962aa381c0982ab381c09a2ac381c09b2ad381c09e2ae381c0a12af381c0a32afb81c0a62b0381c0a92b0b81c0ac2b1381c0af2b1b81c0b22b1b81c0b52b2381c0b82b2381c0bb2b2b81c0be2b2b81c0c22b2b81c0c52b2381c0c82b2381c0cc2b2381c0cf2b1b81c0d32b1381c0d72b0b81c0db2b03806bee71af3c06b8f91ad4006b1071aac39c8e070368ea51474381c0d33a7469d6e070338e932077381c0ca3a1c9de0e070318de4e0703109e8e0703049ece0703009f0e0702f89f2e0702f49f6e0702f09f8e0702f09fae0702ec9fce0702ec9fee0702eca00e0702eca00e0702f0a02e0702f0a02e0702f4a02e0702f8a04e0702f8a04e0702fca04e0702fca02e0702fca02e0702fca02e0702fca00e070300a00e0703009fee0703049fce0703089fae07030c9fae0703149f8e0703189f6e07031c9f4e0703209f4e070324a792c7cb81c0ca3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨128,136,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27640 :=
  Segment.checked (readColumns 256 0x7ab81c0c927a381c0ca4b218de4e070331407d378b81c0cd539dcde0e0703395a73378381c0cf599bcddee070341706c377b81c0d25e1a4ddce07034d8266376b81c0d562190dd6e07036190954a9851d0e07036996954a97d1c8e0703799c5d36a1705ba5a172381c059274381c058275b81c057277b81c056279381c05527ab81c05427c381c05427db81c05427f381c054280b81c054281b81c054283381c054284b81c055286381c055287381c056288b81c05728a381c05828b381c05928cb81c05a28db81c05c28f381c05d290b81c05f291b81c061293381c063294381c065295381c068296381c06a297381c06d298381c070299381c07329ab81c07629bb81c07a29d381c07d29eb81c0802a044220e070210e851188b81c0883a244a24e070230e8d1389b81c0903a445228e070250e93148a381c0993a5cf67b30984562ae0702756993198c5a2cfb7db81c0a25a74ca65178bc2612fb7db81c0a76a7cae570880381c0ad4a84b65b0b7cb81c0b34a9435e8e0702e4ea50c78381c0c13a9c25d6e070324ea90573381c0d53aa4006a8f91a9bc06a6e71a93846a4e070374aa2e070364aa2e070358aa0e07034ca9ee070344a9ce070338a9ce070330a9ae070324a98e07031ca94e070314a92e07030ca90e070304a8ee070300a8ae0702f8a88e0702f4a84e0702eca80e0702e8a7ee0702e4a7ae0702e0a76e0702dca72e0702d8a6ee0702d4a68e0702d4a62e0702d0a5ee0702d0a58e0702d0a52e0702d0a4ce0702d4a48e0702d4a42e0702d4a3ce0702d8a34e0702dca2ee0702e0a28e0702e4a22e0702e8a1ce0702eca14e0702f0a0ee0702f8a06e0702fc9fee070345a2c237e381c0d369b14df0e070355aaca37a381c0d4277b81c0d9275b81c0dc273381c0dd20000000000000000000000000000000006c3245bcc11702f05c4e0702e49c6e0702d49c8e0702c89c8e0702c09c8e0702b49c8e0702ac9c6e0702a49c4e07029c9c0a516fa8c5baa216ca805a89f1652745849b15ea645cee0703716e99379b81c0d75a264df6e07034d6697381381c0ce5ba58e12e07031984ab55a5121ee0703359ab95ca994c9258a381c0b85c291489a4d241634e0702dd6e8e38fb81c0b75ba34e48e0702d96c8b394381c0b65b22ce5ae0702d56a8a398b81c0b55aa28e6ce07022ca74e07022ca7ae070230a82e070230a8ae070234a90e070238a98e07023ca9ee070240aa4e070244aaae07024caaee070254ab2e070258ab8e070260abce07026cabee070274ac2e070280ac6e070288ac8e070294acae0702a0acce0702acacee0702b8ad0e0702c4ad2e0702d0ad2e0702dcad4e0702e8ad4e0702f4ad4e070300ad4e070310ad4e07031cad4e07032cad4e070338ad2e070348ad2e070358ad0e070368acee01b33986caf01b1be46c50071381c0dd3b0419d0e070348ebd0a76381c0cb3adc39dee070318eb31179381c0c13ab4d269137ab81c0bd4a94d269167c381c0ba4a7cd2691a7db81c0b74a5cd2691d7eb81c0b54a3489fee0702c8e812980b81c0b0381381c0af282381c0ad282381c0ac282b81c0ab282b81c0aa283381c0aa283381c0aa283381c0aa282b81c0ab282b81c0ac282381c0ad282381c0af281b81c0b1281b81c0b3281381c0b5280b81c0b8280b81c0bb280381c0bd27fb81c0bf27fb81c0c027f381c0c127eb81c0c227e381c0c427db81c0c527d381c0c627cb81c0c827c381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨136,144,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27545 :=
  Segment.checked (readColumns 256 0x7bb81c0c827b381c0c927a381c0cb279b81c0cc4ca0cde2e070335447b378381c0ce549d8ddee0703415e72377b81c0d15a1b8ddce07034d726b376b81c0d45f24d2668476381c0d661198dd4e0703658c954a98d1cee07036d92954a9851c4e06697c9a85d16e9705c6e0701689cee0701649d6e0701609dce07015c9e2e0701589e8e0701589eee0701549f4e0701549fae070154a00e070154a06e070154a0ae070154a10e070158a16e070158a1ae07015ca20e070160a26e070164a2ae070168a30e07016ca34e070174a3ae070178a40e070180a44e070188a4ae070190a4ee070198a52e0701a4a56e0701aca5ae0701b8a5ee0701c4a62e0701d0a68e0701dca6ce0701eca72e0701f8a78e070208a7f0f87b81c0853a0c4220e070224e871188b81c08d3a2c4a24e070244e8d1389b81c0953a44ee772e9745228e0702696952f97c562ae07027929730984562afa7d381c0a35a6cc663168b42210fb7db81c0a96a74ae57097f381c0ae4a7cb65b0c7c381c0b44a8c35e6e0702ecea50c77b81c0c23a9c25d4e07032cea70472b81c0d83a9bfc6a6f81a9bb86a4e51a93806a2e070370aa2e070364aa0e070354a9ee07034ca9ee070340a9ce070334a9ae07032ca98e070320a96e070318a94e070310a92e070308a8ee070300a8ce0702fca8ae0702f4a86e0702f0a84e0702e8a80e0702e4a7ce0702e0a78e0702dca74e0702d8a70e0702d4a6ce0702d0a68e0702d0a62e0702cca5ce0702cca58e0702cca52e0702cca4ce0702cca46e0702cca40e0702d0a3ae0702d0a34e0702d4a2ee0702d8a28e0702dca22e0702e0a1ae0702e4a14e0702e8a0ce0702f0a06e0702f49fee070341a0bf37db81c0d168b08deee07034da6c6379b81c0d76bb34ddee0703609d4e0703709cae07037880000000000000000000000000000000001a8ca16db045bcbd1702e45c0b51702c85c0b01702b45c0ab1702a45bea716ea945b4a416b28859ea116327c57e9d15ca6c5d4e07036d689b37a381c0d65826cdf8e070349609a381b81c0cd5a260e14e0703197eaa55255220e0703359aba5d29d4e9d4ea4da2ae0702e572a552a6d369158db81c0b85c23ce40e0702dd6e8d392b81c0b65b230e52e0702d96c8b397381c0b65b22ce64e0702d56a8a39b381c08b29d381c08b29f381c08c2a1381c08d2a3381c08d2a4b81c08e2a6381c08f2a8381c0902a9b81c0912ab381c0932ac381c0942adb81c0962aeb81c0982afb81c09b2b0381c09d2b1381c0a02b2381c0a22b2b81c0a52b3381c0a82b3b81c0aa2b4381c0ad2b4b81c0b02b5381c0b32b5b81c0b62b5b81c0ba2b5b81c0bd2b6381c0c02b6381c0c32b6381c0c72b5b81c0ca2b5b81c0ce2b5b81c0d22b5381c0d62b4b81c0da2b43806cee61b33c46caf91b1c01c8e070364ec30674b81c0d03afc25dae070328ebb0c78381c0c43adcd2690e7a381c0c04ac4d269117bb81c0bc4aacd269137d381c0b94a94d269167eb81c0b64a7469fee0702cce951e80b81c0b13a2c8e06e0702bce7f2a82b81c0ad383381c0ac283381c0ab283b81c0aa283b81c0a9284381c0a8284381c0a8283b81c0a8283b81c0a9283381c0aa283381c0ab282b81c0ad282381c0ae282381c0b1281b81c0b3281381c0b6280b81c0b9280381c0bc27fb81c0be27f381c0c027f381c0c127eb81c0c227e381c0c327db81c0c527d381c0c627cb81c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨128,136,320,352,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 26757 :=
  Segment.checked (readColumns 256 0x7db81c0be541a0df4e0702f95c6537d381c0bd5a984df4e07030180b05827d3e5e57cb81c0bf5fa793c5b47c381c0bf5fa753a5947bb81c0be5f26d365647b381c0cf67af57a9a4d1515eae07033d9ebd5ea653252579381c0ce673158abc5e2613050677b81c0d36613cdd6e0703659c4d372b81c0dd682391c4b46a1285be49173381c048275381c047277381c047279381c04627ab81c04627cb81c04527e381c04527fb81c045281381c046282b81c046284381c046285b81c047286b81c048288381c049289b81c04a28ab81c04b28c381c04c28d381c04e28e381c04f28f381c051290b81c053291b81c055292b81c057293b81c059294381c05c294b81c05f295381c062295b81c065296381c068297381c06b297b81c06e298381c072299381c07629ab81c07929cc8a450c86381c07d49dc92490d86b81c08149ec964b0e87381c08649f49a4d0f87b81c08a4a04d2692894472391088381c08f6a0cb65b1a88381c0944a14c2611e84b81c0994a1c8a08e07027ce8b237fb81c0a53a3489f6e0702ace8f207c381c0b13a4479e8e0702e0e931b78381c0c03a5459d8e070324e971173b81c0d43a6428697041a5bf4696f51a53b8694e91a4b94690e21a438068ee070370a8ce070368a8ae070360a88e070358a86e070354a84e07034ca82e070344a80e070340a7ce07033ca7ae070334a76e070330a74e07032ca70e070328a6ce070328a6ae070324a66e070320a62e070320a5ee070320a58e070320a54e070320a4ee070320a48e070320a44e070324a3ee070324a38e070328a32e070328a2ce07032ca26e070330a20e070334a1ae070338a14e070340a0ee070344a08e07034ca00e0703509fae0703589f2e0703689eae0703709e0e0703709d8e0703709cce371b81c0db372381c0dc271b81c0dd2000000000000000000000000000006cb2c5bcc51703005c4e0702f09c8e0702e49cae0702d49cae0702cc9cae0702c49cae0702b89cae0702b09c8e0702ac9c6e0702a49c6e0702a09c0a61702945bca416da8c5b0a216a284598a1161a805749f15a27c5d0e07037158a137ab81c0d627f381c0d2282b81c0ce286381c0c9289b81c0c25aaa5529c48cb81c0bc5e2a954a150a6163ce0702ed76a85427d3e95592381c0ba5d29d4e9d4ea613093694b81c0b95ca954a9b4da592c944a245e5ce0702e17090399381c0b85c23ce6ee0702e1708f39db81c0b85c23ce7ee0702e1708f3a1b81c0902a3381c0922a4b81c0932a6b81c0942a8381c0952a9b81c0972aab81c0982ac381c09a2adb81c09c2aeb81c09d2afb81c09f2b0b81c0a22b1b81c0a52b2381c0a72b2b81c0aa2b3b81c0ad2b4381c0b02b4b81c0b32b4b81c0b62b5381c0b92b5381c0bc2b5b81c0bf2b5b81c0c22b5b81c0c52b5b81c0c92b5b81c0cc2b5381c0d02b5381c0d32b4b81c0d72b4381c0db2b3b806cce41b23ac6c6f31b0bec6bf021ae42dc4e070370eb31374b81c0d23ab469dae070330ea52178381c0c73a64a1e6e07030ce89337ab81c0c037bb81c0be27cb81c0bb27db81c0b927eb81c0b827fb81c0b7280381c0b6280b81c0b5281b81c0b5282381c0b5282b81c0b4282b81c0b5283381c0b5283b81c0b5283b81c0b6283b81c0b7283b81c0b7284381c0cc662e0e10e07033198b8384381c0cc6630984b8484381c0b9283b81c0b9283381c0ba283381c0ba282b81c0bb282c0200fb7dbc9e4e0702f1608e0702f8a06e0702fca06e070300a04e070308a8f2e81381c0c33a749604e070310ea71e81381c0c53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨136,144,320,352,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 26529 :=
  Segment.checked (readColumns 256 0x7db81c0c14e1c0df4e070305466b37d381c0c25419cdf2e0703095c894498d1f2e07030d668a451811f0e0703116ea150a29145d57bb81c0c55e291488b459695ece07031d7eb359a994c8c461619eae07032984b55aa9d4e8c461599e8e0703398abe5f2dd6ea954a351a54778b81c0d163948ddce0703599450375381c0da662351a4e4713819e4d26a92c5c04a173381c049275381c049277381c048279381c04727ab81c04727c381c04727e381c04627fb81c046281381c047282b81c047283b81c047285381c048286b81c049287b81c04a289381c04b28a381c04c28bb81c04d28cb81c04f28db81c05028f381c052290381c054291381c056292381c058293381c05a293b81c05d294381c060294b81c062295381c066295b81c069296381c06c297381c06f297b81c073298b81c07729a381c07a29c48a450c86381c07e49d48e470d86b81c08249dc92490d86b81c08749ecde6f3198c964b198cc3a1ce07022de7f3399c9e4f1b8dc3e1ee070241a812d96c6a1ee070255285309847a10e0702692872281b81c0a03a2489fee070298e8d217db81c0ac3a3c81eee0702c8e911d79b81c0b93a4c65e0e070304e951575b81c0ca3a5c3dcae07035ce97091a5c0c694fb1a53cc692ed1a4ba0690e41a438468ee070378a8ce070370a8ce070364a8ae07035ca88e070354a86e07034ca84e070348a80e070340a7ee07033ca7ce070334a78e070330a76e07032ca72e070328a70e070324a6ce070320a68e070320a66e07031ca62e07031ca5ce070318a58e070318a52e070318a4ee070318a48e07031ca42e07031ca3ee07031ca38e070320a32e070324a2ce070324a26e070328a20e07032ca1ae070334a14e070338a0ee07033ca08e070344a00e0703489fae0703509f2e07035c9eae07036c9e2e0703709dae0703709d0e0703709cae271381c0dc371b85c0de20000000000000000000000000000006a3345b6c416f2fc5c0bb1702e05c4e0702d49c4e0702c89c4e0702c09c4e0702b89c4e0702b09c0ab1702a45bea816ea985b6a516ca905aaa416828c58ea315f28856ca2157a885d6e0703689eee0703549fee070348a0ee070334a1ce070324a28e0703095ea753a7d234e0702f57aac5628d469a590381c0bb5daa552a05025964ae0702e97494395381c0b95ca48e5ee0702e17090399b81c0b85c23ce70e0702e1708f39e381c0b85c23ce80e0702e1708f3a2381c0902a3b81c0912a5b81c0922a7381c0932a8b81c0952aa381c0962abb81c0982acb81c0992ae381c09b2af381c09d2b0381c09f2b1381c0a22b2381c0a42b2b81c0a72b3b81c0aa2b4381c0ac2b4b81c0af2b5381c0b22b5b81c0b52b5b81c0b82b6381c0bb2b6381c0be2b6381c0c12b6381c0c52b6381c0c82b6381c0cb2b6381c0cf2b5b81c0d32b5b81c0d62b5381c0da2b4b806d0e41b33a86caf21b1bec6c3021afc29c8e070364eb91275381c0d03acc65dae070328eab1f78b81c0c63a8495e6e070308e952d7b381c0bf37c381c0bc27d381c0ba27e381c0b827f381c0b727fb81c0b6280b81c0b5281381c0b4281b81c0b4282381c0b3282b81c0b3283381c0b3283b81c0b4283b81c0b4283b81c0b5284381c0b6284381c0b6284381c0b7284381c0cc662e0e10e0702e0a10e0702e0a0ee0702e4a0ce0702e4a0ce0702e8a0ae0702eca08e0702f0a08e0702f8a06e0702fca04e070300a02e070308a02e07030ca952b80381c0c43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨128,144,352,384,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26517 :=
  Segment.checked (readColumns 256 0x1f4e0703149f0e07031d267b37b381c0c84d9d0de8e070329426f379381c0cc539acde2e0703395668377b81c0cf58194ddce0703456862376b81c0d35c180dd8e070359788d469751d4e070361808e4716d1d0e070369888f479651c6e0703798e573659545a45416d1485c051173381c050275381c04f276b81c04f278381c04e279b81c04e27b381c04d27cb81c04d27db81c04d27f381c04d280b81c04e281b81c04e283381c04f284381c050285b81c051286b81c052288381c053289381c05428a381c05528bb81c05728cb81c05928e381c05a28f381c05c290b81c05f291381c061292381c064292b81c067293381c06a294381c06d294b81c070295b81c074297381c077298b81c07b29b42e16e0701f8e730c86381c08239e43a1ce070218e7d0f87b81c08a3a04ea75349a4a2511088381c08f6a14d66b2994c4622e07024d68b2b95c4a24e07026128f2d96c4e26f97cb81c09d5a4cb2591083381c0a24a5c5600e0702a0e9b157db81c0ae3a7c51eee0702d4ea11279381c0bd3a9441dce070318ea50c73b81c0d23a9c206a7031a9bf46a4f61a93b86a2e81a8b8c6a0e01a8381c0db2a7b81c0d82a7381c0d52a6b81c0d32a6381c0d02a6381c0ce2a5381c0cc2a4b81c0ca2a4381c0c82a3b81c0c62a3381c0c42a2381c0c32a1b81c0c12a0b81c0c02a0381c0bf29f381c0be29e381c0bd29d381c0bc29c381c0bb29ab81c0bb299b81c0ba298381c0ba296b81c0ba295b81c0ba294381c0ba292b81c0bb291381c0bb28fb81c0bc28e381c0bc28cb81c0bd28ab81c0be289381c0bf287b81c0c0285b81c0c1284381c0c3282381c0c4280b81c0d369b14dfae070355aac937cb81c0d027ab81c0d7278381c0da275b81c0dc273381c0de200000000000000000000000000000000000000000065af8598bb1652e458eb71612dc4000001d8e0703689eee0703549fee070348a0ee070338a1ae070324a26e07030ca32e070301809f38fb81c0bd5ea68e48e0702f17897394b81c0bb5da54e5ce0702e97493399381c0ba5d24ce6ee0702e5729239db81c09229fb81c0932a1b81c0932a3b81c0932a5b81c0942a7381c0942a8b81c0952aab81c0962ac381c0972ad381c0982aeb81c0992afb81c09b2b0b81c09d2b1b81c0a02b2b81c0a22b3381c0a52b4381c0a72b4b81c0aa2b5381c0ad2b5b81c0b02b6381c0b32b6b81c0b62b7381c0b92b7381c0bc2b7381c0bf2b7b81c0c32b7b81c0c62b7b81c0ca2b7b81c0cd2b7b81c0d12b7381c0d52b7381c0d92b6b81c0de2b63906d6ec1b53d06d2fb1b44086cd0872b81c0d93b2435d4e070338ec51177b81c0c83afc55e4e070308eb9187b381c0be3ad46df2e0702e8ead399cc75f8e0702dd2a7399cc81fee0702d129f399cc9202e0702c5295399cca208e0702bd2892d83381c0ac384381c0ab284b81c0a9285381c0a7286381c0a6286b81c0a5286b81c0a4287381c0a4287381c0a4286b81c0a4286b81c0a5286b81c0a6286b81c0a7286381c0a9286381c0aa285b81c0ad284b81c0b0284381c0b3283b81c0b5283381c0b8282b81c0b9281b81c0bb281381c0bd280b81c0bf27fb81c0c027f381c0c227e381c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨128,136,352,384,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 28248 :=
  Segment.checked (readColumns 256 0x7eb81c0c14e1b8df6e070309426a37cb81c0c453198deee070319566337ab81c0c857980de8e070329665d379b81c0cc5b96cde4e070339768a451611e0e0703417e8b459591dee07034d848b459511dae0703598a8c461491d4e0703659051372381c0dd6613cda64d16d9305c4e07012c9cce0701289d4e0701249dce0701209e2e0701209e8e07011c9eee07011c9f4e07011c9f8e07011c9fee07011ca04e070120a08e070120a0ee070124a14e070124a18e070128a1ee07012ca22e070130a28e070138a2ce07013ca30e070140a36e070148a3ae070150a40e070158a44e070160a48e070168a4ce070174a4ee070180a52e07018ca54e070198a58e0701a4a5ce0701b0a62e0701c0a68e0701cca6f0b85b81c07739d4361ae0701ece790e87381c07f39f4e271329949a4d0f87b81c0836a04d269289444220e07021d685359aca6531188b81c08c5a2cae571289381c0904a3cb65b1389b81c0954a4cbe5f1686b81c09a4a5c660ce070280e9b1980b81c0a63a7c5df8e0702b0ea1147c381c0b33a8c45e6e0702ecea50e77381c0c53a9c25d0e070344ea7031a9bf06a6f51a9bb86a6e91a93946a4e11a9381c0de2a8b81c0db2a8381c0d82a8381c0d62a7b81c0d32a7381c0d12a6b81c0cf2a6381c0cd2a5b81c0cb2a5381c0c92a4b81c0c72a3b81c0c62a3381c0c42a2381c0c32a1b81c0c12a0b81c0c029fb81c0bf29f381c0be29e381c0bd29cb81c0bc29bb81c0bc29ab81c0bb299381c0bb297b81c0bb296b81c0bb295381c0bb293b81c0bb292381c0bc290b81c0bc28f381c0bd28db81c0bd28c381c0be28a381c0bf288b81c0c0287381c0c1285381c0c2283b81c0c4281b81c0d369b18dfee070355aaca37db81c0d127b381c0d7279381c0d9276b81c0db273b81c0dc200000000000000000000000000000000000000000662f859eb91682d859eb31672c0598ae164ab0588ab15f2a4570a815929c5d4e07036c9ece0703549fee070344a0ee070334a1ce070320a28e07030ca34e07030d86b45a2b55aa5590381c0bf5fab95ca65327564ae0702f57aab55a89449e4f265a54e07025ca5ee070254a68e07024ca70e070248a7ae070244a82e070244a8ae070248a90e070248a98e07024caa0e070250aa6e070250aace070254ab2e070258ab8e070260abce070264ac2e07026cac6e070274acae07027cacee070284ad2e070290ad4e07029cad8e0702a4adae0702b0adce0702bcadee0702c8ae0e0702d4ae2e0702e0ae2e0702ecae4e0702f8ae4e070304ae4e070310ae4e070320ae4e07032cae4e07033cae4e07034cae2e07035cae2e07036cae0e01b7b906dceb1b6bc86d8fa1b5409c6e07036ced10975381c0ce3b3439dee07031cec91379b81c0c13b0c5deee0702f0ebf1a7d381c0b73ae479fce0702d0eb12180381c0b03aac9606e0702b4ea12983381c0ab3a5cba10e0702a0e853785381c0a6385b81c0a4286b81c0a3287381c0a1287b81c0a0288381c09e288b81c09e288b81c09d288b81c09d288b81c09d288b81c09d288b81c09e288381c09e288381c0a0288381c0a1287b81c0a5287381c0a9286381c0ad285b81c0b0285381c0b3284b81c0b5284381c0b7283381c0b9282b81c0bb282381c0bd2a2cd204e0702fce9b2b80b81c0c13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨136,144,352,384,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 28094 :=
  Segment.checked (readColumns 256 0x1fee0703011e7937eb81c0c14b9c8df6e07030d3a6d37cb81c0c5511a4deee0703194e6637ab81c0c856188de8e0703296060379381c0cc5a174de2e07033d7089449691e0e070345788a451611dce070351808b459591d8e070359868c461511d2e0703698e52371381c0de66140da64f16d9385c04c173381c04b274b81c04b276b81c04a278381c049279b81c04927b381c04827cb81c04827e381c04827f381c048280b81c049281b81c049283381c04a284b81c04a285b81c04b287381c04c288381c04d289381c04f28ab81c05028bb81c05128d381c05328e381c05528f381c057290b81c059291b81c05b292381c05e293381c061293b81c064294381c067295381c06a296381c06d297381c071299381c07429ac2a14e0701e0e710c86381c07c39cc3218e070200e770d86b81c08439f4ca65269343e1ee070221681289444220e0702352872a9544622e07024528b2b95c4a24e0702592911985381c09c3a546a08e070284e991980381c0a73a745df6e0702b8e9f147bb81c0b53a8445e4e0702f4ea30d76b81c0c73a9421cce070354ea5021a93ec6a4f41a93b46a4e81a93906a2e01a8b81c0dd2a8381c0da2a8381c0d72a7b81c0d52a7381c0d22a6b81c0d02a6381c0ce2a5b81c0cc2a5381c0ca2a4b81c0c82a4381c0c62a3b81c0c52a2b81c0c32a2381c0c22a1381c0c02a0381c0bf29fb81c0be29eb81c0bd29db81c0bc29cb81c0bb29b381c0bb29a381c0ba298b81c0ba297b81c0ba296381c0ba294b81c0ba293381c0ba291b81c0ba290381c0bb28eb81c0bb28d381c0bc28bb81c0bc28a381c0bd288b81c0be286b81c0bf285381c0c1283381c0c2281381c0d269310dfce070351a8c737d381c0d66b330dece0703549e2e0703649d8e07036c9cce0703748000000000000000000000000000000000000000000190bc164ae0590b51632cc584b115eac056ab010076b81c0d927c381c0d4280b81c0d0284381c0cc287b81c0c828ab81c0c328db81c0b2290b81c0c0602c160a85429148a0693381c0be5f26ce56e070260a60e070254a6ae070250a72e070248a7ae070248a84e070248a8ce070248a92e070248a9ae07024caa2e070250aa8e070250aaee070254ab4e070258abae07025cac0e070264ac4e07026cac8e070270acce07027cad0e070284ad4e070290ad6e070298adae0702a4adce0702b0adee0702b8ae0e0702c4ae2e0702d0ae4e0702dcae4e0702e8ae6e0702f4ae6e070304ae8e070310ae8e07031cae8e07032cae8e07033cae6e070348ae6e070358ae4e070368ae4e01b8b906e0eb1b7bcc6dafb1b6409cae07035ced50975b81c0cc3b4439e0e070314ecd127a381c0bf3b2455f0e0702ecec3187db81c0b63af46dfee0702cceb71e81381c0af3ac4f2792182b81c0ac4aa4f2792483b81c0aa4a84f2792884b81c0a74a54ee772d85b81c0a54a14d61ae07028ce1ce070284a20e070280a22e070278a22e070274a24e070270a24e07026ca24e07026ca24e07026ca22e07026ca22e07026ca22e07026ca20e070270a20e070278a1ee070288a1ae0702a0a18e0702b0a16e0702bca14e0702c8a12e07032994b4383b81c0b6283381c0b8282b81c0ba281b81c0bc281381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨128,144,384,416,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 28090 :=
  Segment.checked (readColumns 256 0x77381c0d3276b81c0d4276381c0d5275b81c0d6275381c0d6274b81c0d7274381c0d8273b81c0d9273381c0da272b81c0db272381c0dc271b81c0dd5ba50d808d163a2059e8416b2045bc7e171b81c07c273b81c07a274b81c078276381c076277b81c075279381c07427a381c07327bb81c07227d381c07127eb81c071280381c071281381c070282b81c070284381c071285b81c071287381c071288b81c07228ab81c07328c381c07428db81c07428fb81c076291381c077293381c079294b81c07b295b81c07d297381c080298381c082299b81c08529ab81c08729c381c08a29db81c08d29eb81c0902a0381c0932a1381c0962a2b81c0992a3b81c09c2a54562ae070280e99168b381c0a33a745e2ee07029ce9f178bb81c0ab3a8c6230e0702c0ea5198cbf1f8e0702d52a7198cbf1f8e0702e92a91a8d3f5fae0702fd2ab379bc6a34fd7ebd5eaee77381c0c67ab4964af475b81c0cd4abc9a4cf572381c0d74ac3dc6b0f41ac3b06b0e070378ab0e070360aaee07034caaee07033caace07032caaae07031caa8e070310aa6e070304aa4e0702f8aa2e0702ecaa0e0702e4a9ee0702d8a9ce0702d0a98e0702c4a96e0702bca92e0702b4a90e0702aca8ce0702a4a88e0702a0a86e070298a82e070290a7ee07028ca7ae070288a74e070280a70e07027ca6ae07027ca64e070278a5ee070278a5ae070278a54e070274a4ce070274a46e070274a40e070274a3ae070278a34e070278a2ce07027ca26e07027ca1ee070280a18e070284a10e070284a0ae070288a02e0702909fae0702949f2e07031188a737ab81c0c562aa4de2e0703198cac376381c0d46a32190af473381c0db6d361b0d56ab2994b366bae05a2bd168310400000000000000000000000000000001bcca171b81c0c2273381c0bd273b81c0b8274b81c0b4274b81c0b1274b81c0ae274b81c0ab274b81c0a8274381c0a5273381c0a3272381c0a0271381c09d26f26c5a698165a5858e931622445cee0703758eac562411e0e07035d96ad56a391eee070359accb65ad96ca150a5d2e8c77eb81c0cb65ad56a8a481381c0cb65ad56a89483b81c0b45a21ce18e0702cd6686388b81c0b359a14e2ce0702cd668538d381c0b359a14e3ce070214a46e070214a4ee070218a56e070218a5ee070218a64e07021ca6ce070220a74e070220a7ae070224a80e070228a88e07022ca8ee070230a94e070234a9ae07023ca9ee070240aa4e070248aa8e070250aace070258ab0e070260ab2e070268ab6e070274ab8e070280abae07028cabee070298ac0e0702a4ac0e0702b0ac2e0702bcac4e0702c8ac4e0702d4ac6e0702e4ac6e0702f0ac6e070300ac8e070310ac8e070320ac6e070330ac6e070340ac6e070350ac4e070368ac4e31b0bc06c0f31afca250f271b81c0db4af4a250f274b81c0d24ae47a3cff7fbddeeef77b81c0cb6adc763afe7f381c0c64acc7238fe7f381c0c14ac47238fe7f381c0bd4ab46e36e0702e4ea91a8d381c0b63a8c6230e0702cce9f178bb81c0b03a6381c0ae2a4b81c0ac2a3381c0a92a1b81c0a729fb81c0a629db81c0a429bb81c0a2299b81c0a1296b81c0a0294381c09f291381c09d28eb81c09c28cb81c09b28a381c09a288381c099285b81c097283b81c097282381c099280381c09b27eb81c09e27d381c0a827bb81c0b927a381c0c2279381c0c8278381c0cc277381c0cf276b81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨128,144,384,416,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26721 :=
  Segment.checked (readColumns 256 0x1e4e07033c9e2e0703409dee0703449dce07034c9dae0703509d6e0703549d4e0703589d2e07035c9d0e0703609cce0703654891372b81c0db57a1cdc6e0703716e82371381c0de5f1f4d8a7a1669d85a67416d9c85c070172b81c06e274381c06c275b81c06b277381c06a278381c069279b81c06827ab81c06727c381c06727d381c06727eb81c067280381c067281381c067282b81c068284381c068285381c069286b81c06a288381c06a289b81c06b28b381c06d28cb81c06e28e381c07028fb81c072291381c074292381c077293381c079294381c07c295381c07f296b81c081298381c084299b81c08729b381c08b29d381c08e29ec3a1ce070244e811088381c0953a144622e070260e8b1289381c09c3a3c4e26e070280e91148a381c0a43a54562ae0702a0e993e9f4c663168b3edf6e0702b5a9b3198c5a2cfb7db81c0b25a7cce67178bc261302813edf6e0702ddea12793bfdeae0702f52a32994c05dee0703112a72a95409d4e0703312a90272b81c0d63aabfc6aafb1aabd46aae91aab806aae070368aaae070354aa8e070348aa6e070338aa6e07032caa4e070320aa2e070314aa0e070308a9ee0702fca9ce0702f4a9ae0702eca98e0702e0a94e0702d8a92e0702d0a8ee0702c8a8ce0702c4a88e0702bca86e0702b4a82e0702b0a7ee0702a8a7ae0702a4a76e0702a0a70e07029ca6ce070298a66e070298a60e070298a5ce070294a56e070294a50e070294a4ae070294a44e070294a3ce070298a36e070298a30e070298a2ae07029ca22e0702a0a1ce0702a0a14e0702a4a0ce0702a8a06e0702ac9fee07031d8ead37db81c0c8642bcdece07032592b1379381c0cb65ad4ddae07035daecd66ae51cee070371aabf30000000000000000000000000000000000000000006a3145aac016b2f05a8ba1682e0590b615ead44168ad159aa055ca8174381c0dc56298de2e07036160a237c381c0d45caad569d47fb81c0ce60268e08e0703399cc562aed7696585381c0ba5d24ce1ee0702e5729138a381c0b85c23ce32e0702dd6e8e38f381c0b75ba34e44e0702d96c8c393b81c0b65b230e56e070230a5ee070230a66e070234a6ee070234a76e070238a7ce070238a84e07023ca8ae070240a92e070240a98e070244a9ee070248aa4e070250aaae070254aaee07025cab2e070264ab6e07026cabae070274abee07027cac0e070284ac2e070290ac6e07029cac8e0702a8acae0702b4acce0702c0acce0702ccacee0702d8acee0702e8ad0e0702f4ad0e070300ad0e070310ad0e070320ad0e070330ad0e070340ad0e070350acee070364acee01b33ac6caf41b23e86c6fc71b81c0da3b0cba5cfc74381c0d14b04ba5cfd76b81c0ca4af4b65afd79b81c0c54ae47a3cff7fbbddee0703016b51d8ec361afe7f381c0bc5ac472390d86bf9fce0702e16ad1b8dbf5fae0702d52a91a8d381c0b23a8c6230e0702bce9d178bb81c0ac3a5c562ae0702a8e8f1389b81c0a83a1c4622e070298e7d0f87b81c0a439bc2e16e070288e5d0783b81c0a1390b81c09f28d381c09e28b381c09d28a381c09c288b81c09b287b81c09a286b81c099285381c098283b81c096282b81c097281381c09a280381c0a027eb81c0ac27db81c0b627cb81c0bc27bb81c0c227ab81c0c627a381c0c9279b81c0cb278b81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨128,144,416,448,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 28182 :=
  Segment.checked (readColumns 256 0x9d4361ae070324e730c86381c0cc39c411f4e07033ce6d0979381c0d139a42ddce070350e650c75b81c0d6397c39d2e070360e571073b81c0d9392c59cce070368dcae07036c9c8e0703709c6e0703748000166a2160a5c59691169a305b889171381c086272b81c083274381c081275381c080276b81c07e278381c07d279381c07c27ab81c07c27c381c07b27db81c07b27f381c07b280b81c07b282381c07b283b81c07b285381c07c286b81c07c288b81c07d28ab81c07e28cb81c08028e381c08228fb81c084290b81c086292381c089293b81c08b295381c08d296b81c090298381c09229a381c09529bb81c09829d381c09b29eb81c09d2a044220e070280e871188b81c0a43a2c4a24e07029ce8f1389b81c0ab3a4c5228e0702b8e97158ab81c0b23a645a2cfb7db81c0b74a750281329945e2efb7db81c0bc6a7c5e2efb7db81c0c14a84d269188c3f1f8f57abb9dce07031dea524923d9d4e0703392a72592bddc8e07035d2a8f81aa3d46aaee1aab806aae070364aaae070350aaae070340aaae070330aa8e070320aa8e070310aa8e070304aa6e0702f4aa6e0702e8aa4e0702dcaa2e0702d0aa0e0702c4a9ee0702bca9ce0702b4a98e0702a8a96e0702a0a92e070298a90e070290a8ce070288a88e070280a86e070278a82e070274a7ee07026ca78e070268a74e070264a6ee070260a68e07025ca62e07025ca5ee070258a58e070258a50e070254a4ae070254a44e070254a3ee070254a36e070254a30e070254a28e070254a22e070254a1ae070258a12e070258a0ae07025ca02e07025c9fae0702609f2e0702f57a9937a381c0be5f26cddce070341a0bf5fa751d0e070361b0d068301809f56d2885aebe5f2909baa7173381c0aa274b81c0ae275b81c0b1276b81c0b5277381c0b9277b81c0bd277b81c0c1277b81c0c6276b81c0cb275381c0d22000000000000000000000000000000000000000073381c0dd5b2a0ddce0703657ab05828d1e8e070355889e37d381c0ce64a68dfee0703399cbb5da59208e0702e97494384b81c0b95ca48e1ae0702e17090389381c0b85c23ce2ce0702dd6e8e38d381c0b75ba34e3ee070234a46e070234a4ee070234a56e070234a5ee070234a64e070234a6ce070238a74e070238a7ae07023ca82e07023ca88e070240a8ee070244a94e070248a9ae07024caa0e070254aa4e07025caa8e070264aace07026cab0e070274ab4e07027cab6e070284abae07028cabce070298ac0e0702a0ac2e0702acac4e0702b8ac6e0702c0ac8e0702d0acae0702dcacce0702e8acce0702f8acce070308acee070318acee070328acee070338acee07034cacce070360acce11b33bc6cb2b95bc4ac92a953c1c6e0703692c6ef75b81c0d03b14864300803c1e0e0703256c3209040200e0703112bf1f8fbfdfee0702fd2bd1f8fb81c0ba3ae47a3ce0702d8eb71d8eb81c0b23acc7238e0702bceace0702acaa8e0702a0aa4e070294a9ee07028ca98e070280a94e070278a8ee07026ca88e070264a82e07025ca7ae070254a74e07024ca6ee070244a66e07023ca60e070234a58e07022ca52e070224a48e07021ca3ee070218a34e070214a2ce070214a24e070210a1ce070210a14e070210a0ee070210a08e070210a00e0702109fae0702149f4e0702cd66853) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨128,144,416,448,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 27595 :=
  Segment.checked (readColumns 256 0x2871188be1f0e0703252870d7e381c0cb3a1c41ece070338e852994c45e4e0703412831177b81c0d23a0445dae070350e7d1275b81c0d639e449d4e07035ce731374381c0d939b455cee070368e671772b81c0db397c61c8e070374e571a71381c0de392c705569615ba3457e87163a0c59c7f16a9f05b87a1701e05c8e0701d89cee0701d09d2e0701cc9d6e0701c89dce0701c89e0e0701c49e6e0701c49eae0701c49f0e0701c09f4e0701c49fae0701c49fee0701c4a04e0701c8a08e0701cca0ee0701d0a14e0701d4a1ae0701d8a20e0701e0a24e0701e8a28e0701f4a2ae0701fca2ee070208a32e070214a36e07021ca3ae070228a40e070234a4ae070240a54e07024ca611c8e42210e07025926b1f8fc2a14e0702652710c86381c09c39dc361ae070280e7d0f87b81c0a33a044220e07029ce851188b81c0ab3a244a250582be5f2e0702c168d2c9644e2706833fdfef97cb81c0b47a449a4d047c381c0b94a549e4f0579b81c0bf4a64a2510577381c0c54a6c19d4e070334e9f0472b81c0d73a84046a2fd1a93d86a4eb1a93846a4e07036caa4e07035caa4e070348aa4e07033caa4e07032caa4e07031caa4e070310aa2e070304aa2e0702f8aa0e0702eca9ee0702e0a9ce0702d8a9ae0702cca98e0702c4a96e0702bca92e0702b4a90e0702aca8ce0702a4a8ae07029ca86e070298a82e070290a7ee07028ca7ae070284a74e070280a70e070280a6ae07027ca64e070278a60e070278a5ae070274a54e070274a4ee070274a46e070270a40e070270a3ae070270a32e070270a2ce070274a24e070274a1ee070274a16e070278a0ee070278a06e07027c9fce07030180a037d381c0c160a88deae07030984a3377b81c0d26930d86a6474381c0da6d34da6c562aa55aeac1692bc5aab31702dc5cae0702ec9cee0702fc9d2e07030c9d2e07031c9d2e0703309cee07034880000000000000000000000000000000000000000001cee0703709dee0703649ece0703589f8e070348a02e070338a0ee0703256eac386381c0c160a88e22e0702fd7e9d38ab81c0bd5ea68e34e0702f1789838f381c0bb5da58e46e0702ed7695393b81c0ba5d250e56e070250a5ee070250a66e070250a6ee070250a76e070250a7ee070250a84e070250a8ce070254a92e070254a98e070258a9ee07025caa4e070260aaae070268aaee070270ab2e070274ab6e07027cabae070284abee07028cac0e070298ac4e0702a0ac8e0702a8acae0702b4acce0702bcacee0702c8ad0e0702d4ad2e0702e0ad4e0702ecad4e0702fcad6e070308ad6e070318ad6e070328ad6e070338ad6e070348ad6e07035cad6e070374ad4e91b53cc6d2f81b44c260f971b81c0da4b3cc260f974b81c0d04b2cbe5ef977b81c0c84b250e87229140602f078381c0c26b1486430080381c0bd4b0c82410080381c0b94afc7e3ee0702d0ebb1e8f381c0b13adc763ae0702b4eb31c8e381c0aa3abc6e36e07029cea91a8d381c0a43a8c6230e070284e9ce070278a96e070270a8ee070264a88e07025ca80e070254a76e070248a6ce070240a64e070238a5ae070230a52e070228a4ae070220a42e070214a38e07020ca30e070204a28e070200a22e070200a1ce0701fca16e0701f8a10e0701f8a0ae0701f4a04e0701f49fee0702bd5e7d37eb81c0ae571f0df4e0702b95c7c3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨128,144,384,416,57344,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 28042 :=
  Segment.checked (readColumns 256 0x27b267c381c0ca39dca1eee07032ce6f2b7ab81c0cd379b81c0ce278b81c0d0277b81c0d1276b81c0d3276381c0d44f218dd4e0703594e7f374381c0d7571e4dcce0703656875372b89c4e07036d7472471381c0de601bcd8c6c1679a45a86716d1985c064172381c063274381c061275381c060276b81c05f278381c05f279381c05e27ab81c05e27bb81c05d27d381c05d27e381c05d27fb81c05e280b81c05e282381c05f283381c05f284b81c060286381c061287b81c062288b81c06328a381c06428bb81c06628d381c06728f381c06a290381c06c291381c06f292381c071293381c074294b81c077296381c07a297b81c07d299381c08029b381c08329cc3218e07021ce790e87381c08a39fc3e1ee070238e831088381c0923a1c4622e070258e8b1289381c09a3a3cea752d96c4e26e0702796933b9dcba5d148a381c0a35a5cc261158abe9f4e07029d69b3198c5a2cfb7db81c0ad5a745e2f0984bedf6e0702c96a12a95415eee0702e12a30879381c0c03a9c1ddae070320ea90573b81c0d43aac046acfc1ab3d46acec1ab38c6ace070378aace070364aaae070354aaae070348aa8e070338aa8e07032caa6e070320aa4e070318aa2e07030caa0e070304a9ee0702f8a9ce0702f0a98e0702e8a96e0702e0a94e0702d8a90e0702d0a8ee0702cca8ae0702c4a86e0702bca84e0702b8a80e0702b4a7ae0702b0a76e0702aca70e0702a8a6ce0702a8a66e0702a4a60e0702a4a5ae0702a4a54e0702a4a4ee0702a4a48e0702a4a42e0702a4a3ce0702a8a34e0702a8a2ee0702aca26e0702aca20e0702b0a18e0702b4a10e0702b8a0ae0702bca02e07032190b037e381c0ca652ccdf0e07032d96b5379b81c0cd66ae4ddce070361b0cf67af91d0e0703759cc930000000000000000000000000000000000000000000000000000075381c0db27a381c0d627e381c0d3281381c0ce284b81c0c85e2bd5ea85428561ce0702f97c9c38a381c0bc5e260e32e0702ed769538f381c0ba5d24ce46e0702e57291393b81c0b85c240e58e0702e17090398381c0b85c240e68e070240a70e070240a78e070240a80e070244a88e070244a8ee070248a96e070248a9ce07024caa2e070250aa8e070254aaee070258ab4e07025cab8e070264abce07026cac0e070274ac4e07027cac8e070284acae070290acee070298ad0e0702a4ad2e0702b0ad4e0702bcad6e0702c8ad8e0702d4ad8e0702e0adae0702f0adae0702fcadae07030cadce070318adce070328adce070338adae070348adae070358adae07036cad8e21b63b06d6f51b53ec6d2ff72381c0d93b3c01d4e070338ecb3299401dee07031d2c93299401e8e0703052c52190c0200fc7e3e1f0f078381c0bc7b050281209040200e0702e16bd1f8fbfdfee0702d12b91e8f3fdfee0702c12b51d8ebf9fce0702b52af1b8db81c0aa3aac6a34e07029cea5198cb81c0a43a846230e070288e99168b381c0a03a4c5228e070274e8b1289381c09b3a044220e070264e730c86381c097396b81c095290381c09428db81c09228c381c09028ab81c08d289b81c08b288381c087286b81c084285b81c082284381c082283381c0b158a04e06e0702c56281380b81c0b158a04dfee0702c562994ca051fae0702d9468137e381c0bc4fa04df4e0703013a8137cb81c0c34e204deee07031936823) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨128,144,384,416,63488,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 27813 :=
  Segment.checked (readColumns 256 0xa249df4e070320e85287c381c0ca3a0ca5ece07032ce7d2b7a381c0cd39d4b9e4e070338de0e0703409dce0703492a85376381c0d3501f0dd6e0703554e77374b81c0d7571c8dcee070365666f372b81c0db5c9acdc6e0703797e6936299859c641699885b26016f97c5c6e0701749cee0701709d4e07016c9d8e0701689dee0701689e2e0701649e8e0701649ece0701649f2e0701649f6e0701649fae070164a00e070168a04e070168a0ae07016ca0ee070170a14e070174a18e070178a1ee07017ca22e070184a28e070188a2ce070190a32e070198a36e0701a4a3ae0701aca3ce0701b8a40e0701c4a42e0701d0a46e0701dca4ae0701e8a50e0701f4a58e070204a650984b81c08439b42e16e070220e730c86381c08c39e43a1ce07023ce7d0f87b81c0943a04d269289444220e070261685359aca6531188b81c09c5a2cae5712893e5f2e07028568f2d96c4e2706833e5f2e070299a932a9543202e0702ad2972d96c3df6e0702c529b107b381c0b73a7c3de4e0702fcea30d76b81c0c73a9425cee07034cea7051aa3fc6aaf91aabc06aae81aab886aae070374aa8e070364aa8e070354aa6e070348aa6e07033caa4e070330aa2e070324aa0e07031ca9ee070310a9ce070308a9ae070300a98e0702f8a96e0702f0a94e0702e8a90e0702e0a8ee0702d8a8ae0702d4a86e0702cca84e0702c8a80e0702c0a7ce0702bca76e0702b8a72e0702b8a6ce0702b4a66e0702b4a62e0702b4a5ce0702b0a56e0702b0a50e0702b0a4ae0702b4a44e0702b4a3ce0702b4a36e0702b8a30e0702b8a28e0702bca22e0702bca1ae0702c0a12e0702c4a0ae0702c8a02e07032994b437eb81c0cb65ad8df2e0703359ab937a381c0cf67af8ddce07035da8c5374381c0dd20000000000000000000000000000000000000000000000000000075b81c0da27ab81c0d627eb81c0d3282381c0cf285381c0cb288381c0c528ab81c0c361a94e34e0702fd7e9e390381c0bd5ea68e48e0702f17898394b81c0bb5da58e5ce0702ed7695399381c0ba5d250e6ce070250a76e070250a7ee070250a84e070250a8ce070250a94e070254a9ae070254aa0e070258aa8e07025caaee07025cab2e070260ab8e070268abee07026cac2e070274ac6e07027cacae070284acce07028cad0e070298ad2e0702a0ad4e0702acad8e0702b8ad8e0702c4adae0702d0adce0702dcadee0702e8adee0702f8ae0e070304ae0e070314ae0e070320ae0e070330ae0e070340ae0e070350adee070364adee070378adce51b73bc6daf71b63f46d50272381c0d93b4c15d4e070338ecf0777b81c0c63b2cda6d077a381c0c14b24d66b077c381c0bb4b14d269077f381c0b74afcfe7f1f8fc3e1f0783bfdfee0702cdebb3d9ec7a3d0e873fdfee0702bdab74ba5cf2791d8ebf9fce0702b1ab11c8e3f9fce0702a52ad1b8db81c0a63a9c6632e07028cea1188c381c0a13a6c5a2ce07027ce932e9745228e0702712892b95c4a24e07026927d0f87b81c098391b81c09628e381c09428cb81c09228bb81c09028ab81c08e28a381c08c289381c089288381c085287381c082285b81c080284b81c0b0581fce0ee0702bd5e7e382b81c0af579f8e06e0702bd5e7d380b81c0ac529f4dfee0702d53c7c37f381c0bb4d9f0df8e0702f9347b37d381c0c14d1ecdf2e070311327b3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨128,144,416,448,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 26742 :=
  Segment.checked (readColumns 256 0xa6c5602e070320e9b177db81c0ca3a6c5deee070330e9b177a381c0ce3a6c59e2e070340e991677b81c0d23a5c55dae070350e951575b81c0d53a4455d4e07035ce8f1574381c0d93a2c51cce070368e891372381c0dc3a1445c4e0703793e8e4a0c395c8329f43d6c7e29dc457a7a29bc5186762994619273294485a07126b1b85b86c1701ac5c8e0701a89cce0701a49d0e0701a09d4e07019c9d8e07019c9dee0701989e2e0701989e6e0701989eae07019c9eee07019c9f4e0701a09f8e0701a09fce0701a4a00e0701a8a04e0701aca08e0701b4a0ce0701b8a10e0701c4a14e0701cca16e0701d8a18e0701e4a1ae0701eca1ae0701f8a1ce070204a1ce070210a1ce070220a1ae07022ca1ae070238a18e070244a16e070254a12e070260a0ee070270a08e070280a04e0702909fee0702a0a65267e381c0ad39cc89f0e0702c8e7d1f7ab81c0b73a0c71e4e0702f4e8b1877381c0c33a4451d6e07032ce951073381c0d63a642c69b051a73fc69cf61a7bb069ee41a8381c0de2a8381c0da2a8381c0d62a8381c0d22a8381c0cf2a8381c0cb2a8381c0c82a8381c0c52a7b81c0c22a7381c0c02a6b81c0bd2a6381c0bb2a5b81c0b82a5381c0b62a4b81c0b42a4381c0b22a3381c0b02a2b81c0af2a1b81c0ad2a0b81c0ab2a0381c0aa29eb81c0a929db81c0a829cb81c0a729b381c0a6299b81c0a5298b81c0a5297381c0a4295b81c0a4294381c0a4292b81c0a4291381c0a428f381c0a428db81c0a428bb81c0a428a381c0a4288381c0a4286381c0a4284381c0a5282381c0c361a98e00e07031188a737db81c0c562aa4dece0703198cac378381c0d46a32190af474b81c0db6baccda2b81652f4401b8d316fb4c5bcd81000000000000000000000000000000000000000000000074381c0db278b81c0d827c381c0d527f381c0d3282381c0d0284b81c0cd287b81c0c928a381c0c528cb81c0bf28f381c0b5291381c0c46229ce4ee07030582a2395b81c0c06027ce60e0702fd7e9d39a381c09c29c381c09c29e381c09b2a0381c09b2a2381c09a2a3b81c09a2a5b81c09a2a7381c09b2a9381c09b2aab81c09c2ac381c09d2ad381c09e2ae381c0a02af381c0a22b0381c0a42b1381c0a62b2381c0a82b3381c0aa2b3b81c0ac2b4b81c0ae2b5381c0b12b5b81c0b32b6381c0b62b6b81c0b92b7381c0bc2b7b81c0bf2b7b81c0c32b7b81c0c62b7b81c0ca2b7b81c0ce2b7b81c0d22b7b81c0d72b7b81c0dc2b7b8c6dcef1b6be06dafd1b5c05c8e070364ed50374b81c0cf3b4cda6d0477381c0c84b3cd66b0479b81c0c14b2cd66b057cb81c0bc4b1c86431088422110080381c0b76b0c8241108840200e0702cd6bf1f8fc3e1eff7fb81c0af5aec7a3cff7fb81c0ac4adc763ae0702a0eb11c8e381c0a53ab46e36e070288ea5198cb81c09f3a7c5e2ee070274e95158ab81c09a3a344e26e07025ce811088381c09539c381c093297b81c090294381c08e292381c08c290381c08a28f381c08728e381c08528cb81c08228b381c07f289b81c07d288381c07c287381c07b285b81c07a284b81c079283381c078282381c0ac561dce04e0702ad567637fb81c0ab559d4dfae0702a9547437db81c0c562ae170b55aacd66b158aa954748) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨128,144,384,416,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 27439 :=
  Segment.checked (readColumns 256 0x295287e381c0c73a4ca1f4e070320e91297bb81c0ca3a3ca9eae070330e8b2a79b81c0cd3a14b1e2e07033ce812d77b81c0d14c9e927b2e76b81c0d3509d12752f75b81c0d4539c126d3174b81c0d6569b11cee0703616668372b81c0db5c198dc6e0703797c6336218059a5e1691745b05b16f1645c6e0701609cce07015c9d2e0701589d8e0701549dce0701549e2e0701509e6e0701509eae0701509f0e0701509f4e0701549f8e0701549fce070154a02e070158a06e07015ca0ae070160a0ee070164a14e070168a18e07016ca1ce070174a22e070178a26e070180a2ae07018ca2ce070194a30e0701a0a30e0701aca32e0701b8a34e0701c4a34e0701d0a36e0701dca36e0701eca36e0701f8a36e070208a36e070218a34e070224a5d1e8c381c08d39946a28e070248e6d2f97ca2511a87b81c09659d4aa551a85b81c09a49f4b65b1c83381c09f4a147604e070290e8b1c7f381c0aa3a446df4e0702c0e95187b381c0b63a6c55e4e0702f8e9f1276b81c0c63a8435cee070348ea5081a9c0c6a6fd1a9bd46a6ed1aa3986a8e11a9b81c0dd2a9b81c0d92a9381c0d62a9381c0d32a8b81c0d02a8381c0cd2a8381c0ca2a7b81c0c82a7381c0c62a6b81c0c32a6381c0c12a5b81c0bf2a4b81c0bd2a4381c0bc2a3381c0ba2a2b81c0b82a1b81c0b72a1381c0b52a0381c0b429f381c0b329db81c0b229cb81c0b129b381c0b129a381c0b0298b81c0b0297381c0b0295b81c0b0294381c0b0292b81c0b0291381c0b028fb81c0b028e381c0b128c381c0b128ab81c0b2288b81c0b2287381c0b3285381c0b4283381c0b5281381c0cc662dcdfce0703359ab937cb81c0cf67af4de8e070349a4c3377b81c0d8274381c0dd20000000000000000000000000000000000000000000000000000075b81c0da27b381c0d527f381c0d2282b81c0cf285b81c0cc288b81c0c828bb81c0c328e381c0bc290b81c0c46229ce4ce07030582a1395b81c0bf5fa74e60e0702f97c9b39a381c0bd5ea64e72e0702f1789839eb81c0982a0b81c0982a2b81c0982a4381c0982a6381c0982a8381c0982a9b81c0992ab381c0992acb81c09a2ae381c09b2afb81c09c2b0b81c09d2b1b81c09f2b2b81c0a12b3b81c0a32b4b81c0a52b5381c0a82b6381c0ab2b6b81c0ad2b7381c0b02b7b81c0b32b8381c0b62b8b81c0b92b8b81c0bd2b9381c0c02b9381c0c32b9381c0c72b9381c0ca2b9381c0ce2b9381c0d22b9381c0d62b9381c0db2b8b846e2e81b83c46def91b74006d90572b81c0d83b5c25d6e070334ed30c77b81c0c63b3c35e6e070300ecb399cc39f0e0702ed2c7399cc3df8e0702d92c3389c44202e0702c92bd379bc420ae0702b92b949a4cda6d1185b81c0ab5acc7239148a4361afe7f381c0a86ab46e370c863f5fae0702956a7198cb81c0a23a84d269269346230e0702816993198c8e47168b381c09d5a44ba5d2190c5228e07026d685359aca63ae070265238e07025ca34e070254a32e07024ca2ee070244a2ce07023ca2ae070234a26e070228a24e07021ca22e07020ca1ce0701fca18e0702bd5e7d385381c0ae571f0e10e0702b95c7b383b81c0ad569e8e0ae0702b55a79381b81c0ad4f1e0e02e0702d1347837fb81c0b94c1dcdfce0702f5307637e381c0c04b9d8df6e07030930763) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨128,144,384,416,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 27230 :=
  Segment.checked (readColumns 256 0x2a12a7eb81c0c53a7ca5f6e07031ce9f297cb81c0c93a74a5eee070328e9b2a7a381c0cc3a5ca9e4e07033922794a54a9e0e07034134724a4ca5dce070349426d4a44a1d8e0703514e694a3c9dd4e07035958664a2c95d0e07036164634a248dcce371b81c0da5b9816872171b81c0de5e975283216216ca7b2466164a6f296915c9ae5616e9505c4e07014c9cce0701489d2e0701449d6e0701449dce0701409e0e0701409e4e0701409e8e0701409eee0701409f2e0701409f6e0701449fae0701449fee070148a02e07014ca06e070150a0ce070154a10e070158a14e070160a18e070164a1ce07016ca20e070174a22e07017ca26e070188a26e070194a28e0701a0a2ae0701aca2ae0701b8a2ae0701c4a2ae0701d4a2ae0701e0a28e0701f0a26e0701fca24e07020ca20e07021ca1ee07022ca18e070240a14e070250a0ee070264a08e070274a02e07028ca7d2a7f381c0a83a1c95f4e0702b8e8d207bb81c0b53a4c71e6e0702f0e991777381c0c63a7449d0e070348ea10d1a8c1c6a3011a93e46a4f21a93ac6a4e51a93846a4e070374aa2e070368aa2e07035caa0e070350aa0e070344a9ee070338a9ce070330a9ae070324a98e07031ca96e070314a94e07030ca92e070304a90e0702fca8ce0702f8a8ae0702f0a86e0702e8a84e0702e4a80e0702e0a7ce0702d8a78e0702d8a72e0702d4a6ee0702d0a68e0702d0a62e0702cca5ee0702cca58e0702cca52e0702cca4ce0702cca46e0702cca40e0702d0a3ae0702d0a32e0702d0a2ce0702d4a24e0702d4a1ee0702d8a16e0702d8a0ee07033198b7381b81c0cd66ae4dfce0703399cbc37d381c0d168b04deae070351a8c8377b81c0d9274381c0dd20000000000000000000000000000000000000000000000000000076381c0da27b381c0d527fb81c0d2283381c0cf286381c0cc289381c0c928c381c0c628f381c0c2291b81c0bc294381c0b5296b81c0c562aa8e64e07030984a439b381c0c060280e76e0702fd7e9e39fb81c09d2a1b81c09c2a3b81c09c2a5b81c09b2a7381c09b2a9381c09b2aab81c09b2ac381c09c2ae381c09c2af381c09d2b0b81c09e2b2381c0a02b3381c0a12b4381c0a32b5381c0a52b5b81c0a82b6b81c0aa2b7381c0ad2b7b81c0af2b8381c0b22b8b81c0b52b9381c0b82b9b81c0bb2ba381c0bf2ba381c0c22ba381c0c52bab81c0c92bab81c0cc2bab81c0d02ba381c0d42ba381c0d92ba381c0de2b9b8c6e6eb1b93d06e2fb1b84086dd0872b81c0d83b6c31d6e070334ed71078381c0c53b4c4de8e0702fcecf157c381c0ba3b24f67b167e381c0b54b14f279177fb81c0b14afcf2791981b81c0ae4ae4ee771a83b81c0aa4acc7216e07029cead1f87381c0a43a9c8a22e070284e9f2589b81c09f3a5caa2ae070270e8b318b381c09a38bb81c09828c381c09528c381c09328bb81c09228bb81c09028b381c08e28ab81c08c28a381c089289b81c086288b81c082288381c07d287381c0ae571ece18e0702b55a7a385381c0ac561e0e10e0702b15877383381c0ab55a452276482b81c0ad4d1d0e06e0702cd2e73380b81c0b74b1c8e00e0702ed2a7237f381c0be4a9c4df8e0703012c703) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨128,144,416,448,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 26577 :=
  Segment.checked (readColumns 256 0x2ad1d80381c0c63ab479f8e070320eaf1d7c381c0ca3abc71eae070330eaf1b79b81c0ce3abc69e2e070340ead1977b81c0d23ab461dae070350eab1775b81c0d63aa459d2e07035cea91473b81c0d93a9c45cae07036d3e7d4a9439c4e07037954764a8c2d66712a8429726e2a74297e6b2a642d8a682a543196662a3c35a2642a243dac622a0c49b86129ec55c05f29cc65c6e070178e5f2372b81c05e373b81c05d274b81c05d275b81c05d276b81c05d277b81c05d278b81c05d279b81c05e27ab81c05e27bb81c05f27cb81c06027db81c06127eb81c06227fb81c063280b81c065281381c067282381c069282b81c06c283381c06f283b81c072283b81c075284381c078284381c07b284381c07f284381c082284381c086283b81c089283381c08d282b81c091282381c094281b81c098280b81c09c27fb81c0a127eb81c0a527db81c0aa27c381c0af27b381c0b5279b81c0bb278381c0c229ec99d8e070328e851d73b81c0d53a34586910f1a4c24695011a5be0696ef1a63a069ae21a6b81c0de2a6b81c0da2a7381c0d62a7381c0d32a7381c0d02a7381c0cc2a6b81c0ca2a6b81c0c72a6381c0c42a5b81c0c22a5381c0c02a5381c0bd2a4381c0bb2a3b81c0b92a3381c0b72a2b81c0b62a1b81c0b42a1381c0b22a0381c0b129f381c0b029db81c0af29cb81c0ae29bb81c0ad29a381c0ac299381c0ac297b81c0ab296381c0ab294b81c0aa293381c0aa291b81c0aa290381c0aa28e381c0aa28cb81c0aa28ab81c0aa289381c0aa287381c0ab285381c0ab282b81c0c6632b0e02e07031d8eae37e381c0c8642c0deee07032994b3378b81c0d66b33198b8474b81c0dc682fcc00000000000000000000000000000000000000000000000000001d2e07036c9e4e07035c9f2e070350a00e070348a0ce070340a18e070338a24e070330a2ee070324a38e070318a42e070308a4ce0702f8a56e0702e4a60e0702d0a68e0702b8a72e0702a4a7ae070298a82e070290a8ae070288a92e070284a98e070284aa0e070280aa6e070280aaee070280ab4e070284abae070288abee07028cac4e070294ac8e070298acce0702a0acee0702a8ad2e0702b0ad6e0702b8ad8e0702c0adce0702ccadee0702d4ae0e0702e0ae2e0702e8ae4e0702f4ae6e070300ae6e070310ae8e07031cae8e07032cae8e070338ae8e070348ae8e07035cae6e070370ae6e11b9ba86e4f41b8bf46e1031b7c1dc8e070364edb0c75381c0ce3b6439dce07031ced51079381c0c03b44f67b127b381c0bb4b34f279137d381c0b64b24f279147fb81c0b24b0cee771681b81c0ae4af46210e0702a8eb93a9d4a6532190c661ae07029dab33a9d4aa551b89381c0a45ab4e2712994c6e2ee0702856a5359ac9e4f209047239198cb81c09e7a6ce271238eb81c09b4a34e6732c8f381c09848f381c09628f381c09328eb81c09128e381c08f28db81c08d28d381c08a28cb81c08828c381c08628bb81c08328ab81c07f289b81c07c288b81c07a287b81c078286b81c077285b81c0ab559d4e12e0702a95473383b81c0a9549c8e0ae0702a15070381b81c0a8541bce00e07029d4e6d37f381c0b3539b0df8e0702ed486b3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨128,144,448,480,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 28710 :=
  Segment.checked (readColumns 256 0x294e0702eca94e0702f8a92e070304a92e070310a90e07031ca91148a381c0ca3a3c4e26f97cb81c0cd4a344e26f97cb81c0d04a2c723908843d1e0e07034d686f674b81c0d63a0bd9cce070364e7ef671b81c0db39ebd9c0de29dbdc672f319b3c8666f4197be0654fd191c0c400168a816027058c97171381c0de65a4cdc6e070371a490372381c08d272b81c08b274381c08a275b81c089277381c088278b81c087279b81c08727b381c08727d381c08727eb81c087280381c088281b81c08a283381c08c284b81c08e285b81c090287381c092288381c094289b81c09628b381c09828db81c09a290381c09c293381c09f296466330683381c0a149842210e070290e690a85381c0a639bc2e16e0702a4e750d86b81c0ac39ec3a1ce0702bce7f0f87b81c0b23a0c4220e0702d8e871188be1f0e0702e928b12893e5f2e0702f928f3399c8240f97ab81c0c35a4c8642fa77381c0c94a548a44fa74b81c0cf4a648e46fb72381c0d84a73ec69ef71a7bc06a0e21a8381c0db2a8381c0d62a8b81c0d22a8b81c0ce2a8b81c0ca2a8b81c0c62a8b81c0c32a8381c0bf2a8381c0bc2a8381c0b92a7b81c0b62a7b81c0b32a7381c0b02a6b81c0ad2a6381c0aa2a6381c0a72a5381c0a52a4b81c0a22a4381c0a02a3381c09e2a2b81c09c2a1b81c09a2a0b81c09829fb81c09729eb81c09529d381c09429bb81c09329ab81c092299381c091297b81c091296381c090294b81c08f293381c08f291b81c08e28fb81c08e28e381c08d28c381c08d28ab81c08d288b81c08d286b81c08d284b81c08d282381c08e280381c08e27db81c0b85c23cdece0702e1708f378381c0cd66ae57291474b81c0d76bb359ab95ca495b69416cadd6e95271381c098274b81c09a276b81c09c278381c09e279b81c0a127ab81c0a327bb81c0a627cb81c0a927d381c0ab27db81c0ae27e381c0b127e381c0b527e381c0b827e381c0bc27db81c0c127cb81c0c627bb81c0cb279b81c0d2275b81c0dd20000000000000000000000000000000072b81c0dd276381c0da278b81c0d827b381c0d527db81c0d127fb81c0cc5e2c0e08e07031188a7384381c0c160a88e1ae0702fd7e9e388b81c0be5f270e2ae0702f57a9a38cb81c0bc5e260e3ae07025ca44e07025ca4ce070258a54e070258a5ae070258a62e070254a6ae070254a72e070254a78e070258a80e070258a86e07025ca8ce07025ca94e070260a98e070268a9ee07026caa2e070274aa6e07027caaae070284aaee07028cab2e070294ab4e07029cab8e0702a4abce0702acabee0702b4ac0e0702c0ac4e0702c8ac6e0702d4ac8e0702e0acae0702ecacce0702f8acee070308acee070314ad0e070324ad0e070334ad2e070348ad2e070360ad2e01b43b86d12c963c0aceef71b81c0da3b3c8e470180bc1e0e874381c0d06b3512892391c0602f078381c0c86b2c8a450180b81c0c24b248a450180b81c0bd4b148642e0702e0ec32090381c0b33afc7e3ee0702bcebd1f8fb81c0ab3ae381c0a82ad381c0a42abb81c0a12aab81c09e2a9b81c09b2a8b81c0982a7381c0952a6381c0932a4b81c0902a3381c08e2a1b81c08b2a0b81c08929f381c08729db81c08429c381c08229ab81c080298b81c07e296b81c07c294b81c07b292b81c07a290b81c07928eb81c07928d381c07828b381c077289b81c077287b81c076286381c076284b81c0762) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)

def b35 : Box := ⟨128,144,448,480,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b35c0 : Segment b35 0 256 28017 :=
  Segment.checked (readColumns 256 0xa9381c0bc2a946632e0702fcea5198cb81c0c23a946632e070314ea5198cb81c0c83a946632fc7e381c0cb4a8c6230fc7e381c0ce4a849a4d1188bf5e2e0703416a0fd76381c0d33a73f5d2e070358e9afc73381c0d83a649248fc72381c0db4a53edc4e070378e92fa1a3bd068af31a1bcc682f519f3dc674fa19bbf4667015ba4ca5b0760234a471262a2499286171381c0de66210dc6e070375a082372381c0db6ba00dcae0701f89cce0701f49d0e0701f49d4e0701f09d8e0701f09dee0701f09e2e0701f09e8e0701f49ece0701f49f2e0701f89f6e0701fc9fae0702049fee07020ca02e070218a04e070220a08e07022ca0ae070234a0ce070240a0ee070248a0ee070254a10e07025ca10e070268a10e070270a0ee07027ca0ce070288a0ae070294a4f1e81b81c0a839745e02e0702b0e65147f381c0af39ac49f6e0702cce732e9749249107bb81c0b759e4964b0f7a381c0bc49fc9e4f0f78381c0c14a1439dae07031ce8b0c74b81c0ce3a3c25cae07035ce93051a5bfc698f91a63bc69ae41a6b81c0de2a7381c0d92a7381c0d52a7b81c0d12a7b81c0cd2a7b81c0ca2a7b81c0c62a7b81c0c32a7b81c0c02a7381c0bd2a7381c0ba2a6b81c0b72a6b81c0b42a6381c0b12a5b81c0ae2a5381c0ac2a4b81c0a92a4381c0a72a3b81c0a52a2b81c0a32a2381c0a12a1381c09f2a0381c09e29eb81c09d29db81c09c29c381c09a29b381c09a299b81c099298381c098296b81c097295381c097293b81c096292381c096290b81c09528eb81c09528d381c09528b381c095289381c095287381c095285381c095283381c095280b81c0bb5da58df8e0702ed769637bb81c0bc5e25cde2e07033d9ebd5ea651d2e070361b0cf67af97c9b56ca745aa9f16e2845cce0702909d4e0702989dce0702a49e0e0702b09e4e0702bc9e8e0702c49eae0702d09ece0702dc9eee0702ec9eee0702f89ece0703089eae07031c9e6e0703309e0e07034c9d0e070378800000000000000000000000000000000001cce0703709dae0703649e6e07035c9f0e0703549fae07034ca04e070340a0ee070334a18e070324a20e07030ca2ae0702e0a32e0703158aa938f381c0c361a94e44e07030582a2393381c0a0295b81c09f297b81c09e299b81c09d29bb81c09c29d381c09c29f381c09c2a1381c09c2a2b81c09c2a4b81c09c2a6381c09c2a7b81c09d2a9381c09f2aa381c0a02ab381c0a22ac381c0a42ad381c0a52ae381c0a72af381c0a92b0381c0ab2b0b81c0ad2b1b81c0af2b2381c0b22b2b81c0b42b3b81c0b72b4381c0b92b4b81c0bc2b5381c0bf2b5381c0c22b5b81c0c62b6381c0c92b6381c0cd2b6b81c0d22b6b81c0d62b6b81c0dc2b6b9c6d8f21b63dc6d73198bddc6e0703692d530983ddd2e07033d2d32e974462302813edf6f77bbd1e6e07031e2d146a3492490281381c0c15b3d168b2391c0602e0702ed6cb229140602e0702d92c92291381c0b23b148642e0702b4ec32090381c0a93afc7e3ee070298eb91e8f381c0a23ad381c09f2ac381c09c2aab81c0992a9381c0962a7b81c0932a6381c0902a4b81c08d2a3381c08b2a1b81c0882a0381c08629e381c08329cb81c08129b381c07e299381c07c297381c079294b81c078292b81c076290b81c07528eb81c07428d381c07328bb81c072289b81c071288381c070286b81c06f285381c06f283b81c06e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b35_ok : Covered b35 := finish b35c0 (by decide)

def b36 : Box := ⟨128,144,480,512,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b36c0 : Segment b36 0 256 28572 :=
  Segment.checked (readColumns 256 0xaa381c0b02aa381c0b42aab81c0b72aab81c0bb2aa381c0be2aa381c0c22aa381c0c52aa46a34e070324ea7198cb81c0cc3a946632fc7e381c0d04a8c6230fc7e381c0d44a83add0e070360e9eeb71381c0dd3a6bb0698ea1a5388690e070374a8ce07036ca88e070368a84e070368a80e07036ca7ae07036ca74e070374a6ee1199ba465cf31943f1c4e070378e410771b81c0dd372381c0dc272b81c0db273381c0da273b81c0d9274381c0d7274b81c0d6275381c0d55b284dd6e070369b4d76bb4d849d576381c09a276381c099276b81c098277381c09b278381c09d279381c09f27a381c0a027b381c0a127c381c0a327d381c0a427db81c0a527e381c0a627f381c0a827f381c0a927fb81c0ab280381c0ad280381c0ae27fb81c0b0290459fee0702cce510f7eb81c0b5396c2df6e0702e0e63087cb81c0bb39a419ece0702f8e6f0579381c0c239d47e3f0477b81c0c649ec82410375b81c0cb49fc82410274381c0d14a1405c8e070364e88ff1a33e868ef41a43a0692e070378a92e070364a94e070354a94e070344a96e070334a96e070328a96e070318a98e07030ca98e0702fca98e0702f0a96e0702e4a96e0702d8a96e0702cca94e0702c0a94e0702b4a92e0702a8a90e07029ca8ee070290a8ce070288a8ae07027ca88e070274a86e070268a82e070260a80e070258a7ce070250a78e070248a72e070244a6ee070240a68e070238a64e070234a5ee070230a58e07022ca52e07022ca4ae070228a44e070224a3ee070224a36e070220a2ee070220a26e07021ca1ee07021ca16e07021ca0ee07021ca04e07021c9fae07021c9f0e0702d16887378b81c0b45a220dd4e070359accb65ad56a8956e2285b2b25922c9c8e0702349d6e07023c9dee0702409e6e0702489eee0702509f4e0702589f8e0702609fee070268a02e070270a06e070278a08e070280a0ce07028ca0ee070294a10e0702a0a10e0702aca12e0702b8a12e0702c4a12e0702d0a10e0702dca10e0702eca0ee0702fca0ae07030ca06e070320a00e0703349f8e07034c9e8e07037080000000000000000000000001c8e0703749d0e07036c9d8e0703649e0e0703609e8e07035c9f0e0703549fae07034ca02e07033ca0ae07032ca14e070318a1ce0702e8a24e07031d8eae38b381c0c562aa8e36e07029ca3ee070294a46e07028ca4ee070288a56e070284a5ee070280a66e07027ca6ce07027ca74e07027ca7ce07027ca82e07027ca8ae07027ca90e070284a94e070288a98e07028ca9ce070294aa2e070298aa6e0702a0aa8e0702a4aace0702acab0e0702b4ab4e0702bcab6e0702c4abae0702ccabce0702d4ac0e0702e0ac2e0702ecac4e0702f4ac6e070300ac8e07030cacae07031cacce070328acce070338acee07034cacee070360ad0e01b43b86d12c963c0ad12b95bb9c6e0703692d1249240a04f178b81c0cf5b451a8d249240a04e07031d6cf2391c0602e0703052cd2391c0602e0702ed2cb2291381c0b63b248a44e0702c4ec52190b81c0ad3b0b81c0a92afb81c0a52aeb81c0a12adb81c09e2acb81c09a2abb81c0972aab81c0942a9b81c0912a8b81c08e2a7381c08b2a6381c0882a4b81c0862a3b81c0832a2381c0812a1381c07e29fb81c07c29eb81c07a29cb81c07829b381c076299381c074297b81c073295b81c072294381c071292381c070290b81c06f28eb81c06e28d381c06d28b381c06d289b81c06c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b36_ok : Covered b36 := finish b36c0 (by decide)

def b37 : Box := ⟨128,144,480,512,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b37c0 : Segment b37 0 256 28095 :=
  Segment.checked (readColumns 256 0xae381c0b22ae381c0b52ae381c0b82aeb81c0bc2aeb81c0bf2aec7a3ce070308ebb1e8f381c0c63aec7a3ce070324eb91e8f3fdfee0703312b91e8f3fdfeef77b81c0d05adc964b0a853f5faf67b3c1dae070351eb4f173381c0d83acbc1c4e070374eb124923c0aaeec1aab986a8e01a9381c0dd2a8b81c0dc2a7b81c0dc2a6b81c0dc2a5b81c0dc2a4381c0de2a3384686e719fbbdc4e070378e78f671b81c0dd39bbf9c8e070370e650573381c0db395c3dcee07036548a2474381c0d857260dd2e0703596494375b81c0d55b244dd8e070351748f376b81c0d260a34ddce070359accb65ad96c8c577b81c08b278381c08b278b81c08c279381c08f279b81c09127a381c09427ab81c09627b381c09927bb81c09b27c381c09d27cb81c09f27d381c0a027d381c0a227db81c0a427db81c0a627db81c0a827d381c0aa27d381c0ad27cb81c0af27c381c0b227bb81c0b527ab81c0b8279b81c0bc278b81c0bf277381c0c4296c85d8e070324e6d1874b81c0cf39dc45cae070360e7d0b1a0c10684fe1a23d868aeb1a338868ee070374a90e070360a90e070354a92e070344a92e070334a94e070328a94e070318a94e07030ca94e070300a94e0702f4a94e0702e8a94e0702dca92e0702d0a92e0702c4a90e0702b8a8ee0702aca8ee0702a4a8ce070298a88e070290a86e070284a84e07027ca80e070274a7ce07026ca78e070268a74e070260a70e07025ca6ae070258a66e070254a60e070250a5ae07024ca54e070248a4ee070244a46e070244a40e070240a38e07023ca32e07023ca2ae07023ca22e070238a1ae070238a10e070238a06e0702389fce0702e1708f37cb81c0b85c23cde4e07033198b85c2411d4e07035daecd66ae5729156d24c5aeb65b2509c096174b81c098276b81c09a278b81c09c27a381c09e27bb81c0a027d381c0a227e381c0a427f381c0a627fb81c0a9280b81c0ab281381c0ad281381c0b0281b81c0b3281b81c0b6281b81c0ba281381c0bd281381c0c1280381c0c527f381c0ca27e381c0cf27bb81c0d6277b8040000000000000000000000000001cae0703709d4e0703649dce07035c9e6e0703589eee0703549f6e070350a00e07034ca0ae070344a12e07033ca1ce070330a24e070324a2ee070314a36e070300a40e0702e8a48e0702cca50e0702bca5ae0702aca62e0702a4a6ae07029ca72e070298a78e070294a80e070294a88e070290a8ee070290a94e070294a9ae070298aa0e07029caa4e0702a0aa8e0702a8aace0702acab0e0702b0ab4e0702b8ab8e0702c0abce0702c4abee0702ccac2e0702d4ac4e0702dcac6e0702e8acae0702f0acce0702fcacee070304ad0e070310ad2e07031cad2e07032cad4e07033cad6e07034cad6e07035cad8e070374ad8e81b63cc6d8f71b64c662f671b81c0da4b5cc260f675381c0cf4b5c964b02813e5f2f178b81c0c66b54964b0281381c0c04b4c92490281381c0ba4b4492490281381c0b44b3c8e46e0702c0ecb2291381c0ab3b248a44e07029cec52190b81c0a33b0381c09f2af381c09b2ae381c0982acb81c0942abb81c0912aab81c08e2a9381c08b2a7b81c0882a6b81c0852a5381c0832a3b81c0802a2381c07d2a0b81c07b29fb81c07829e381c07529c381c07329a381c071298381c06f296b81c06e294b81c06d292b81c06b291381c06a28fb81c06928db81c06828c381c06728ab81c066289381c0652) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b37_ok : Covered b37 := finish b37c0 (by decide)

def b38 : Box := ⟨128,144,448,480,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b38c0 : Segment b38 0 256 27731 :=
  Segment.checked (readColumns 256 0xad4763ae0702f4eb51d8eb81c0c03adc763ae07030ceb71d8ebf9fce0703152b71d8ebf9fce0703212b72d96c01fae07032d2b72f97c6633047a381c0cd5ad411dee070340eb50376381c0d33acc09d2e070354eb10173b81c0d83abc01c8e070368eacff71381c0de3aabf06a8f61a9bd06a2f31a7bcc69af455a30a96f65a214a90f85e204a8cfa611f4a86fc641e8a7f01659e0a7708669d8a6b0f71381c0de679d525b1971b81c0dc699d11cae070369b4d369b158aa9549c99cce0701c89d0e0701c49d2e0701c49d6e0701c49dae0701c49dee0701c89e2e0701c89e6e0701cc9eae0701d09eee0701d49f2e0701d89f6e0701e09f8e0701ec9fce0701f89fee070200a00e07020ca02e070218a02e070224a04e070230a04e07023ca04e070248a04e070254a04e070260a02e07026ca00e0702789fee0702849fce0702949f8e0702a09f4e0702b09f0e0702c09ece0702d49e6e0702e89e2e0702fca692777381c0c539dc75d6e070330e811673381c0d63a244068d091a3c0c690fb1a4bc4694e81a5b84696e070374a98e070360a98e070354a9ae070344a9ae070338a9ae070328a9ae07031ca9ae070310a9ae070304a98e0702f8a98e0702eca98e0702e0a96e0702d4a94e0702cca92e0702c0a90e0702b8a8ee0702b0a8ae0702a8a88e0702a0a84e070298a80e070294a7ce070290a78e07028ca72e070288a6ee070284a68e070280a62e07027ca5ee070278a58e070278a50e070274a4ae070274a44e070270a3ee070270a36e070270a2ee070270a28e07026ca20e07026ca16e070270a0ee070270a04e0702fd7e9d37eb81c0bf5fa78df0e070301809f379381c0d168b0582a1475381c0d96cb45a2c2612915acbe5f2989a2a916aaac5c6e0702b89cee0702c89d4e0702d49dae0702e09dce0702ec9dee0702f89e0e0703049e0e0703109e0e0703209dce0703349d6e0703508000000000000000000000000000000000000001cee07036c9dee0703609eae0703589f4e070350a00e070348a0ae070344a14e07033ca1ee070330a28e070324a32e070318a3ce070308a44e0702f4a4ee0702dca56e0702c4a60e0702b0a68e0702a0a70e070298a78e070290a80e07028ca88e070288a8ee070288a96e070284a9ce070284aa2e070284aa8e070288aaee07028cab4e070294ab8e070298abce0702a0ac0e0702a8ac2e0702acac6e0702b4acae0702bcacce0702c4ad0e0702d0ad2e0702d8ad4e0702e0ad8e0702ecadae0702f8adae070300adce07030cadee07031cae0e070328ae0e070338ae2e070348ae2e070358ae2e07036cae2e21b83b86e0f71b7bf06deff72381c0d93b74de6f0174b81c0ce4b64da6d0177b81c0c64b5cda6d017ab81c0c04b551e8f2592c0a04f178b81c0ba6b451a8d249240a04e0702d56cd2391c0602e0702c12cb229140602e0702b12c72190b81c0a83b0c8240e070290ebf1f8fb81c0a03ae47a3ce070274eb31c8e381c09a3ab46e36e07025cea6e070250aa0e070244a98e070238a90e07022ca88e070220a7ee070214a76e07020ca6ee070200a66e0701f4a5ee0701eca58e0701e0a4ee0701d4a46e0701cca40e0701c4a38e0701c0a32e0701b8a2ce0701b4a26e0701b0a22e0701aca1ce0701a4a16e0701a0a10e0701a0a0ce07029148673) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b38_ok : Covered b38 := finish b38c0 (by decide)

def b39 : Box := ⟨128,144,480,512,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b39c0 : Segment b39 0 256 28098 :=
  Segment.checked (readColumns 256 0xb1b81c0b32b1b81c0b62b2381c0b92b248a44e0702f4ecb2291381c0c03b2c8a44e07030cecb229140602e0703192cb229140602e0703252cb229140602f078381c0cd5b24b65b1188c0e06f678381c0d06b23ddd4e070350ec6f672b81c0d83b1cb258f571381c0dd4b13d06c2ee1b03a46bee31aeb806b8e070378ab4e070374ab2e070374aaee070374aaae070378aa6e11a839469aec71381c0de55245294f372381c0dd57a3128ef972b81c0db592252870073b81c0d95a21927f0674381c0d85aa112750e75381c0d65ba092691675b81c0d45ca051dae07034d7880377381c0d1609fcde0e070351a8c8642c1607f578b81c0d46a32190b0581fd5e4e0701fc9e6e0702009eae0702049ece0702109eee07021c9eee0702289f0e0702349f2e0702409f2e0702489f4e0702549f4e0702609f6e0702689f6e0702709f6e07027c9f6e0702849f6e07028c9f6e0702989f4e0702a49f2e0702ac9f0e0702b89eee0702c89ece0702d49e8e0702e49e4e0702f49e0e0703089dce07031c9d4e0703389cce070358a671b19cc446790a19f408680f91a0bbc686e81a238468ae070374a8ce070364a8ee070354a90e070344a90e070338a92e07032ca92e07031ca92e070310a92e070304a92e0702f8a92e0702eca90e0702e0a90e0702d4a8ee0702cca8ee0702c0a8ce0702b4a8ae0702aca88e0702a0a84e070298a82e070290a7ee070288a7ae070284a76e07027ca72e070278a6ce070274a68e070270a62e07026ca5ce070268a56e070264a50e070260a4ae070260a42e07025ca3ce070258a34e070258a2ce070254a24e070254a1ce070254a12e070254a08e0702ed769537fb81c0bb5da58df2e0702f17897379b81c0ce672f17898475b81c0d86c33d9ebd5eaad56a251265db0ba5d26c9a69d16d27c5cce0702849d6e07028c9dee0702989e4e0702a09e8e0702a89ece0702b09f0e0702bc9f4e0702c49f6e0702cc9f8e0702d89fae0702e49fae0702f09fae0703009f8e07030c9f6e0703209f2e0703349ece0703489e2e070368800000000000000000000000000000001cee07036c9d8e0703609e2e0703589eae0703509f4e07034c9fee070348a06e070344a10e070340a1ae070340a24e070338a2ee070330a38e070328a42e07031ca4ae070310a54e070300a5ce0702eca64e0702dca6ce0702cca74e0702c0a7ce0702b8a84e0702b0a8ce0702aca92e0702a8a9ae0702a4aa0e0702a8aa6e0702acaaae0702b0ab0e0702b4ab4e0702b8ab8e0702bcabce0702c4ac0e0702c8ac2e0702d0ac6e0702d8ac8e0702dcacce0702e4acee0702f0ad0e0702f8ad4e070300ad6e07030cad8e070318adae070324adae070330adce07033cadce07034cadee07035cadee070370ae0e31b83b86e0f71b83f06deff72381c0d93b7cde6f0074b81c0ce4b74da6cff77b81c0c64b6cd66afe7bb81c0bf4b652693269340e06e0702e56d748a44964b0281381c0b35b4c92490281381c0ae4b449248e0702a8ecd2391b81c0a53b2c8a44e070284ec72190b81c09d3b048240e070264ebd1f8fb81c0963adb81c0922ac381c08f2ab381c08c2a9b81c0882a8381c0852a6381c0822a4b81c0802a2b81c07d2a1381c07a29fb81c07729e381c07429c381c07129a381c06f298381c06d296381c06b294b81c069292b81c067291381c06628fb81c06428e381c06328cb81c06128b381c060289b81c05f288381c05e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b39_ok : Covered b39 := finish b39c0 (by decide)

def b40 : Box := ⟨128,144,448,480,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b40c0 : Segment b40 0 256 27771 :=
  Segment.checked (readColumns 256 0xb0c8240e0702f8ec52190b81c0c03b1c86430080381c0c34b1c86430080381c0c54b24da6d097f381c0c84b24de6f2090429f0e0703296c90a79b81c0cd3b2425dee070340ec70876381c0d23b1c1dd4e070354ec50573b81c0d73b1411cae070368ec30171381c0dd3b03f46c0f71af3d13e872aebcd527f2ae3c9607a2ad3cd6e762ac3cd7a732abbd184702aabd98e6e2a93dd986c2a83ed9c6a2a6c019e692a4c19c4e070379a2684a3431c8e070371aa674a0c49cce070365b2d168b0984a45219de771973b81c066398c95d2e070198dd6e0701989d8e07019c9dce07019c9e0e0701a09e2e0701a49e6e0701a89eae0701ac9eee0701b09f2e0701b89f4e0701c09f8e0701cc9fae0701d89fce0701e49fee0701f0a00e0701fca00e07020ca02e070218a02e070224a02e070230a02e070240a02e07024ca00e07025c9fee0702689fee0702789fce0702849f8e0702949f6e0702a49f2e0702b49eee0702c89eae0702dc9e4e0702f49e0e07030c9d8e07032c9cee070354a731f19f4546810f1a141c688fe1a2bd468ced1a4398692e11a4b81c0dd2a5381c0d92a5b81c0d52a5b81c0d22a5b81c0cf2a5b81c0cb2a5b81c0c82a5b81c0c52a5b81c0c22a5b81c0bf2a5381c0bd2a5381c0ba2a4b81c0b72a4381c0b52a3b81c0b32a2b81c0b12a2381c0af2a1381c0ad2a0381c0ac29f381c0ab29e381c0a929d381c0a829c381c0a729ab81c0a6299381c0a6298381c0a5296b81c0a4295381c0a4293b81c0a3291b81c0a3290381c0a328e381c0a228cb81c0a228ab81c0a2288b81c0a2286b81c0a2284381c0c160a88e08e07030984a337f381c0c361a94df2e07031188a7379381c0d369b158aa9475381c0da6bab4da2c160ac0996b31672dc5b2bc171381c0c0273381c0c2273b81c0c5274381c0c8274381c0cb274381c0d0272381c0d7200000000000000000000000000000000000000000074381c0db278381c0d727bb81c0d427e381c0d2281381c0d1284381c0d0286b81c0ce289381c0cd28c381c0cb28eb81c0c9291381c0c7293b81c0c4295b81c0c0298381c0bd29a381c0b929cb81c0b429eb81c0b02a0b81c0ad2a2b81c0ab2a4b81c0a92a6381c0a82a8381c0a72a9b81c0a62abb81c0a62ad381c0a72aeb81c0a82afb81c0a92b0b81c0ab2b1b81c0ac2b2b81c0ae2b3b81c0b02b4381c0b12b5381c0b32b5b81c0b52b6b81c0b82b7381c0ba2b7b81c0bc2b8381c0bf2b8b81c0c22b9381c0c52b9b81c0c82ba381c0cb2ba381c0ce2bab81c0d22bab81c0d62bab81c0db2bab806eae81ba3cc6e8fc1b9c046e50672381c0d93b8c25d4e070334edf0b77381c0c53b74f67b0c79b81c0bf4b64f2790d7c381c0b94b5cf2790d7eb81c0b44b4cee770e82381c0af4b3d168b2391c4a250180b81c0ab6b2d52a943a1c8a450180b81c0a66b1486430080381c0a34b048240e07027cebb1e8f381c09b3ad4763ae070260eaf399cc6e36e0702552a7198cb81c0923a7c5e2ee07023ce93148a381c08c3a1c4622e070224e76e070218a66e07020ca5ce070200a56e0701f4a50e0701e8a4ce0701dca48e0701d0a42e0701c4a3ce0701bca36e0701b4a32e0701aca2ce0701a4a28e0701a0a22e070198a1ee070190a18e07018ca14e0702854262383b81c0a150984e0ae070281405f3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b40_ok : Covered b40 := finish b40c0 (by decide)

def b41 : Box := ⟨128,144,480,512,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b41c0 : Segment b41 0 256 28261 :=
  Segment.checked (readColumns 256 0xb54964ae0702d4ed72592b81c0b83b5c964ae0702e8ed92693381c0bd3b6c9a4ce070300edb269340e06e07030d2db269340e06e0703192db269340e06f178b81c0c95b6cd66b198cc2e16fd7a381c0cd6b6bf5dae070340edafc74b81c0d43b63e9cce070360ed932993e5c4e0703752d6f61b5bc06d4eb1b4b946d0e21b33806cae070378ac8e070378ac4e0703794a883b03815a822af385647e2ae3916a7c2ad3a9c4e0703796e794abbc1c8e07037170784aa3d9cce07036972764a8bf1d0e07036172754a7409d4e07035974744a5421d8e07035178744a343ddae0703497c734a0c59dee070345847349dc79e0e07034da6c562aa95473679381c0d369b158aaa551cd5e6e07034da6c562aa9547457ab81c07427b381c07527c381c07727cb81c07a27d381c07d27db81c08027e381c08427e381c08727eb81c08a27eb81c08e27f381c09127f381c09427f381c09627f381c09927f381c09c27f381c09f27eb81c0a227e381c0a527e381c0a827db81c0ab27d381c0ae27c381c0b227b381c0b627a381c0ba279381c0bf277b81c0c5276381c0cc273b81c0d520096c786691319c424676ff19ebd867eee1a0ba0684e21a2381c0de2a2b81c0da2a3381c0d62a3381c0d32a3b81c0cf2a3b81c0cc2a4381c0c92a4381c0c62a4381c0c22a4381c0bf2a3b81c0bd2a3b81c0ba2a3381c0b72a3381c0b42a2b81c0b22a2381c0af2a1b81c0ad2a0b81c0ab2a0381c0a929f381c0a729e381c0a629d381c0a529bb81c0a329ab81c0a2299381c0a1297b81c0a0296381c0a0294b81c09f293381c09e291b81c09d28fb81c09d28db81c09c28c381c09c28a381c09b287b81c09b285b81c0be5f26ce0ce0702f97c9c380381c0bf5fa74df4e0702fd7e9e37a381c0d06830180a0475b81c0d96cb45a2c160a895a8bc5e2909a0a616a2a05c6e0702ac9d0e0702b89d8e0702c09dce0702cc9e2e0702d49e4e0702dc9e8e0702e89eae0702f09ece0702fc9ece0703089eae0703189e8e0703289e6e07033c9dee0703588000000000000000000000000000000000001d0e07036c9dce07035c9e6e0703549f0e07034c9fae070344a04e070340a0ee07033ca18e07033ca22e070338a2ee070338a38e070334a42e070330a4ce070328a54e070320a5ee070314a66e070308a70e0702fca78e0702eca80e0702e0a88e0702d4a90e0702c8a98e0702c4a9ee0702bcaa6e0702b8aace0702b8ab2e0702bcab6e0702c0abae0702c4abee0702c8ac2e0702ccac6e0702d4acae0702d8acee0702e0ad0e0702e8ad4e0702ecad6e0702f4ad8e070300adae070308adee070310ae0e07031cae0e070328ae2e070334ae4e070340ae4e070350ae6e07035cae6e070370ae6e11ba3a46e8f41ba3f06e7011b9c15c8e070364ee50875381c0cd3b8c29dee070314ee13d9ec29e8e0702f92df3c9e429f2e0702dd2db3b9dc2a00e0702c92d949a4c9a4d148a40e06e0702b5ad547a3c964b1389c0a04e0702a1ad1249240a04e0702912cd2391b81c0a03b248a44e070270ec52190b81c0983afc7e3ee070250eb91e8f381c0903acc7238e070234ead1b8db81c0893a9381c0862a7381c0832a4b81c0802a2b81c07d2a0381c07a29e381c07729c381c07429ab81c071299381c06e297381c06b295b81c068293b81c066292381c064290b81c06228fb81c06028e381c05f28cb81c05d28b381c05b28a381c05a288b81c059287381c0572) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b41_ok : Covered b41 := finish b41c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨128,144,256,512,32768,81920⟩ := (cutB 384 (cutB 320 (cutF 57344 (cutB 288 (cutF 45056 b0_ok b1_ok) (cutF 45056 b2_ok b3_ok)) (cutF 69632 (cutB 288 (cutA 136 b4_ok b5_ok) b6_ok) (cutB 288 (cutA 136 (cutF 75776 b7_ok b8_ok) b9_ok) (cutA 136 b10_ok b11_ok)))) (cutF 57344 (cutF 45056 (cutB 352 b12_ok b13_ok) (cutB 352 b14_ok b15_ok)) (cutF 69632 (cutB 352 b16_ok (cutA 136 b17_ok b18_ok)) (cutB 352 (cutA 136 b19_ok b20_ok) (cutF 75776 b21_ok (cutA 136 b22_ok b23_ok)))))) (cutB 448 (cutF 57344 (cutB 416 (cutF 45056 b24_ok b25_ok) (cutF 45056 b26_ok b27_ok)) (cutF 69632 (cutB 416 (cutF 63488 b28_ok b29_ok) b30_ok) (cutB 416 (cutF 75776 b31_ok b32_ok) b33_ok))) (cutF 57344 (cutB 480 (cutF 45056 b34_ok b35_ok) (cutF 45056 b36_ok b37_ok)) (cutF 69632 (cutB 480 b38_ok b39_ok) (cutB 480 b40_ok b41_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
