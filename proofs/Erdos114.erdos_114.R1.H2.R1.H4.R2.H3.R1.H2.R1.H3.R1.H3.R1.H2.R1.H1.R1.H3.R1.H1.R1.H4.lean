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
def b0 : Box := ⟨128,136,256,288,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26045 :=
  Segment.checked (readColumns 256 0x87381c0964b130e1ae0702552a4a386381c0944a11ce14e07024d2645384b81c0924910ce0ee0702452241382381c09048100e02e07023d1e3e37f381c0b85c23d1e3d47d381c0b75ba391c3b47ab81c0cc662dd6e8d468e95dee070359accc662dd6e8d468e59cce070375a886430e11ac37171381c037274b81c036277381c036279b81c03627bb81c03527db81c03527fb81c036281b81c036283381c036284b81c037286b81c038288381c039289b81c03a28b381c03b28c381c03c28db81c03d28eb81c03f290381c041291381c042292381c044293381c046293b81c049294b81c04b295381c04d295b81c050295b81c053296381c056295b81c05a295b81c05d295381c061294b81c064293b81c068292381c06c290b81c07128eb81c07528cb81c07a28ab81c07e289381c083287381c088285b81c08d284381c093282b81c098281381c09e27fb81c0a427eb81c0aa27cb81c0b027b381c0b7279381c0be277381c0c7274381c0d2299c7466917199c4c6650f198c286630619840c65f00196bf8658fc195bec652fa1943e464cf8192be0646f7190bdc63ef718ebe0634f818c3e462afb188bf061aff1000000000000000006d3205bec5171381c0c5272381c0c6272b81c0c7273381c0c9273381c0cb273381c0ce272b81c0d3272381c0d82000000000075381c0dc276b81c0d7277b81c0d4278b81c0d0279b81c0cd27a381c0ca27ab81c0c727b381c0c427bb81c0c227c381c0bf27c381c0bc27cb81c0ba27cb81c0b727d381c0b527d381c0b227d381c0b027d381c0ae27cb81c0ac27cb81c0aa27c381c0a827bb81c0a627bb81c0a527b381c0a327ab81c0a227a381c0a0279381c09f278b81c09e277b81c09d277381c09c276381c09b275381c09a274381c099273381c099271b81c0982702605bc9716d25c5ac9716825c5909715fa5c57098175381c0db58a68df0e0703554e9f380b81c0d0284b81c0cc288381c0c828bb81c0c428eb81c0bf291381c0b6293b81c0a8296381c0a3298381c0a029ab81c09f29cb81c09e29e381c09e2a0381c09e2a2381c09f2a3b81c0a02a5381c0a12a6b81c0a22a8381c0a32a9b81c0a42aab81c0a62ac381c0a72ad381c0a92ae381c0ab2af381c0ad2b0381c0b02b0b81c0b32b1381c0b62b1b81c0b92b2381c0bc2b2381c0bf2b2b81c0c22b2b81c0c52b2b81c0c82b2b81c0cb2b2b81c0cf2b2b81c0d22b2381c0d62b1b81c0d92b1381c0dd2b0b846c0e61af3a86b8f01ad3d46b0fb1aac086a5091a7440695181a1495c6e070370dd6e572b81c0d2377badd6e773b81c0cd4793b5dae974b81c0c947abbddeea75381c0c747c3c9e4ec76381c0c447d3cde6ed76b81c0d26930d5faf57abb9dce070345a2c157fbbddee070341a0c0480bc1e0e07033d9ebe481bc5e2e07033d9ebd482bc9e4e0703399cbc483bcde6e0703359ac4622e9612f47a381c0b93853d5eae0702e0e18f67b381c0b6387381c0b4288381c0b3289381c0b228a381c0b128bb81c0b028cb81c0b028eb81c0af290b81c0af294381c0af29c381c0b02a2c4a24e0702c0e99168b381c0b03a8c6230e0702c0ead1b8db81c0b03ad381c0b02af381c0b02b148642e0702c0ecb2291381c0b03b4c9248e0702c0ed92693381c0b13b7c9e4ee0702c4ee32894381c0b13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨136,144,256,288,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26071 :=
  Segment.checked (readColumns 256 0x21ce0702613050386b81c0974b934e18e0702592c4b385b81c0954a924e14e07024d2646384381c09249110e0ce0702452242381b81c09148904e02e0702e17090480fd1fae0702e1708f478f91f2e0702dd6e8e470f11e8e07033198b75ba391c3b577381c0d569a1d0e3a471b81c0de69a190c3946b8e05c6e0700dc9d2e0700dc9dce0700dc9e6e0700d89eee0700d89f6e0700d89fee0700d8a04e0700dca0ce0700dca12e0700e0a18e0700e0a1ee0700e4a24e0700e8a2ae0700eca30e0700f4a34e0700f8a3ae070100a3ee070104a42e07010ca46e070114a4ae07011ca4ee070124a52e070130a54e070138a56e070144a58e070150a58e07015ca58e070168a56e070174a54e070184a52e070194a4ee0701a4a4ae0701b4a42e0701c4a3ce0701d4a32e0701e8a2ae0701fca24e070210a1ce070224a16e070238a10e07024ca0ae070264a04e0702789fee0702909f8e0702ac9f2e0702c49eae0702e09e4e0703009dae070324a5f2673381c0d639a46866915199c446670c1994206630419840065efe1973f065afa195be0654f7194bd864ef5192bd4648f51913d0640f418f3d4636f518cbd862ef718a3e0622f9186bec60f00100000000000000006db2c5c0c9171381c0c9271b81c0c9272381c0cb272b81c0cd272b81c0d0272b81c0d4271b81c0da2000000000072b81c0de275381c0d8276381c0d4277381c0d1278381c0cd278b81c0ca279b81c0c727a381c0c527ab81c0c227b381c0bf27b381c0bc27bb81c0ba27bb81c0b727c381c0b527c381c0b227c381c0b027c381c0ae27bb81c0ac27bb81c0aa27b381c0a827b381c0a627ab81c0a527a381c0a3279b81c0a1279381c0a0278b81c09f277b81c09d277381c09c276381c09b275381c09b274b81c09a273b81c099272381c098271381c09826fa605b89716ca5c5a897166a5c58a9715ea5c56c97177381c0d957a68df4e0703514c9f381b81c0cf285b81c0cc289381c0c828c381c0c328f381c0be291b81c0b4294381c0a7296b81c0a2299381c09f29b381c09e29d381c09d29f381c09d2a1381c09d2a2b81c09e2a4381c09f2a6381c0a02a7b81c0a12a9381c0a22aa381c0a32abb81c0a52acb81c0a62ae381c0a82af381c0aa2b0381c0ac2b0b81c0af2b1b81c0b22b2381c0b52b2b81c0b82b3381c0bb2b3381c0be2b3b81c0c12b3b81c0c42b3b81c0c72b3b81c0ca2b3b81c0cd2b3b81c0d12b3381c0d42b2b81c0d82b2b81c0dc2b1b806c4e41b0ba46beee1aebcc6b6f91acc006ad061a943469d151a4485cae070360dd6e0703409dee0703309e6ee773a5d2e0703251eae0703189f0f2793b1d8e0703111f4e0703089faf57abb9dce070341a0c057fbddeeef77b81c0d0682fd602f87c3c1e0e07033d9ebe581be9f4f178b81c0ce672f1608f279381c0ce672ed20cf379b81c0cd66ae9210f47a381c0b93853d5eae07033198c2612dd618f67b381c0b63873ddeee0702d0e1ee0702cca22e0702c8a26e0702c4a2ae0702c0a2ee0702c0a34e0702bca3ae0702bca44e0702bca58e0702c0a7d0f87b81c0b03a445228e0702c0e9d178bb81c0b13aa46a34e0702c4eb11c8e381c0b13aec7a3ce0702c4ec12090381c0b13b248a44e0702c4ecf2391b81c0b13b54964ae0702c4edb2693381c0b23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨128,136,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 26960 :=
  Segment.checked (readColumns 256 0x220e07024d2646387b81c09249110e1ae0702452242386381c09048100e14e07023d1e3e384381c08e470f0e0ae0702351a3a381381c0b75ba351a3947fb81c0b65b231183747db81c0b65b22d163647b381c0cb65ad96c8b458d55e0e070359accb65ad56a8a450d19cee070371a683418cd1ac32171381c032274b81c031277381c031279381c03127bb81c03127db81c03127fb81c031281381c031283381c032284b81c032286b81c033288381c034289b81c03528ab81c03628c381c03728db81c03928eb81c03a290381c03c291381c03e292381c040293381c042294381c044294b81c046295b81c049295b81c04c296381c04f296381c052296381c055295b81c058295b81c05c294b81c060294381c064292b81c068291b81c06c28fb81c07028e381c07528c381c07928ab81c07e289381c083287b81c089286381c08e284b81c093283381c099281b81c09f280381c0a527e381c0ac27cbddeef57abc9e4ec76381c0b367abc9e4ef77ba9d4e0702ed5e0ec763a1d0e07031126d2174b81c0d039cc5c6711219c43c66f0b19b42066905199c0c66501198bfc660fe1973f465afc195bec652fb1943e864cfa1923e8644fa1903e863afb18dbec630fc18abf8624ff186c084000000000000001a6c916db105bec2171381c0c2272381c0c3272b81c0c5273381c0c7273381c0ca273b81c0cd273381c0d1272381c0d7200000000000073381c0db275381c0d6276381c0d2277381c0cf277b81c0cc278381c0c9278b81c0c6279381c0c3279b81c0c027a381c0bd27a381c0bb27ab81c0b827ab81c0b527ab81c0b327ab81c0b127ab81c0af27a381c0ad27a381c0ab279b81c0a9279381c0a7278b81c0a5278b81c0a4278381c0a2277381c0a1276b81c0a0275b81c09f275381c09d274381c09c273381c09c272381c09b271381c09a2702645ba9916d2605ae98169a6059a97163a5c57e9815ca605d6e070369649a37d381c0d355278e08e07033ca18e07032ca26e07031ca34e07030ca40e0702f8a4ae0702e4a54e0702c4a5ee0702a8a68e070298a70e070290a78e070288a80e070284a88e070284a8ee070288a94e070288a9ce07028caa2e070290aa8e070294aace070298ab2e07029cab6e0702a4abce0702a8ac0e0702b0ac4e0702bcac6e0702c4acae0702d0acce0702dcacee0702e8ad0e0702f4ad0e070300ad2e07030cad2e070318ad2e070324ad2e070330ad2e070340ad2e07034cad0e07035cad0e07036cacee070378acce21b2b9c6c6eb1b13c06c0f51af3e86b7001acc186ad0c1a944869b1c71b81c0db3a24a9dae673381c0cf478ba1d0e070328deaea75381c0c637cbb1d8e07030cdf8ee77381c0c037f3bddee07033d9ebe480bc1e0e0703399cbc481bc5e2e0703359aba4833cde6e0703359ab94843d1e8e07033198b74853d5eae07032d96b6486bd9ece07032d96b5487bddeee07032994bf5facd622f87c381c0c964af97cb258a3e9f4e0702c0e2ce0702b8a32e0702b4a36e0702aca3ce0702a8a42e0702a4a4ae0702a0a56e07029ca6ce07029ca88e07029ca9b168b381c0a83a9c6632e0702a4eb11c8e381c0aa3ae47a3ce0702a8ebee0702acac6e0702b0acd2391b81c0ac3b4c9248e0702b0edb2693381c0ad3b7c9e4ee0702b4ee52994b81c0ae3bacaa54e0702bceef2b95b81c0af3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨128,136,256,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26346 :=
  Segment.checked (readColumns 256 0x88381c09249110e1ee0702452242386b81c090480fce18e07023d1e3d385381c08e470ece10e0702351a3a382b81c08c460e0e04e0702d96c8b458d91fee0702d96c8b458d51f6e0702d56a8a450d11ece07032d96b55aa291433578381c0d66b32d96b55aa251232673b81c0dc690c4daa301700bc5d0e0700bc9dae0700b89e4e0700b89ece0700b89f4e0700b89fce0700bca04e0700bca0ae0700bca12e0700c0a18e0700c4a1ee0700c8a24e0700cca2ae0700d0a2ee0700d4a34e0700dca38e0700e0a3ee0700e8a42e0700f0a46e0700f8a48e070100a4ce070108a4ee070110a50e07011ca52e070128a52e070134a52e070140a50e07014ca50e07015ca4ce070168a4ae070178a46e070188a40e070198a3ce0701a8a36e0701bca32e0701cca2ce0701e0a26e0701f4a22e070208a1ce07021ca18e070234a12e070248a0ce070260a06e070278a00e0702909fae0702ac9f2e0702c89eae0702e89e0e07030c9d2e070340a691e19a46066715199c446650e198c2c66109197c1c65d05196410657021954046510119340064b00191bfc642ff18fbfc63b0018d40062f0118a408623041000000000000000006a31c5b6c316fb045c4e0703049c6e0703089cae0703109cce0703189cce0703249cee0703349cce0703449c8e07035c8000000000000001c8e07035c9cee0703489d2e07033c9d4e07032c9d8e0703209dae0703149dce0703089dce0702fc9dee0702f09dee0702e89e0e0702dc9e0e0702d49e0e0702cc9dee0702c49dee0702bc9dce0702b49dae0702ac9dae0702a89d8e0702a09d6e0702989d4e0702949d0e0702909cee07028c9cae0702889c8e0702849c4e0702809c09f16f2785b89e16ca745ac9d16927459c9c1642705849d15d2745669f176381c0da27d381c0d3282381c0ce286b81c0cb28a381c0c728d381c0c4290381c0c0293381c0bc295b81c0b8298381c0b329ab81c0af29cb81c0ab29eb81c0a82a0b81c0a72a2b81c0a62a4381c0a52a6381c0a52a7b81c0a62a9381c0a62aab81c0a72ac381c0a82ad381c0a92aeb81c0aa2afb81c0ac2b0b81c0ae2b1b81c0b02b2b81c0b32b3381c0b62b3b81c0b82b4381c0bb2b4b81c0be2b5381c0c12b5381c0c42b5b81c0c72b5b81c0ca2b5b81c0ce2b5b81c0d12b5b81c0d52b5381c0d82b4b81c0dc2b4b806d0e41b33a06caed1b1bc46c4f61b03f06bb011adc1c6b10d1aa44c69f1e71b81c0db3a34b1dae673381c0cf4793a5d2e070324deceb75b81c0c537cbb1d8e070308dfaee77381c0bf37fbbddee07033d9ebd4813c5e2e0703399cbb482bc9e4e0703359ab9483bcde6e07033198b84853d5eae07032d96b64863d9ece07032994b44873ddeee07032994b3488be1f0e07032592b2489be5f2e07032190bc5e2c162afa7d381c0c763aed76ae58c381c0ad28d381c0ab28eb81c0aa28fb81c0a8291b81c0a7293b81c0a7296b81c0a629c381c0a62a344e26e070298e9f178bb81c0a63aac6a34e0702a0eb51d8eb81c0a93af47e3ee0702a4ec32090381c0aa3b2c8a44e0702aced12492381c0ab3b649a4ce0702b0edf2793b81c0ad3b94a652e0702b4ee92a95381c0ae3bbcae56e0702bcef52d96b81c0af3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨136,144,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26964 :=
  Segment.checked (readColumns 256 0x220e0702552a4a387b81c0944a11ce1ce07024d2645386b81c0924910ce16e0702452241384b81c090480fce0ee07023d1e3d382b81c0b75ba391c3b481381c0b75ba351a3a47f381c0b65b2311862310e15f4e0702d96c8c460dd1eae07032d96b65b22d1636577b81c0d569a110835471b81c0de690d0dae33171b81c033274b81c032277381c032279381c03227bb81c03127db81c03127f381c032281381c032283381c032284b81c033286381c034287b81c035289381c03628ab81c03728c381c03828d381c03a28eb81c03b28fb81c03d290b81c03f291b81c040292b81c043293b81c045294b81c047295381c04a295b81c04c296381c04f296381c052296381c055296381c059295b81c05c295381c060294381c064293381c068291b81c06c28fb81c07128e381c07528c381c07a28ab81c07f288b81c084287381c089285b81c08e284381c094282b81c09a281381c0a027fb81c0a627db81c0ad27c381c0b427a3c5e2ef77ba9d4e0702f16632977badd6e773b81c0c659bc79cee070350e731519cc446710d19bc2466d0619ac0c669011993fc662fd1983f065cfb196be8656f91953e0650f81933dc648f71913dc640f718f3e0638f818cbe462efa18a3ec620fd1863fc4000000000000001a8cc16e31c5c0c6171381c0c6271b81c0c8272b81c0c9273381c0cc273381c0cf272b81c0d3271b81c0d92000000000000073381c0d8274b81c0d3275b81c0cf276381c0cc277381c0c9277b81c0c6278381c0c3278b81c0c0278b81c0bd279381c0bb279b81c0b8279b81c0b5279b81c0b3279b81c0b0279b81c0ae279381c0ad279381c0ab278b81c0a9278381c0a7278381c0a5277b81c0a4277381c0a2276b81c0a1275b81c09f275381c09e274381c09d273b81c09c272b81c09b271b81c09a2702685bc9916e2605b29816aa605a297165a5c5889715f25c56e97177b81c0d858a64df8e070349509d383381c0ce287381c0ca28ab81c0c628db81c0c2290b81c0bd293b81c0b8296381c0b0298381c0a929ab81c0a529cb81c0a329eb81c0a12a0b81c0a12a2b81c0a02a4b81c0a12a6381c0a12a7b81c0a22a9381c0a32aab81c0a42ac381c0a52ad381c0a62aeb81c0a82afb81c0a92b0b81c0ab2b1b81c0ae2b2b81c0b02b3381c0b32b3b81c0b62b4381c0b92b4b81c0bc2b5381c0bf2b5381c0c22b5b81c0c52b5b81c0c82b5b81c0cb2b5b81c0ce2b5b81c0d22b5381c0d52b5381c0d92b4b81c0dd2b43846cee51b33a86c8ee1b13cc6c2f81af3f86b9041acc246ad101a8c69cce07035ce972676b99cce0703391e4e974b81c0c937abbddeea75381c0c547cbb1d8e070308df8ee77381c0bf37f3bddee0702f4e02f078381c0ce672ed206f178b81c0cd66ae920cf379b81c0cc662e1210f47a381c0cc662dd214f57ab81c0cb65ad9218f67b381c0ca652d121cf77bb81c0ca652cd222f87c381c0c964af57ab1589be5f2e0702c0e2afa7d381c0ae38bb81c0ac28d381c0ab28e381c0aa28fb81c0a9291381c0a8293381c0a7297381c0a729fb81c0a72a5c562ae0702a0ea3188c381c0a93ab46e36e0702a8eb51d8eb81c0ab3af47e3ee0702acec32090381c0ac3b2c8a44e0702b0ed12492381c0ad3b5c964ae0702b4edd2793b81c0ae3b8ca250e0702bcee92a95381c0af3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨136,144,256,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26366 :=
  Segment.checked (readColumns 256 0x88381c0944a11ce1ee07024d2645387381c0924910ce1ae0702412040385b81c08f478f8e12e0702391c3c383b81c08e470ece0ae0702dd6e8d468e5204e0702d96c8c460dd1fce0702d96c8b458d91f4e0702d96c8b458d51eae07032d96b55aa291434577b81c0d668a090432471b81c0de688c8dae31171381c030274381c030276b81c02f279381c02f27b381c02f27d381c02f27f381c02f281381c030282b81c030284381c031286381c031287b81c032288b81c03328a381c03528bb81c03628cb81c03728e381c03928f381c03b290381c03c291381c03e292381c040292b81c043293b81c045294381c048294b81c04a294b81c04d294b81c050294381c054294381c057293381c05b292b81c05e291b81c062290381c06628f381c06b28db81c06f28c381c07428b381c078289b81c07d288381c083287381c088285b81c08d284381c093283381c099281b81c09f27fb81c0a527e381c0ac27c381c0b327a381c0bb277b81c0c52974a1cee070350e691b19a45866913199c3c6650c198c2466107197c1465d03196c04657001953fc650fe193bf864afd191bf4644fd1903f463afd18dbf4632fe18b3f8626ff18840461704100000000000000006ab285b8c61703145c4e0703149c6e07031c9cae0703249cce07032c9cce07033c9cae07034c9c6e07036480000000000000001c6e0703509cce07033c9d0e0703309d2e0703209d4e0703149d6e0703089d8e0702fc9dae0702f49dae0702e89dce0702dc9dce0702d49dae0702cc9dae0702c49dae0702bc9d8e0702b49d8e0702ac9d6e0702a49d4e0702a09d2e0702989d0e0702949cee07028c9cae0702889c8e0702849c4e0702809c09f16f27c5b89e16d2745ae9d16a2745a09c16627058c9c15fa705709d158a785dee0703609fae070348a0ce070338a1ee070328a2ce070318a38e07030ca44e0702fca50e0702eca5ae0702dca64e0702cca6ce0702b8a76e0702a8a7ee07029ca86e070298a8ce070294a94e070294a9ae070294aa2e070294aa8e070294aaee070298ab2e07029cab8e0702a0abee0702a4ac2e0702acac6e0702b4acae0702bcacee0702c8ad0e0702d0ad2e0702dcad4e0702e8ad6e0702f4ad8e070300ad8e07030cadae070318adae070324adae070330adae070340adae07034cad8e07035cad8e070368ad6e070378ad4e21b4b986d0eb1b33c06c8f51b13e86c0ff1af4146b70b1ac4446a71c73381c0d73a6c9ddce773b81c0ce49ecede6e974b81c0c847b3add6e070310df4ed76b81c0c137ebb9dce0702f8dfeef77b81c0bc3813c5e2e0703359aba482bc9e4e0703359ab9483bcde6e07033198b7484bd1e8e07032d96b64863d9ece07032994b44873ddeee07032994b34883e1f0e07032592b14893e5f2e07032190bc5e2c1628fa7d381c0c763aed76ae58bbedf6e0702b4e32e0702aca36e0702a8a3ce0702a0a40e07029ca48e070298a50e070298a60e070294a831088381c0a63a6c5a2ce070298ea7198cb81c0a83ac47238e0702a4eb91e8f381c0aa3b048240e0702a8ec92291381c0ab3b3c8e46e0702b0ed52592b81c0ac3b6c9a4ce0702b4ee12894381c0ae3b9ca652e0702b8eed2b95b81c0af3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨128,136,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26774 :=
  Segment.checked (readColumns 256 0x83381c09a4d14ce0ae0702653251382381c0974b938e06e0702592c4c381381c0954a928e02e0702e974944a11d1fee0702e97493499191fae0702e57292491111f4e0702e57291489091eee0702e57291489051e6e07033198b85c241203f577381c0d668a21103e473381c0dd69221103d46a8f05c03b173b81c03a276381c03a278381c03927a381c03927c381c03927e381c039280381c039281b81c039283381c03a284b81c03b286381c03b287b81c03c289381c03d28a381c03e28bb81c03f28cb81c04128e381c04228f381c044290381c046291381c048292381c04a293381c04c294381c04e294b81c051295381c054295b81c056296381c059296381c05c296b81c060296b81c063296b81c067296381c06b295381c06f293b81c073291b81c07728eb81c07c28c381c081289b81c086287b81c08b285b81c090283b81c096282381c09b280b81c0a127eb81c0a827d381c0ae29dcb1eee0702d4e7d2679b81c0bd3a0c7ddce070318e851874381c0d23a24446870b1a1c18685011a13ec682f71a03cc67ef019fbb867ceb19eba4678e719db98674e419c38c66ee219b384668e0199b80662e070378a60e070378a5ce070374a58e070374a54e070374a50e070374a4ce070374a48e070374a42e070374a3ee070378a38e070378a32e018bb80628e0188b8061ce1185b88610e3182390602e517eb9c5f2e81000071b81c0dd272381c0dc272b81c0dc272b81c0dd6eb68dcae070375bad9372381c0db200000000000000000000006cb545c0cc172381c0c7273381c0c2274381c0bf274b81c0bc274b81c0b9275381c0b6275381c0b4275381c0b2275381c0af275381c0ad275381c0ab274b81c0a9274b81c0a8274381c0a6273b81c0a5273381c0a3272381c0a2271b81c0a12702805be9f16ea785b49e16b2745a49d1662705889c15e27056c9c175381c0db57274df0e070354a02e070340a14e070330a22e070320a30e07030ca3ce0702e8a46e0702fd7eaf57a9d4e9e594381c0be5f2b55aa552a7165ae0702f57aac5628d469f4fa69a64e070264a6ce070260a74e07025ca7ce07025ca84e07025ca8ce070260a92e070264a9ae070268aa0e07026caa6e070274aace070278ab0e07027cab6e070284abae07028cac0e070294ac4e07029cac6e0702a8acae0702b0acce0702bcacee0702c8ad0e0702d4ad2e0702e0ad4e0702ecad4e0702f8ad6e070304ad6e070310ad6e07031cad6e070328ad6e070338ad6e070344ad4e070354ad2e070360ad0e070370acee01b33946caea1b1bbc6c2f61afbf06bb031adc286af1371b81c0dc3a9c75d4e070340e9b2777bb5daeb75b9dcee07032da853479381c0c637ab81c0c327c381c0c027d381c0be27e381c0bc27fb81c0ba280b81c0b9281381c0b8282381c0b7283381c0b6283b81c0b5284c1a0d0381bf9fcf47a381c0cb65ad5e14e07032994b4385b81c0ca652d0e18e07032994b3386b81c0ca652fd7eb348740a04f77bb81c0c964af97cb2687bddeee0702c8e20f87c381c0b1388be1f0e0702c0e24f97cb81c0b0389b81c0b028ab81c0b028b381c0b128bb81c0b228cb81c0b329fcda38e0702d4e993198c5a2ce0702d92a7198cb81c0b73ac47238e0702dceb91e8f381c0b83b048240e0702e4ec72190b81c0b93b3c8e46e0702e8ed52592b81c0ba3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨136,144,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26726 :=
  Segment.checked (readColumns 256 0x82b81c09c4e160e0ae07026d3655382381c0994c948e06e0702f178984c141204e0702f178974b935202e0702ed76964b12d200e0702ed76954a9251fce0702e974944a11d1f8e0702e97493499151f2e0703359ab95ca49246b3590d9ece0703359ab95ca452242579381c0d66b33198b85c2412040676b81c0d867a1d0e3f471b81c0de680f8dac3d1700f05cee0700ec9d8e0700ec9e0e0700e89e8e0700e89f0e0700e89f8e0700e89fee0700e8a04e0700e8a0ce0700eca12e0700eca18e0700f0a1ce0700f4a22e0700f8a28e0700fca2ce070100a32e070108a36e07010ca3ae070114a3ee07011ca44e070120a46e07012ca4ae070134a4ee07013ca52e070148a54e070150a54e07015ca56e070168a58e070174a58e070184a58e070190a58e07019ca58e0701aca54e0701bca50e0701d0a46e0701e0a3ae0701f4a2ee070204a26e070218a1ce070230a14e070244a0ee070258a06e070270a00e0702889fae0702a49f2e0702bca792a7b381c0b639fc91e4e0702fce831e76b81c0c83a1459cce070358e870f1a1c28685041a13fc682fa1a0bd4680f219fbbc67cec19eba8678e819db98674e419cb8c670e119bb8066ae019a381c0de299b81c0de298b81c0dd297b81c0dc297381c0dc296381c0db295381c0db294381c0db293381c0db292381c0db290b81c0db28fb81c0dc28e381c0dc28cb81c0dd28bb81c0dd28a381c0de288b81c0de287380616e018438460ae218138c5fce417d3945ece7100071381c0de271b81c0dd272381c0dc272b81c0dc272381c0de6f36cdc6e070379bcdc3000000000000000000000006c3485bec9171381c0c4272381c0c0272b81c0bd273381c0ba273b81c0b7273b81c0b5274381c0b2274381c0b0274381c0ae274381c0ac273b81c0aa273b81c0a8273381c0a7272b81c0a5272381c0a4271381c0a32702885bea116ea805b69f16c2785a89e167a745929d1602745729d1592745dae07036554a037d381c0d4281b81c0cf285b81c0cc289381c0c728cb81c0c228fb81c0ba292b81c0bf5fabd5ea753a79654e0702f97cad56a91489b597b81c09a299b81c09829c381c09729e381c0972a0381c0962a2381c0972a3b81c0982a5b81c0992a7381c09a2a8b81c09b2aa381c09c2abb81c09d2ad381c09f2ae381c0a02afb81c0a22b0b81c0a42b1b81c0a62b2b81c0a92b3381c0ab2b4381c0ae2b4b81c0b12b5381c0b42b5b81c0b72b6381c0ba2b6381c0bd2b6b81c0c02b6b81c0c32b6b81c0c62b6b81c0c92b6b81c0cd2b6381c0d02b6381c0d42b5b81c0d72b5b81c0db2b53806d0e41b3ba46ccee1b23d06c4fb1b04086bb091ad449cae070360ead1b75b81c0cf3a8c91dee070328e952e79b81c0c537b381c0c227c381c0bf27db81c0bd27eb81c0bb27fb81c0ba280b81c0b8281b81c0b7282b81c0b6283381c0b6284381c0b5284b81c0b4285381c0ca652d0e16e07032994b3386c1e0f0180bd9ece07032994b3686b81c0c964ac8e1ce0702c8a1f0381bddeee07032592bd5eadd6eb178841208f87c381c0b14883e1f0e0702c0e22f87c381c0b03893e5f2e0702c0e26e0702c0a28e0702c4a28e0702c8a2ae0702cca2ce0702d4a8d338c381c0b63a7c8e3ce0702dceab1a8d381c0b83ad4763ae0702e0ebd1f8fb81c0b93b148642e0702e8ecb2291381c0ba3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨128,136,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27787 :=
  Segment.checked (readColumns 256 0x84381c0974b934e0ee0702552a4a383381c0944a120e0ae07024d2646382381c09249110e04e0702e5729148909200e0702e17090481011fce0702e1708f478f91f6e0702e1708f478f51f0e07033198b75ba391c3b57a381c0cc662dd6e8d468e95dee070355a239373381c0dc688e0daa371700d85cee0700d49d8e0700d49e0e0700d09e8e0700d09f0e0700d09f8e0700d09fee0700d0a06e0700d4a0ce0700d4a12e0700d8a18e0700d8a1ee0700dca22e0700e0a28e0700e4a2ee0700eca32e0700f0a38e0700f8a3ce0700fca40e070104a44e07010ca48e070114a4ce07011ca50e070128a54e070130a56e07013ca58e070148a58e070154a5ae070160a5ce07016ca5ce07017ca5ce070188a5ae070198a58e0701a8a54e0701b8a4ce0701cca40e0701dca36e0701f0a2ee070204a26e070218a1ee070230a16e070244a10e07025ca08e070274a6f3580b81c0a339ecb5fae0702a8e81277cb81c0b13a1489eae0702e4e891c78381c0c33a2c55d2e070340e8d0e1a342468b041a2c00688fc1a1be0686f51a13cc682f01a03b867eec19f3a867ae919e39c674e619cb94670e419b38c66ae2199b84664e119838065ce0196380656e0194b8064ce0192380642e018f380638e018cb8462ce1189b88622e218738c614e4183b94608e5180b985fae817c3a84001c6e0703749c8e0703709cae07036c9cce070371b8d8372b81c0dc6e35cdc8e07036880000000000000000000000001b2cd16f31c5c0c2171381c0bf271b81c0bc271b81c0b9272381c0b6272381c0b3272381c0b1272381c0ae272381c0ac271b81c0ab271b81c0a9271381c0a72702985c0a416f28c5b8a216da845b0a016b27c5a69e167a745949d161a7057a9c15ba705d6e070369609d37d381c0d354280e08e07033ca18e070328a28e070318a36e070308a42e0702eca4ce0702bca58e07030582b2592a954a2598b81c0c0602c160a854291489f69ab81c09d29d381c09c29f381c09b2a1381c09a2a3381c09a2a4b81c09b2a6b81c09b2a8381c09c2a9b81c09d2ab381c09e2acb81c0a02ae381c0a12af381c0a32b0b81c0a42b1b81c0a62b2b81c0a82b3b81c0ab2b4381c0ae2b5381c0b02b5b81c0b32b6381c0b62b6b81c0b92b7381c0bc2b7381c0bf2b7b81c0c22b7b81c0c52b7b81c0c82b7b81c0cc2b7b81c0cf2b7b81c0d32b7381c0d62b7381c0da2b6b81c0de2b63886d6e61b4bac6d0f01b33d46cafb1b1c046c1071aec41c6e07036ceb519763a5d2e673381c0ce5aac85e2ec763a1d0e0703216a12a7a381c0c33a34ddf0f2793b1d8e0702fd5f6f77bbd1e8ed76b81c0bc57f3e9f4f67b3bddee0702e5600e0702dca06fe7f3e9f4f178b81c0b5582c0200fb7dbc9e4e0702d160ee0702c8a12e0702c4a1700803d5eae0702c121b0180bd9ece0702bd21ce07031d8eae38841208f87c381c0c763ab56250582be5f2e0703198cac589c1a0cf97cb81c0c6632b1628fa7d381c0c6632ad22cfb7db81c0c6632e572ab58bbedf6e0703158ab85c2a9630fc7e381c0aa38d3f5fae0702a4e38fe7f381c0a838f381c0a8291381c0a8294381c0a92a4cba5d148a381c0aa4a846230e0702b0eab1a8d381c0ae3acc7238e0702c0ebb1e8f381c0b13b0c8240e0702ccecb2291381c0b43b449248e0702d4ed72592b81c0b63b749e4ee0702d8ee32894381c0b73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨128,136,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27253 :=
  Segment.checked (readColumns 256 0x84381c0954a928e0ee0702512848383381c09349914e0ae0702492443382381c0b95ca452241481381c0b85c241203f480381c0b85c23d1e3d47f381c0b75ba391c3c47db81c0b75ba351a3a47c381c0cc662dd6e8d468e55e8e07032d96b65b2311837577b81c0d667a0d0636473381c0dc680d4daa3416f8cc5cce0700cc9d6e0700c89e0e0700c89e8e0700c89f0e0700c89f6e0700c89fee0700c8a04e0700c8a0ae0700cca10e0700cca16e0700d0a1ce0700d4a22e0700d8a26e0700dca2ce0700e4a30e0700e8a34e0700f0a3ae0700f4a3ee0700fca42e070104a44e07010ca48e070114a4ce070120a4ee070128a50e070134a52e070140a52e07014ca52e070158a52e070164a52e070174a50e070180a4ce070190a48e0701a0a42e0701b4a3ce0701c4a36e0701d8a2ee0701eca28e070200a22e070214a1ce070228a16e070240a10e070258a08e070270a02e0702889fae0702a4a732f7cb81c0b139f49deae0702e4e832078381c0c23a1465d2e070340e89121a2434687081a1c10685001a13f0682f91a03d867ef419fbc867cf019ebb8678ec19dbac672ea19c3a066ee719b398668e5199b90662e4197b8c65ce3196388654e2194b8864ce1192384642e218fb88638e218cb8862ee318a38c622e3187390616e418439460ae61813985fce717d3a44001c6e0703749c8e0703709cae07036c9cce070371b8d7372b81c0dc6e35cdc8e070364800000000000000000000000000001aec716cb085b6be16e2ec5bab816ead45bab316eac45baaf16e2b45b6ab16d2a85b2a816ba9c5aaa6169a945a0a4166a90592a3161a8c57aa315b29055ca5175b81c0da27d381c0d3282b81c0ce286b81c0ca28ab81c0c728db81c0c3291381c0be293b81c0b9296b81c0b1299381c0a929b381c0a429db81c0a129fb81c09f2a1b81c09e2a3b81c09e2a5b81c09e2a7381c09e2a8b81c09f2aab81c0a02ac381c0a02ad381c0a12aeb81c0a32b0381c0a42b1381c0a62b2b81c0a72b3b81c0a92b4381c0ac2b5381c0af2b5b81c0b22b6381c0b42b7381c0b72b7381c0ba2b7b81c0bd2b8381c0c02b8381c0c32b8b81c0c62b8b81c0ca2b8b81c0cd2b8b81c0d02b8381c0d42b8381c0d72b7b81c0db2b73806dce31b63a06d6ec1b53c46d0f71b33f46c9031b14246bf1171b81c0db3adc69d8e974b99cce0703396af2378bb1d8e874381c0c75a8cb1eaef77ba9d4e07030968d3a7c381c0be37e3d5eaee77381c0bb47f381c0b8280b81c0b62823edf6f279381c0b44833f1f8f379b81c0b2484381c0b1285381c0af28640602f67b381c0ae48740a04f77bb81c0ad48841208f87c381c0c6632b16250582be5f2e0703198cab589c1a0cf97cb81c0c6632ad62b0783be9f4e0703158aaa58b3edf6e0703158aa948c3f1f8e0703158aa948cbf1f8e07031188b65b2a1634fd7eb81c0a838e3f9fce07029ce3cff7fb81c0a7390381c0a6292381c0a6295381c0a72a5cc261158ab81c0a94a946632e0702aceaf1b8db81c0ac3ae47a3ce0702b8ec12090381c0b03b248a44e0702c4ecf2391b81c0b33b54964ae0702d0edb2693381c0b53b84a250e0702d8ee72994b81c0b73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨136,144,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27719 :=
  Segment.checked (readColumns 256 0x84381c0994c944e0ee07025d2e4e383381c0964b130e0ae0702552a49382381c0944a11ce06e0702e9749349915202e0702e572924910d1fee0702e57291489051fae0702e17090480fd1f6e07033198b85c23d1e3e57bb81c0cc662dd6e8e470f15e6e070359accc662dd6e8e470ed9dae07035d9e85428e91c6e070379a03936b0e05c037173b81c036276381c036278381c03527a381c03527c381c03527db81c03527fb81c035281381c035282b81c036284381c037285b81c037287381c038288b81c03928a381c03a28b381c03c28cb81c03d28db81c03f28eb81c04028fb81c042290b81c044291b81c046292b81c048293b81c04a294b81c04d295381c050295b81c053295b81c056296381c059296b81c05c296b81c05f296b81c063296b81c067296381c06b295381c06f293381c073290381c07828db81c07d28b381c082289381c087287381c08c285b81c092283b81c098282381c09e29ccc600e070290e7d2b7e381c0ab3a0499f0e0702cce85207a381c0bb3a1c69deed76badd6e773b81c0c56a2c51cee070350e8b0d1a2c2068b031a23f8686fa1a1bdc684f41a0bc4680ef1a03b467eeb19f3a4678e719db98674e519cb9066ee219b384668e1199b80662e019838065ce070378a58e070378a54e070378a50e070374a4ce070374a46e070378a42e070378a3ce070378a38e070378a32e018b380626e018838061ae1185b8860ee218238c602e417f3945f4e617a3a4401c4e0703789c8e0703709cae0703709cae07036c9cae070375bada371b81c0dc2000000000000000000000000006bb2c5b6c516eb045bebd1702e85c0b71702d05c4e0702c89c4e0702bc9c4e0702b49c0ab1702a45c0a816fa985baa516e28c5b4a216c2845aca016a27c5a09e16627858e9d160a745749c15a2705dee070361589e37e381c0d2283381c0ce287381c0ca28ab81c0c628e381c0c1291381c0bb294381c0af296b81c0c160ac964aa55289664e07030180b0582a150a45227da6ee070274a76e07026ca7ee070268a86e070268a8ee070268a96e070268a9ce07026caa2e070270aaae070274ab0e070278ab4e07027cabae070280ac0e070288ac4e07028cac8e070294acce07029cad0e0702a8ad4e0702b4ad6e0702bcad8e0702c8adae0702d4adce0702e0adee0702ecae0e0702f8ae0e070304ae2e070310ae2e07031cae2e07032cae2e070338ae2e070344ae0e070354ae0e070364adee070374adce11b6b946d8ea1b53bc6d2f41b3be86cb001b1c186c10f73381c0d73aec61dae974b99cce0703356b32078b81c0c73aa4a1eae070308e9d317c381c0be37db81c0bb27f381c0b9280bf1f8f87c3c1e0e0702d9606e0702d0a0ae0702cca0ee0702c4a12e0702c0a16e0702bca1ae0702b8a1f0984c0e06f77bb81c0ad588381c0c763ab4e250582be5f2e0703198cac589b81c0c6632ace28e0703198cab38b42210fb7db81c0c562aa962efb7db81c0c562ae170aa58c3f1f8e0703158ab75baa5632fc7e381c0a938d3f5fae0702a0e38fe7f381c0a738f381c0a8290381c0a9291b81c0aa2a64c663168b381c0ac4a946632e0702b8eaf1b8db81c0b03adc763ae0702c4ebf1f8fb81c0b33b1c8642e0702d0ecd2391b81c0b53b4c9248e0702d8ed92693381c0b73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨136,144,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27198 :=
  Segment.checked (readColumns 256 0x84b81c0974b938e10e0702592c4c383b81c0bb5da552a49483381c0ba5d2512847482381c0b95ca492444481b81c0b95ca452242480b81c0b85c2412040480381c0b85c241203f47eb81c0b85c23d1e3d47db81c0cc662dd6e8e470ed5eee07033198b75ba351a3a579b81c0cf6733198ca653158abc5e2a55284420e65dae07035d9a82410dd1c6e0703799e3636b0d45c034173381c034275b81c033277b81c033279b81c03327bb81c03327db81c03327f381c033281381c033282b81c034284381c034285b81c035286b81c036288381c037289b81c03828ab81c03928bb81c03b28d381c03c28e381c03e28f381c040290381c042291381c044291b81c046292b81c048293381c04b293b81c04e294381c051294381c054294381c057294381c05a294381c05e293b81c061292b81c065291b81c069290381c06d28eb81c07228d381c07728bb81c07b289b81c080288381c086286b81c08b285381c091283b81c097282381c09d280381c0a327ebedf6f97cbd5eaee77381c0aa69d4b5f2f77bbd5eaf2793b1d8e0702c9e7d257a381c0ba3a047ddee070314e851773b81c0d43a1c406870b1a1c1c685021a13f8682fb1a03e0680f519fbcc67cf019ebb8678ed19dbac674ea19cba0670e719b39866ae519a390664e3198b8865ee2196b84658e1195380650e0193380646e0190b8063ce018e380632e018b384628e1188b8861ce2185b8c610e3182b90604e417fb945f6e617b3a0401c4e0703789c8e0703709cae07036c9cae07036c9cae070375bada371b81c0db200000000000000000000000000000069b185acc016c2f45b2b916d2d85b4b416d2c45b4b016cab85b0ac16baac5aca916aaa05a6a716829859ca516529458ca4160290572a415929441dee0703609fae070348a0ce070338a1ee070328a2ce070318a3ae070308a46e0702f8a52e0702e0a5ce0702c4a66e0702a4a70e070290a78e070284a80e07027ca8ae070278a90e070274a98e070274aa0e070278aa6e070278aace07027cab2e070280ab8e070284abee070288ac2e07028cac8e070294acce07029cad0e0702a4ad4e0702acad6e0702b8adae0702c4adce0702ccadee0702d8ae0e0702e4ae2e0702f0ae4e0702fcae4e070308ae4e070314ae6e070320ae6e070330ae6e07033cae4e07034cae4e070358ae2e070368ae2e070378ae0e21b7b9c6daeb1b63c06d6f61b4bf06cf021b2c206c51173381c0d73af465dae070330eb521793b5dae974b81c0c65ab4a9ecf0783add6e07030569f337cbd5eaf2793b1d8e0702f59f8e0702e89fefb7dbddeeef77b81c0b8580b81c0b5282381c0b3283381c0b2284381c0b0285c160b00803d5eae0702bd618e0702b8a1ce0702b4a20e0702b0a250582be5f2e0703198cab589b81c0c562aa8e2b0783be9f4e0703158aa958b42210fb7db81c0c562aa562f0984bedf6e07031188a858c3f1f8e07031188b65b2a1634fd7eb81c0c4622d96ca758dbf5fae07029ce38fe7f381c0a638f3fdfee070298e40e070298a44e07029ca833e92b81c0a93a74ca65178bb81c0aa4aac6a34e0702b0eb51d8eb81c0ae3af47e3ee0702c0ec52190b81c0b13b2c8a44e0702cced32492381c0b43b649a4ce0702d4edf2793b81c0b63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨128,136,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26870 :=
  Segment.checked (readColumns 256 0x1fee0702dd5a5d37f381c0bf5fadd6eae572753a5a67eb81c0be5f2b55a9c4e15d5f8e0702f57a9a4d1511f6e0702f57a994c9491f4e0702f178984c13d1f2e0703399cbc5e25d2e4d57bb81c0ce672ed76964b12d5ece0703399cc562aed76954a9259e6e07033992c562b0582b95caa552884411e1e0e07034d9446376381c0d8662211044472b81c0dd6710cda84216f1045cae0701009d2e0700fc9dae0700fc9e2e0700f89eae0700f89f0e0700f89f6e0700f89fce0700f8a02e0700f8a08e0700f8a0ee0700fca14e070100a18e070100a1ee070104a22e070108a28e070110a2ce070114a30e07011ca34e070120a38e070128a3ce070130a40e070138a44e070140a48e070148a4ae070154a4ce070160a4ee07016ca4ee070178a50e070184a50e070194a50e0701a0a50e0701b0a4ee0701bca4ce0701cca48e0701dca42e0701eca38e070200a2ee070210a24e070224a1ae070238a753384b81c09439f4be0ae070268e832c81381c0a03a1ca5fce070298e8b267db81c0ad3a3c89eee0702d0e911e79b81c0bc3a4c65dce070314e971374381c0d23a5c30697061a5c00696fa1a53d0694ef1a4bac692e81a4394690e21a3b8068ce070378a8ae070370a88e070368a86e070360a84e07035ca82e070354a80e070350a7ce07034ca7ae070348a76e070344a74e070340a70e07033ca6ce070338a6ae070334a66e070334a62e070330a5ce070330a58e070330a52e070330a4ee070330a48e070330a42e070334a3ee070334a38e070338a32e070338a2ce07033ca26e070340a20e070344a1ae070348a14e07034ca0ce070350a06e070358a00e07035c9f8e0703689f0e0703709e6e0703709dee07036c9d2e472381c0db37338dc6e07036cdc8e271381c0dc3000000000000000000000000000000000006930c5aabe16b2ec5aeb816bad45aeb316bac45acaf16aab45a6ac1682ac59aaa1642a8582aa15c2ac401d4e07036c9eee070354a02e070340a12e070334a20e070324a2ee070310a3ae0702f8a44e0703158aaa394381c0c0602c160a854291489f696b81c09b299381c09829bb81c09629db81c0952a0381c0942a2381c0942a3b81c0952a5b81c0962a7381c0972a8b81c0982aab81c0992abb81c09a2ad381c09b2aeb81c09d2afb81c09f2b1381c0a02b2381c0a22b3381c0a52b4381c0a72b4b81c0aa2b5381c0ad2b6381c0b02b6b81c0b22b7381c0b52b7b81c0b82b7b81c0bb2b8381c0be2b8381c0c12b8381c0c52b8381c0c82b8381c0cb2b8381c0cf2b8381c0d22b7b81c0d62b7381c0da2b7381c0de2b6b886d8e81b53b46d2f41b3bf06cb031b1c2dc6e07036cec11375381c0cf3aec69dee070324eb32179b81c0c33aaca1ece0702fce9f307cb81c0bc37db81c0b927f381c0b6280381c0b4281381c0b2282381c0b1283381c0af284381c0ae284b81c0ae285381c0ad286381c0ac286b81c0ac287381c0ac287381c0ac287b81c0ad287b81c0ad288381c0ae288381c0c763ab8e20e07032190af388381c0c8642bce20e0702c0a1ee0702c4a1ee0702c4a1ce0702c8a1ae0702d0a1b0180bd9ece0702d5218e0702dca16e0702e0a973585b81c0ba3a94b214e0702f0eb12585381c0be3ae47e12e0702fcec11984b81c0c03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨136,144,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26645 :=
  Segment.checked (readColumns 256 0x80381c0ba5098cdfce0702ed4c5f37eb81c0bc55970df8e0702f55e84421651f6e0702fd689d4ea150a5657d381c0c05c27d3e864314d5f2e07030976ae572854286431459f0e0703157cb158a8d46874393d9eee07032582ba5d2cd66a45221d0e4d77ab81c0cd6192cde4e0703458c49377b81c0d5642211047475b81c0d9652211046471b81c0de67110daa4316f1085cae0701049d2e0701009dae0701009e2e0700fc9e8e0700fc9f0e0700fc9f6e0700fc9fce0700fca02e0700fca08e0700fca0ce070100a12e070104a18e070104a1ce070108a22e07010ca26e070114a2ae070118a2ee07011ca34e070124a38e07012ca3ce070134a3ee07013ca42e070144a46e07014ca48e070158a4ae070164a4ce070170a4ce07017ca4ce070188a4ce070194a4ce0701a4a4ce0701b4a4ae0701c0a48e0701d0a42e0701e0a3ce0701f0a34e070204a2ae070214a22e070228a1ae07023ca733284381c09539f4ba0ae070268e812c80b81c0a13a1ca1fce07029ce8b257d381c0ae3a3485ece0702d4e911d79381c0be3a4c61dae07031ce951173381c0d53a542c695051a53f8694f81a53cc692ee1a4ba8690e71a439068ee11a338068ae070374a88e07036ca88e070364a84e07035ca82e070358a80e070350a7ee07034ca7ce070348a78e070340a76e07033ca72e070338a70e070334a6ce070334a68e070330a64e07032ca60e07032ca5ce07032ca56e07032ca52e07032ca4ce07032ca48e07032ca42e07032ca3ce070330a36e070330a30e070334a2ce070334a26e070338a20e07033ca1ae070340a12e070344a0ce070348a06e0703509fee0703549f8e0703609f0e07036c9e8e0703709dee07036c9d4e07036c9cce371b81c0dc371b81c0dd20000000000000000000000000000000000006531c5a0bf1692ec5a6b8169ad45a6b31692c45a2b0167ab8598ad1642b4584ad15cabc4001dae0703649f2e070350a04e070340a14e070330a22e070320a30e070310a3ce0702f8a48e0702c0a52e07030582b158aa552a552a8d46a1797381c09c299b81c09929c381c09729e381c0952a0b81c0942a2b81c0942a4b81c0952a6381c0952a8381c0962a9b81c0972ab381c0982acb81c09a2ae381c09b2af381c09c2b0b81c09e2b1b81c0a02b2b81c0a22b3b81c0a42b4b81c0a72b5381c0a92b6381c0ac2b6b81c0af2b7381c0b22b7b81c0b52b8381c0b82b8b81c0bb2b8b81c0be2b9381c0c12b9381c0c42b9381c0c72b9381c0cb2b9381c0ce2b8b81c0d22b8b81c0d52b8381c0d92b8381c0dd2b7b886dce71b63b46d6f41b4bec6d1021b2c2dcae070360ec71375b81c0ce3b0465e0e07031ceb92079b81c0c23ac499ece0702f8ea72d7cb81c0bb3a6cd5f8e0702e0dfee0702d4a02e0702cca06e0702c4a0ae0702c0a0ee0702b8a10e0702b4a14e0702b4a16e0702b0a18e0702b0a1ae0702aca1ce0702aca1ee0702aca1ee0702b0a20e0702b0a20e0702b4a20e0702b8a20e07031d8eae388381c0c8642bce20e07032190bc5e2bd21ee0702c0a1ee0702c4a1ce0702c8a1ae0702cca18e0702d4a16e0702d8a14e0702e0a14e0702e8a9d3284b81c0bc3aacae10e0702f4eb32583b81c0bf3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨128,136,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26791 :=
  Segment.checked (readColumns 256 0x7f381c0c04b9acdf8e070309386637cb81c0c451188df0e0703194c5f37b381c0c855970deae0703295e59379b81c0cc5a15cde4e0703396e54378381c0d15d948ddee07034d7e50376b81c0d661221104e475381c0d963130dc8e070375944b3691245b44817011c5cae0701189d2e0701149dae0701109e0e0701109e6e07010c9ece07010c9f2e07010c9f6e07010c9fce07010ca00e070110a06e070110a0ae070114a10e070118a14e070118a18e070120a1ce070124a20e070128a26e070130a2ae070134a2ee07013ca30e070144a34e07014ca38e070154a3ae070160a3ce070168a3ee070174a3ee070180a3ee070190a3ee07019ca3ee0701a8a3ce0701b8a3ae0701c8a38e0701d4a34e0701e4a30e0701f4a2ae070208a24e070218a1ee07022ca18e07023ca12e070250a793182b81c09a3a14ae04e07027ce8d277f381c0a53a448df6e0702b0e971f7bb81c0b33a6469e6e0702ece9d1677381c0c53a7c41d0e070348e9f0a1a84106a0fd1a7bd869ef01a7bac69ee71a7b8c69ce01a7381c0dd2a6b81c0db2a6b81c0d82a6381c0d62a5b81c0d42a5381c0d22a4b81c0d02a4381c0ce2a3b81c0cc2a3381c0cb2a2381c0c92a1b81c0c82a1381c0c62a0381c0c529fb81c0c429eb81c0c329db81c0c229cb81c0c129bb81c0c029a381c0c0299381c0bf297b81c0bf296b81c0bf295381c0bf293b81c0bf292381c0bf290b81c0bf28f381c0c028db81c0c028c381c0c128ab81c0c2289381c0c3287381c0c4285b81c0c5283b81c0c6282381c0d56ab24e00e0703389f6e0703509eee0703609e4e0703689dae07036c9cee07037080000000000000000000000000000000000000000000000000001d2e07036c9ece070354a00e070344a0ee070334a1ce070328a2ae07031ca36e070308a42e0702f4a4ce0702c4a56e070294a60e07027ca6ae07026ca74e070264a7ce070260a84e07025ca8ee07025ca94e07025ca9ce07025caa4e07025caaae070260ab0e070264ab6e070268abce07026cac2e070270ac6e070278acce070280ad0e070288ad2e070290ad6e07029cadae0702a4adce0702b0adee0702bcae0e0702c4ae2e0702d0ae4e0702dcae6e0702e8ae8e0702f4ae8e070300ae8e070310ae8e07031cae8e07032cae8e070338ae8e070348ae8e070358ae6e070364ae6e070378ae4e21b8ba06e0ef1b73dc6dafe1b5c19c6e07036ced30e75b81c0ce3b3c51dee07031cec91979b81c0c13b0c79eee0702f0ebd237d381c0b83adc9dfae0702d0ead2d80381c0b13a8cce04e0702b8e913c82381c0ab383b81c0a9284381c0a7285381c0a5286381c0a4286b81c0a2287381c0a1287b81c0a0288381c09f288381c09f288b81c09f288b81c09f288b81c0a0288b81c0a1288b81c0a2288381c0a4288381c0a5287b81c0a8287381c0ab286b81c0ae286381c0b0285b81c0b3285381c0b5284381c0b6283b81c0b8283381c0ba282381c0bc2a24f606e0702f8e9f3080b81c0c03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨136,144,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 26742 :=
  Segment.checked (readColumns 256 0x80381c0bf441dcdfce070305226f37e381c0c24c1a8df4e0703113c6537c381c0c651988dece070321505e37a381c0ca5616cde6e0703316059378b81c0cf5a958de0e0703457054377381c0d45e148dd8e0703598050374b81c0da62138dc4e070379944c36912c5b2491701205cae07011c9d2e0701189d8e0701189dee0701149e4e0701149eae0701109f0e0701109f4e0701109fae0701109fee070114a04e070114a08e070118a0ee07011ca12e070120a16e070124a1ae070128a1ee07012ca22e070134a26e070138a2ae070140a2ee070148a32e070150a36e070158a38e070164a38e07016ca3ae070178a3ae070184a3ae070194a3ae0701a0a3ae0701aca38e0701bca38e0701cca34e0701d8a30e0701e8a2ce0701f8a28e07020ca22e07021ca1ce070230a16e070244a0ee070258a08e07026ca7f2d80b81c0a13a24a1fce07029ce8f237d381c0ad3a4c7dece0702d4e971a79381c0bd3a6c55dae07031ce9d0f73381c0d53a742469d021a73ec69cf51a73bc69cea1a739869ce31a6b8069ae070374a98e070368a98e070360a96e070354a94e07034ca92e070344a90e07033ca8ee070334a8ce07032ca8ae070328a88e070320a84e07031ca82e070314a7ee070310a7ce07030ca78e070308a74e070304a70e070300a6ce0702fca66e0702fca62e0702f8a5ce0702f8a58e0702f8a52e0702f8a4ce0702f8a48e0702f8a42e0702f8a3ce0702fca36e0702fca30e070300a28e070300a22e070304a1ce070308a14e07030ca0ee070310a06e07034da6c637fb81c0d56ab28df6e0703449ece0703589e2e0703689d8e07036c9cce07037480000000000000000000000000000000000000000000000000001dae0703649f0e070350a02e070340a12e070334a20e070328a2ce070318a38e070308a44e0702f4a4ee0702d8a58e0702a0a62e070284a6ce070274a76e070268a7ee070260a86e07025ca8ee07025ca96e07025ca9ee07025caa6e070260aace070260ab2e070264ab8e070268abee07026cac4e070270ac8e070274acee07027cad2e070284ad6e070290ad8e070298adce0702a4adee0702acae0e0702b8ae4e0702c4ae6e0702d0ae8e0702dcae8e0702e8aeae0702f4aeae070300aece07030caece07031caece070328aece070338aece070344aeae070354aeae070364ae8e070374ae6e21b93a06e2ef1b83dc6deff1b6c19cae07035ced70d76381c0cd3b4c4de0e070314ecf187a381c0c03b2475eee0702ecec3217db81c0b73af495fce0702cceb52980381c0b03aacba06e0702b4ea13482b81c0aa384381c0a8284b81c0a6285b81c0a4286b81c0a2287381c0a1287b81c0a0288381c09f288b81c09e288b81c09d288b81c09d288b81c09e288b81c09e288b81c09f288b81c0a0288b81c0a2288381c0a3287b81c0a7287381c0aa286b81c0ad286381c0b0285b81c0b2284b81c0b4284381c0b6283b81c0b8282b81c0ba282381c0bc281381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨128,136,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 26172 :=
  Segment.checked (readColumns 256 0x80381c0b65415cdfee0702dd5c5437f381c0b759944dfae0702f178b359aa954974b9399f8e0702ed76964b1311f6e0703399cbb5daa150954a9299f2e0703359ac4622e974944a1219f0e07031586b45a2914885429199ece070329864437a381c0cf62908de0e0703519084421011d8e0703619485428fd1cae0703759a3e3698f05ba3b172381c03b274b81c03a276b81c039278381c03927a381c03927bb81c03827db81c03827f381c039280381c039281b81c039283381c03a284381c03b285b81c03c286b81c03d287b81c03e289381c03f28a381c04028b381c04228bb81c04428cb81c04628db81c04828e381c04a28f381c04c28fb81c04e290381c051290381c054290381c057290381c05a290381c05e28fb81c06128fb81c06528eb81c06828e381c06c28d381c07028c381c07428b381c078289b81c07d288b81c082287381c087285b81c08c284381c092282b81c097281381c09e27fb81c0a427db81c0ab29ecbdf0e0702c8e83287a381c0bb3a2485dee070310e8d1a74381c0d13a3c4c68f0d1a3c1c68f011a3bf068ef71a3bcc68cef1a33b068ae91a2b9c688e41a1b88684e01a1381c0de2a0b81c0dc2a0381c0db29f381c0d929eb81c0d829e381c0d729db81c0d629cb81c0d529c381c0d429b381c0d329ab81c0d2299b81c0d1298b81c0d1297381c0d0296381c0d0295381c0d0293b81c0d0292b81c0d0291381c0d0290381c0d028eb81c0d128d381c0d128bb81c0d128a381c0d2288b81c0d3287381c0d3285b81c0d4284381c0d5282b81c0d7280b81c0d827f381c0db27cb81c0dd27ab81c0db278381c0db275b95cae070368dcee371b81c0db372381c0dc2000000000000000000000000000000000000000000000000000075381c0db27c381c0d4281381c0d0285381c0cc288b81c0c928c381c0c628fb81c0c2292381c0be295381c0b8297b81c0af29a381c0a629cb81c0a029f381c09d2a1381c09b2a3381c09a2a5381c09a2a7381c09b2a8b81c09b2aa381c09c2ac381c09d2adb81c09e2aeb81c09f2b0381c0a02b1b81c0a12b2b81c0a32b3b81c0a52b4b81c0a72b5b81c0aa2b6381c0ad2b7381c0af2b7b81c0b22b8381c0b52b8b81c0b82b9381c0bb2b9b81c0be2b9b81c0c12b9b81c0c42ba381c0c72ba381c0cb2ba381c0ce2b9b81c0d12b9b81c0d52b9381c0d92b9381c0dd2b8b846e0e61b7bac6daf11b63e06d4ff1b44186cd0e71b81c0db3b1c5dd6e07033cebf1e78381c0c83adc99e6e070308ead2d7bb81c0be3a7cddf4e0702e8dfae0702dc9fee0702d4a04e0702c8a08e0702c0a0ce0702bca10e0702b4a14e0702b0a16e0702aca1ae0702a8a1ce0702a8a1ee0702a4a20e0702a4a22e0702a4a24e0702a4a24e0702a8a26e0702a8a26e0703198cab389b81c0c6632ace26e0703198cac389b81c0c6632e572ac489b81c0ad289381c0ae288b81c0af288c1208f87c381c0b14883e1f0e0702c8e1ee0702d0a1ce0702d4aa53687381c0b73ac4ba1ae0702e4ebb2886381c0bb3b148a16e0702f4ecb1d85381c0be3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨136,144,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 26087 :=
  Segment.checked (readColumns 256 0x204e0702e13c5d380381c0ba51964dfee0702ed4e7f3f9591fce0702f558804014d1f8e0702fd60984c201005057db81c0c159938df4e0703116eaa5527138814092d9f2e070319744937bb81c0ca5e91cdeae0703358083419151e6e07034586834190d1e0e0703558a84421091d6e0703659040371b81c0de660fcda83e16e8f45c6e0700f09d0e0700ec9d8e0700e89e0e0700e89e6e0700e89eee0700e89f4e0700e49fae0700e8a00e0700e8a04e0700e8a0ae0700eca10e0700f0a14e0700f4a18e0700f8a1ee0700fca22e070100a26e070104a2ae07010ca2ee070114a30e070118a34e070120a36e07012ca3ae070134a3ce07013ca3ee070148a3ee070154a3ee070160a3ee07016ca3ee070178a3ce070188a3ae070194a38e0701a4a36e0701b4a32e0701c4a2ee0701d4a2ae0701e8a24e0701f8a20e07020ca1ae070220a14e070234a0ee070248a08e070260a02e07027c9fce0702949f6e0702b0a792e7bb81c0b43a0c9de6e0702f0e872077381c0c63a2c65cce070354e8d121a343068d061a340068cfa1a33d468cf11a2bb868aeb1a23a0688e51a1b8c684e11a1380682e070374a80e070370a7ee070368a7ce070360a7ae07035ca76e070358a74e070354a72e070350a6ee07034ca6ae070348a68e070344a64e070340a60e070340a5ce07033ca56e07033ca52e07033ca4ee07033ca48e07033ca44e07033ca3ee07033ca38e07033ca32e07033ca2ee070340a28e070340a22e070344a1ce070348a16e07034ca10e070350a08e070354a02e0703589fae0703649f2e0703709eae0703709e0e07036c9d8e07036c9cee371b81c0db372389c4e070374c0000000000000000000000000000000000000000000000000001dce0703649f4e07034ca06e07033ca18e070330a26e070324a32e070314a40e070308a4ce0702f8a56e0702e0a60e0702c8a6ce0702a0a74e070288a7ee070278a86e070270a90e070268a96e070268a9ee070268aa6e07026caace07026cab2e070270ab8e070274abee070278ac2e07027cac8e070284acce070288ad2e070290ad6e07029cad8e0702a4adce0702b0adee0702bcae0e0702c4ae4e0702d0ae6e0702dcae6e0702e8ae8e0702f4aeae070300aeae07030caeae070318aeae070328aeae070334aeae070344aeae070350ae8e070360ae8e070370ae6e01b93946e2ea1b7bc06dcf71b63fc6d5061b4439cae07035cecb1676381c0cd3b1475e0e070318ebf247a381c0c13ad4adeee0702f4eab327db81c0b93a5cf9fae0702d8e00e0702d0a04e0702c4a0ae0702bca0ee0702b8a12e0702b0a14e0702aca18e0702a8a1ae0702a4a1ee0702a4a20e0702a0a22e0702a0a24e0702a0a24e0702a0a26e0702a4a26e0702a4a26e0702a8a26e0703198cab389b81c0c6632ace26e0703198cac389b81c0ad289381c0ae288b81c0af288381c0b0287b81c0b2287381c0b3286b81c0b52a5cfe18e0702dceab3485b81c0b93adcb614e0702ecebf2784b81c0bd3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨128,136,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 26721 :=
  Segment.checked (readColumns 256 0x200e0702f92a6437f381c0c04d97cdf6e070309405c37cb81c0c452164df0e070319525637b381c0c85694cde8e07032d6281409411e6e0703356a4e378b81c0d05c930ddee07034d784a39f4e1dae070355804849fcd1d4e070365884649f4c9cae070375924546810c5b0421701045c8e0701009d0e0700fc9d8e0700fc9dee0700f89e4e0700f89eae0700f89f0e0700f89f4e0700f89fae0700f89fee0700f8a02e0700fca08e070100a0ce070104a10e070108a14e07010ca18e070110a1ce070114a20e07011ca24e070124a26e070128a2ae070130a2ce07013ca30e070144a32e070150a32e070158a32e070164a34e070174a34e070180a32e07018ca32e07019ca30e0701a8a2ee0701b8a2ce0701c8a2ae0701d8a26e0701e8a22e0701fca1ee07020ca1ae070220a14e070234a10e070248a0ae070260a04e0702749fee070290a7f307e381c0aa3a24a1f0e0702c8e8f227a381c0ba3a4c75dee070310e971674381c0d13a64406990a1a6c0c69afd1a6bdc69af21a6bb4698ea1a6398698e31a5b80696e070378a94e07036ca94e070364a92e07035ca90e070354a8ee07034ca8ce070344a8ae070340a88e070338a86e070330a82e07032ca80e070328a7ce070320a7ae07031ca76e070318a72e070314a6ee070314a6ae070310a64e07030ca60e07030ca5ae07030ca56e07030ca50e07030ca4ae07030ca44e07030ca40e07030ca3ae07030ca32e070310a2ce070314a26e070314a20e070318a18e07031ca12e070320a0ae070359accb380b81c0d027e381c0d527c381c0d8279b81c0da277381c0da274381c0dc2000000000000000000000000000000000000000000000000000075381c0db27bb81c0d4280b81c0d0284b81c0cd288381c0ca28bb81c0c728eb81c0c4291b81c0c1294381c0bc297381c0b8299b81c0b129c381c0a929e381c0a32a0b81c0a02a2b81c09e2a4b81c09c2a6b81c09c2a8b81c09b2aab81c09b2ac381c09c2adb81c09c2af381c09d2b0b81c09e2b2381c09f2b3381c0a12b4b81c0a22b5b81c0a52b6b81c0a72b7381c0a92b8381c0ac2b8b81c0ae2b9381c0b12ba381c0b42bab81c0b72bab81c0ba2bb381c0bd2bbb81c0c02bbb81c0c32bbb81c0c62bc381c0ca2bc381c0cd2bbb81c0d12bbb81c0d42bbb81c0d82bb381c0dc2bb3846eae61ba3ac6e6f21b8be86e1011b7425c6e07036ced91175b81c0ce3b4c5de0e070318ecf1d7a381c0c03b248df0e0702ecec1287db81c0b63ae4b9fce0702cceaf3480b81c0af3a84f608e0702b0e0ce0702a8a10e07029ca14e070294a18e07028ca1ce070288a1ee070280a20e07027ca24e070278a26e070274a26e070274a26e070274a28e070274a28e070274a28e070278a28e07027ca26e070284a26e070288a24e070294a22e0702a0a20e0702a8a1ee0702b4a1ce07032190af386b81c0b2285b81c0b3285381c0b5284381c0b7283b81c0b92a84e60ae0702f0eaf3182381c0be3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨136,144,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 26757 :=
  Segment.checked (readColumns 256 0x81381c0bd449b4e00e0702fd226737f381c0c14b988df6e070309385e37cb81c0c55096cdeee07031d4a5837b381c0c955154de8e07032d5c80401492813d79381c0ce591412873878b81c0d05b1392893477b81c0d35d1312893176381c0d65f1292892e74b81c0d9619212892c71b81c0de649192832e68914a79326c10c9be42172381c041274381c041275b81c040277381c03f278b81c03f27a381c03f27bb81c03f27cb81c03f27e381c03f27f381c040280381c040281b81c041282b81c042283b81c043284b81c044285b81c045286b81c046287b81c048288381c04a289381c04b28a381c04d28ab81c04f28b381c05228bb81c05528c381c05728c381c05a28c381c05e28c381c06128c381c06428bb81c06828bb81c06b28b381c06f28ab81c073289b81c077289381c07c288381c080287381c084286381c089284b81c08e283b81c093282381c099280b81c09f27f381c0a529dcc9f6e0702b0e85297bb81c0b33a3489e6e0702f0e911c77381c0c63a5455cce070354e970f1a5c24697021a5bf0696f61a63c4696ed1a5ba4696e61a5b88694e01a5381c0dd2a4b81c0db2a4b81c0d92a4381c0d62a3b81c0d42a3381c0d22a2b81c0d12a2381c0cf2a1b81c0cd2a1381c0cc2a0381c0ca29fb81c0c929eb81c0c729e381c0c629d381c0c529c381c0c429b381c0c429a381c0c3298b81c0c2297b81c0c2296381c0c2295381c0c1293b81c0c1292381c0c1291381c0c228fb81c0c228e381c0c228cb81c0c328b381c0c3289381c0c4287b81c0c5285b81c0c6284381c0c6282381c0d56ab24e00e07035daecd37e381c0d327bb81c0d7279381c0da276b81c0db273381c0dd2000000000000000000000000000000000000000000000000000076b81c0d927cb81c0d3281381c0cf285381c0cc288b81c0c928c381c0c728f381c0c4292381c0c0294b81c0bd297b81c0b829a381c0b329cb81c0ac29eb81c0a52a1381c0a12a3381c09f2a5381c09d2a7381c09c2a9381c09c2ab381c09c2acb81c09c2ae381c09c2afb81c09d2b1381c09e2b2b81c09f2b4381c0a02b5381c0a22b6381c0a42b7381c0a62b8381c0a92b8b81c0ab2b9b81c0ae2ba381c0b12bab81c0b32bb381c0b62bbb81c0b92bc381c0bc2bc381c0bf2bcb81c0c32bcb81c0c62bcb81c0c92bcb81c0cd2bcb81c0d02bcb81c0d42bc381c0d82bc381c0dc2bbb806ece51babac6e8f21b9be86e5011b8425cae07035cedd1176381c0cc3b5c5de2e070310ed31c7ab81c0bf3b3489f0e0702e8ec7267e381c0b53afcadfee0702c8eb73181381c0ae3aacde08e0702b0e994183b81c0a9384b81c0a6285b81c0a4286b81c0a2287381c0a1288381c09f288b81c09e289381c09d289b81c09c28a381c09b28a381c09b28a381c09b28a381c09c28a381c09d28a381c09e28a381c09f289b81c0a1289381c0a4288b81c0a7288381c0aa287b81c0ac287381c0af286381c0b1285b81c0b3285381c0b5284381c0b7283b81c0b9282b81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨128,144,384,416,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 26367 :=
  Segment.checked (readColumns 256 0x2a5307f381c0c43a94bdf6e070318ea52e7cb81c0c83a94b9eee070328ea32d7ab81c0cc3a8cb1e6e0703351e734a84b1e0e07033d306d4a84a9dce0703453c684a7ca1d8e07034d48644a7c99d4e07035954604a7491d0e070361605d4a7485cce371b81c0da5a96d69b1d71b81c0de5d9612991d61158a951e65150a8f1f68148a89216b144a83236e140a7b277013ca6b2e72b81c04e374381c04d275b81c04c276b81c04c277b81c04b278b81c04b279b81c04c27ab81c04c27bb81c04c27cb81c04d27db81c04d27eb81c04e27fb81c04f280b81c050281b81c051282b81c053283b81c054284381c056285381c058286381c05a286b81c05c287381c05f287b81c062287b81c065288381c068288381c06c288381c06f287b81c073287b81c076287381c07a287381c07e286381c082285b81c086285381c08a284381c08f283381c093282381c098281381c09d27fb81c0a227e381c0a827d381c0ae27b381c0b52a04a9e4e0702f4e8b2277381c0c63a446dd0e070348e97151a643c69b091a6c0869cfa1a73cc69eec1a7b9c69ce31a738069ce070370a9ce070364a9ae070358a9ae070350a98e070344a96e07033ca94e070330a92e070328a92e070320a8ee070318a8ce070310a8ae070308a88e070304a84e0702fca82e0702f8a7ee0702f0a7ae0702eca76e0702e8a72e0702e4a6ce0702e4a68e0702e0a62e0702e0a5ee0702dca58e0702dca52e0702dca4ce0702dca46e0702dca40e0702dca3ae0702e0a34e0702e0a2ce0702e0a26e0702e4a1ee0702e4a18e0702e8a10e0703399cbb382381c0cf67af4dfee070341a0c037d381c0d369b18deae0703549dee0703689d0e070374800000000000000000000000000000000000000000000000000001d8e0703689ece0703549fee070348a0ce07033ca1ae070334a26e07032ca32e070320a3ee070314a48e070308a52e0702f8a5ce0702e4a66e0702d0a70e0702bca78e0702a8a82e070298a8ae07028ca92e070284a9ae070280aa2e070280aa8e07027cab0e07027cab6e07027cabce070280ac2e070280ac8e070284acce070288ad0e070290ad4e070298ad8e0702a0adce0702a8adee0702b4ae2e0702bcae4e0702c8ae6e0702d4ae8e0702e0aeae0702ecaeae0702f8aece070304aece070314aece070320aeee070330aeee07033caeee07034caece07035caece070370aece11bab9c6e8ef1b9be06e4ff1b8c186df0c72b81c0d83b6c49d6e070334ed71678381c0c63b4c69e6e0702fcecf1d7bb81c0ba3b2485f4e0702d8ec3237f381c0b23af49a02e0702b8eb541a0ca608e0702ad2ad41a0cb20ee0702a12a340a04c212e0702952973686381c0a2387381c0a0288381c09d288b81c09b289b81c09928a381c09728a381c09528a381c09428a381c09328a381c091289b81c090289381c08f289381c08d288b81c089287b81c084287381c0b158a08e18e0702c56281385381c0b0582613080484b81c0a5461f4e0ee0702ad147a382b81c0b0451dce08e0702d11675381381c0b8459cce00e0702ed187137fb81c0be471bcdfae0703011e6e3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨128,144,384,416,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26720 :=
  Segment.checked (readColumns 256 0xaccc600e07030ceb5307eb81c0c43ad4bdf6e070318eb52e7cb81c0c83ad4b5ece07032910704ad4b1e8e07033122694ad4ade4e07033930644acca5dee0703413c604acc99dae07034d485c4acc91d6e07035552594acc85d2e472381c0d7579596b31d73381c0da5a1512b11a71b81c0dd5d1492af186093caad1864938aa91867930aa7196a92caa3196d924a9f1a70120a9b1c72381c0483a5475cee07011ce8f2075381c0463a2489dae070118e7d2977b81c046378b81c046279381c04627a381c04627b381c04727c381c04727d381c04827e381c04927f381c04a27fb81c04b280b81c04d281b81c04e282b81c050283381c051284381c053284b81c055285b81c058286381c05b286381c05e286b81c061286b81c065286b81c068286b81c06b286b81c06f286b81c073286381c077286381c07b285b81c07f285381c083284b81c088283b81c08c283381c091282381c096281381c09b280381c0a027eb81c0a627d381c0ac27bb81c0b3279b81c0bb277b81c0c52a0c95d0e070344e8b1c1a44586930f1a5424697011a63e8698f41a63b8698ea1a6398698e21a6380696e070370a96e070364a96e070358a94e070350a92e070348a92e07033ca90e070334a8ee07032ca8ce070324a8ae07031ca86e070318a84e070310a82e070308a7ee070304a7ae0702fca76e0702fca72e0702f8a6ee0702f4a68e0702f0a64e0702f0a5ee0702eca5ae0702eca54e0702eca4ee0702eca48e0702eca42e0702eca3ce0702eca36e0702eca2ee0702f0a28e0702f0a20e0702f0a1ae0702f4a12e07033d9ebe382b81c0d068300e00e070349a4c437db81c0ce27b381c0d6278381c0da274b81c0dd20000000000000000000000000000000000000000000000000000076381c0d927bb81c0d4280381c0d1283b81c0cf287381c0cc28ab81c0cb28db81c0c9290b81c0c6293381c0c4296381c0c1298b81c0be29b381c0ba29db81c0b629fb81c0b22a2381c0ae2a4381c0ab2a6381c0a82a8381c0a62aa381c0a42abb81c0a32adb81c0a32af381c0a32b0b81c0a32b2381c0a32b3b81c0a42b4b81c0a52b5b81c0a72b6b81c0a92b7b81c0ab2b8b81c0ad2b9b81c0af2ba381c0b22bab81c0b52bb381c0b72bbb81c0ba2bc381c0bd2bc381c0c12bcb81c0c42bcb81c0c72bd381c0cb2bd381c0ce2bd381c0d22bd381c0d62bcb81c0da2bcb806f0e41bc3ac6eef31bb3ec6eb021ba4246e51072b81c0d83b8459d8e070330edd1b78381c0c53b5c7de8e0702fced3237c381c0b93b349df6e0702d4ec52b7f381c0b13afcbe04e0702b4eb53482381c0aa3aace60ee070298e974285381c0a4386381c0a1287381c09e288381c09c289381c09a289b81c09828ab81c09528ab81c09428ab81c09228ab81c09128ab81c09028ab81c08f28a381c08e28a381c08c289b81c089288b81c084288381c0b158a08e1ce0702c562994ca0521ae0702710e7e385b81c0a4429e4e14e0702a90c75384381c0ae439c8e0ce0702c9106f382381c0b6449b4e06e0702e5146b380b81c0bc461a4dfee0702f91a673) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨128,144,416,448,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 28175 :=
  Segment.checked (readColumns 256 0x2c31c82b81c0c33b147200e070314ec71c7e381c0c73b1c6df2e070324ec71a7b381c0cb3b1c65e8e070334ec71878b81c0d03b145ddee070348ec51676b81c0d43b0c51d6e0703592c754b0c49d0e070361406f4b043dcce0703694e6a4b042dc4e0703795e664afc1d6e632af4197a602aec15845e2adc158e5c2ad4159a5a2ac419a4592ab41dae572aa421b8562a9425c0552a7c2dc6e070150e990f72b81c0533a4c51cee07014ce891974b81c05339fc81d4e07014ce672d76381c053377381c053278381c054279381c05427ab81c05527bb81c05627cb81c05727db81c05827eb81c05a27f381c05b280381c05d281381c05f282381c061282b81c064283381c067283b81c06a284381c06d284381c070284381c074284b81c077284b81c07b284b81c07f284381c082284381c086283b81c08a283381c08e282b81c092281b81c097281381c09b280381c0a027f381c0a527e381c0aa27cb81c0b027b381c0b6279381c0be29a4c1dce070318e812274381c0d23a246468f121a442c693041a53f4696f51a63bc69ae91a6b9069ce01a7381c0dc2a7381c0d82a7b81c0d52a7b81c0d22a7381c0cf2a7381c0cc2a6b81c0c92a6b81c0c72a6381c0c52a5b81c0c22a5381c0c02a4b81c0be2a3b81c0bc2a3381c0ba2a2b81c0b82a1b81c0b72a0b81c0b529fb81c0b429eb81c0b329db81c0b229cb81c0b129b381c0b0299b81c0b0298b81c0af297381c0af295b81c0af294381c0ae292b81c0ae291381c0ae28f381c0ae28db81c0ae28bb81c0ae28a381c0ae288381c0ae286381c0af283b81c0c8642c0e04e07032592b237eb81c0cb65ad4df0e0703359ab9379381c0d86c351a8d269341a0bf675381c0dc20000000000000000000000000000000000000000000000000000075b81c0da27ab81c0d527eb81c0d2282381c0d0285381c0ce288381c0cc28b381c0cb28e381c0c9290b81c0c6293381c0c4295b81c0c1298381c0bd29ab81c0ba29cb81c0b629f381c0b12a1381c0ae2a3381c0aa2a5381c0a82a7381c0a62a9381c0a52aab81c0a42acb81c0a42ae381c0a42afb81c0a42b1381c0a42b2381c0a62b3b81c0a72b4b81c0a92b5b81c0ab2b6381c0ad2b7381c0af2b8381c0b12b8b81c0b32b9b81c0b52ba381c0b82bab81c0ba2bb381c0bd2bbb81c0c02bc381c0c32bc381c0c62bcb81c0ca2bcb81c0cd2bcb81c0d12bcb81c0d52bcb81c0da2bcb806f0e51bc3b46eef61bb3f86eb041ba429cae070360ee50e75b81c0cc3b8c49e0e070310edf157a381c0bd3b6c5df0e0702e0ed742a1465f8e0702cd2d341a0c6a00e0702b92cd40a046e0ae0702a92c940a047212e0702992c33f9fc7a1ae0702892bd2089381c09f3adcfa7d2f97ca251218b381c09c6ac4fa7d3198caa55248d381c0996aa4f67b329949e3ae07025969f3d9ecd2692c8fb81c0935a44fa7d3490381c090490b81c08d290b81c08a290381c08728fb81c08528f381c08228eb81c07f28e381c07c28d381c07828cb81c07528bb81c07128ab81c06e289b81c06d288b81c06b287b81c0a5529a4e18e0702914867385381c0a351998e10e0702894464383381c0a25118ce08e0702854262381381c0c0602c160a050181600e0702d54e5f3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨128,144,416,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 28373 :=
  Segment.checked (readColumns 256 0xb3c820ae070304ed12080b81c0c33b447dfce070318ed31e7d381c0c83b4c75f0e070328ed31b7ab81c0cc3b4c69e6e070338ed31978381c0d13b4c5ddce07034d22704b4455d6e070355346a4b444dd2e07036142654b443dcce07036952614b3c2dc6e070375605e4b3c1d705b2b34157a592b2c1184572b240d90552b140d9a532b0c0da4522afc11ae502af411b84f2ae415be4e2ad419c6e070134eaf0972b81c04d3aac39cce070134ea31274381c04d3a745dd4e070134e951d76381c04d3a2491dce070138e792e78381c04e379381c04f27a381c05027b381c05127c381c05227d381c05327e381c05527f381c05627fb81c058280b81c05a281b81c05d282381c05f282b81c063283381c066283b81c069284381c06c284381c070284381c074284381c077284381c07b284381c07f284381c083283b81c087283381c08b282b81c090282381c094281b81c099280b81c09e27fb81c0a327eb81c0a827d381c0ae27bb81c0b5279b81c0bc277381c0c5274381c0d229e4906831a1a1c4c68b0c1a3c14690fd1a4bd8694f01a5bac698e61a638869ae070378a9ae070368a9ae07035ca9ae070350a9ae070344a98e07033ca98e070330a96e070328a94e07031ca92e070314a90e07030ca8ee070304a8ce0702fca8ae0702f4a86e0702eca84e0702e8a80e0702e0a7ae0702dca76e0702d8a72e0702d4a6ee0702d4a68e0702d0a62e0702cca5ee0702cca58e0702c8a52e0702c8a4ce0702c8a46e0702c8a3ee0702c8a38e0702c8a30e0702c8a2ae0702c8a22e0702c8a1ae07032592b2384381c0ca652cce06e07032d96b637f381c0cd66ae4df2e07033d9ebe379381c0d7275381c0dc20000000000000000000000000000000000000000000000000000076381c0da27b381c0d527f381c0d2282b81c0cf286381c0cd289381c0cb28c381c0ca28f381c0c9291b81c0c7294b81c0c5297381c0c3299b81c0c129c381c0be29e381c0bb2a0b81c0b72a2b81c0b42a4b81c0b02a6b81c0ad2a8b81c0ab2aab81c0a92ac381c0a82ae381c0a72afb81c0a72b1381c0a72b2b81c0a72b4381c0a82b5381c0aa2b6381c0ac2b7381c0ad2b8381c0af2b8b81c0b12b9b81c0b32bab81c0b52bb381c0b82bbb81c0ba2bc381c0bd2bcb81c0c02bd381c0c22bdb81c0c62bdb81c0c92be381c0cd2be381c0d02be381c0d42be381c0d82be381c0dd2bdb886f6e91bd3c46f4f91bcc046f1071bb435cae07035ceeb1276381c0cb3b9c5de2e07030cee31b7ab81c0bd3b7c79f2e0702dcedb217e381c0b23b548e00e0702b4ecf2582381c0a93b2d1a8d2784381c0a54b0d168b2985b81c0a14af512892b87381c09e4ad4ba24e07026cead328ab81c0973a8cde2ee070250e8f418cb81c09138db81c08e28eb81c08b28eb81c08828eb81c08628eb81c08328e381c08028e381c07d28db81c07a28d381c07628cb81c07228bb81c06e28ab81c06b289b81c069289381c0a45219ce20e07028d4665387381c0a25118ce18e0702854261384b81c0a050180e0ee07027d3e5e382b81c0c06027d3e5d481b81c0ad5296ce02e0702d5425a3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨128,144,448,512,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 26540 :=
  Segment.checked (readColumns 256 0x2d52592b81c0be3b5c964b0281381c0c14b649a4d0381b81c0c34b649a4d148a42e170381b81c0c66b6cf67b0d7eb81c0c84b6cf67b2592c66330d7c381c0cb6b6c35e8e070334edb0c78b81c0cf3b6429dce070348ed90975b81c0d43b5c21d2e07035ced7389c419cce0703652d70471381c0dd3b53fc6d2f71b43d46cef41b33cc6caf34d208ac6f3521ecac4f4551dcac0f5581ccabcf65a9c0ab8fa5c1b8ab2fe5d1b4aaf0371b81c0de5d9ad2a90872b81c0db5d9a92a10d73b81c0d95d9a529b1274b81c0d75e1a52931875b81c0d55e1a12891f76b81c0d25f1a127b2777b81c0d0601a11e2e07035daed269341a0cd631a19e6e070345a2c261291486857a381c0d26930d86a5529a55ece070349a4c361a954a6957c381c0d26930d86a5529a95f4e0701ac9f8e0701b49fae0701c49fee0701d4a00e0701e4a00e0701f4a02e070208a04e070218a04e070228a04e070234a06e070244a06e070250a06e07025ca06e070268a04e070274a04e07027ca02e070288a00e0702949fee0702a09fae0702b09f8e0702bc9f4e0702cc9eee0702e09eae0702f49e4e0703089dae0703249d0e07034c80025d1b19a4406710719dbf867af71a03c0682eb1a1b98688e11a2b81c0dd2a3381c0d92a3b81c0d62a3b81c0d22a4381c0cf2a4381c0cc2a4381c0c92a4381c0c52a4381c0c22a3b81c0c02a3b81c0bd2a3381c0ba2a3381c0b72a2b81c0b52a1b81c0b32a0b81c0b129fb81c0b029eb81c0af29db81c0ae29c381c0ad29b381c0ac299b81c0ab298381c0aa296b81c0aa295381c0a9293b81c0a8292381c0a8290381c0a828eb81c0a728cb81c0a728ab81c0a7288b81c0a7286b81c0a7284381c0c4622a0e08e0703158aa937f381c0c6632acdf2e07031d8ead379381c0d46a32190b0475381c0db69ad4d92c361af480001b8d316eb5840000000000000000000000000000000000000000000001d2e0703689e0e0703589eae07034c9f4e0703449fce07033ca06e070338a10e070334a1ae070330a24e070330a30e07032ca3ae07032ca44e07032ca4ee070328a58e070324a62e070320a6ce070318a74e07030ca7ee070304a86e0702f8a90e0702eca98e0702e0aa0e0702d8aa6e0702d0aaee0702ccab4e0702c8abce0702ccac0e0702d0ac4e0702d4ac8e0702d8acce0702dcad0e0702e4ad4e0702e8ad6e0702f0adae0702f4adce0702fcae0e070304ae2e07030cae4e070314ae6e070320ae8e070328aeae070334aece070340aece070350aeee07035caeee07036caf0e01bc3946f0ed1bc3d86f0fd1bbc0c6ed0872b81c0d83bac35d6e070330ee91078381c0c33b944deae0702f0ee1147cb81c0b73b750683147f381c0b14b6d02811481b81c0ad4b54fe7f1484b81c0a84b451a8d249246e371389c0a04e070291ecd55aad12892391c0602e070281ac95badd4ea743a1c8a450180b81c09d7b0c8240e070264ebf1f8fb81c0963ae47a3ce070248eb11c8e381c08f3aa4de6f1a8d381c08c4a846230e070224e93148a381c08639fc3e1ee07020ce66e070200a5ae0701f0a54e0701e4a50e0701d4a4ce0701c4a48e0701b4a42e0701a4a3ce07019ca36e070194a30e07018ca2ce070184a26e07017ca22e070178a1ce0702793c5c386381c09e4f16ce12e0702753a59383b81c09c4e160e08e07027138573) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨128,144,448,512,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26885 :=
  Segment.checked (readColumns 256 0x2df2793c0e06e0702f92e1289441208e0703012e3289445a2d0482381c0c35b8c4206e070314ee541a0ca653117eb81c0c75b9445f0e070328ee5107ab81c0cc3b9439e2e07033cee50d77381c0d13b942dd8e070350ee53e9f429d2e0703592e30873381c0d93b8c15c6e070374ee3001b83e06def61b73d12e7c2b6bcd3e752b63c94c712b5bc9586d2b4bcd626a2b43cd6c682b33d174662b23e178642b13f17a632afc05c6e0703757a624aec15cae07036d7a624ad429cee0703657a614abc3dd2e0703597c614a9c51d6e0703517c614a8469dce07034580614a5c7de0e07033d88614a349de4e070345a2c160a85426169dcc9e8e070345a2c160a85426267b381c0d168b0582a1509895f0e070345a2c160a89446357d381c0d168b0582a2511915f8e0701949fce07019c9fee0701aca02e0701bca02e0701cca04e0701e0a06e0701f0a08e070200a08e070214a08e070224a0ae070230a0ae070240a0ae07024ca08e070258a08e070264a06e070270a04e07027ca02e07028ca00e0702989fee0702a49fae0702b49f6e0702c49f2e0702d89ece0702ec9e4e0703049dce0703209d0e07034c8000025f1419ac246730119dbe467cf31a03b4684e81a1b90688e01a2b81c0dc2a3381c0d82a3b81c0d42a3b81c0d12a3b81c0ce2a3b81c0ca2a3b81c0c72a3b81c0c42a3b81c0c12a3381c0bf2a3381c0bc2a2b81c0b92a1b81c0b72a1381c0b62a0381c0b429f381c0b329db81c0b229cb81c0b129b381c0b029a381c0af298b81c0ae297381c0ad295b81c0ad294381c0ac292b81c0ac290b81c0ac28f381c0ab28d381c0ab28b381c0ab289381c0aa287381c0aa284b81c0c6632ace08e07031d8ead37fb81c0c8642bcdf2e07032592b2379b81c0d66b32d96b6475b81c0dc672f8c00000000000000000000000000000000000000000000000000001d4e0703689e2e0703549eee0703489f8e070340a00e070338a0ae070334a16e070330a20e07032ca2ae07032ca36e070328a40e070328a4ae070328a54e070328a60e070328a68e070324a72e07031ca7ce070318a86e07030ca8ee070304a96e0702f8a9ee0702f0aa6e0702e4aaee0702dcab6e0702d8abce0702d4ac2e0702d8ac8e0702dcacce0702e0ad0e0702e4ad4e0702e8ad8e0702ecadae0702f0adee0702f8ae0e070300ae4e070308ae6e070310ae8e070318aeae070320aece070328aeee070334af0e070340af2e07034caf2e070358af4e070368af4e070378af4e31bd3a46f4f01bd3e46f5001bd4186f30c72b81c0d73bbc45d8e07032ceed1578b81c0c33ba461eae0702f0ee51b7cb81c0b63b8475fae0702c0edd46a347a04e0702b12d945a2c7a0ce07029d2d344a247e16e07028d2cf43a1c8220e07027d2c953a9d0a85218ab81c09b5b0d06833198ca653218db81c0986af4fa7d2e9747e3ee0702516b73c9e4b2591d8eb81c0915abce6731b8db81c08e4a9cda6d198cb81c08b4a64c663168b381c087496b81c084295381c081294381c07e293381c07b292b81c077292381c073291b81c06f290b81c06b28fb81c06728e381c06428d381c06228c381c05f28ab81c05d289b81c05b288b81c09d4e968e1ce0702713858386381c09b4d958e14e07026d3655383b81c09a4d14ce0ae07026532523) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨128,144,256,512,81920,98304⟩ := (cutB 384 (cutB 320 (cutB 288 (cutF 90112 (cutA 136 b0_ok b1_ok) (cutA 136 (cutF 94208 b2_ok b3_ok) (cutF 94208 b4_ok b5_ok))) (cutF 90112 (cutA 136 b6_ok b7_ok) (cutA 136 (cutF 94208 b8_ok b9_ok) (cutF 94208 b10_ok b11_ok)))) (cutF 90112 (cutB 352 (cutA 136 b12_ok b13_ok) (cutA 136 b14_ok b15_ok)) (cutB 352 (cutA 136 b16_ok b17_ok) (cutA 136 b18_ok b19_ok)))) (cutB 448 (cutB 416 (cutF 90112 b20_ok b21_ok) (cutF 90112 b22_ok b23_ok)) (cutF 90112 b24_ok b25_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
