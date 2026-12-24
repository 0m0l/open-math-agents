import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
def b0 : Box := ⟨0,16,0,32,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 28650 :=
  Segment.checked (readColumns 256 0x1ac8916923459491160a60566a3171381c0de271381c0de271b81c0dd290c39c8e070370e510872b81c0db396415cce07036ce610273b81c0da399bf9d4e070364e6b0a853d5eae07036126d0b85b81c0d639c381c0d429cb81c0d129cb81c0cf29d381c0cc29d381c0c929db81c0c629db81c0c329d381c0c029d381c0bd29d381c0b929cb81c0b629bb81c0b229ab81c0ae299b81c0ab298b81c0a8297b81c0a5296b81c0a1295b81c09d294b81c098293381c094292381c08f291381c08a290381c08628eb81c08328db81c0b0581fce30e0702b95c7c38ab81c0ad569e4e24e0702b15877387b81c0aa551d0e16e0702a55272383b81c0c4622a15070481b81c0c4622a1506f47f381c0c46229d4e6d47cb81c0d26933d9ecd65b1d8ec361a994c6c879381c0d564a69346a475381c0db64a6532694641a0594661689985be65173381c065275b81c064278381c06427a381c06427c381c06427db81c06427fb81c064281b81c064283381c065284b81c065286b81c066288381c067289b81c06828b381c06928cb81c06a28db81c06b28eb81c06c290381c06e291381c070292381c072293381c073294381c075294b81c078295b81c07a296381c07d296b81c07f297381c082297b81c085298381c088298b81c08b299381c08e299381c092299b81c095299b81c099299b81c09c299b81c0a0299b81c0a4299b81c0a8299b81c0ac299b81c0b0299c2612e0702d4e650984b81c0b9398c2210e0702f8e5f0783b81c0c339741e0ef379b81c0c849641a0cf379b81c0ce494badcee070354e4f0a853b8a4af2191bbc640e518eb81c0dd28d381c0da28bb81c0d728a381c0d6288381c0d4286b81c0d4285381c0d3283381c0d3281381c0d427eb81c0d627bb81c0d8277b81c0de2000000000000000000000000000000000000071381c0dc2863e5cce070354e28f275b81c0cf38cbf1f8ee77381c0ca48ebf9fce070314e410080381c0c139140602e0702f0e490281381c0b839340e06e0702d0e4ee0702c0a4ee0702b0a50e0702a0a52e070290a52e070280a52e070270a54e070264a54e070254a54e070248a52e07023ca52e07022ca50e070220a50e070214a4ee070208a4ce0701fca4ae0701f0a48e0701e8a44e0701dca42e0701d4a3ee0701cca3ae0701c4a36e0701bca34e0701b8a2ee0701b0a2ae0701a8a26e0701a4a22e07019ca1ce070198a16e070194a12e07018ca0ce07018ca06e070188a00e0701849f8e0701809f0e0701809e8e07017c9e0e07017c9d6e07017c9cce07017c9ba6016798059660171b8198974b984ddee0703619a984c1891eee070345a2c964b0582a25120d066377eb81c0c160a894464481b81c0c26128d4665484381c0c26128d4666486b81c0a4521a0e22e0702954a6938ab81c0a6531ace32e07029d4e6d38e381c0a8541bce3ee0701c8a46e0701d0a4ce0701dca52e0701e8a56e0701f0a5ce0701fca62e070208a66e070214a6ce070220a70e07022ca76e070238a7ae070244a7ee070250a84e07025ca88e07026ca8ae07027ca8ce070288a8ee070298a90e0702a8a92e0702b4a94e0702c0a94e0702d0a96e0702dca96e0702e8a96e0702f4a96e070300a96e07030ca94e070314a94e070320a92e07032ca90e070338a8ee070340a8ce07034ca8ae070358a86e070360a831088381c0da39fc3e1ef77bb81c0dd49eb9dc8e070378e74e81) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨0,16,0,32,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 28074 :=
  Segment.checked (readColumns 256 0x1ae7816a9ec59e7e1642046531361214a610d71381c0de5d22d2690971b81c0dd582492710772381c0dc39dc82410572b81c0db49ec11cee070368e7f0374381c0d93a0c09d2e070360e84fe76b81c0d73a1c4622f87c381c0d64a244a24e070354e8b1289381c0d33a2b81c0d12a2b81c0cf2a2b81c0cc2a2b81c0ca2a2b81c0c82a2381c0c52a1b81c0c32a1b81c0c02a1381c0be2a0b81c0bc29f381c0b929e381c0b729cb81c0b529bb81c0b429a381c0b2299381c0b1297b81c0af296b81c0ae295b81c0ad294381c0ab293381c0a8291b81c0bb5daa15095490b81c0b55aa81408a48f381c0b359a71388548db81c0b058200e30e0702bd5e7d38ab81c0ad569e8e22e0703198cac561dd21ce0703198cb95caad5675585381c0c25dae572b75bac964a954a5d2e73882b81c0c85da592c71480381c0cd5da552a6f47d381c0d25da51286d47a381c0d65da4d266b475b81c0da5e1a4d7e681619985946516a9945be64172b81c063275381c063277381c063279381c06227b381c06227cb81c06227eb81c062280381c063282381c063283b81c064285381c064286b81c065288381c066289b81c06728ab81c06828bb81c06a28d381c06b28e381c06d28f381c06f290381c070290b81c072291b81c074292b81c077293381c079293b81c07c294381c07f294b81c082295381c085295381c088295b81c08b296381c08e296381c092296381c096296381c099296381c09d296381c0a1296381c0a529641a0ce0702a4e570582b81c0ae3954160ae0702c8e530482381c0b7393c0e06e0702f0e4b0281381c0c139140602f078381c0c748fbc1dae070334e3908843d5cae070355232fc18b3f8624fb1873e0612ee183394604e117fb805f8e017bb845e0e5100000000000000000000000000000000000000000071381c0dc272b81c0d4274b81c0ce276b81c0c82853e1eae07030ce24f97cb81c0be38b3edf6e0702e8e34fd7eb81c0b538e3f9fce0702c4e3cff7fb81c0ac39040200e0702a0e42e070290a42e070280a44e070274a44e070264a46e070254a46e070244a46e070238a46e07022ca44e07021ca44e070210a42e070204a42e0701f8a40e0701eca3ee0701e4a3ce0701d8a38e0701d0a36e0701c8a32e0701c0a2ee0701b8a2ce0701b0a28e0701aca24e0701a4a1ee07019ca1ae070198a16e070194a10e07018ca0ce070188a06e070184a00e0701809fae0701809f4e07017c9eee0701789e6e0701789dee0701789d6e0701789cce0701789be5e16997c5925f16217c5c6e0703798460378381c0d860a49246247c381c0d360a49246347fb81c0cd6124d2664482b81c0c26128d468442195614e07030984a4522190c67587b81c0c2612914886431dcee68689b81c0a5529a8e30e0702994c6c38db81c0a7539b8e3ee0702a15070391b81c0aa551cce4ce0702ad5675394b81c079296381c07c297b81c080299381c08429ab81c08829c381c08c29d381c09029eb81c0932a0381c0962a1b81c0992a2b81c09c2a4381c09f2a5381c0a22a6381c0a62a7381c0a92a7b81c0ac2a8381c0af2a8b81c0b22a9381c0b52a9b81c0b72a9b81c0ba2aa381c0bd2aa381c0c02aab81c0c22aab81c0c52aab81c0c72aab81c0ca2aa381c0cd2aa381c0cf2a9b81c0d12a9381c0d42a8c6230e070358ea1188c381c0d93a7c5e2efb7db81c0db4a6c5a2cfb7dbb5dae070375698e971b80a94e91) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨0,16,32,64,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28507 :=
  Segment.checked (readColumns 256 0x6f1d45be77171b81c079272b81c07b272b81c07e272381c0b158a04dc6e07032592b2592111c6e0703719c88372381c0dc63230dcae07036d7c92372b81c0da5a268dcce0703649cee0703609d0e0703609d2e07035c9d4e0703589d6e0703549d8e0703509dae0703509dce07034c9e4e0703489f4e070344a410080381c0d1392381c0cf293381c0cd293b81c0cb292b81c0c9291b81c0c6290b81c0c4290381c0c228fb81c0c028f381c0be28eb81c0bc28e381c0ba28db81c0b928cb81c0b728c381c0b528bb81c0b228ab81c0bc5e2a954a150a5d626e0702e170a45223d222e0702d56a8a387b81c0b359a18e18e0702c96483385381c0c8642c16080483b81c0c8642f178af579f5606e07031d8ebb5dab95c7b580381c0c763b0582ba5d2b55a7967db81c0cd61a753a8a451d95eee070349889c4e1d11e2e07035d889b4d9c91d2e07036d889b4d9c518a6f1641b459c6c16d9ac5c8e0701a89d2e0701a89dae0701a49e2e0701a49eae0701a09f2e0701a09f8e0701a0a00e0701a0a06e0701a0a0ee0701a0a14e0701a4a1ae0701a4a20e0701a8a26e0701aca2ce0701aca32e0701b0a38e0701b8a3ee0701bca42e0701c0a48e0701c4a4ee0701cca52e0701d0a56e0701d8a5ae0701e0a5ce0701eca60e0701f4a62e070200a64e07020ca66e070214a6ae070220a6ce070230a6ce07023ca6ee070248a70e070258a70e070264a72e070274a72e070284a74e070294a74e0702a4a74e0702b4a750d86b81c0b239d4361ae0702d8e730c86381c0bb39cc3218e070304e710c863d9ece07031926d0b85bd5eae07033526b0a853d5eaea75381c0d459a43e1eeb2993bc660ec197381c0de296381c0d8295381c0d5294381c0d2293381c0cf292381c0cd291381c0cb28fb81c0c928eb81c0c828db81c0c728c381c0c628ab81c0c5289b81c0c5288381c0c5286b81c0c6284b81c0c6283381c0c7281381c0c927eb81c0cb27bb81c0ce278381c0d420000000000000000000000000000071381c0dd272381c0d8273381c0d3274b81c0ce276b81c0ca280be1f0f078381c0c6485bd5eae070308e20f87c381c0be38a3e9f4e0702e8e2efb7db81c0b638cbf1f8e0702c8e34e0702b8a38e0702a8a3ae070298a3ce07028ca3ee07027ca40e07026ca40e070260a40e070250a40e070244a40e070238a40e070228a40e07021ca40e070210a3ee070204a3ce0701f8a3ae0701f0a36e0701e8a34e0701dca30e0701d4a2ee0701cca2ae0701c4a26e0701c0a22e0701b8a1ee0701b0a1ae0701a8a16e0701a4a12e0701a0a0ce070198a08e070194a02e0701909fce07018c9f6e0701889eee0701849e8e0701849e0e0701809d6e0701809cce07017c9bc5f1681785985e171b819a964b17cddee07035d9c974b97d1f0e070341a0c060281406057f381c0c160a854261482381c0c160a854262485381c0c160a894463487b81c0a251190e26e07028d466538c381c0a45219ce38e070291486838fb81c06a291b81c06d293381c06f295381c071296b81c074298381c076299b81c07929b381c07b29cb81c07e29db81c08029f381c0832a0381c0852a1b81c0882a2b81c08a2a4381c08d2a5381c0902a6381c0942a6b81c0972a7381c09b2a8381c09e2a8b81c0a12a9381c0a52a9b81c0a82a9b81c0ab2aa381c0ae2aa381c0b12aab81c0b42aab81c0b82aab81c0bb2aab81c0be2aab81c0c12aab81c0c42aa381c0c72aa381c0ca2a9b81c0cd2a9381c0d02a8b81c0d32a8381c0d62a7381c0d92a6b81c0dd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨0,16,32,64,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27594 :=
  Segment.checked (readColumns 256 0x6f1a45bc6a171b81c06c272381c06e272b81c0a8541c0dc8e0702a95473371b81c0d369b198cab559d95c8e07036d9a78372b81c0da631f0dcce0703658080373b81c0d85ca10dd0e07035d628a375381c0d65324cdd6e0703549d8e0703509dae07034c9dee0703489e0e0703449e2e070340a571f79ba5d2e07033d25d187c381c0ce397c4602e070334e610884381c0cc39842210e07032ce60e070328a60e070324a5ae07031ca54e070318a50e070314a4ce07030ca48e070308a46e070304a42e070300a40e0702fca3ee0702fca3ae0702f8a38e0702f8a34e0702f8a30e0702f8a2ce0702fca28e0702fca24e070304a1ee0703093e90386381c0c453224e12e07031d5484383381c0c9562592c80481381c0cc572592c7d47eb81c0d0582552a7a47c381c0d3589dcde4e0703596874375381c0da5b9c4d766f1601b458e6c1681ac5b66a171381c069273b81c068275b81c067277b81c067279b81c06727bb81c06627d381c06627f381c066280b81c066282381c067283b81c067285381c068286b81c068288381c069289b81c06a28b381c06b28cb81c06c28db81c06d28f381c06e290381c070291b81c071292b81c073293b81c075294381c078295381c07a295b81c07d296381c07f296b81c082297381c085297b81c088298381c08c298b81c08f298b81c093299381c096299381c09a299381c09e299b81c0a2299b81c0a6299c2612e0702ace670984b81c0af39942612e0702d0e630884381c0b939842210e0702fce5d0783bcde6e07031525906833cde6e07032d2570d86bbdcce0703512530e873cca4ef6192bcc646e9190381c0de28f381c0da28e381c0d728cb81c0d528bb81c0d328ab81c0d2289381c0d0288381c0d0286b81c0cf285381c0cf283b81c0cf282381c0d0280381c0d127db81c0d327b381c0d6276b81c0dc200000000000000000000000000000000071381c0dc272b81c0d7273381c0d1274381c0cd275381c0c8277381c0c3279381c0bf27cb81c0bb282bc9e4e0702d8e16f57ab81c0b2387bddeee0702b8e24f97cb81c0aa38a381c0a628ab81c0a228bb81c09e28c381c09b28cb81c09728cb81c09428d381c09028d381c08d28d381c08928d381c08628cb81c08328cb81c08028cb81c07d28c381c07a28b381c07828ab81c07628a381c074289381c072288b81c070287b81c06e286b81c06d286381c06b285381c069284381c068282b81c066281b81c065280b81c06427f381c06327db81c06227c381c06127ab81c060279381c060277381c05f275381c05f272b81c05e2701785a85e16517858a5d171b81c0de61978de0e07036186914897d1f2e070349889249181200e0703298a934998520ce07030582a150a090462586381c0c160a8944834198d622e07030582a25120d06743a191a2ce07028d466638d381c0a45219ce3ee0702954a69391381c0a6531ace4ce07029d4e6d395381c0a8541bce5ae0701c8a62e0701d4a68e0701e0a6ee0701eca74e0701f8a7ae070204a80e070210a86e07021ca8ce070228a90e070234a96e07023ca9ce070248aa0e070254aa4e070264aa8e070270aaae07027caaee070288ab0e070294ab2e0702a0ab4e0702acab6e0702b8ab8e0702c4abae0702d0abae0702dcabce0702e8abce0702f0abce0702fcabce070308abce070314abce070320abce07032cabae070334abae070340ab8e07034cab6e070358ab51d8eb81c0d93acc7238fe7f381c0dd4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨0,16,0,32,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27472 :=
  Segment.checked (readColumns 256 0x267176b9a8a750e6b1b0a7d0a689b8a8307659c4a8905631d0a8d0471381c0de601dd2910372381c0dc5c9ed2950372b81c0db599fd2990373381c0da55a1529b0374381c0d94fa3929d0375381c0d73a7c09d6e070358ea0ff78381c0d53a846230fc7e381c0d44a846230e070348ea1188c381c0d13a846230e07033cea0e070338aa0e070330a9ee070328a9ce070320a9ae070318a98e070310a96e070308a94e070300a90e0702f8a8ce0702f0a86e0702e8a80e0702e4a7ae0702e0a74e0702dca6ee0702dca68e0702d8a62e0702d8a5ee0702d8a58e0702d8a52e0702d8a4ee0702d8a48e0702dca42e0702e0a3ce0702e8a36e0702f0a30e0702f9368638a381c0c1502412080488381c0c451a3d1e7b486381c0c7522391c78483b81c0ca531d0e04e070339507137e381c0d1551bcdeae0703555c6c376381c0d9591a8d6e6815e198586651659905ac6316f18c5c6e0701889d0e0701889d8e0701849e0e0701849e6e0701849eee0701849f4e0701849fce070184a02e070188a08e070188a0ee07018ca14e070190a1ae070194a1ee070198a22e07019ca28e0701a4a2ce0701a8a30e0701b0a34e0701b8a36e0701bca3ae0701c4a3ee0701d0a40e0701d8a42e0701e4a44e0701f0a46e0701fca48e070208a48e070214a4ae070220a4ae07022ca4ce07023ca4ce070248a4ce070258a4ce070268a4ae070278a4b0281381c0a239240a04e07029ce470180b81c0ab390c0200e0702c0e3eff7fb81c0b538e3f9fce0702e8e30fc7e381c0bf388be5e0e070314dd2e0703309cae070350800000000000000000000000000000000000000000000000000001c6e07036c9cce07034c9d0e0703309d6e0703189dee0703049e6e0702f09f6e0702dca16f57ab81c0b2388be1f0e0702b8e2afa7d381c0a938bbedf6e070294e32fc7e381c0a138d381c09d28db81c09928e381c09528e381c09128eb81c08e28eb81c08a28eb81c08728e381c08428e381c08128e381c07e28db81c07b28d381c07828cb81c07528c381c07328bb81c07128ab81c06f289b81c06d289381c06b288381c069287381c068286381c066285381c065284381c063282b81c062281b81c061280381c06027eb81c05f27d381c05e27bb81c05e27a381c05d278b81c05d276b81c05c274b81c05c272381c05d26f9745ac5d1659785865e15e97c5c6e0703797260378b81c0d75b184df2e07034d6663380381c0cf59194e0ee070329668d46999218e070315668e471a1222e0702fd668f479a922ce07030d86b55aab95ca653225126c78d381c0c46229d4e8b459f4fa6e68f381c0a9549c4e44e0702a95473393381c0ab559d8e52e0702b55a944a1e9258e0702bd5e974b9f9260e0702cd669c4e215266e0702e1709039b381c09a29cb81c09e29e381c0a029fb81c0a12a1381c0a22a2b81c0a42a4381c0a52a5b81c0a62a7381c0a82a8b81c0aa2a9b81c0ad2aa381c0af2ab381c0b12abb81c0b42acb81c0b62ad381c0b82adb81c0bb2ae381c0bd2aeb81c0bf2aeb81c0c22af381c0c42af381c0c72afb81c0c92afb81c0cb2afb81c0ce2af381c0d02af381c0d22af47e3ee070354ebb1e8f381c0d73ae47a3ce070364eb71d8ebf9fce07036d2b51d8ebf9fcef77b9dcee070375ab2eb71380aaeea1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨0,16,32,64,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27030 :=
  Segment.checked (readColumns 256 0x6e9745bc5f171b81c0a050180dc8e0702854262372381c0a251190dc8e07030984a3519991c6e070349a4c361a954a69572b81c0da669acdcce0703658c6e373b81c0d8601c4dd2e07035d7474398c91d4e070355687849ac89d8e0703515a7d49c485dae07034d4a8349d481dee0703452e8f49dc7de0e070340e791e79381c0cf39ec75e6e070338e7d1c7ab81c0cd39f465f0ec76381c0cb49f455fce070328e7b0e873ddeee07032527b0e87381c0c839e43a1ce07031ce76e070318a74e070314a6ce070310a64e07030ca5ee070308a58e070304a52e070304a4ee070300a4ce070300a48e0702fca44e0702fca42e0702fca3ee0702fca3ae0702fca36e070300a32e070300a2ee070304a2ae070308a24e070310a1ee070314a18e07031ca10e070328a08e0703309fee07033d348137d381c0d2501ecde8e0703554c77375b81c0d9561ccd647015c1b857e6c1639ac5a26916c9a05c067172b81c066274b81c066276b81c065278381c06527a381c06427c381c06427db81c06427f381c064280b81c065282381c065283b81c066285381c066286b81c067288381c068289b81c06928ab81c06a28c381c06c28d381c06d28eb81c06f28fb81c070290b81c072291381c075292381c077292b81c07a293381c07c293b81c07f294381c082294b81c085295381c088295b81c08c295b81c08f295b81c093296381c097296381c09b296381c09f29641a0ce070290e570582b81c0a8395c160ae0702b4e530482381c0b239441208e0702dce4b0281381c0bd391c6a35128940602f078381c0c36904562b0a853d5d8e07032963b0c863f1cce07034d2350118c40462afe1893e461eee186b94616e0184b81c0de283381c0dd282381c0dc280b81c0dc27f381c0dc27d381c0dd27a3804000000000000000000000000000000000000001c6e0703709cce0703549cee0703409d2e07032c9d4e0703189d8e0703049dce0702f09e4e0702dc9ece0702cc9f8e0702bca06e0702a8a10e070298a18e070288a1ce070278a20e070268a24e07025ca26e07024ca26e07023ca28e070230a28e070224a28e070218a28e070208a26e0701fca26e0701f0a26e0701e8a24e0701dca20e0701d4a1ee0701cca1ce0701c4a1ae0701bca16e0701b4a12e0701aca10e0701a8a0ce0701a0a08e07019ca04e070194a00e0701909fae07018c9f6e0701889f0e0701849eae0701809e4e07017c9dee07017c9d8e0701789d0e0701789c8e0701749be5d16b1745985d16217457c5d171b81c0de5d978de2e07035d6e5f37d381c0d35b180e04e0703396c8c46185210e0703216e8d4698921ce070309708e47191226e07030984b359a8d468442195a30e07030984a4522190c6758eb81c0a5529a4e42e0702994c6b392b81c0a7539b4e52e0702a1506f396b81c0a9549c8e62e0702ad567539a381c0ad569e4e70e0701f4a76e070208a7ce070218a84e07022ca8ae070238a90e070244a96e070250a9ce070258aa2e070260aa8e070268aace070274ab2e07027cab4e070288ab8e070294abce07029cabee0702a8ac2e0702b4ac4e0702bcac6e0702c8ac8e0702d0acae0702dcacce0702e4acee0702f0acee0702fcacee070304ad0e070310ad0e070318ad0e070324ad0e070330acee070338acee070344acce070350acd2391b81c0d73b2c8a44e070368ec9229140602f078381c0dd5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨0,16,0,32,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27359 :=
  Segment.checked (readColumns 256 0x299086b978a9f036b97caa30169184aa7006698caab0071381c0de6425d2e655ab401c6e07037584684abc05c8e0703717a6b4ac409cce0703696e6e4acc0dcee07036562724ad40dd2e07036156764adc0dd6e070359467b4adc09dae07035534834ae3fde6e07034ceb91e8f3fdfee0703492b71d8ebf9fce0703412b71d8eb81c0cf3adc763ae070334eb51d8eb81c0cc3acb81c0ca2ac381c0c82abb81c0c62ab381c0c52aab81c0c32a9b81c0c12a9381c0bf2a8381c0be2a6b81c0bc2a4b81c0bb2a3381c0ba2a1381c0b929fb81c0b929e381c0b829cb81c0b829b381c0b8299b81c0b8298381c0b8296b81c0b8295381c0b9293b81c0ba292381c0bb290b81c0bc28f381c0bd28d381c0bf28bb81c0c1289b81c0c4287381c0c6284b81c0c9481f4e08e0703312e7637f381c0d04e9c8dece07034d446e376b81c0d8541acd5c6915a99c576651619905986316a9885b8611701845cae0701809d2e0701809dae07017c9e2e07017c9e8e07017c9f0e07017c9f6e0701809fce070180a02e070184a08e070184a0ee070188a12e07018ca18e070194a1ce070198a20e07019ca24e0701a4a28e0701aca2ce0701b4a30e0701bca32e0701c4a34e0701cca36e0701d8a38e0701e4a3ae0701eca3ce0701f8a3ee070204a3ee070214a40e070220a40e07022ca40e07023ca40e07024ca3ee07025ca3eff7fb81c09b38f3fdfee07027ce38fe7f381c0a438d3f5fae0702a0e2efb7db81c0ad3893e5f2e0702c8e12fe7f3d1e8e0702e11e4e0702f49dae0703109d2e07032c9cae07034c800000000000000000000000000000000000000000000000000001c6e0703689cee0703489d2e07032c9d6e0703149dae0702fc9e0e0702e49e8e0702d09f0e0702bc9fee0702aca0ee070298a1af67b381c0a2388be1f0e070274e26e070264a2ae070254a2ce070244a2ee070238a2ee070228a2ee07021ca2ee07020ca2ee070200a2ee0701f4a2ce0701e8a2ae0701dca2ae0701d0a28e0701c8a26e0701bca22e0701b4a20e0701aca1ce0701a8a18e0701a0a14e070198a10e070194a0ce07018ca08e070188a04e070184a00e07017c9fae0701789f4e0701789f0e0701749eae0701709e4e0701709dce07016c9d6e07016c9cee07016c9c6e07016c9bc5b16b97059a5c16217457a5e15b97c5c8e0703796460379381c0d656188df6e0703495064381381c0ce52998e10e0703294468387381c0c6501ace26e07030d3c6d38c381c0bf4ea1d0e7048eb81c0bb4e2211074490b81c0b84ca251279492b81c0b54a1fce52e0702cca58e0702c4a60e0702bca66e0702b8a6ee0702b0a74e0702b0a7ae0702aca80e0702aca88e0702aca8ee0702aca94e0702b0a9ce0702b0aa2e0702b4aa8e0702b8aaee0702bcab2e0702c4ab6e0702ccabae0702d4abee0702dcac0e0702e4ac4e0702ecac6e0702f4ac8e0702fcacae070304acce07030cacee070314acee070320ad0e070328ad0e070330ad0e070338ad0e070344ad12492381c0d33b449248e070354ed1249240a04e07035d2cf2391c0602e0703652cf2391c0602f078381c0db4aa39acceb73381c0dd522092caec71381587c3b23a964772) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨0,16,32,64,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26790 :=
  Segment.checked (readColumns 256 0x1ba5316e9505c6e07026d3656398ca5c8e070271385749cc85c8e0702fd7e9d4e96567d1d72381c0d0682fd7e9e4f16da831b72381c0d86c341a0c06027d3e5d7a1c69cae070365985f4a2c65cee0703618a614a3c65d0e07035d80644a4465d4e07035574674a54c6631976381c0d45a1a96951a77381c0d2571b92971b77b81c0d1541c92991b78b81c0cf509dd2991c79b81c0ce4c1fd2991c7ab81c0cc3a646dece07032ce991a7cbb1d8e070325297177f3bddee0703212951283381c0c73a4c5228e070314e91148a381c0c43a344e26e07030ce8ae070308a86e070304a7ee070300a74e0702fca6ce0702f8a64e0702f8a5ee0702f4a5ae0702f4a54e0702f4a50e0702f4a4ee0702f4a4ae0702f4a46e0702f4a42e0702f4a3ee0702f8a3ae0702fca34e0702fca30e070304a2ae070308a24e07030ca1ce070314a14e070320a0ce070328a02e0703349f8e0703409eae0703512e7d376b81c0d8501d8d50721581bc56e6d15f1ac58e691679a05ae6716e9985c4e0701949cce0701909d4e07018c9dce07018c9e2e07018c9eae0701889f0e07018c9f6e07018c9fee07018ca04e070190a0ae070190a10e070194a14e070198a1ae07019ca20e0701a0a24e0701a4a2ae0701a8a2ee0701b0a34e0701b4a36e0701bca3ae0701c8a3ce0701d0a3ee0701d8a40e0701e4a44e0701f0a46e0701fca46e070208a48e070214a4ae070224a4ae070230a4ae070240a4ae070250a4ae070260a4b0281381c09d39240a04e070284e470180b81c0a639140602e0702ace3eff7fb81c0b038e3f9fce0702d4e2efb7db81c0bb387401e0e070308dd4e0703249cce070348800000000000000000000000000000000000000000000000000001c6e07036c9cce0703509d0e0703389d4e0703249d4e07030c9d6e0702f89dae0702e49dee0702d09e4e0702c09eae0702ac9f4e07029c9fee07028ca06e070278a0ee070268a14e070258a18e07024ca1ae07023ca1ce07022ca1ce070220a1ce070214a1ce070208a1ce0701fca1ce0701f0a1ce0701e4a1ae0701d8a18e0701cca16e0701c4a14e0701bca10e0701b4a0ee0701b0a0ce0701a8a08e0701a0a04e07019ca00e0701949fce0701909f8e07018c9f4e0701849f0e0701809eae0701809e4e07017c9dee0701789d8e0701789d2e0701749cce0701749c4e0701709ba5c16b17059c5c16297057a5c15c1745c8e070379665d379381c0d65797cdf8e0703495660381b81c0ce54188e14e0703254c63388381c0c552994e2ce0703054a864319d236e0702f14c88441a9240e0702dd4c89449b1248e0702c94a8a451f4fa6f594381c0ad519c8e58e0702a1449d4ea5d2e8c461d5a60e07028d3e964b231187959a381c0a14c249248c461fd670e070280a76e07027ca7ee07027ca84e07027ca8ce07027ca92e07027ca9ae070280aa0e070280aa6e070284aace070288ab2e070288ab8e070290abee070298ac2e0702a0ac6e0702a8acae0702b0acce0702b8ad0e0702c0ad2e0702ccad6e0702d4ad8e0702dcadae0702e4adce0702f0adee0702f8ae0e070300ae0e07030cae0e070314ae2e070320ae2e070328ae2e070334ae2e07033cae0e070348ae12894381c0d43b84a250e07035cedf2793c0e06e0703692dd2793c0e06f178b81c0dd5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨0,16,64,96,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28406 :=
  Segment.checked (readColumns 256 0x1be6816f9a45cce0701ac9d2e0701b49d8e0701bc9dae0701c49dce0701cc9dee0701d49dee0701e09dce0701ec9dae0701f49d8e0702049d4e0702109d2e0702d16888374b81c0cc662dd6e8d475381c0d35d24cdd4e070351569d375b81c0d3276381c0d3276b81c0d2277381c0d1277b81c0d1278381c0d0278b81c0d0278b81c0cf279381c0ce279381c0ce279bb9dce974b81c0cd47ab81c0cd27c381c0cd27e381c0cd27fb81c0cc281381c0cc282b81c0cb283381c0cb283b81c0ca284381c0c9284381c0c9284381c0c8284381c0c8283b81c0c8283381c0c8282381c0c9281b81c0ca280b81c0cb5624cdfce070335608e37db81c0d05a27d3e944a2255f0e0703496c9e4f2191e8e070355729e4f2091dee070361749d4e9fd1d0e07036d787c3601e4588771651d45a8741701cc5cae0701c49d4e0701c09dce0701c09e2e0701bc9eae0701b89f2e0701b89f8e0701b49fee0701b4a06e0701b4a0ce0701b4a12e0701b4a18e0701b8a20e0701b8a26e0701bca2ce0701c0a32e0701c0a36e0701c4a3ce0701c8a42e0701d0a48e0701d4a4ce0701d8a52e0701e0a56e0701e8a5ae0701f0a5ee0701f8a62e070200a66e070208a68e070214a6ce07021ca6ee070228a72e070234a74e070240a76e070250a78e07025ca78e07026ca7ae07027ca7ce07028ca7ce07029ca7ee0702aca7ee0702c0a7f0f87b81c0b439fc3e1ee0702e4e7f0f87b81c0bf39f43e1ef77bb81c0c549f43e1ef77bb81c0cb49ec3a1cf77bbadd6e07034d67912893a4a77148a3b4a72e919c381c0db29b381c0d629ab81c0d2299b81c0ce298b81c0cb298381c0c8297381c0c6296381c0c3295b81c0c1294b81c0bf293b81c0be292b81c0bc291b81c0bb290b81c0ba28fb81c0b928e381c0b828d381c0b828bb81c0b828ab81c0b8289381c0b8287b81c0b8286381c0b8284b81c0b9282b81c0ba280b81c0bc27e381c0bf27bb81c0c3278b81c0c8274b81c0d0200000000000000000000071381c0de272381c0dc272b81c0da272b81c0d7273381c0d3273b81c0cf274b81c0cb275b81c0c7277b81c0c327ab81c0bf27f381c0bb282381c0b7284381c0b3285b81c0af286b81c0ab287b81c0a7288b81c0a3289381c0a0289b81c09c28a381c09828ab81c09528ab81c09128b381c08e28b381c08b28b381c08828ab81c08428a381c082289b81c080289381c07d288b81c07b288381c079287b81c077287381c075286381c073285381c071284b81c070283b81c06e282b81c06c281b81c06b280381c06a27f381c06827db81c06727c381c06627ab81c065279381c064277381c063275381c063272b81c06226e18459e611659845c6e06625d2e61377b81c0d866a5d2e6147bb81c0d168b2592c160a85428140985dfce07030582a150a050261582b81c0c160a854262485381c0c160a854262488381c0a25118ce2ae070289446338d381c0a251190e3ce07028d4666391381c068293381c06a294b81c06c296b81c06e298381c070299b81c07229b381c07429cb81c07729e381c07929fb81c07b2a1381c07d2a2b81c0802a3b81c0822a5381c0842a6381c0872a7381c0892a8381c08d2a9381c0902aa381c0932aab81c0962ab381c0992ac381c09c2acb81c0a02ad381c0a32adb81c0a62adb81c0a92ae381c0ac2aeb81c0b02aeb81c0b32aeb81c0b62aeb81c0b92aeb81c0bd2aeb81c0c02aeb81c0c32aeb81c0c72ae381c0ca2ae381c0ce2adb81c0d22ad381c0d62acb81c0dc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨0,16,64,96,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27730 :=
  Segment.checked (readColumns 256 0x1bc5e16f97c5cce0701809d2e0701889d6e0701909dae0701949dae07019c9dce0701a89dce0701b09dae0701b89d8e0701c49d6e0701d09d6e0702b15877375381c0ad569e8dd6e07032190af579f91d8e07033d7483377381c0d86c351a8d0582215dee0703414891378381c0cf278b81c0ce279381c0cd27a381c0cc27ab81c0cb27b381c0cb27b381c0ca27bb81c0c927c381c0c827d3b5dae070320df8e0703209fee07031ca04e07031ca0ae07031ca0ee07031ca12e07031ca14e07031ca16e07031ca18e07031ca18e07031ca18e07031ca16e07031ca14e070320a12e070320a0ee070324a0ae070328a06e070330a00e0703349fae07033c9f4e0703489eae070351408a378381c0d75420cdd2e0703695c7f35a1ec576781611d85927416a1c85ba71171b81c070273b81c06f275b81c06e277b81c06d279b81c06c27b381c06c27cb81c06b27eb81c06b280381c06b281b81c06b283381c06b285381c06c286b81c06c288381c06d289b81c06e28ab81c06f28c381c07028db81c07128f381c072290381c073291b81c075292b81c077293b81c079294b81c07b295b81c07d296381c07f297381c082298381c084298b81c087299381c08a299b81c08d29a381c09129ab81c09429b381c09829b381c09c29bb81c0a029bb81c0a429c43218e0702a4e710c86381c0ad39c43218e0702c8e6f0b85b81c0b739bc2e16e0702f4e6d0b85bd5eae07030d26b1f8fc2a14f57ab81c0ca599bb1d0e07034ce651188bc0a62f31983bc65ce2196381c0da295b81c0d6294b81c0d3293b81c0d0292b81c0cd292381c0cb291381c0c9290381c0c728f381c0c628e381c0c428d381c0c328c381c0c228b381c0c2289b81c0c1288b81c0c1287381c0c1285b81c0c1284381c0c2282b81c0c3281381c0c427f381c0c627cb81c0c827a381c0cb276b81c0d12000000000000000000000000071381c0de272b81c0da273381c0d7273b81c0d4273b81c0d0274381c0cc274381c0c8275381c0c3276381c0bf277b81c0bb279b81c0b627cb81c0b227f381c0ae281b81c0aa283381c0a6284381c0a2285381c09f286381c09b286b81c097287381c094287381c090287b81c08d287b81c08a287b81c087287b81c083287b81c081287381c07e286b81c07c286381c07a285b81c078285381c076284b81c074284381c072283381c070282b81c06e281b81c06d280b81c06b27fb81c06a27eb81c06927db81c06727c381c06627ab81c065279b81c064278381c063276381c063274381c062272381c06126f1845a46016498058860171b81c0de61180de0e0703618491489811f2e070349869249185200e0703298a934998520ce07030582a150a050261586381c0c160a85428241189624e07030582a25118d22ee070289446438e381c0a351994e42e07028d4666392b81c0a4521a0e52e0702954a6a396b81c06c298381c06e29a381c07129bb81c07329db81c07629f381c0792a0b81c07b2a2381c07e2a3b81c0802a5381c0832a6b81c0852a7b81c0882a9381c08a2aa381c08d2abb81c0902ac381c0932ad381c0962ae381c0992aeb81c09c2afb81c09f2b0381c0a22b0b81c0a52b1381c0a82b1b81c0ab2b2381c0ae2b2b81c0b12b2b81c0b42b3381c0b72b3381c0bb2b3381c0be2b3381c0c12b3381c0c42b3381c0c72b3381c0cb2b2b81c0ce2b2b81c0d22b2381c0d62b1b81c0dc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨0,16,96,128,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 28604 :=
  Segment.checked (readColumns 256 0x6f9785be5f173b81c061276381c062278381c064279381c06527ab81c06727b381c06927c381c06b27cb81c06d27cb81c07027d381c07227cb81c07527cb81c07727c381c07a27bb81c07d27ab81c08127a381c084279381c088278381c08d277b81c093277b81c0be5f26cddee0703189e0e0703309e2e0703389e4e0703389e4e0703389e6e0703389e6e0703349e6e0703349e6e0703349e6e0703349e4e0703349e4e0703349e4e0703349e4e0703349e6e0703349eae0703349ece0703389eee0703389f0e0703389f2e07033c9f2e0703409f2e0703409f0e0703449eee0703489eae07034c9e6e0703549e0e07035c9d8e0703649cee070371589235aa2c57887161a0c5948116b1fc5be7d172381c07b274381c079276381c078278381c077279b81c07627bb81c07527d381c07427eb81c074280b81c074282381c074283b81c074285381c074286b81c074288381c074289b81c07528bb81c07628d381c07628e381c07728fb81c078291381c079292b81c07b294381c07d295381c07e296381c080297381c083298381c085299381c087299b81c08929ab81c08c29bb81c08f29c381c09129d381c09429db81c09729eb81c09b29f381c09e29fb81c0a22a0381c0a52a0b81c0aa2a1381c0ae2a144622e0702cce871188b81c0b83a1c4622e0702f8e871188be1f0e0703112851188be1f0e0703292852994c4622f87c3b1d8e07034da83158aba4a81168b3b0a7ee819f381c0da29eb81c0d429e381c0cf29d381c0cc29cb81c0c829c381c0c529b381c0c229ab81c0bf29a381c0bd299381c0ba298381c0b8297b81c0b6296b81c0b4295b81c0b3295381c0b1294381c0b0293381c0af292381c0ae291381c0ad290381c0ac28f381c0ab28db81c0ab28cb81c0aa28b381c0aa289b81c0aa288381c0ab286381c0ac284b81c0ae282b81c0af280b81c0b127f381c0b427d381c0b627b381c0ba278b81c0be276b81c0c2273b81c0c926e35440000000000001c4e0703789c8e0703709c8e0703709cae07036c9cae07036c9cce07036c9cce07036c9cce07036c9cae07036c9cae0703549cae0703349cce07031c9d2e0703089dce0702f49e6e0702e09eee0702d09f6e0702bc9fce0702aca02e07029ca06e07028ca08e07027ca0ce07026ca0ee070260a10e070250a12e070244a12e070234a12e070228a10e070220a10e070218a10e07020ca0ee070204a0ce0701fca0ce0701f4a0ae0701eca08e0701e4a04e0701dca02e0701d49fee0701cc9fce0701c49f8e0701c09f4e0701bc9eee0701b49eae0701b09e4e0701ac9dee0701a89d8e0701a49d0e0701a09c6e07019c9b2661671945926517138194984c194ddce07036198994c9951ece070345a2c964b0582a25120d066477eb81c0c26128d4665481b81c0c26128d4665484b81c0c26128d4665487381c0a351994e26e07028d466638c381c0a351998e3ae0702914867390b81c069292b81c06a294b81c06b297381c06d298b81c06f29ab81c07029cb81c07229e381c07429fb81c0762a1381c0782a2b81c07a2a3b81c07c2a5381c07e2a6b81c0812a7b81c0832a8b81c0852aa381c0882aab81c08b2abb81c08e2acb81c0912ad381c0942ae381c0972aeb81c09a2af381c09d2afb81c0a02b0381c0a32b0b81c0a72b1381c0aa2b1b81c0ad2b1b81c0b12b2381c0b42b2381c0b82b2381c0bb2b2381c0bf2b2381c0c32b2381c0c72b2381c0cb2b2381c0cf2b1b81c0d42b1381c0db2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨0,16,96,128,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 28098 :=
  Segment.checked (readColumns 256 0x1be5516f9585cee07015c9d8e0701649dee0701689e4e0701709e8e0701749ece07017c9eee0701849eee07018c9f0e0701949f0e0701a09f0e0701a89eee0701b49ece0701bc9eae0701c89e8e0701d89e6e0701e49e4e0701f49e4e0702049e4e0702cd6686379b81c0b65b230de8e0702fd509737ab81c0c527b381c0d46a320deee070351a8ce673211f0e0703209f0e0703209f0e0703209f0e0703209f0e0703209f0e0703209f0e0703209f0e0703209f0ec76381c0c837cbb1d8e070320df4e0703209f6e0703209f8e0703249fae0703249fae0703289fae0703289fae07032c9fae0703309f6e0703349f4e07033c9f0e0703409eae0703489e4e0703509dce07035c9d0e07036894095157a2856e8515fa085907f1691f45b47b1701e45cae0701dc9d2e0701d89d8e0701d09e0e0701cc9e8e0701cc9eee0701c89f4e0701c89fce0701c4a02e0701c4a08e0701c4a0ee0701c4a14e0701c8a1ae0701c8a20e0701cca26e0701cca2ce0701d0a32e0701d4a38e0701d8a3ee0701e0a42e0701e4a46e0701eca4ae0701f4a4ee0701fca52e070204a56e070210a5ae070218a5ee070224a60e07022ca64e070238a66e070244a6ae070250a6ce070260a6ee07026ca70e07027ca74e07028ca74e07029ca770d86b81c0ac39dc361ae0702c4e770d86b81c0b639dc361ae0702f0e750d86bd9ece0703092752391c361af67b381c0c959cc8a450c863d9eceb75b95cae070349e711389bb8a6ef219b3b866ae019a381c0d8299381c0d4298b81c0d0298381c0cc297381c0c9296b81c0c7296381c0c4295381c0c2294b81c0c0293b81c0be293381c0bc292381c0bb291381c0b9290381c0b828fb81c0b728eb81c0b628db81c0b528c381c0b528b381c0b428a381c0b4288b81c0b4287b81c0b4286381c0b4284b81c0b5282b81c0b6280b81c0b827eb81c0ba27cb81c0bd27a381c0c0277b81c0c5274b81c0ca26f354400000000000000001c4e0703789c8e07036c9cce0703689cce0703689cee0703649cee0703649cee0703649cee0703689cee070371b8d8373b81c0cd273381c0c6272b81c0c1273b81c0bb275381c0b6277381c0b2279381c0ae27b381c0a927cb81c0a527db81c0a127eb81c09e27f381c09a27fb81c096280b81c093281381c08f281381c08c281381c089281381c086281381c084281381c082280b81c07f280b81c07d280381c07b27fb81c07927f381c07727eb81c07627e381c07427db81c07227cb81c07027bb81c06f27b381c06e27a381c06c278b81c06b277b81c06a276381c069274b81c068272b81c06727019c5b46616799458e651611905c6e0703798064377b81c0d85f990df0e07034d8092491911fee07033584944a19520ae07030984a351a110865585b81c0c26128d468442195620e07030984a35199922ce07028d466638db81c0a45219ce3ee0702914868392381c0a5529a4e52e0702954a6a396b81c06c298b81c06e29ab81c06f29cb81c07129eb81c0732a0381c0762a2381c0782a3b81c07a2a5381c07d2a6b81c07f2a7b81c0812a9381c0832aab81c0852abb81c0882ad381c08b2ae381c08d2af381c0902afb81c0932b0b81c0962b1b81c0992b2381c09c2b3381c09f2b3b81c0a22b4381c0a52b4b81c0a82b5381c0ab2b5b81c0ae2b5b81c0b22b6381c0b52b6381c0b82b6b81c0bc2b6b81c0bf2b6b81c0c32b6b81c0c72b6b81c0cb2b6b81c0cf2b6381c0d42b6381c0db2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨0,16,64,96,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 27101 :=
  Segment.checked (readColumns 256 0x1bc5416f1545cae0701589d2e0701609d6e0701649d8e07016c9dae0701749dae07017c9dae0701849d8e07018c9d8e0701989d6e0702914868375b81c0a6531acdd8e07031188a7539b91dce0703158aa9549c51dee0703297475378b81c0d66b331627a479381c0cc541fcde8e07032d3c8737ab81c0ca27b381c0c927c381c0c827cb81c0c727d381c0c627db81c0c527e381c0c527f3bddee070310e02f078381c0c3381b81c0c3283381c0c3284b81c0c2285b81c0c2286b81c0c2287381c0c2287b81c0c2288381c0c2288381c0c2288381c0c3287b81c0c3287b81c0c4286b81c0c4286381c0c5285381c0c6284381c0c8283381c0c9281b81c0cb280381c0cd27e381c0cf27bb81c0d2279381c0d5275b81c0d94fa14d527e1589e8570771601d0590721691c45b26f1701b85c8e0701b49d0e0701b09d8e0701ac9e0e0701a89e6e0701a49eee0701a49f4e0701a49fae0701a4a00e0701a4a08e0701a4a0ee0701a8a14e0701a8a1ae0701aca20e0701b0a24e0701b4a2ae0701b8a30e0701bca34e0701c0a3ae0701c8a3ee0701d0a42e0701d8a46e0701e0a4ae0701e8a4ce0701f0a50e0701f8a54e070204a56e070210a58e07021ca5ae070228a5ce070234a5ee070244a5ee070254a60e070264a60e070274a630884381c0a2398c2210e070298e610884381c0ab39842210e0702c0e5f0783b81c0b5396c1a0ce0702ece5922914663306833cde6e070309a55178bc160af2793a5d2e070325a530f87bd5cce07034924efa1933ec648f71913b8640e218f381c0dc28e381c0d928db81c0d628cb81c0d428bb81c0d228b381c0d028a381c0cf289381c0ce288381c0cd286b81c0cc285b81c0cc284381c0cc282b81c0cc281381c0cd27f381c0ce27d381c0d027ab81c0d3277b81c0d7200000000000000000000000000000071b81c0dd273381c0d8273b81c0d5274381c0d2274b81c0ce274b81c0c9274b81c0c4274b81c0bf275b81c0bb276b81c0b6277b81c0b2279b81c0ae27bb81c0aa27db81c0a527fb81c0a2281381c09e282b81c09a283381c096283b81c093284381c08f284381c08c284b81c089284b81c086284b81c083284b81c080284b81c07d284381c07a283b81c078283381c076282b81c074282381c072281b81c071281381c06f280381c06d27fb81c06c27eb81c06a27db81c06927cb81c06727bb81c06627ab81c065279381c064277b81c063276b81c063274b81c062273381c061271381c06126e1805a8601651805865f15e97c5c6e0703797460378b81c0d75b180df4e07034d6a61381381c0ce5b2311861484381c0c85ba351a62487b81c0c05ca391c6348a381c0c160ac964a25120d066468d381c0c26128d466548fb81c0a351998e48e0702914886431dcee6f3799da50e0702954a69396381c0a6531ace60e07029d4e6e39a381c0a8541c0e70e0701cca76e0701dca7ee0701e8a84e0701f8a8ae070204a92e070210a98e07021ca9ee070224aa4e070230aaae070238ab0e070240ab4e07024cabae070254abee070260ac2e07026cac6e070278ac8e070280acce07028cacee070298ad2e0702a0ad4e0702acad6e0702b8ad8e0702c4adae0702ccadce0702d8adce0702e4adee0702f0adee0702fcadee070308adee070314adee070320adee07032cadee07033cadce07034cadce07035cadb2693381c0dc3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨0,16,96,128,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 27460 :=
  Segment.checked (readColumns 256 0x1bc4c16f9345cee0701389d8e07013c9dee0701449e2e0701489e6e0701509eae0701589ece07015c9ece0701649ece07016c9ece0701789ece0701809eae07018c9eae0701949e8e0701a09e8e0701ac9e6e0701bc9e8e0701c89e8e0702ad567637ab81c0ad569e8deee0702c1608037c381c0b45a2bd5ea954a793c8767cb81c0be27d381c0d168b04df6e070345a2c237e381c0d26932d96c347eb81c0d26932d96c763b0d5fae07030c9fae07030c9fae07030c9fae07030c9fae07030c9fcef77b81c0c337f3bddee07030cdfeef77b81c0c3380381c0c4280b81c0c4281381c0c4281381c0c5281381c0c6281381c0c7280b81c0c8280b81c0c927fb81c0ca27eb81c0cc27db81c0ce27c381c0d027a381c0d2278381c0d5275381c0d920054a285668515da0458a7d1671ec5ac7816e1d85c075172b81c073274b81c072276b81c071278b81c07027a381c06f27bb81c06f27db81c06f27f381c06f280b81c06f282381c06f283b81c06f285381c070286b81c070288381c071289b81c07228b381c07328cb81c07528db81c07628eb81c07828fb81c07a290b81c07c291b81c07e292b81c080293b81c083294b81c085295381c088296381c08b296b81c08e297381c091298381c095298b81c098299381c09c299c2612e070280e690a85381c0a539a42a14e0702a4e670984b81c0af399c2612e0702d0e650984b81c0ba398c2210f47a381c0c14984723908843d1e8e07032165f10883c9cee07034525d12893d8a5af81963d0656e9194b81c0de294381c0d9293381c0d5292b81c0d2292381c0cf291381c0cc290b81c0ca290381c0c828f381c0c628eb81c0c528db81c0c328cb81c0c228c381c0c128b381c0c028a381c0bf289381c0bf287b81c0be286b81c0be285381c0be284381c0bf282b81c0bf281381c0c027fb81c0c127d381c0c327ab81c0c6278381c0ca274381c0d12000000000000000000000071b81c0dd272b81c0db273b81c0d9274381c0d8274381c0d8274381c0d8274b81c0d8274381c0dc6e369b4d7474381c0dc6e361b0cf474381c0c6273b81c0c0273381c0ba273381c0b5274b81c0b0275b81c0ac277b81c0a8279381c0a327ab81c0a027b381c09c27c381c09827cb81c09527d381c09127db81c08e27e381c08b27e381c08827eb81c08527eb81c08227e381c08027e381c07e27e381c07c27db81c07a27d381c07827cb81c07627c381c07427bb81c07327b381c07127ab81c06f279b81c06e278b81c06d277b81c06c276b81c06a275b81c069274381c069272b81c068271381c06726f1985b06616819458e6416099057664171b81c0de5b990de0e07035d686437cb81c0d359194e00e07033d6465383b81c0ca59a351a66486b81c0c45aa391c66489b81c0c2612ed76b359a9148864319de30e07030984b359a91486858eb81c0a4522190c773b9a1644e0702954a69393b81c0a5529a8e58e0702994c6c398381c0a7539b4e6ae0702a1506f39cb81c07229eb81c0742a0b81c0772a2b81c07a2a4381c07d2a5b81c07f2a7381c0822a9381c0842aab81c0862ac381c0882ad381c08a2aeb81c08c2b0381c08f2b1381c0922b2381c0942b3381c0972b4381c0992b5381c09c2b5b81c09f2b6b81c0a22b7381c0a42b7b81c0a72b8b81c0aa2b9381c0ad2b9b81c0b02b9b81c0b32ba381c0b62bab81c0b92bab81c0bd2bab81c0c02bb381c0c42bb381c0c72bab81c0cb2bab81c0d02bab81c0d52ba381c0db2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨0,16,64,96,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26281 :=
  Segment.checked (readColumns 256 0x1bc4a16f12c5cae0701349d0e0701389d4e07013c9d6e0701449d8e07014c9d8e0701549d8e07015c9d8e0701649d8e07016c9d8e07027d3e5d376b81c0a050180ddce07030582a25118d1e0e07030984a3519991e4e0703157669379b81c0d46a321626d47ab81c0d46a321527247bb81c0c8509dcdf0e07031d2e7f37d381c0c627db81c0c527eb81c0c327f381c0c22803e1f0f078381c0c14813c5e2e070300e0af279381c0bf383bcde6e0702fce14e0702f8a1ae0702f8a1ee0702f8a22e0702f8a26e0702f8a28e0702f8a28e0702f8a2ae0702f8a28e0702f8a28e0702fca26e0702fca24e070300a22e070304a20e070308a1ce07030ca18e070314a12e070318a0ce070320a04e07032c9fce0703349f2e0703409e8e0703509d8e070360934851531f455c7915b1d857c731639c459e6f16b1b45b86c1701a85cae0701a49d2e0701a09dae0701a09e0e07019c9e8e07019c9eee07019c9f6e07019c9fce07019ca02e07019ca08e0701a0a0ee0701a0a14e0701a4a1ae0701a8a1ee0701aca24e0701b0a2ae0701b4a2ee0701bca32e0701c4a36e0701c8a3ae0701d4a3ee0701dca42e0701e4a44e0701eca48e0701f8a4ce070204a4ee070210a50e07021ca50e070228a52e070238a52e070248a52e070258a550582b81c09a3954160ae07027ce530482381c0a439441208e0702a4e4f0381b81c0ae392c0a04e0702d0e450180bc1e0e0702e923f178bc3e1eff7fbddeeef77b81c0c078e43218fd76381c0c848c41dcce070344e2b0a189c286210718740461af51863a4616e3185380612e070374a10e070370a0ce07036ca06e070368a02e0703689fce0703689f4e07036c9ece0703749dee2100000000000000000000000000000000000071b81c0de6f370dcce07035c9d0e07034c9d2e07033c9d4e07032c9d4e0703189d4e0703049d4e0702f09d4e0702dc9d6e0702c89dae0702b89e0e0702a49e6e0702949ece0702849f4e0702749fae070264a00e070254a02e070248a04e070238a06e07022ca06e070220a08e070214a08e070208a08e0701fca08e0701f0a06e0701e4a06e0701dca04e0701d4a02e0701cca00e0701c49fee0701bc9fce0701b49f8e0701b09f6e0701a89f2e0701a49eee07019c9eae0701989e6e0701949e2e0701909dee07018c9d8e0701889d2e0701889cce0701849c6e0701809be6016d1805a65f16597c5865f15e17c56c5f172381c0de59180de4e0703595a6037db81c0d255184e06e0703395062385381c0c95398ce22e0703154e6438bb81c0c05421d0e6548e381c0ba552211066491381c0b2562a150a45226d368a451a1e4ce07030d86a552a21106a595b81c0a7539b4e5ee0702a15070399b81c0a954a391c7249bb81c0ab55a45227649db81c0ad56a51287a49fb81c0b158a04e86e070224a8ce07023ca94e070244a9ae07024caa2e070250aa8e070254aaee070258ab4e07025cabae070260ac0e070268ac6e070270acae07027cacee070284ad2e07028cad6e070294adae07029cadce0702a8ae0e0702b0ae2e0702b8ae6e0702c4ae8e0702ccaeae0702d8aece0702e0aece0702ecaeee0702f8aeee070300af0e07030caf0e070318af0e070324af0e070330af0e07033caeee07034caef2b95b81c0d73bb4ae570582b81c0dc4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨0,16,96,128,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 26644 :=
  Segment.checked (readColumns 256 0x6f10c5bc44173b81c045275b81c046277381c048278b81c049279381c04b27a381c04c27a381c04e27ab81c05027ab81c05227ab81c05427ab81c05727ab81c05927a381c05c27a381c05e27a381c06127ab81c0a351994dece070291486837bb81c0a6531b0df2e0702a1507037d381c0ab559d4df8e0702b55a7a37eb81c0b65020cdfce0703359aba380381c0ce672f0e02e07033d9ebd380b81c0cf67b1d8ebe480b81c0cf67b1d8ebe480b81c0cf67b1d8ec361af9604f97cbc5e2e0702fd204f97cbc5e2e0702fd206f178b81c0bf3823c9e4e0702fce0af279381c0bf3833cde6e0702fce0ce0702fca0ee070300a0ee070304a0ee070304a0ee070308a0ee07030ca0ce070310a0ae070318a06e07031ca02e0703249fce0703309f6e0703389eee0703449e4e0703509d6e0703648001468b157a105727f1611ec594781691d85b07416e9c85c4e0701c09cce0701bc9d4e0701b89dce0701b49e2e0701b49eae0701b49f0e0701b09f6e0701b09fee0701b0a04e0701b4a0ae0701b4a10e0701b8a16e0701b8a1ce0701bca20e0701c0a26e0701c8a2ae0701cca30e0701d4a34e0701dca38e0701e4a3ce0701eca40e0701f4a42e070200a46e070208a4ae070214a4ce070220a4ee07022ca50e070238a52e070248a54e070258a570582b81c09a39641a0ce070278e590683381c0a239641a0ce07029ce570582b81c0ac3954160ae0702c8e5104823c9e4e0702e124f158ac0e06f178b81c0bf592c3a1cf776b81c0c7491c4220fe73381c0d14914046430118fbf463af618e3a0636e018cb81c0dc28c381c0d928bb81c0d628b381c0d428ab81c0d2289b81c0d0289381c0cf288381c0cd287b81c0cc286b81c0cc285b81c0cb284381c0cb283381c0cb281b81c0cb280381c0cc27eb81c0cd27cb81c0ce27ab81c0d0278381c0d3275381c0d7200000000000000000000000000071b81c0dd273381c0da274381c0d8274b81c0d7274b81c0d7275381c0db6db65b2d6475381c0db6db61b0d5475381c0d86c340dd2e070369b4d46a31d1d2e0702fc9d0e0702e49cee0702d09cce0702bc9cee0702a89d4e0702989dae0702889dee0702789e4e0702689e6e07025c9e8e07024c9eae0702409ece0702349eee0702249eee0702189f0e07020c9f0e0702009f0e0701f89eee0701f09eee0701e89ece0701e09ece0701d89eae0701d49e8e0701cc9e6e0701c49e2e0701c09e0e0701b89dce0701b49dae0701b09d6e0701a89d2e0701a49cee0701a49c8e0701a09c4e07019c9bc6616d1985aa6516799458e641601905726415a1905c8e0703795e64379381c0d655194df4e0703494e66381381c0ce52198e12e0703294667387b81c0c6511a0e2ae0703094686431a5234e0702f54a88441a9240e0702dd4e89449ad24ae0702bd52a653289449a4d22d167c3e1b6254e07029d4e8b459f4fa6e597b81c0a8541c0e68e0702a5528e471c9270e0702a9548f479d127ae0702b15892491dd282e0702b95c7b3a2b81c0802a4b81c0852a6381c0882a8381c08b2a9b81c08c2abb81c08e2ad381c08f2aeb81c0902b0381c0912b1b81c0932b2b81c0952b4381c0972b5381c0992b6381c09c2b7381c09e2b8381c0a02b9381c0a32ba381c0a52bab81c0a72bbb81c0aa2bc381c0ad2bcb81c0af2bd381c0b22bdb81c0b52be381c0b82beb81c0bb2beb81c0be2beb81c0c12bf381c0c42bf381c0c82bf381c0cc2bf381c0d02beb81c0d52beb81c0db2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨0,16,128,160,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 28561 :=
  Segment.checked (readColumns 256 0x1be5716f9605d2e0701649dce0701689e4e0701709ece0701749f2e07017c9f8e0701809fce070188a00e070190a04e070198a06e0701a0a08e0701a8a0ae0701b0a0ae0701bca0ae0701c4a0ae0701d0a0ae0701dca08e0701e8a06e0701f4a02e070200a00e0702109fce07021c9f6e0702309f2e0702409eee0702589eae0702809e8e0702bc9e6e0702ec9e6e07030c9e6e0703209e6e07032c9e6e07035daecd379b81c0ce279b81c0ce279381c0ce279381c0ce279381c0cf278b81c0cf278381c0cf278381c0d0277b81c0d0277badd6e773b81c0d1477b9dcee070344ddee0703489dce07034c9dce0703509dae0703589d8e07035c9d2e0703649cce07037080016a9b1602505968f16ba305be89171b81c086273b81c084275b81c082277b81c080279381c07f27b381c07e27cb81c07d27e381c07c280381c07c281b81c07b283381c07b284b81c07b286381c07b288381c07c289b81c07c28b381c07d28cb81c07d28e381c07e28fb81c07f291381c081292381c083293381c084294b81c086295b81c088296b81c08a297b81c08d298b81c08f299b81c09129ab81c09429b381c09729c381c09a29cb81c09d29db81c0a029e381c0a329f381c0a729fb81c0ab2a0381c0af2a0c4220e0702cce851188b81c0b83a1c4622e0702f4e8912893e5f2e07030d28912893e5f2e07032928912893e5f2ec76381c0d25a245a2ce82a1c5e2eec2a1b9c684e070364a82e07034ca80e070338a7ee070328a7ce070318a7ae07030ca78e0702fca76e0702f0a72e0702e4a70e0702dca6ee0702d0a6ce0702c8a68e0702c0a66e0702b8a62e0702b0a60e0702a8a5ce0702a0a58e07029ca56e070294a52e070290a4ee07028ca4ae070288a46e070284a40e070280a3ce07027ca36e07027ca30e070280a28e070280a22e070284a1ce070284a16e070288a10e070290a0ae070294a02e0702989fce0702a09f6e0702a89eee0702b49e8e0702bc9e0e0702cc9dae0702d89d2e0702ec9c8e0703049bcca1000000071b81c0de273381c0dc273b81c0db274381c0db273b81c0da272b81c0da272b81c0da272b81c0da272b81c0db272b81c0db272381c0dc272381c0dc271b81c0dd271381c0de20006fb145c6e0702f49cee0702d89d4e0702c49dae0702b09e0e07029c9e6e0702889eae0702789ece0702689f0e07025c9f2e0702509f2e0702449f4e07023c9f4e0702309f6e0702289f6e07021c9f4e0702149f4e07020c9f2e0702049f2e0701f89f0e0701f09ece0701ec9eae0701e49e8e0701dc9e4e0701d89e0e0701d09dce0701cc9d6e0701c89d0e0701c09c8e0701bc9c06e16a1b45986c1639ac5c4e063a65326b376b81c0d964269346b47ab81c0d365269346a47db81c0d26930d86a5529a9602e07030d86a5529a920ce07030d86a5529a9218e0702954a6a388b81c0a5529a8e2ae0702954a6a38d381c0a6531ace3ce0702994c6c391b81c06d293b81c06e295b81c070297b81c071299b81c07229bb81c07429d381c07529f381c0772a1381c0782a2b81c07a2a4381c07c2a5b81c07d2a7381c07f2a8b81c0812a9b81c0832aab81c0852abb81c0882acb81c08a2adb81c08d2aeb81c0902afb81c0932b0381c0962b1381c0992b1b81c09c2b2381c09f2b2b81c0a22b3381c0a62b3b81c0a92b4381c0ac2b4b81c0b02b4b81c0b42b5381c0b72b5381c0bb2b5381c0bf2b5381c0c42b5381c0c82b5381c0cd2b5381c0d32b4b81c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨0,16,128,160,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27952 :=
  Segment.checked (readColumns 256 0x1be4f16f93c5d0e0701409dce0701489e4e07014c9ece0701509f2e0701589f6e07015c9fae0701649fee07016ca00e070170a02e07017ca04e070184a04e07018ca06e070194a04e0701a0a04e0701aca02e0701b4a00e0701c09fee0701cc9fce0701dc9fae0701e89f6e0701f89f4e0702089f2e07021c9f0e0702349f0e07025c9f0e0702a49f2e0702d89f2e0702f49f2e0703049f2e0703109f2e07034da6c637c381c0d46a320df0e070351a8ce673211f0e0703249eee0703249eee0703289ece0703289eae0703289eaef77ba9d4e07032d1e8e0703309e8ea75381c0cc37a3a9d4e070334de8e0703389e6e0703409e4e0703449e2e07034c9dee0703549d8e07035c9cee07036c80001589c15d24858c8d1682245b08616fa0c5c6e0702049cee0701fc9d6e0701f49dee0701f09e4e0701ec9ece0701e89f2e0701e49f8e0701e4a00e0701e0a06e0701e0a0ce0701e0a12e0701e4a18e0701e4a1ee0701e4a26e0701e8a2ce0701eca32e0701f0a36e0701f4a3ce0701fca40e070204a44e07020ca48e070214a4ce07021ca50e070224a54e070230a58e070238a5ce070244a60e070250a62e07025ca66e070268a68e070274a6ce070284a6ee070290a710c86381c0a839cc3218e0702b4e750d86b81c0b139dc361ae0702d8e770d86b81c0bc39dc361af67b381c0c249e4964b0e873ddeee0703256792592c3a1cf77bbadd6e070349a77148a3b4a76f119d3b4672e070374a70e07035ca6ee070348a6ce070338a6ae070328a68e07031ca66e070310a64e070304a62e0702f8a60e0702f0a5ce0702e8a5ae0702dca58e0702d4a54e0702d0a52e0702c8a4ee0702c0a4ce0702bca48e0702b4a44e0702b0a40e0702aca3ce0702a8a38e0702a4a34e0702a0a30e0702a0a2ae0702a0a24e0702a0a1ee0702a4a18e0702a8a12e0702a8a0ce0702b0a04e0702b49fee0702bc9f6e0702c49f0e0702cc9e8e0702d89e0e0702e49d8e0702f09d0e0703049c4e07031c800000000001c6e0703789cee07036c9d2e0703689d4e0703649d4e0703649d0e472381c0d9373b81c0d9273b81c0d9273381c0d9273381c0da272b81c0db272b81c0db272381c0dc271b81c0de2006cb045beb9171381c0b3272b81c0ae273b81c0a9275381c0a5276381c0a0277381c09c277b81c098278b81c095279381c092279b81c08f279b81c08d27a381c08a27a381c08827a381c08627a381c08427a381c082279b81c07f279b81c07d279381c07c278b81c07a278381c078277381c077276b81c075275b81c074274b81c073273b81c071272381c0702701bc5b86e16a1b45966c1629ac57e6b171b81c0de5e1acddce070365746b37b381c0d45da4d266b47eb81c0cf5ea51286b481b81c0c95f2552a6b484b81c0c361af178b55aa994c6b687381c0c361a994c6b489b81c0a6531ace30e0702994c6b38eb81c0a6531b0e42e0702994c6c393381c0a7539b8e54e0702a1506f397b81c071299b81c07229bb81c07429db81c07629fb81c0772a1b81c0792a3381c07b2a5381c07c2a6b81c07e2a8b81c0802aa381c0812abb81c0832acb81c0852adb81c0872af381c08a2b0381c08c2b1381c08f2b2381c0922b2b81c0952b3b81c0972b4b81c09a2b5381c09d2b5b81c0a02b6b81c0a32b7381c0a72b7b81c0aa2b8381c0ad2b8381c0b12b8b81c0b42b9381c0b82b9381c0bc2b9381c0c02b9381c0c42b9381c0c82b9381c0cd2b9381c0d32b9381c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨0,16,160,192,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 28123 :=
  Segment.checked (readColumns 256 0x1be5216f94c5d4e0701509e0e0701509eae0701589f2e07015c9f8e070160a00e070164a06e07016ca0ae070174a0ee070178a12e070180a16e070188a1ae070190a1ce070198a1ee0701a4a20e0701aca22e0701b4a22e0701c0a22e0701cca22e0701d4a22e0701e0a22e0701eca20e0701fca1ee070208a1ae070214a16e070228a10e070240a08e070258a02e0702749fae0702909f4e0702ac9f0e0702c89ece0702e09e8e0702f49e8e0703089e6e0703189e6e0703249e4e0703309e4e0703389e2e070361b0cf378381c0d1277b81c0d1277381c0d2276b81c0d3276381c0d4275b81c0d5275381c0d6274381c0d8273b81c0d9272381c0dc20000000061a8c5a49b16da585c4e0702489cce07023c9d4e0702309dce0702289e4e0702249eae07021c9f2e0702189f8e0702149fee070214a06e070210a0ce070210a12e070210a1ae070210a20e070210a26e070214a2ee070214a34e07021ca38e070220a3ee070228a42e07022ca48e070234a4ce07023ca50e070244a54e07024ca5ae070254a5ee070260a60e070268a64e070274a68e070280a6ce07028ca70e070298a72e0702a4a76e0702b4a78e0702c4a7d0f87b81c0b539fc3e1ee0702e8e811088381c0bf3a044220f87c381c0c44a0c4220f87c381c0cb4a0c4220f87c3b1d8e07034d682e91a145e2eec2a139c682e070364a82e07034ca82e070338a82e070324a80e070314a80e070304a7ee0702f8a7ce0702e8a7ae0702dca78e0702d0a76e0702c8a74e0702bca72e0702b4a6ee0702a8a6ce0702a0a6ae070298a66e070290a64e070288a60e070280a5ee07027ca5ae070274a56e070270a52e070268a4ee070264a4ae070260a44e070260a3ee07025ca38e07025ca34e07025ca2ee07025ca28e070260a22e070260a1ce070264a14e070264a0ee070268a08e07026ca02e0702709fce0702749f6e07027c9eee0702849e8e0702889e2e0702909dae07029c9d2e0702a49cae0702b09c0b01682d44001c8e0703789d4e0703709dce0703689e2e0703609e6e07035c9eae0703589eee0703589f0e0703589f0e07035c9f0e0703649eee0703689eae0703709e2e0703749c4e070378800000000001a0b616c2bc5baaa1702985c8e0702889cce0702789d0e07026c9d2e0702609d4e0702549d6e0702489d8e07023c9d8e0702349d8e0702289d8e0702209d6e0702189d6e0702109d4e0702089d0e0702009cee0701fc9cae0701f49c4e0701ec9be7a16b9e059c771641d8588751713818474276381c0da61a6d3673479b81c0d562271387347cb81c0cf62a713887439c95fce0703158aa9549c9208e0703158aa9549c5210e0702a55271386b81c0a8541c0e24e0702a1507038b381c0a9549c4e36e0702a5527138fb81c072291b81c073293b81c074295b81c076297b81c077299b81c07829bb81c07929db81c07a29fb81c07c2a1381c07d2a3381c07e2a4b81c0802a6381c0812a7b81c0822a9381c0842aab81c0862abb81c0882ad381c08a2ae381c08c2af381c08e2b0381c0902b1381c0932b1b81c0962b2b81c0992b3381c09c2b4381c09f2b4b81c0a22b5381c0a62b5b81c0a92b6381c0ad2b6381c0b12b6b81c0b52b7381c0b92b7381c0bd2b7381c0c22b7381c0c62b7b81c0cc2b7381c0d22b7381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨0,16,160,192,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27379 :=
  Segment.checked (readColumns 256 0x6f9285be4a174b81c04b278381c04c27a381c04d27c381c04e27e381c05027fb81c051281381c052282381c054283381c056284381c058285381c05a285b81c05c286381c05e286b81c060286b81c062287381c065287381c068286b81c06a286b81c06d286381c070285b81c073285381c077284381c07a283b81c07e282b81c083281b81c089280381c09027f381c09727e381c09f27db81c0a727d381c0ae27cb81c0b427cb81c0b927cb81c0bd27c381c0c027c381c0c327bb81c0c627b381c0c827ab81c0d56ab24deae070359accb37a381c0d66b330de4e0703389e2e07033c9e0e0703409dce0703489dae974b99cce07034d1d6e0703549d2e472381c0d737338dc6e07036cc0000000017e9e16625c5aa9116e2385c4e07022c9cce0702209d4e0702189dce0702149e4e07020c9eae0702089f2e0702089f8e070204a00e070204a06e070200a0ce070200a12e070204a1ae070204a20e070208a26e07020ca2ce070214a30e070218a36e070220a3ae070224a3ee07022ca44e070234a48e070240a4ce070248a50e070250a54e07025ca56e070268a5ae070274a5ee070280a62e07028ca64e07029ca690a85381c0aa39ac2a14e0702bce6d0b85b81c0b339bc2e16e0702e0e6f0b85b81c0bd39c43218f67b381c0c349c43218f67b381c0ca49c43218f67b3add6e874395cae070349e731389bb8a72f219cbb4672e070378a70e07035ca70e070348a70e070334a70e070324a6ee070314a6ce070308a6ce0702fca6ae0702f0a68e0702e4a66e0702dca64e0702d0a62e0702c8a60e0702c0a5ce0702b8a5ae0702b0a58e0702a8a54e0702a0a52e07029ca4ee070294a4ae070290a48e070288a44e070284a40e070280a3ae070280a36e07027ca30e07027ca2ae07027ca24e070280a1ee070280a18e070280a12e070284a0ce070288a06e07028ca00e0702909fae0702989f4e07029c9ece0702a49e6e0702ac9e0e0702b49d8e0702c09d0e0702d09c8e0702e09bebe100000072381c0de275b81c0db277b81c0da279b81c0d827b381c0d827c381c0d727d381c0d727db81c0d727e381c0d827eb81c0d927eb81c0da27e381c0db27d381c0dc27aba5c4e070374c000000000194b41682b05aaa716c28c5b6a016f2705c0991702585c4e0702509c6e0702449c8e07023c9c8e0702309c8e0702289c8e0702209c8e0702189c6e0702109c6e0702089c4e0702009c07f16f1f45b67c16b9e85a4791659e0588771601d457475171b81c0de5b9d0ddae070365687437a381c0d5599d0df6e07034568944a1d1200e0703356c954a9cd20ce07032170964b2150a73585b81c0be5e2e170b359aa954984c1cde20e0703158ab75baa5528e4720100793c9ca228e0702a5527238cb81c0a9549c8e3ce0702a95473391381c0aa551cce4ce0702a95474395b81c076297b81c077299b81c07929c381c07a29e381c07c2a0381c07d2a2381c07f2a3b81c0802a5b81c0812a7b81c0822a9381c0842aab81c0852ac381c0872adb81c0882aeb81c08a2b0381c08c2b1381c08e2b2381c0902b3b81c0922b4b81c0952b5381c0972b6381c09a2b6b81c09d2b7b81c0a02b8381c0a32b8b81c0a72b9381c0aa2b9b81c0ae2ba381c0b12bab81c0b52bab81c0b92bb381c0bd2bb381c0c22bbb81c0c72bbb81c0cc2bbb81c0d22bb381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨0,16,128,160,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27216 :=
  Segment.checked (readColumns 256 0x6f9185be47174381c048277381c049279381c04a27ab81c04b27c381c04d27d381c04e27e381c05027f381c05227fb81c054280381c056280381c058280381c05a280381c05c280381c05f280381c06227fb81c06427f381c06727eb81c06a27e381c06e27e381c07127db81c07527db81c07927db81c07e27db81c08427e381c08e27eb81c0a027eb81c0af27f381c0b627f381c0bb27f381c0be27eb81c0d068300dfae070345a2c137eb81c0d168b08df8e070349a4cb65b0d1f8e070349a4cb65b111f6e0703149f6f47a3b5dae0703191f4f379bb5dae0703191f4ed76b81c0c737d3b5dae070320df2ec76381c0c937cbb1d8e070328df2e07032c9eee0703349ece07033c9e8e0703449e2e07034c9dce0703589d2e07036880000016c90160a2859686169a0c5b48016f9f45c6e0701ec9d0e0701e89d6e0701e49dee0701e09e6e0701dc9ece0701d89f4e0701d89fae0701d8a00e0701d4a06e0701d8a0ce0701d8a12e0701d8a1ae0701dca20e0701e0a26e0701e4a2ae0701e8a30e0701f0a34e0701f8a38e0701fca3ce070204a40e070210a44e070218a48e070220a4ce07022ca50e070238a52e070240a56e070250a58e07025ca5ce070268a5ee070278a610884381c0a2398c2210e070298e650984b81c0aa39942612e0702bce670984b81c0b4399cb65b289447a3d0984b81c0ba699ca2511e8f42612f47a381c0c06994763b0984bd1e8e0703216651188bc5cee0703452651389bd4a62f71983cc65ee6197381c0dc296b81c0d7296381c0d3295b81c0cf295381c0cc294b81c0c9294381c0c6293b81c0c4293381c0c2292b81c0c0292381c0be291381c0bc290b81c0ba290381c0b928f381c0b728e381c0b628db81c0b528cb81c0b428bb81c0b328ab81c0b3289b81c0b2288b81c0b2287381c0b1285b81c0b2284381c0b3282b81c0b4280b81c0b527f381c0b727d381c0b927b381c0bb279381c0be276b81c0c1274381c0c5271381c0cc200000000000000072381c0dd274b81c0da275b81c0d9276b81c0d8277381c0d8276399cce07035cdd2e472381c0d7374381c0d8274381c0d8273b81c0d9273381c0da273381c0db272381c0dc271b81c0dd271381c0de26a2f45b6b516fabc5c0ab171b81c0a6272b81c0a2273b81c09e274381c09a275381c097275b81c093276381c090276b81c08d276b81c08b277381c088277381c086277381c084277381c082277381c080276b81c07e276b81c07c276381c07b275b81c079275381c077274b81c076274381c075273381c073272381c072271381c07126f9c05b86f16b9b85a26d1651b45866c15e9ac56e6b171b81c0de599acde0e07035d5e6b37c381c0d3569acdfee070341586c382b81c0cb56a351a6c485b81c0c7572351a6c488381c0c15823d1e6d48ab81c0b959a41207f3f9b5636e07031188a7539b9240e07029d4e6e392381c0a8541bce52e0702a15070397381c0a9549c4e64e0702a9547339b381c07529db81c07729fb81c07a2a1b81c07c2a3b81c07e2a5b81c0802a7b81c0812a9381c0832ab381c0842acb81c0852ae381c0872afb81c0892b0b81c08b2b2381c08d2b3381c0902b4381c0922b5381c0952b6381c0972b7381c09a2b8381c09d2b8b81c09f2b9b81c0a22ba381c0a52bab81c0a82bb381c0ab2bbb81c0af2bc381c0b22bcb81c0b52bcb81c0b92bd381c0bd2bd381c0c02bdb81c0c42bdb81c0c92bdb81c0ce2bd381c0d32bd381c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨0,16,160,192,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26497 :=
  Segment.checked (readColumns 256 0x6f9085be42174b81c043277b81c04427a381c04527c381c04627db81c04727f381c049280b81c04a281b81c04c282b81c04d283b81c04f284381c051284b81c053285381c056285381c058285381c05a285381c05d285381c05f285381c062284b81c065284381c068283b81c06c283381c06f282b81c073282381c076281b81c07c280b81c082280381c08927fb81c09127fb81c09a27f381c0a227f381c0a927f381c0af27f381c0b327eb81c0b727eb81c0bb27e381c0bd27db81c0c027db81c0c227d381c0d269310df0e07034da6c637bb81c0d46a31cdece070355aac937abc9e4ef77ba9d4e070359accb679b81c0cd2793a5d2e07035daed369b395e0e874381c0d137739dcee07034cdd8e673381c0d6374391c8e070368c00000000017a991642445a28d16c2245bc86171b81c084273b81c082275b81c081277b81c080279381c07f27b381c07e27cb81c07d27eb81c07d280381c07d281b81c07d283b81c07e285381c07e286b81c080287b81c081289381c08328a381c08428bb81c08628cb81c08828db81c08a28f381c08c290381c08e291381c091291b81c094292b81c097293381c09a294381c09d295381c0a0295c160ae070290e590683381c0a8396c1a0ce0702b0e5d0783b81c0b139741e0ee0702d8e5d0783b81c0bb39741e0ef379b81c0c149746a350783bcde6e07032165f10883c9cee07034525f12893d8a5ef7197bcc65ee6197b81c0dc297b81c0d6297381c0d2297381c0ce297381c0ca296b81c0c7296381c0c4296381c0c2295b81c0bf295381c0bd294b81c0ba294381c0b8293b81c0b6293381c0b4292381c0b2291b81c0b1291381c0af290381c0ae28fb81c0ad28eb81c0ab28db81c0aa28cb81c0a928bb81c0a828ab81c0a8289381c0a8287b81c0a8286b81c0a9285381c0a9283b81c0aa282381c0ab280381c0ac27eb81c0ad27d381c0af27bb81c0b0279b81c0b2278381c0b5276381c0b8274381c0bb271b81c0bf26f3184000000001cae0703749d8e0703689e2e0703649eae0703609f0e07035c9f6e07035c9fae07035c9fee07035ca02e07035ca04e070360a06e070364a06e070368a06e07036ca04e571b81c0dd37fbb5c4e070378c0000000190af166aa45a0a316927c5aa9c16b2685b09716ca505b69216da405b88d16e22c5ba8916e21c5b88516da0c5b68216ca005b07f16b1f85a67c1681ec5967a1631e45807815d9dc56e761589d85c6e0703795876377b81c0d7541d8dece070351487637e381c0d0511dce04e0703354277384381c0ca511dce1ae070319488e471dd224e0703054e8f479dd22ee0702f1527738e381c0b555aa150a552a793c91489dde40e0702b1589f4fa492477592b81c0ac5627d3e92491e1654e0702b55a93499e525ce0702b55a944a1e9266e0702b95c954a9f126ee0702bd5e7e39e381c0812a0381c0822a2381c0842a4381c0852a6381c0862a8381c0872aa381c0882abb81c0892adb81c0892af381c08b2b0b81c08c2b1b81c08e2b3381c08f2b4b81c0912b5b81c0932b6b81c0952b7b81c0972b8b81c0992b9b81c09c2ba381c09f2bb381c0a22bbb81c0a52bcb81c0a82bd381c0ab2bdb81c0af2be381c0b22beb81c0b62beb81c0ba2bf381c0be2bf381c0c22bf381c0c72bfb81c0cc2bfb81c0d22bf381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨0,16,128,160,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 26242 :=
  Segment.checked (readColumns 256 0x1bc3e16f0fc5d0e0701009dae0701049e2e0701089eae07010c9eee0701109f2e0701189f6e07011c9f8e0701249fae07012c9fce0701349fce07013c9fce0701449fce0701509fce0701589fce0701649fae0701709fae07017c9fae0701889f8e0701949f8e0701a49fae0701b49fae0701c49fce0701d49fee0701eca00e070210a02e070254a04e0702a0a04e0702c0a04e0702d0a04e0702dca04e0703359ab9380b81c0ce672ece02e07033d9ebd380bf9fcfc7e3e1f0f078381c0cf67af9e00e070341a0bf3803e1f0f078381c0d06832190c06803e1f0f078381c0d168b2592c167fbbddee070308dfeef77b81c0c337fbbddee070310dfcef77b81c0c537f3bddee07034da6cd66b2994c667eb81c0c827db81c0ca27d381c0cc27bb81c0ce27a381c0d1278381c0d4275381c0d92000000059a3457c87163a0c59e7f16b1f05b67a1701e05c8e0701dc9d0e0701d49d8e0701d09e0e0701d09e6e0701cc9eee0701cc9f4e0701cc9fce0701cca02e0701cca08e0701cca0ee0701d0a14e0701d0a1ae0701d8a20e0701dca24e0701e4a28e0701e8a2ce0701f0a32e0701f8a36e070200a3ae07020ca3ee070214a40e070220a44e070228a46e070234a4ae070244a4ce070250a4ee07025ca510482381c09b394c1208e07027ce550582b81c0a33954160ae0702a0e550582b81c0ad394c1208e0702c8e531f8fc5a2d04823c9e4e0702e1a51168b41208f279381c0bf59443e1ef677381c0c649444622fb73b81c0d0493bfc64cfe192be8648f2191b90644e070374a42e070364a40e070354a3ee070348a3ce070340a3ae070334a38e07032ca36e070324a34e07031ca32e070314a30e070310a2ce07030ca2ae070304a26e070300a22e070300a1ee0702fca1ae0702f8a16e0702f8a12e0702f4a0ee0702f4a08e0702f4a04e0702f89fce0702fc9f4e0703009ece07030c9e2e0703189d8e0703289cae070340800000000000000000001cae0703749d4e0703689dae0703609e0e07035c9e2e0703589e2e874381c0d637739dcee070358dd4e773b95cae0703591d2e07035c9d0e0703609cee0703649cce0703689cae07036c9c8e0703749c4e070379a2ba36c2c85b8ac16fa9c5c0a3171381c09f271b81c09b272b81c098273381c094273b81c091273b81c08e274381c08b274b81c088274b81c086274b81c084274b81c082274b81c080274b81c07e274381c07d273b81c07b273b81c079273381c078272b81c076272381c075271381c0742701cc5be7116e1c45b27016b1bc5a46e1669b458e6d1609b05746c15a9ac55e6b172381c0de551b0de2e0703594a6d37cb81c0d2509b4e00e0703393c6e383b81c0cb4e1bce1ae07031d3470389381c0c44d1c4e30e0702fd3687439c923ae0702ed3c89449cd244e0702d93c89449d124ee0702c53e8a452010075596381c0aa4fa6934954aa2d1677698b81c0ac5627d3e92491e166ae0702b55a944a1e9274e0702bd5e974b9f927ee0702c964833a1b81c0872a3b81c08a2a5b81c08b2a8381c08b2a9b81c08c2abb81c08c2adb81c08c2af381c08d2b1381c08e2b2381c08f2b3b81c0912b5381c0932b6381c0952b7381c0972b8381c0992b9b81c09b2ba381c09d2bb381c0a02bc381c0a22bd381c0a52bdb81c0a72be381c0aa2bf381c0ad2bfb81c0b02c0381c0b32c0381c0b62c0b81c0ba2c1381c0bd2c1381c0c12c1381c0c52c1b81c0c92c1b81c0ce2c1b81c0d32c1381c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨0,8,160,192,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 27492 :=
  Segment.checked (readColumns 256 0x1be3a174381c03a277b81c03b27a381c03c27c381c03d27e381c03e27fb81c03f281381c040282381c042283381c043284381c045284b81c047285381c049285b81c04b285b81c04d285b81c04f285b81c052285b81c054285381c057285381c05a284b81c05d284b81c060284381c063283b81c067283381c06b283381c06e282b81c074282b81c07a282b81c080282b81c088282b81c090282b81c099282381c0a0282381c0a6281b81c0ab281b81c0af281381c0b3280b81c0b6280381c0b827fb81c0bb27f381c0cf67af4dfaf57abb9dce070341a0bf57e3d5eaee77381c0d168b055f6ed76b81c0d26930d1f4ed76b81c0d369b151f2ec76381c0d46a3211eeeb75b81c0d56ab291eaea75381c0d76bb351e6e974b81c0d86c33d1dee070369b4d3375381c0dc6e360c00000001549c15da4058a8a166a145a88216c9fc5be7d171b81c07b273b81c07a275b81c079277b81c078279381c07727b381c07727cb81c07627e381c076280381c077281b81c077283381c078284b81c079286381c07a287381c07b288b81c07d289b81c07f28b381c08028c381c08228d381c08528e381c08728f381c089290381c08c290b81c08f291b81c092292381c09529340e06e070264e4f0381b81c09c39441208e070280e510482381c0a539441208e0702a4e510482381c0ae39447e3f168b41208e0702cd651168b41208e0702e5251168b41208f279381c0bf59443a1cf577b81c0c74943edcee070340e52f9194bd0652e8194b80652e070368a52e070358a52e070348a50e07033ca4ee070330a4ee070328a4ce07031ca4ae070314a48e07030ca46e070304a44e0702fca42e0702f4a40e0702eca3ce0702e8a3ae0702e0a36e0702dca34e0702d8a30e0702d4a2ce0702d0a28e0702cca24e0702c8a20e0702c4a1ce0702c4a16e0702c4a12e0702c4a0ce0702c8a06e0702cca00e0702cc9fae0702d09f4e0702d49ece0702dc9e6e0702e09e0e0702e89d8e0702f49d0e0702fc9c8e07030c9bec716b34040000000001c6e0703789dae0703649e6e07035c9eee0703549f6e0703509fee070350a04e07034ca0ae07034ca0ee070350a14e070350a16e070354a1ae070358a1ce07035ca1ee070364a20f87c3b1d8e67338dc6e07036da20e771381c0dd387bac61af1184be458ab61662b859ea91692905a8a016aa705ae9816c2545b29316d2445b68e16da305b88a16e2205b88616e2105b88216da045b67f16d1f45b27c16c1ec5ac7a16a9e05a4771681dc59a761649d45887415f1d05727315a1cc55c73177b81c0d7539ccdeee07034d427437f381c0cf4e9d4e08e0703313276385381c0c94b1e0e20e070315267938ab81c0c2491e8e34e0702f9227b38fb81c0bb491f0e48e0702dd2889449f5252e0702c92c7e397381c0ad4b9f8e64e0702992e7f39bb81c0b058261309249231188069e381c0b25926d368f47a0d680e0702d168873a2b81c0892a4b81c08a2a6b81c08a2a9381c08a2aab81c08a2acb81c08b2aeb81c08b2b0381c08b2b2381c08c2b3b81c08d2b5381c08e2b6b81c08f2b7b81c0912b9381c0922ba381c0932bb381c0952bc381c0982bd381c09a2be381c09c2bf381c09f2bfb81c0a22c0381c0a52c1381c0a82c1b81c0ab2c2381c0ae2c2b81c0b22c2b81c0b52c3381c0b92c3381c0bd2c3b81c0c22c3b81c0c62c3b81c0cc2c3b81c0d12c3b81c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨8,16,160,192,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 27453 :=
  Segment.checked (readColumns 256 0x1cae0700e49be39175381c03a278381c03a27ab81c03b27cb81c03c27eb81c03d280381c03f281381c040282b81c041283b81c043284381c045285381c046285b81c048286381c04a286381c04c286381c04f286381c051286381c054286381c056285b81c059285381c05c285381c05f284b81c063284381c066283b81c06a283b81c06d283381c073282b81c078282b81c07f282b81c086282b81c08d282381c095282381c09d282381c0a3281b81c0a8281b81c0ad281381c0b1280b81c0b4280381c0b727fb81c0ba27f3e9f4f67b3bddee0702f15faf57abb9dce07033d9ebe57e3d5eaee77381c0d168b055f6ed76b81c0d26930d1f2ec76381c0d369b151f0ec76381c0d46a3211eceb75b81c0d56ab291e8ea75381c0d76bb351e4e974b81c0d86c3411dce773b81c0da6d34d1d2e070375bad930000000005926858090164a285a08616b20c5b8811701fc5cae0701f49d2e0701f09dae0701ec9e2e0701e89e8e0701e49f0e0701e49f6e0701e49fce0701e4a02e0701e4a0ae0701e8a10e0701eca14e0701f0a1ae0701f4a20e0701fca24e070200a28e070208a2ee070210a32e070218a36e070224a3ae07022ca3ee070238a40e070244a44e070250a46e07025ca4b0281381c09a39340e06e070278e4f0381b81c0a2393c0e06e070298e4f0381b81c0aa393c0e06e0702bce4f0381b81c0b5393c562b0381b81c0ba493c562b0381bc5e2e0703056510e873d5dae070325250fa73381c0d33943dc650f1194394650e070374a50e070364a50e070354a50e070344a50e070338a4ee07032ca4ee070320a4ce070318a4ae07030ca48e070304a46e0702fca44e0702f4a42e0702eca40e0702e8a3ce0702e0a3ae0702dca36e0702d4a34e0702d0a30e0702cca2ce0702c8a28e0702c4a26e0702c0a20e0702c0a1ce0702bca16e0702bca12e0702bca0ce0702c0a06e0702c0a00e0702c49fae0702c89f4e0702cc9eee0702d09e8e0702d89e0e0702e09dae0702e89d2e0702f09cae0702fc9c0c316db2440000000001cce0703709dce0703609e8e0703589f2e0703549fae070350a02e07034ca08e07034ca0ee07034ca14e07034ca18e07034ca1ce070350a20e070354a22e07035ca24e070360a26e070368a28fa7d3b5dae67338dc6e070371a28e7189bac624f11873e058cb1165aa859ca51682805a49c16a2645aa9616b24c5ae9116c23c5b28c16ca285b48816d2185b48416d2085b48116c9fc5b07e16b9f05ac7b16a9e85a6791689e059c771659d858e751611d05787415b9cc56473172381c0dd561ccde0e0703594a7437c381c0d2501d4dfee0703393676382b81c0cb4b9dce16e0703212878388381c0c5491e8e2ae070309207b38d381c0be481f0e3ee0702e9227d392381c0b64a225127e494b81c0b24a9fce5ce0702b52c7f399381c0a64b1fce6ee0702c562a552a65328d46a05a78e0702cd669c4e215280e0702d56a893a2b81c08a2a4b81c08b2a6b81c08b2a9381c08b2aab81c08b2acb81c08b2aeb81c08b2b0b81c08b2b2381c08c2b3b81c08d2b5381c08e2b6b81c08f2b7b81c0912b9381c0922ba381c0942bb381c0952bcb81c0972bd381c09a2be381c09c2bf381c09f2bfb81c0a22c0b81c0a52c1381c0a82c1b81c0ab2c2381c0ae2c2b81c0b22c3381c0b52c3381c0b92c3b81c0bd2c3b81c0c22c3b81c0c72c3b81c0cc2c3b81c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨0,16,192,224,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 27832 :=
  Segment.checked (readColumns 256 0x6f9385be4f175381c04f278b81c05027b381c05127db81c05227fb81c053281b81c054283381c056284b81c057286381c059287381c05a288b81c05c289b81c05e28ab81c06028b381c06228c381c06428cb81c06628db81c06928e381c06b28eb81c06e28f381c07028f381c07328fb81c07628fb81c079290381c07c290381c080290381c08428f381c08928db81c08e28bb81c093289b81c098287381c09d284b81c0a2282381c0a7280381c0ac27e381c0b127cb81c0b527b381c0ba27a381c0be279b81c0c2278b81c0c5278381c0c9277b81c0cb277381c0ce276b81c0d1276381c0d3275381c0d5274b81c0dc6e35cdcee070375bad9372381c0dc2000000000000061ac45a8a516f27c5c8e07026c9d0e07025c9dae0702549e2e07024c9eae0702449f0e0702409f8e07023ca00e070238a06e070238a0ee070234a16e070238a1ce07023ca22e070240a28e070244a2ee070248a34e070250a38e070254a3ee07025ca42e070264a48e07026ca4ce070274a50e07027ca54e070284a58e070290a5ce07029ca60e0702a4a64e0702b4a68e0702c0a6d0b85b81c0b439bc2e16e0702dce730c86381c0bc39d4361ae070300e770d86bd9ece0703192770d86bd9ece0703312790e873ddeeeb75b81c0d459ec4e26e929ec562aed29eba067ae070368a7ce070350a7ce07033ca7ce070328a7ae070318a7ae070308a7ae0702fca7ae0702eca7ae0702e0a78e0702d0a78e0702c4a76e0702b8a76e0702aca74e0702a0a72e070298a70e07028ca6ee070284a6ae07027ca68e070274a66e07026ca62e070264a5ee070260a5ce070258a58e070254a54e07024ca4ee07024ca4ae070248a44e070244a3ee070244a38e070244a34e070240a2ee070240a28e070240a22e070240a1ce070244a14e070244a0ee070244a08e070248a02e07024c9fce0702509f4e0702509eee0702549e6e07025c9e0e0702609d8e0702649cee07026c9c4e0702709a89e166a7c594a2172381c0de662e572a5476381c0d96729cde2e07034da0a837b381c0d369b3198c562aa95f2e0703198cac37e381c0c763ab8dfee07032592b1380b81c0ca652cce08e07032d96b6382b81c0cd66ae4e0ee07033d9ebd384381c0c0284b81c0c3285381c0c6285381c0c9285381c0cc285381c0d0284b81c0d4284381c0d8282b81c0de280b9440000000000000018caf166aa05a4a316aa785ac9b16ba5c5ae9416ba485aa8f16923459a8a16422058886160a10578831713817482275b81c0da5c204de2e07035d749d4ea011ece07034d769d4e9fd1f6e07033d7a7e380381c0c95f9f4e08e07031d8ebb5dab95c7b584b81c0c763ab95c7b486b81c0ad569e8e22e0702b55a7a38b381c0ad569e8e34e0702b55a7a38f381c07b291381c07c293381c07d295b81c07d297b81c07e299b81c07f29bb81c08029db81c08129f381c0822a1381c0832a3381c0842a4b81c0852a6b81c0862a8381c0882a9b81c0892aab81c08b2abb81c08d2ad381c08f2ae381c0912af381c0932b0381c0952b1381c0982b2381c09a2b3381c09c2b4381c09f2b4b81c0a22b5b81c0a42b6381c0a82b6b81c0ab2b7381c0af2b7b81c0b32b8381c0b72b8b81c0bb2b8b81c0c02b8b81c0c52b9381c0ca2b9381c0d12b9381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨0,16,192,224,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 26439 :=
  Segment.checked (readColumns 256 0x1be4616f91c5d4e07011c9e2e0701209ece0701249f6e0701289fee07012ca04e070130a0ae070138a10e07013ca16e070144a1ae070148a1ee070150a22e070158a26e070160a2ae070168a2ce070170a2ee07017ca30e070184a30e070190a32e070198a32e0701a4a32e0701b0a32e0701bca32e0701c8a30e0701d4a2ee0701e4a2ae0701f8a24e07020ca1ee070220a16e070234a10e07024ca0ae070260a04e070278a00e07028c9fae0702a49f8e0702b89f4e0702c89f2e0702d89f0e0702e89eee0702f89ece0703049eae0703109e6e07031c9e4e0703289e0e0703309dee07033c9dae0703449d6e070369b4d4374b81c0db6db58dcae070375bada300000000000000632945a49d16d2605c094172b81c092275381c08f277381c08e279381c08c27b381c08b27cb81c08a27eb81c08a280381c08a282381c08a283b81c08b285381c08c286b81c08d288381c08e289b81c09028ab81c09128c381c09328d381c09528eb81c09728fb81c099290b81c09b291b81c09e292b81c0a1293b81c0a3294b81c0a7295c160ae0702a8e590683381c0ad39741e0ee0702c4e5f0783b81c0b539842210e0702e8e630884381c0bf398c2210f47a381c0c449942612f47a381c0cb499c3e1eec74381c0d3499c4622ef29a3cc668ee19a380668e070360a68e07034ca6ae070338a6ae070328a6ae07031ca6ae07030ca68e070300a68e0702f0a68e0702e4a68e0702d8a66e0702cca66e0702c0a64e0702b8a62e0702aca60e0702a4a5ee07029ca5ce070294a5ae07028ca56e070284a54e070280a50e070278a4ee070274a4ae07026ca46e070268a40e070268a3ce070264a36e070264a30e070260a2ce070260a26e070260a20e070260a1ae070264a14e070264a0ee070264a08e070268a02e07026c9fce0702709f6e0702749f0e0702789e8e07027c9e2e0702849dae0702889d2e0702909cae0702989c0a91692b058aaf15dad441cae0703789dae0703689e6e07035c9eee0703509f6e0703449fee070338a04e070330a0ae07032ca0ee070328a12e070328a16e070328a1ae07032ca1ce070330a1ee070334a20e07033ca22e070344a22e07034ca22e07035ca20e070368a1ee0186b94610ee10000000000000005fa9c586a216327858e9b16425c5909516324858a9016123857e8b15da245708815aa1856085171b81c0de56214dd8e0703655085379381c0d652a10df0e07034d4a8437eb81c0d05320ce04e07033152964b20920ce07032556964b2311881585b81c0c457200e20e0702f9607e38a381c0c8642bd5e7e48c381c0af579f4e3ae0702bd5e7d390b81c0af579f8e4ce0702c1607f395381c080297381c081299b81c08329bb81c08429db81c08429fb81c0852a1b81c0862a3b81c0872a5b81c0882a7b81c0882a9381c0892ab381c08b2acb81c08c2adb81c08e2af381c0902b0381c0912b1b81c0932b2b81c0952b3b81c0972b4b81c0992b5b81c09b2b6b81c09e2b7b81c0a02b8b81c0a32b9381c0a52ba381c0a82bab81c0ac2bb381c0af2bbb81c0b32bc381c0b72bc381c0bc2bcb81c0c02bcb81c0c52bcb81c0cb2bd381c0d12bd381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨0,16,224,256,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 27240 :=
  Segment.checked (readColumns 256 0x6f9305be4c175b81c04d279381c04e27bb81c04e27e381c04f280b81c050282b81c051284b81c052286381c054287b81c055289381c05628ab81c05828bb81c05a28d381c05b28e381c05d28f381c05f290381c061290b81c064291b81c066292b81c068293381c06b294381c06d294b81c070295381c073295b81c075296b81c079296b81c07d296b81c081296b81c085296b81c089296381c08d296381c092295b81c096294b81c09b294381c09f293381c0a429140602e0702a0e16e0702b0a06e0702c49fce0702d49f2e0702e49ece0702f49e6e0703049e0e0703109dce0703209d8e0703309d6e07033c9d2e07034c9cee0703589c8e0703688000000000000000000194b516caa85c0a5173b81c0a1276381c09e278381c09c27ab81c09b27cb81c09a27eb81c09a280b81c09b282381c09b284381c09c285b81c09d287381c09e288b81c09f28a381c0a028bb81c0a228d381c0a328e381c0a528fb81c0a7290b81c0a9291b81c0ac293381c0ae294381c0b12954160ae0702d0e590683381c0b739741e0ee0702e8e5f0783b81c0be398c2210e07030ce650984bd1e8e07031d2670984bd1e8e0703352690a853d5eaea75381c0d459ac4220eb29b3b866cea19bb81c0db29bb81c0d529c381c0d129c381c0cc29c381c0c829cb81c0c529cb81c0c129cb81c0bd29cb81c0ba29cb81c0b629cb81c0b329cb81c0b029c381c0ad29c381c0aa29bb81c0a729bb81c0a429b381c0a129b381c09f29ab81c09c29a381c09a299b81c097299381c095298381c094297b81c092296381c091295381c08f294381c08e292b81c08e291b81c08d290381c08c28f381c08c28db81c08b28c381c08b28ab81c08b289381c08a287b81c08a286381c08a284b81c08a282b81c08b281381c08b27f381c08b27db81c08c27bb81c08c279b81c08d277b81c08d275b81c08e273381c08f26e2405a2901682c56292272b81c0de69acd6693477381c0d76bb4da6ce672ed769567a381c0ce672ed769647cb81c0ce672f1789747eb81c0bc5e260e02e0702f57a9a382381c0be5f270e0ee0702fd7e9e385381c0c060280e1ae07030582a2387b81c0a5288b81c0a8289b81c0aa28ab81c0ad28b381c0b028c381c0b328cb81c0b628d381c0b928db81c0bd28db81c0c028e381c0c428e381c0c828e381c0cc28db81c0d128d381c0d628cb81c0db28b384620eb100000000000000000000000713805d2e0703689dae0703609e4e0703589ece07034c9f4e070341529437f381c0cd57240e06e070325628d383b81c0c35a228e16e07032d96b55aa2521ee0702d16888389b81c0b45a21ce2ee0702d1688738db81c087290381c088292381c088294381c089296381c089298b81c08929ab81c08a29cb81c08a29eb81c08a2a0b81c08b2a2b81c08b2a4381c08c2a6381c08d2a7b81c08f2a9381c0912aa381c0922abb81c0942acb81c0952adb81c0972af381c0992b0381c09b2b1381c09d2b2381c09f2b3381c0a22b3b81c0a42b4b81c0a72b5b81c0aa2b6381c0ad2b6b81c0b02b7b81c0b32b8381c0b72b8b81c0bb2b9381c0bf2b9381c0c42b9b81c0ca2ba381c0d02ba381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨0,8,224,256,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 27607 :=
  Segment.checked (readColumns 256 0x1c044174b81c044278b81c04527bb81c04527e381c046280b81c047282b81c048284b81c049286381c04a287b81c04b289381c04d28ab81c04e28bb81c05028d381c05128e381c05328f381c055290381c057290b81c059291b81c05c292381c05e293381c061293b81c063294381c066294b81c069295381c06b295381c06e295b81c072295b81c076295381c07a294381c07e293381c083292381c087290381c08c28d381c09028a381c095287381c09a284b81c09f282b81c0a3280b81c0a827f381c0ac27db81c0b027cb81c0b527bb81c0b927ab81c0bd279b81c0c1278b81c0c4278381c0c8277381c0cc275b81c0d0274b81c0d4273381c0d820000000000000000060ab85a0a316ca785c09a172b81c097275381c095277381c093279381c09227b381c09127d381c09127f381c091280b81c092282381c093283b81c094285b81c095286b81c096288381c097289b81c09928b381c09b28c381c09d28db81c09f28eb81c0a128fb81c0a3290b81c0a6291c0602e0702a4e4b0281381c0ac393c0e06e0702bce510482381c0b3394c1208e0702dce550582b81c0bb395c160ae070300e5922914663306833cde6e070315a5b198cc1a0cf379b81c0cb59743a1cee73b81c0d3497bc4660ec198b80662e070364a64e070350a64e070340a66e070330a66e070324a66e070314a66e070308a68e0702f8a68e0702eca68e0702e0a66e0702d4a66e0702c8a66e0702bca66e0702b4a64e0702a8a62e07029ca62e070294a60e07028ca5ee070280a5ce070278a5ae070270a56e070268a54e070264a50e07025ca4ce070258a48e070254a44e070250a3ee07024ca3ae070248a34e070248a30e070244a2ae070244a26e070244a20e070244a1ae070240a14e070240a0ee070244a08e070244a02e0702449fce0702489f4e0702489eee07024c9e8e07024c9e0e0702509d8e0702549d0e0702589c6e07025c9b698167a645c6e070379969b377381c0d966ad56a9d47ab81c0d06830180b05827d5f4e070341a0c0602811fee07030582a1382381c0c160a88e0ee07030984a3385b81c0c261290e1ce07030d86a6388b81c0c46229ce28e0703158aa938b381c0c6632ace30e0702b8a34e0702c0a38e0702cca3ce0702d8a3ee0702e0a42e0702eca44e0702f8a46e070308a46e070314a48e070324a48e070334a48e070344a48e070354a46e070364a42e070378a3ce518cbb4622f91000000000000000000000075381c0da278381c0d627a381c0d427cb81c0d127f381c0cf281381c0cd283381c0ca285b81c0c7287b81c0c3289b81c0bf5023ce30e0702e5468c38e381c0b25327d3e984c229640e0702d56a9f4fa2524ae0702d56a9f4fa25252e0702d56a8a397381c08a299381c08a29bb81c08b29db81c08b29fb81c08b2a1b81c08b2a3b81c08b2a5b81c08b2a7b81c08c2a9b81c08c2ab381c08e2acb81c08f2adb81c0902af381c0922b0b81c0932b1b81c0952b2b81c0972b4381c0992b5381c09a2b6381c09c2b7381c09f2b8381c0a12b8b81c0a32b9b81c0a62ba381c0a92bb381c0ac2bbb81c0af2bc381c0b32bcb81c0b62bd381c0bb2bdb81c0bf2bdb81c0c42be381c0c92be381c0d02be381c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨8,16,224,256,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 27601 :=
  Segment.checked (readColumns 256 0x1cce0701109be44175b81c044279381c04527c381c04527eb81c046280b81c047282b81c048284b81c049286b81c04a288381c04b289b81c04c28b381c04e28c381c04f28d381c05128eb81c05328fb81c055290381c057291381c059292381c05b292b81c05e293b81c060294381c063294b81c065295381c068295b81c06b296381c06e296381c072296381c076295b81c07a295381c07e294b81c082293381c087291b81c08b28f381c09028bb81c094288b81c099285b81c09e283381c0a2281381c0a727fb81c0ab27e381c0b027cb81c0b427bb81c0b827ab81c0bc279b81c0c0278b81c0c4277b81c0c8276b81c0cc275b81c0d0274381c0d4272b81c0d9200000000000000000062ab85a4a416da7c5c09b173381c099275b81c097277b81c095279b81c09427bb81c09427db81c09427fb81c095281381c095282b81c096284381c097285b81c098287381c099288b81c09b28a381c09d28b381c09e28cb81c0a028db81c0a328eb81c0a528fb81c0a829140602e0702a8e470180b81c0ad392c0a04e0702c4e4f0381b81c0b439441208e0702e0e530482381c0bc394c1208f279381c0c14954160af279381c0c6495c62310582bc9e4e07033565b0d86bb9cce07035525cf0197ba865ee070374a60e070360a62e07034ca62e07033ca62e07032ca64e070320a64e070310a64e070304a66e0702f8a66e0702eca66e0702dca66e0702d0a64e0702c8a64e0702bca64e0702b0a62e0702a4a62e07029ca60e070290a5ee070288a5ce07027ca5ae070274a58e07026ca56e070264a52e070260a50e070258a4ce070254a46e070250a42e07024ca3ee070248a38e070248a34e070244a2ee070240a2ae070240a24e070240a1ee07023ca18e07023ca14e07023ca0ee07023ca06e070240a00e0702409fae0702409f4e0702449ece0702449e6e0702489dee07024c9d8e0702509cee0702509c4e0702549ae9616725c5cce0703759699378381c0d8672d56a9b47b381c0d0682fd7eae572755f8e070341a0bf5fa79202e070301809f382b81c0c060280e12e07030582a1386381c0c160a88e20e07030984a3389b81c0c361a94e2ae07031188a738c381c0c562aa4e34e0702b0a38e0702b8a3ce0702c4a40e0702cca42e0702d8a46e0702e4a48e0702f0a4ae0702fca4ce070308a4ce070318a4ee070328a4ee070334a4ee070344a4ee070358a4ae070368a46e0190398636ef1893f0400000000000000000001c6e0703789d6e0703649e0e0703589eae07034c9f2e0703449fae07033ca04e070334a0ce070328a14e07031ca1ee07030ca26e0702fca2ee0702ed3c9038e381c0b450a34e40e0702d96ca150a31248e0702d96ca150a31252e0702d96c8c396b81c08d299381c08c29b381c08c29db81c08c29fb81c08c2a1b81c08c2a3b81c08c2a5b81c08c2a7b81c08d2a9381c08d2ab381c08f2ac381c0902adb81c0912af381c0932b0381c0942b1b81c0962b2b81c0972b3b81c0992b5381c09b2b6381c09d2b7381c09f2b7b81c0a22b8b81c0a42b9b81c0a72ba381c0aa2bab81c0ad2bbb81c0b02bc381c0b32bcb81c0b72bd381c0bb2bdb81c0c02bdb81c0c52be381c0ca2be381c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨0,8,192,224,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 27277 :=
  Segment.checked (readColumns 256 0x700f85d2e0700fc9e0e0700fc9ece0701009f4e0701049fee070108a04e07010ca0ce070110a12e070114a16e07011ca1ce070120a20e070128a24e070130a26e070138a2ae070140a2ce070148a2ee070150a30e070158a30e070164a30e070170a30e070178a30e070184a30e070190a2ee07019ca2ce0701a8a28e0701b8a26e0701c8a20e0701dca1ce0701f0a16e070204a12e070218a0ee070230a0ae070248a06e070260a04e070274a00e07028c9fee0702a09fce0702b09fae0702c49f8e0702d09f6e0702e09f4e0702ec9f2e0702fc9eee0703089eae0703149e8e07031c9e4e0703289e0ec763a1d0e0703351dcea7539dcee070361b0d0575b95cae070369b4d3473b81c0dc6e360c0000000000016ea416326459e9316ba3c5ba8c171381c089273381c087275381c086277381c085279381c08427b381c08327cb81c08327eb81c082280381c082282381c083283b81c084285381c085286381c086287b81c088289381c08928a381c08b28bb81c08d28cb81c08f28db81c09128eb81c09428fb81c096290b81c099291b81c09c292b81c09f29340e06e070288e510482381c0a6394c1208e0702a4e550582b81c0ad3954160ae0702c8e550582b81c0b7395c8643188c4160af279381c0bc695c62310582bc9e4e07030965906833cde6e07032525b10883cdcee07034525af51973c065ce2197381c0db297b81c0d7297b81c0d2297b81c0cf297b81c0cb297b81c0c8297b81c0c5297b81c0c1297b81c0be297381c0bc297381c0b9297381c0b6296b81c0b4296381c0b2295b81c0b0295381c0ae294b81c0ac293b81c0aa293381c0a8292381c0a7291b81c0a5290b81c0a4290381c0a328f381c0a228db81c0a128cb81c0a028bb81c0a028a381c0a0288b81c09f287b81c09f286381c09f285381c0a0283b81c0a0282381c0a0280b81c0a127f381c0a227db81c0a327c381c0a427ab81c0a5279381c0a6277b81c0a8276381c0a9274381c0ab272b81c0ae2702c05b6b4166ae8401c6e0703789dae0703689e8e07035c9f2e0703509fce070348a04e070340a0ae070338a12e070334a18e070330a1ce07032ca22e07032ca26e070330a2ae070330a2ce070334a30e07033ca32e070340a34e070348a34e070350a36e070360a34e07036ca34e018cb9062eeb189bcc617011000000005caac57ea51612805889c16326458e9616425059291164a3c5908d163a2c58c8a161a205808715ea145728415aa0c562821562045dae0703614a8237a381c0d44fa0cdf4e070345368437fb81c0ce4ba14e08e0703312886384b81c0c949a1ce1ce0703152887389b81c0c24ba14e30e0702f936904821123ae0702e53c83390b81c0b450208e4ce0702b1449e4f269349249205a54e0702c562994ca0525ee0702c5629a4d209266e0702c9649b4da0d270e0702cd668539e381c0862a0b81c0872a2b81c0872a4b81c0882a6b81c0882a8b81c0892aab81c0892acb81c08a2ae381c08b2afb81c08c2b1381c08d2b2b81c08f2b3b81c0902b5381c0922b6381c0932b7b81c0952b8b81c0972b9b81c0992bab81c09b2bbb81c09d2bc381c09f2bd381c0a22be381c0a52beb81c0a82bf381c0ab2bfb81c0af2c0381c0b32c0381c0b72c0b81c0bb2c0b81c0c02c1381c0c52c1381c0ca2c1381c0d12c1381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨8,16,192,224,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 27127 :=
  Segment.checked (readColumns 256 0x72b81c03e26f8f85d4e0700f89e2e0700fc9eee0701009f6e0701049fee070108a06e07010ca0ce070110a12e070114a18e070118a1ce070120a22e070128a26e07012ca28e070134a2ce07013ca2ee070144a30e070150a32e070158a32e070160a34e07016ca34e070178a32e070184a32e070190a30e07019ca2ee0701a8a2ce0701b4a28e0701c4a24e0701d8a1ee0701eca18e070200a14e070214a10e07022ca0ce070240a08e070258a04e07026ca02e0702849fee0702989fce0702ac9fae0702bc9f8e0702cc9f6e0702dc9f4e0702e89f0e0702f89eee0703049eae0703109e6e07031c9e2e0703289dee0703349dae0703409d4e0703509cce070375bad9300000000000005e28c5929a1692505b29016fa345c8e07022c9d0e0702249d8e0702209e0e07021c9e8e0702189eee0702149f6e0702149fce070214a04e070214a0ae070218a10e07021ca16e070220a1ae070228a20e07022ca26e070234a2ae07023ca30e070244a34e07024ca38e070254a3ce070260a40e070268a44e070274a46e070280a4b0281381c0a439340e06e07029ce510482381c0ab39441208e0702bce530482381c0b3394c1208e0702e0e55209045e2f0582bc9e4e0702f5a55178bc160af279381c0c3595c160af2793b5dae974b81c0cb69643e1ef373381c0d44963d065aed196b8065ce070368a5ce070354a5ce070344a5ce070338a5ce070328a5ce07031ca5ce070310a5ce070300a5ce0702f8a5ce0702eca5ae0702e0a5ae0702d4a58e0702cca58e0702c0a56e0702b8a54e0702b0a50e0702a8a4ee0702a4a4ce07029ca48e070294a46e070290a42e07028ca3ee070284a3ae070280a36e070280a32e07027ca2ce07027ca28e070278a22e070278a1ee070278a18e070278a12e070278a0ee070278a08e07027ca02e07027c9fce0702809f6e0702849f0e0702889eae07028c9e4e0702909dee0702989d6e07029c9d0e0702a49c8e0702ac9c0ae16d2c4596b610073381c0dd277b81c0d927b381c0d627db81c0d327fb81c0d1282381c0cf283b81c0cd285381c0cb286b81c0ca288381c0ca289381c0c928ab81c0ca28bb81c0ca28c381c0cb28d381c0cc28db81c0ce28e381c0d028eb81c0d228f381c0d528f381c0d828f381c0dc28eb80638e518d3b062ef418840040000000168ad15da9057e9f160a705869916225858a93162a4458a8f1622345848b16022857a8815d21c56c85159a1055e83172381c0de54a0cddce07035d448437ab81c0d44e214df4e0703452e87380381c0ce49224e0ae07032ca14e070320a1ce070314a26e070309248938c381c0be4ca41208648e381c0ba4e241208a4521d0c84690b81c0b54f20ce4ce0702b93e82395381c0b158a693482497b81c0b25926d3683499b81c0b359a14e70e0702cd668639e381c0872a0b81c0882a2b81c0882a4b81c0892a6b81c0892a8b81c0892aab81c08a2ac381c08a2ae381c08b2afb81c08c2b1381c08e2b2b81c08f2b3b81c0912b5381c0922b6381c0942b7b81c0952b8b81c0972b9b81c0992bab81c09b2bbb81c09d2bc381c0a02bd381c0a22be381c0a52beb81c0a82bf381c0ab2bfb81c0af2c0381c0b32c0b81c0b72c0b81c0bc2c1381c0c02c1381c0c52c1381c0cb2c1381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨0,8,224,256,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 26500 :=
  Segment.checked (readColumns 256 0x1c03c174b81c03d278b81c03d27bb81c03e27e381c03e280381c03f282381c040284381c041286381c042287b81c044288b81c04528a381c04728b381c04828c381c04a28d381c04c28e381c04e28f381c05028fb81c052290381c054290b81c057291381c059291b81c05c291b81c05f291b81c062291b81c065291b81c068291b81c06c290b81c07028f381c07428db81c07928c381c07d28ab81c082288b81c087287381c08c285b81c091284381c096282b81c09b281b81c0a0280b81c0a427fb81c0a927eb81c0ad27db81c0b127d381c0b527c381c0b927b381c0bd27a381c0c1279381c0c5278381c0c9276b81c0cd275b81c0d1273b81c0d72000000000000000005daa85929f1692645b29517024c5c8e0702409d2e07023c9dae0702389e2e0702349eae0702349f0e0702349f8e0702389fee070238a04e07023ca0ae070240a10e070248a16e07024ca1ae070254a20e07025ca24e070264a28e07026ca2ce070274a30e070280a34fd7eb81c0a338e3f9fce070298e3afe7f381c0a938f3fdfee0702b4e3eff7fb81c0b038fbfdfee0702d0e410080381c0b939040200f078381c0be490c422100803c1e0e07030d6450a853cddae070329246f973381c0d2392bdc64cf2193b9864ee070374a50e070364a52e070354a52e070344a54e070334a54e070328a54e07031ca56e070310a56e070304a56e0702f8a56e0702eca56e0702e0a56e0702d4a54e0702cca54e0702c0a52e0702b8a52e0702aca50e0702a4a4ee07029ca4ee070294a4ae07028ca48e070284a44e070280a42e070278a3ee070274a3ae070270a36e070270a30e07026ca2ce070268a26e070268a22e070268a1ce070264a18e070264a12e070264a0ce070264a08e070264a02e0702689fce0702689f6e07026c9f0e07026c9eae0702709e4e0702749dce0702789d6e07027c9cee0702809c6e0702849baa3168290590a6171b81c0de602a4ddee07036572af37b381c0d527e381c0d061ad8e02e07032592b2383381c0c964ac4e14e07032190b0387381c0c8642c0e22e07032592b138a381c0c964ac8e2ee07032994b338d381c0ca652d0e38e07032d96b638f381c0b7290381c0b9291381c0bc292381c0be292b81c0c0293b81c0c3294381c0c6294b81c0ca294b81c0cd294b81c0d1295381c0d4294b81c0d8294b81c0dd293b8864ae8190bc0636f91000000000000000000000075b81c0d8279381c0d527bb81c0d227db81c0cf280381c0cd282b81c0ca284b81c0c8286b81c0c6289381c0c328b381c0c128db81c0be28fb81c0bb292381c0b7294b81c0b4296b81c0af299381c0ab29bb81c0a629db81c0a02a0381c09c2a2381c0992a4b81c0962a6b81c0952a8b81c0932aab81c0932acb81c0922ae381c0932afb81c0942b1381c0952b2b81c0962b3b81c0972b5381c0982b6381c0992b7b81c09b2b8b81c09c2b9b81c09e2bab81c0a02bbb81c0a22bcb81c0a52bd381c0a72be381c0aa2beb81c0ad2bf381c0b02bfb81c0b32c0b81c0b72c0b81c0bb2c1381c0bf2c1b81c0c42c1b81c0ca2c2381c0d02c2381c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨8,16,224,256,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 26538 :=
  Segment.checked (readColumns 256 0x73381c03c26f8f05d6e0700f49e4e0700f49f0e0700f89fae0700f8a02e0700fca0ae070100a12e070104a18e070108a1ee07010ca24e070114a2ae070118a2ee070120a32e070128a36e070130a3ae070138a3ce070140a40e070148a42e070150a44e07015ca46e070164a48e070170a48e07017ca48e070184a4ae070190a4ae0701a0a48e0701aca44e0701bca40e0701d0a3ae0701e0a32e0701f4a2ce070204a24e070218a1ee07022ca18e070240a12e070254a0ce070268a06e07027ca02e07028c9fee0702a09fae0702b09f6e0702c49f4e0702d49f0e0702e49ece0702f49e8e0703049e4e0703149e0e0703249dae0703349d4e0703489cce07036080000000000000000017caa1662805a89b16da5c5c094173381c092275381c091277381c090279381c09027b381c09027cb81c09027e381c091280381c092281b81c093283381c094284b81c095285b81c097287381c099288381c09b289381c09d28a381c09f28b381c0a228c3f1f8e070290e34fd7eb81c0a738dbf5fae0702ace38fe7f381c0ae38ebf9fce0702c8e3cff7fb81c0b638f3fdfee0702e8e3cff7fbbddee0702fd23f0f87bfdfeef77b81c0c559042a14f475b81c0cc4913e5cae070350e46f61923c064ae3193381c0dc293b81c0d8293b81c0d4294381c0d0294b81c0cd294b81c0c9294b81c0c6295381c0c3295381c0c0295381c0bd295381c0ba295381c0b7295381c0b5294b81c0b2294b81c0b0294b81c0ad294381c0ab293b81c0a8293b81c0a6293381c0a4292b81c0a2291b81c0a0291381c09f290381c09d28f381c09c28e381c09b28d381c09b28c381c09a28ab81c099289b81c099288381c098287381c098285b81c098284b81c098283381c098281b81c098280381c09827eb81c09927d381c09927bb81c09a27a381c09a278b81c09b277381c09c275381c09d273381c09e271381c0a026da8459ca21632905cee0703757ea7378b81c0d85d2b0df0e07035170b237f381c0ce62ac8e06e07032190af383b81c0c763ab8e16e07031d8eae387b81c0c763ab8e26e07032190af38b381c0c8642bce32e07032190b038db81c0c964ac8e3ce07032994b3390381c0b5291381c0b7292381c0b9293381c0bc294381c0be294b81c0c1295381c0c4295b81c0c7296381c0ca296381c0ce296b81c0d2296b81c0d5296b81c0d9295b81c0de294b8c64cea1913c4638fc10000000000000000000071b81c0de276b81c0d8279381c0d427bb81c0d127e381c0cf280381c0cc282381c0ca284b81c0c8286b81c0c6288b81c0c328b381c0c128d381c0be28fb81c0bb291b81c0b8294381c0b4296b81c0b0298b81c0ac29b381c0a729db81c0a229fb81c09e2a2381c09a2a4381c0982a6b81c0962a8b81c0942aab81c0942ac381c0932ae381c0942afb81c0952b1381c0952b2381c0962b3b81c0972b5381c0992b6381c09a2b7381c09b2b8b81c09d2b9b81c09f2bab81c0a12bbb81c0a32bc381c0a52bd381c0a82be381c0aa2beb81c0ad2bf381c0b02bfb81c0b42c0381c0b72c0b81c0bb2c1381c0c02c1b81c0c52c1b81c0ca2c2381c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨0,8,192,224,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 28765 :=
  Segment.checked (readColumns 256 0x6f8dc5d2e0700dc9e0e0700e09ece0700e09f6e0700e49fee0700e8a06e0700eca0ce0700f0a12e0700f4a18e0700fca1ce070100a20e070108a24e070110a28e070118a2ae070120a2ee070128a30e070130a30e070138a32e070140a32e07014ca32e070158a32e070160a32e07016ca30e070178a30e070184a2ee070190a2ce0701a0a28e0701b0a24e0701c4a20e0701d8a1ce0701eca1ae070200a18e070214a16e07022ca14e070244a12e070258a10e070270a0ee070284a0ae070294a08e0702a8a04e0702b8a00e0702c89fee0702d49fae0702e09f6f47a3b5dae0702f11f2f2793b1d8e0702fd1eef178badd6e07030d1eaea75381c0c63793a5d2e070355aaca477b9dcee070361b0cf475395cae07036db6d54000000000005828057c95163a3c59c8b16a2205b48516fa0c5c6e0702049d0e0702009d8e0701fc9dee0701f89e6e0701f89eee0701f49f4e0701f49fce0701f4a02e0701f8a08e0701fca0ee070200a14e070208a18e07020ca1ee070214a22e070218a28e070220a2ce070228a30e070234a34e07023ca38e070248a3ce070254a40e070260a430080381c09b391c0602e070278e490281381c0a2392c0a04e070298e4b0281381c0aa393486431d8ec52290381b81c0af6934763b148a40e06e0702d164f158ac0e06e0702e524f158ac0e06f178b81c0bf59441208f279381c0c7494be1d0e070340e54f6195bc0656e5196381c0de296381c0d9296381c0d5296381c0d1296381c0ce296381c0ca296381c0c7296381c0c4295b81c0c1295b81c0bf295b81c0bc295381c0b9294b81c0b7294381c0b5293b81c0b3293381c0b1292b81c0af291b81c0ae291381c0ac290381c0ab28fb81c0a928eb81c0a828db81c0a728cb81c0a628bb81c0a528ab81c0a5289381c0a4288381c0a4286b81c0a4285b81c0a4284381c0a4282b81c0a4281b81c0a4280381c0a527eb81c0a527d381c0a627bb81c0a727a381c0a8278b81c0a9277381c0aa275b81c0ac273b81c0ad272381c0af2702c85b6b416a2e04001c8e0703789e0e0703609eee0703549f8e07034ca02e070344a0ce07033ca12e070338a1ae070334a20e070334a26e070334a2ce070334a30e070334a34e070338a38e07033ca3ce070340a3ee070348a40e07034ca42e070354a44e070360a44e070370a44e0191390642e918fbbc63af718c4004000170a715e2885809e16126858897162a5058c92163a3c5908d16422c5928916421c59085163a0c58c82162a005867f1601f857a7c15d1ec56c7a1581e85e0e070359527a37c381c0d2521ecdfee0703393e7b382b81c0ca4d9f0e16e07031d327c388381c0c34b9f4e2ae0703012c7d38d381c0bc4b1f4e3ee0702e1327d392381c0b34f2391c7d494b81c0ad522452287439f565ce0702b95c954aa251283419f1a64e0702b95c7c39bb81c0ae571ece78e0702b95c7c3a0381c0ae571f0e8ae0702bd5e7e3a4b81c07f2a6b81c0812a8b81c0822aab81c0832acb81c0842aeb81c0852b0381c0862b2381c0872b3b81c0892b5381c08a2b6b81c08c2b7b81c08e2b9381c08f2ba381c0912bb381c0932bc381c0952bdb81c0972be381c0992bf381c09c2c0381c09e2c1381c0a12c1b81c0a42c2381c0a72c2b81c0ab2c3381c0ae2c3b81c0b22c4381c0b62c4381c0bb2c4b81c0c02c4b81c0c52c4b81c0ca2c5381c0d12c5381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)

def b35 : Box := ⟨0,8,192,224,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b35c0 : Segment b35 0 256 28091 :=
  Segment.checked (readColumns 256 0x1be33174b81c033278381c03427b381c03527d381c03527fb81c036281381c037283381c038284b81c03a285b81c03b287381c03d288381c03e288b81c040289b81c04228a381c04428ab81c04628b381c04828bb81c04a28bb81c04d28bb81c04f28bb81c05228bb81c05528bb81c05828b381c05b28ab81c05e28ab81c06128a381c065289381c069288b81c06e288381c072287b81c078287381c07d286b81c082286381c088286381c08e285b81c094285381c099284381c09e283b81c0a3282b81c0a7282381c0ab281381c0af280381c0b327fbddeeef77b81c0b647ebd5eaee77381c0ba47dbd1e8ed76b81c0bd47cbb1d8e070304deeeb75b81c0c437a3a9d4e070355aac94783a1d0e07035daecd475b95cae070369b4d440000000000005d2505868e1652285a28616ba105b8811702005cae0701f89d2e0701f49dae0701f09e2e0701f09e8e0701f09f0e0701ec9f6e0701f09fce0701f0a02e0701f4a08e0701f8a0ee070200a14e070204a18e07020ca1ee070214a22e07021ca28e070224a2ce07022ca30e070238a32e070240a36e07024ca3ae070258a3cff7fb81c09938fbfdfee070274e410080381c0a139040200e070294e430080381c0a9390c7239188c442210080381c0ae690c6231108840200e0702cd643108840200e0702e12451188c0602f078381c0bf591c3a1cf977381c0c64923f1d0e07033ce4af91933cc64ce9193b8464ee070370a4ee07035ca4ee070350a4ee070340a4ee070334a4ee070328a4ee07031ca4ee070314a4ee070308a4ce0702fca4ce0702f4a4ae0702eca48e0702e4a46e0702dca42e0702d4a40e0702cca3ee0702c8a3ae0702c0a38e0702bca34e0702b8a30e0702b0a2ee0702aca2ae0702a8a26e0702a8a20e0702a4a1ce0702a4a16e0702a4a12e0702a4a0ce0702a4a06e0702a4a02e0702a49fce0702a89f6e0702a89f0e0702ac9eae0702b09e4e0702b49dee0702b89d8e0702bc9d2e0702c49cce0702cc9c4e0702d49bcb816caec5a2c11000072381c0de278381c0d827c381c0d527eb81c0d3281381c0d1283b81c0d0285b81c0cf287381c0ce289381c0ce28ab81c0ce28c381c0ce28d381c0cf28e381c0cf28f381c0d0290381c0d1291381c0d3291b81c0d4292381c0d6292b81c0d9292b81c0dc29338064ae4192ba4646ef190bd463afe10005b29c574a215e27857e9a16025c58495161a48586901622345888b162a2458a8816221858884161a0c5828116020057c7f15d9f85707c15a9ec5647b1561ec5e2e070359487b37cb81c0d14f1f4e00e070335307e383381c0c949a00e18e0703191c82388b81c0c228bb81c0bf28e381c0bc290b81c0b8293381c0b5295b81c0b1297b81c0ad29a381c0a84aa18e72e07027d38994ca592c904820da7ce0702c5629a4d209284e0702c9649b4da0d28ee0702c964843a5b81c0862a8381c0872aa381c0882ac381c0882ae381c0882b0381c0892b1b81c0892b3b81c08a2b5381c08b2b6b81c08d2b8381c08e2b9381c0902bab81c0912bbb81c0932bd381c0952be381c0962bf381c0982c0381c09a2c1381c09d2c1b81c09f2c2b81c0a12c3b81c0a42c4381c0a72c4b81c0ab2c5381c0af2c5b81c0b32c6381c0b72c6381c0bb2c6b81c0c02c6b81c0c52c6b81c0ca2c6b81c0d12c6b81c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b35_ok : Covered b35 := finish b35c0 (by decide)

def b36 : Box := ⟨8,16,192,224,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b36c0 : Segment b36 0 256 28706 :=
  Segment.checked (readColumns 256 0x1cae0700d89be36175381c037278b81c03727bb81c03827db81c039280381c03a281b81c03b283b81c03c285381c03d286381c03f287b81c040288b81c042289b81c04328ab81c04528b381c04728bb81c04928c381c04b28cb81c04e28d381c05028d381c05328d381c05528d381c05828d381c05b28d381c05e28cb81c06128c381c06428bb81c06828ab81c06c289b81c070288b81c075287b81c07a286b81c07f286381c084285b81c08a285381c08f284b81c095284381c09a283b81c09f282b81c0a4282381c0a8281381c0ad280381c0b127f381c0b427ebe5f2f57abb9dce0702e15f6f77bbd1e8ed76b81c0bb57cbc9e4ec76381c0bf47bbc5e2eb75b81c0c347a3a9d4e070318de4e974b81c0ca37739dcee07033cdd0e472381c0d630000000000005a28058296164a405a08c16b2245b8871702145cae07020c9d2e0702089dae0702049e2e0702009eae0702009f0e0702009f8e0702009fee070200a04e070204a0ae070208a10e070210a16e070214a1ae07021ca20e070220a24e070228a2ae070230a2ee07023ca32e070244a36e070250a3ae070258a3ee070264a410080381c09d39140602e070280e470180b81c0a439240a04e0702a0e490281381c0ac39240a04e0702c0e4b1c8e44e270281381c0b5592c4e270281381c0bb493452290381bc5e2e07030564f0381bc5e2e874381c0c85943ddcee070348e52f51953b8654e3195b81c0dc295b81c0d8295b81c0d4295b81c0d0295b81c0cd295b81c0c9295b81c0c6295b81c0c3295b81c0c0295381c0be295381c0bb294b81c0b8294b81c0b6294381c0b4293b81c0b2293381c0b0292381c0ae291b81c0ac291381c0ab290381c0a928f381c0a828eb81c0a728db81c0a528cb81c0a428bb81c0a428a381c0a3289381c0a3288381c0a2286b81c0a2285381c0a2284381c0a2282b81c0a2281381c0a3280381c0a327eb81c0a327d381c0a427bb81c0a527a381c0a6278b81c0a7277381c0a8275b81c0a9273b81c0ab272381c0ad2702bc5b6b216a2d458cbc10074381c0dc279381c0d727cb81c0d427f381c0d2281b81c0d0283b81c0ce285b81c0cd287b81c0cc289381c0cb28ab81c0cb28c381c0cb28d381c0cb28e381c0cc28f381c0cd290381c0ce291381c0cf291b81c0d1292381c0d3292b81c0d6293381c0d9293381c0dd29338064ae51923a8646f11903e063302100005aa9c574a115ea70580991612585869316224058a8e16323058c8a16322058c86162a1058883161a045828015f1f85767d15c1f056a7b172b81c0dd571ecde4e0703554e7b37cb81c0d1511f0e00e0703353a7c382b81c0c94c9f4e16e0703192e7e388381c0c34a9f8e2ae0702fd287f38d381c0bc4a1fce3ee0702e12e7e392381c0b34e2351a7e494b81c0ae512412087439f965ae0702bd5e964b1f5264e0702b95c7c39bb81c0ae571f0e76e0702b95c7c3a0381c0af579f4e8ae0702bd5e7e3a4b81c0802a6b81c0812a8b81c0822aab81c0832acb81c0842aeb81c0852b0381c0862b2381c0872b3b81c0892b5381c08b2b6381c08c2b7b81c08e2b9381c0902ba381c0922bb381c0932bc381c0952bdb81c0982be381c09a2bf381c09c2c0381c09f2c1381c0a12c1b81c0a42c2381c0a72c3381c0ab2c3b81c0ae2c3b81c0b22c4381c0b72c4b81c0bb2c4b81c0c02c5381c0c52c5381c0cb2c5381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b36_ok : Covered b36 := finish b36c0 (by decide)

def b37 : Box := ⟨8,16,192,224,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b37c0 : Segment b37 0 256 28007 :=
  Segment.checked (readColumns 256 0x72b81c03226f8cc5d4e0700cc9e2e0700d09eee0700d09f6e0700d49fee0700d8a06e0700dca0ce0700e0a12e0700e4a18e0700eca1ce0700f0a20e0700f8a24e070100a28e070104a2ae07010ca2ce070118a2ee070120a30e070128a30e070130a30e07013ca30e070148a30e070150a30e07015ca2ee070168a2ce070174a2ce070180a2ae070190a26e0701a4a24e0701b4a20e0701c8a1ee0701dca1ce0701f0a1ae070204a18e07021ca18e070234a16e070248a12e070260a10e070274a0ee070284a0ae070298a06e0702a8a04e0702b8a00e0702c89fce0702d49f8f57abb9dce0702e51f4f379bb5dae0702f51f0ec76381c0c137b3add6e070310de6e974b81c0c9377b9dcee070338dd2e472381c0d630000000000005628857895162a3c59a8b169a205b28516f20c5c4e0702089cee0702009d6e0701fc9dce0701fc9e4e0701f89ece0701f89f2e0701f89fae0701fca00e070200a06e070204a0ae070208a10e07020ca16e070214a1ae07021ca20e070224a24e07022ca28e070234a2ce07023ca30e070248a34e070254a36e070260a3afe7f381c09b38f3fdfee07027ce3eff7fb81c0a238fbfdfee070298e3eff7fb81c0ab38fbfdfee0702bce41188c442210080381c0b4590442210080381c0ba490c422100803c1e0e0703016450d86be5dae070321246fb73b81c0d23923e064af1192b9864ce0193381c0da293381c0d6293381c0d3293381c0cf293381c0cc293381c0c9293381c0c6293381c0c3293381c0c1292b81c0be292b81c0bc292381c0b9291b81c0b7291381c0b5290b81c0b4290381c0b228f381c0b028eb81c0af28db81c0ad28d381c0ac28c381c0ab28b381c0aa28a381c0a9289381c0a8288381c0a8286b81c0a7285b81c0a7284381c0a7283381c0a7281b81c0a7280381c0a827f381c0a827db81c0a927c381c0a927ab81c0aa279381c0ab277b81c0ac276381c0ad274b81c0af273381c0b1271381c0b326f2d45b2b8168af840001d0e0703709e4e07035c9f2e0703509fee070348a08e070340a12e07033ca1ae070338a20e070334a28e070334a2ee070334a34e070334a38e070334a3ce070338a42e070338a46e070340a48e070344a4ce070348a4ee070350a50e07035ca52e070368a52e070374a52e1194b94650ea193bc064af718fbfc400166a615ba845749c15ea6457c9615fa4c58291160a385848c1612285848816121c5828516020c57e8215f2045787f15c9f856c7d1599f05607b172b81c0dd549ecde4e070355447c37d381c0d04e1f8e02e0703312c7f383b81c0c948208e18e070314a22e070308a2ee0702fca38e0702eca42e0702e0a4ce0702d4a54e0702c4a5ee0702b4a68e0702a1248739cb81c0a14c210e7ce0702c9649b4da0d284e0702c9649b4da1128ee0702cd66863a5b81c0872a8381c0882aa381c0882ac381c0882ae381c0892b0381c0892b1b81c0892b3b81c08a2b5381c08c2b6b81c08d2b8381c08f2b9381c0902bab81c0922bbb81c0932bd381c0952be381c0972bf381c0992c0381c09b2c1381c09d2c2381c09f2c2b81c0a22c3b81c0a52c4381c0a82c4b81c0ab2c5381c0af2c5b81c0b32c6381c0b72c6381c0bb2c6b81c0c02c6b81c0c52c6b81c0cb2c7381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b37_ok : Covered b37 := finish b37c0 (by decide)

def b38 : Box := ⟨0,8,224,256,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b38c0 : Segment b38 0 256 27392 :=
  Segment.checked (readColumns 256 0x6f8d45d2e0700d49e2e0700d89eee0700d89f8e0700dca02e0700e0a0ae0700e0a10e0700e4a18e0700eca1ee0700f0a24e0700f4a2ae0700fca2ee070100a32e070108a36e070110a3ae070118a3ee070120a40e070128a42e070130a44e07013ca46e070144a48e070150a4ae07015ca4ae070164a4ae070170a4ae07017ca4ae07018ca46e07019ca42e0701aca3ce0701bca36e0701d0a30e0701e0a2ae0701f4a26e070208a20e07021ca1ce070230a18e070244a14e070258a10e07026ca0ce07027ca0ae070290a06e0702a0a02e0702b49fce0702c49f8e0702d49f2e0702e89eee0702f89e8e0703089e2e07031c9dcea7539dcee0703311d2e472381c0d33000000000000000059a945849a165a505a49116c2385ba8b171381c08a273381c088275b81c087277b81c087279381c08727b381c08727cb81c08827e381c08927fb81c08a281381c08b282b81c08d284381c08e285b81c090286b81c092287b81c094288b81c097289b81c09928abe9f4e070270e2cfb7db81c09f38c3f1f8e070288e32fc7e381c0a538cbf1f8e0702a4e34fd7eb81c0ad38d3f5fae0702c4e35168b44a250b85bf5fae0702d9a35128942e16fd7eb81c0bb58dc3218fd7ebb9dce07030563b0c863eddae07032123efd73b81c0d0390be4646f31923a4648e0192b81c0db293381c0d7293381c0d4293b81c0d0293b81c0cd293b81c0ca293b81c0c7294381c0c4294381c0c1293b81c0be293b81c0bb293b81c0b9293b81c0b6293381c0b4293381c0b1292b81c0af292381c0ad292381c0ab291b81c0a9290b81c0a7290381c0a528f381c0a428eb81c0a228db81c0a128cb81c0a028bb81c0a028a381c09f289381c09e288381c09e286b81c09d285b81c09d284381c09d283381c09d281b81c09d280381c09d27eb81c09d27d381c09e27c381c09e27ab81c09f278b81c09f277381c0a0275b81c0a1273b81c0a2272381c0a326fa905b2a6167a9c58ea9172381c0de5eab8de2e0703609f2e0703509fee070340a08e07032ca12e0702fca1ae0702e8a22e0702e0a2ae0702dca30e0702dca36e0702e0a3ce0702e0a42e0702e8a46e0702eca4ce0702f0a50e0702f8a52e070300a56e070308a58e070314a5ce070320a5ee070330a5ee07033ca60e070348a60e070358a60e070368a60e070378a5ee3196ba0654ef193bd8642ff100000000000000000000077b81c0db6db65b2d647b381c0d227e381c0ce281381c0cb283b81c0c8285b81c0c5288381c0c228ab81c0bf28d381c0bd28f381c0ba291b81c0b8294381c0b5296b81c0b2298b81c0ae29b381c0aa29db81c0a52a0381c0a02a2381c09a2a4b81c0962a6b81c0932a8b81c0912aab81c0902acb81c08f2aeb81c08f2b0b81c08f2b2381c0902b3b81c0912b5381c0922b6b81c0942b7b81c0952b9381c0962ba381c0982bb381c0992bcb81c09b2bdb81c09d2beb81c09f2bf381c0a12c0381c0a42c1381c0a62c1b81c0a92c2b81c0ac2c3381c0af2c3b81c0b32c4381c0b62c4b81c0ba2c5381c0bf2c5381c0c42c5b81c0c92c5b81c0d02c5b81c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b38_ok : Covered b38 := finish b38c0 (by decide)

def b39 : Box := ⟨0,8,224,256,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b39c0 : Segment b39 0 256 26927 :=
  Segment.checked (readColumns 256 0x1be31174b81c031278b81c03227bb81c03227e381c033280381c034282b81c035284381c036286381c037287b81c038288b81c03a28a381c03b28b381c03d28c381c03e28d381c04028e381c04228eb81c04428f381c04728fb81c049290381c04b290b81c04e290b81c050291381c053291381c056291381c059290b81c05c290b81c06028fb81c06428eb81c06828d381c06c28c381c07128b381c07528a381c07a289381c07f288381c084287381c089286b81c08e285b81c093284b81c098284381c09d283381c0a2282381c0a6281381c0ab280381c0af27eb81c0b327dbddeef47a3b5dae0702e15f0e0702f09eae0703049e4ed76ba5d2e0703191dee773b81c0cb375395cae07034cc000000000000000162a316026059092167a385aa8c16da245c088172381c086274b81c085276381c085278381c08527a381c08527bb81c08627d381c08727eb81c088280381c089281b81c08b283381c08c284381c08e285381c090286381c092287381c095288381c097288be1f0e070268e26f97cb81c09d38a3e9f4e070280e28fa7d381c0a438a381c0a828a381c0ac289b81c0b02893e5f2e0702d4e210a8541208f87c381c0ba587c15e4e070300e270776381c0c738c40dd0e070340e36fd18ebd863ced18fb90640e070378a40e070368a42e07035ca42e07034ca44e070340a44e070334a44e070328a46e07031ca46e070310a46e070308a46e0702fca44e0702f0a44e0702e8a44e0702e0a42e0702d4a40e0702cca40e0702c4a3ee0702bca3ce0702b4a3ae0702aca38e0702a4a34e0702a0a32e07029ca2ee070298a28e070294a24e070290a20e07028ca1ce07028ca16e07028ca12e070288a0ee070288a08e070288a04e0702889fee0702889f8e0702889f2e0702889eee07028c9e8e07028c9e2e0702909dce0702949d6e0702989cee07029c9c8e0702a09c0aa16daac5a6ad1642c057eb4172381c0de278b81c0d827cb81c0d4280381c0d1282b81c0cd285381c0ca287b81c0c6289b81c0c328bb81c0c028d381c0be28eb81c0bd290381c0bd291b81c0be292b81c0be294381c0bf295381c0c1296381c0c2296b81c0c4297b81c0c7298381c0ca298b81c0cd299381c0d0299381c0d4299b81c0d7299b81c0db299b80664e41983a865af01953d8648ff18c438400000000000000000001e0e0703589eee0703449fce07035daed269341a0cd581b81c0ca284381c0c7286b81c0c4289381c0c128bb81c0be28db81c0bc290381c0b9292b81c0b7295381c0b5297b81c0b2299b81c0b029c381c0ad29eb81c0aa2a1381c0a72a3b81c0a32a5b81c0a02a8381c09c2aa381c0992ac381c0972ae381c0952b0381c0942b2381c0932b3b81c0942b5381c0942b6b81c0952b8381c0962b9b81c0972bab81c0982bc381c0992bd381c09b2be381c09c2bf381c09e2c0381c0a02c1381c0a22c2381c0a42c2b81c0a72c3b81c0a92c4381c0ac2c5381c0af2c5b81c0b32c6381c0b62c6b81c0bb2c6b81c0bf2c7381c0c42c7b81c0c92c7b81c0d02c7b81c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b39_ok : Covered b39 := finish b39c0 (by decide)

def b40 : Box := ⟨8,16,224,256,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b40c0 : Segment b40 0 256 27409 :=
  Segment.checked (readColumns 256 0x1cce0700d49be35175b81c035279381c03527c381c03627eb81c037280b81c037282b81c038284b81c039286381c03a288381c03c289381c03d28ab81c03f28c381c04028d381c04228e381c04428f381c04628fb81c048290b81c04a291381c04c291b81c04f292381c051292b81c054293381c056293381c059293b81c05c293b81c05f293381c063292b81c067291381c06b290381c06f28eb81c07328cb81c07828b381c07c289b81c081288b81c086287381c08b286381c090285381c095284381c09a283381c09f282381c0a3281381c0a8280381c0ac27f381c0b127e381c0b527cb81c0b927b381c0be27a3c5e2ef77ba9d4e07030d5e2ec763a1d0e0703211dae974b99cce0703351cee0703548000000000000000016ca616226c59896169a485b29016fa345c6e0702309d0e07022c9d8e0702289e0e0702289e6e0702289eee07022c9f4e07022c9fae070230a00e070238a06e07023ca0ce070240a12e070248a16e070250a1ae070258a1ee070260a22e07026ca26f97cb81c09e38abe9f4e070280e2cfb7db81c0a438bbedf6e07029ce30fc7e381c0ab38c3f1f8e0702b8e30fc7e381c0b338c3f1f8e0702dce311188c2a14fc7e381c0bd58d42e16fd7ebb9dce07030d638fc76381c0ca38f3f1cce07034ce40f8190bc4644e6191b80648e070368a48e070358a4ae07034ca4ae07033ca4ce070330a4ce070324a4ce070318a4ce07030ca4ce070300a4ce0702f4a4ce0702eca4ce0702e0a4ce0702d4a4ae0702cca4ae0702c4a48e0702b8a46e0702b0a46e0702a8a44e0702a0a42e070298a3ee070290a3ce070288a38e070284a34e070280a30e07027ca2ce070278a28e070278a22e070274a1ee070274a1ae070270a14e070270a10e070270a0ae070270a04e070270a00e0702709fae0702709f4e0702709eee0702749e8e0702749e2e0702789dce0702789d4e07027c9cee0702809c6e0702849bca316ba9059aa5162a9c5d0e07037178ac379b81c0d727d381c0d3280b81c0ce283381c0c9285b81c0bb287b81c0b7289b81c0b628bb81c0b528d381c0b528eb81c0b5290381c0b6291b81c0b7292b81c0b9294381c0ba295381c0bc296381c0be296b81c0c0297b81c0c3298381c0c6298b81c0c9299381c0cc299b81c0d0299b81c0d329a381c0d7299b81c0db299b80662e4197ba8658f01943dc645011000000000000000000072b81c0dd278381c0db6db61b0d547bb81c0d127eb81c0ce281381c0cb283b81c0c8285b81c0c5288381c0c228ab81c0bf28cb81c0bc28f381c0ba291b81c0b8293b81c0b5296381c0b2298b81c0af29b381c0ab29d381c0a729fb81c0a22a2381c09d2a4381c0982a6b81c0952a8b81c0922aab81c0912acb81c0902aeb81c08f2b0b81c0902b2381c0912b3b81c0922b5381c0932b6381c0942b7b81c0962b9381c0972ba381c0982bb381c09a2bc381c09c2bdb81c09e2be381c0a02bf381c0a22c0381c0a42c1381c0a72c1b81c0a92c2b81c0ac2c3381c0b02c3b81c0b32c4381c0b72c4b81c0bb2c5381c0c02c5381c0c52c5b81c0ca2c5b81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b40_ok : Covered b40 := finish b40c0 (by decide)

def b41 : Box := ⟨8,16,224,256,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b41c0 : Segment b41 0 256 26937 :=
  Segment.checked (readColumns 256 0x73381c03126f8c45d6e0700c49e4e0700c89f0e0700c89fae0700cca02e0700d0a0ae0700d4a12e0700d8a18e0700dca1ee0700e0a24e0700e4a2ae0700eca2ee0700f4a32e0700f8a36e070100a38e070108a3ce070110a3ee070118a40e070124a42e07012ca44e070138a44e070140a46e07014ca46e070158a46e070164a46e070170a44e070180a40e070190a3ce0701a0a36e0701b0a32e0701c0a2ee0701d4a28e0701e8a24e0701fca20e070210a1ce070224a1ae070238a16e07024ca12e070260a10e070274a0ce070284a08e070298a04e0702a89fee0702bc9fae0702cc9f4e0702e09f0f57abc9e4ec76381c0bc57abbddeea75381c0c14793b5dae974b81c0c647739dcee070330dd0e472381c0d53000000000000000005a28c584991652505a29016ba345ba8b1702285cce0702249d4e0702209dce0702209e2e0702209eae0702249f0e0702249f6e0702289fce070230a02e070234a08e070238a0ce070240a12e070248a16e070250a1ae07025ca1ce070264a20f87c381c09c388be1f0e07027ce24f97cb81c0a2389be5f2e070298e26f97cb81c0a9389b81c0ad289381c0b22883e1f0e0702d8e1d088440a04f77bb81c0bc578b81c0c228941dd6e070324e2d0273b81c0d238d3f0638f418ebac63ae218f381c0dd28fb81c0d9290381c0d6290381c0d2290b81c0cf290b81c0cc290b81c0c9290b81c0c6291381c0c3291381c0c1290b81c0be290b81c0bc290b81c0b9290b81c0b7290381c0b428fb81c0b228fb81c0b028f381c0ae28eb81c0ac28e381c0aa28db81c0a828d381c0a728c381c0a528b381c0a428a381c0a4289381c0a3287b81c0a2286b81c0a2285b81c0a1284381c0a1283381c0a1281b81c0a1280b81c0a027f381c0a127e381c0a127cb81c0a127b381c0a1279b81c0a2278381c0a3276b81c0a3275381c0a4273b81c0a5271b81c0a626faa05b2a9168aac58eae15eac85d0e0703709e8e07035c9f6e07034ca04e070340a0ee070330a18e070320a20e070310a28e070300a30e0702f4a38e0702f0a3ee0702eca44e0702eca4ae0702f0a4ee0702f0a54e0702f4a58e0702fca5ce070300a60e070308a62e070314a66e070320a68e07032ca6ae070338a6ae070344a6ce070354a6ce070360a6ce070370a6ae119a398664eb197bc4658f819340463112100000000000000000072b81c0dd278b81c0d527c381c0d86c351a8d047f381c0cd281b81c0ca284381c0c7286b81c0c4289381c0c128b381c0be28db81c0bb290381c0b9292b81c0b7294b81c0b5297381c0b2299b81c0b029c381c0ad29eb81c0aa2a1381c0a72a3381c0a42a5b81c0a12a8381c09d2aa381c09a2ac381c0982ae381c0962b0381c0952b2381c0942b3b81c0942b5381c0952b6b81c0962b8381c0972b9381c0982bab81c0992bbb81c09a2bd381c09b2be381c09d2bf381c09f2c0381c0a02c1381c0a32c2381c0a52c2b81c0a72c3b81c0aa2c4381c0ad2c4b81c0b02c5b81c0b32c6381c0b72c6b81c0bb2c6b81c0c02c7381c0c52c7b81c0ca2c7b81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b41_ok : Covered b41 := finish b41c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨0,16,0,256,32768,81920⟩ := (cutB 128 (cutB 64 (cutF 57344 (cutB 32 (cutF 45056 b0_ok b1_ok) (cutF 45056 b2_ok b3_ok)) (cutF 69632 (cutB 32 b4_ok b5_ok) (cutB 32 b6_ok b7_ok))) (cutF 57344 (cutB 96 (cutF 45056 b8_ok b9_ok) (cutF 45056 b10_ok b11_ok)) (cutF 69632 (cutB 96 b12_ok b13_ok) (cutB 96 b14_ok b15_ok)))) (cutB 192 (cutF 57344 (cutB 160 (cutF 45056 b16_ok b17_ok) (cutF 45056 b18_ok b19_ok)) (cutF 69632 (cutB 160 b20_ok b21_ok) (cutB 160 b22_ok (cutA 8 b23_ok b24_ok)))) (cutF 57344 (cutB 224 (cutF 45056 b25_ok b26_ok) (cutF 45056 b27_ok (cutA 8 b28_ok b29_ok))) (cutF 69632 (cutB 224 (cutA 8 b30_ok b31_ok) (cutA 8 b32_ok b33_ok)) (cutB 224 (cutA 8 (cutF 75776 b34_ok b35_ok) (cutF 75776 b36_ok b37_ok)) (cutA 8 (cutF 75776 b38_ok b39_ok) (cutF 75776 b40_ok b41_ok)))))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
