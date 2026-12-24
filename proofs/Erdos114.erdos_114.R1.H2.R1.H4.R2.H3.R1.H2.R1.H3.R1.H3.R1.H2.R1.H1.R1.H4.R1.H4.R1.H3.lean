import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
def b0 : Box := ⟨240,256,256,288,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 27147 :=
  Segment.checked (readColumns 256 0x1e8e0703309e8e0703309e8e0703309e6e0703349e6e0703349e4e0703389e2e0703389e2e0703389e0e07033c9e0e07033c9e0e0703409e2e0703409e4e0703409e6e0703409e6e0703409e8e0703409e8e070341528d379b81c0d158a1cde4e0703496c82378b81c0d35d9f8ddee0703557e7b376b81c0d861a753a8a451dd5d4e0703698c75372b81c0de64a793c724651c059c6e16a9b05c4e0701a89cee0701a49d6e0701a09dee07019c9e6e0701989ece0701949f2e0701949fae070190a00e070190a06e070190a0ce070190a12e070190a1ae070190a20e070194a26e070194a2ce070198a32e07019ca38e0701a0a3ee0701a4a44e0701a8a48e0701b0a4ee0701b4a54e0701bca5ae0701c4a5ee0701cca62e0701d4a68e0701e0a6ce0701e8a70e0701f4a74e070200a78e07020ca7ce070218a80e070224a84e070230a88e07023ca8ce07024ca90e07025ca95158ab81c09b3a5c562ae07027ce99168b381c0a33a645a2ce0702a0e99168b381c0ad3a645a2ce0702cce99168b3edf6e0702e1299168b3edf6e0702f92993198c5a2cfb7dbb5dae070315a972190bddd6e07033129722913e5cae070359294fb1a53e8692f51a439c68ce070374a8ae070360a88e070354a86e070344a84e070338a80e07032ca7ee070324a7ce07031ca78e070310a76e070308a72e070304a70e0702fca6ce0702f8a68e0702f0a66e0702eca62e0702e8a5ee0702e4a5ae0702e0a56e0702dca52e0702dca4ee0702d8a4ae0702d8a46e0702d8a40e0702d8a3ae0702dca34e0702dca2ee0702e0a28e0702e4a22e0702e8a1ce0702f0a16e0702f8a0ee0702fca08e070304a02e0703109fce0703189f6e0703249f0e0703309eae07033c9e2e0703489dce0703589d6e0703689cee070378800000000000000000001bad7172381c0cf274b81c0ca276b81c0c6278381c0c2279b81c0be27b381c0bb27c381c0b727d381c0b427e381c0b027f381c0ad27fb81c0aa27fb81c0a7280381c0a4280381c0a2280381c09f280381c09d280381c09b280381c09927fb81c09727f381c09527eb81c09327e381c09127db81c09027d381c08e27c381c08c27bb81c08a27ab81c089279b81c087278381c086277381c084275b81c083273b81c082271b81c08026e1fc59a7e1639f05887b172b81c0dd62a81407a478381c0d863a85427a47bb81c0d164a85427947f381c0c6632b15892491e1608e0703198cac561e1214e0703198cac561dd21ee0702b1587738ab81c0ac561dce34e0702b1587738f381c0ac561dce46e0702b15878393b81c079296381c07a298381c07b29a381c07d29bb81c07e29db81c08029f381c0822a0b81c0842a2381c0862a3381c0882a4b81c08a2a5b81c08c2a7381c08e2a8381c0902a9381c0922aa381c0952ab381c0982abb81c09a2acb81c09d2ad381c0a02adb81c0a32ae381c0a62aeb81c0a92af381c0ac2afb81c0af2afb81c0b22afb81c0b52b0381c0b92b0381c0bc2b0381c0bf2b0381c0c32afb81c0c62afb81c0ca2af381c0cd2af381c0d12aeb81c0d52ae381c0da2adb846b2ee1ac3cc6ad2592bd1c0de3aa3d5cae07035cea4f774b81c0d23a85168b3a9d4964afa77381c0ce6a6bf1e4e07032ce952492446230783bf9ece070325a8f249244a250984c05f2e07031da89249245229057d381c0c65a04964b178bc29f6e0703156772592c6a35107db81c0c459a4964b177db81c0c447d381c0c427d381c0c427cb81c0c527c381c0c627bb81c0c727b381c0c827ab81c0ca27a381c0cb27a381c0cc27a381c0cd27a381c0cd27a381c0cc27a381c0cc27ab81c0cc27a381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨240,256,288,320,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27184 :=
  Segment.checked (readColumns 256 0x1eee0703249eae07032c9e8e0703309e8e0703349e6e0703389e6e0703389e4e07033c9e2e07033c9e2e0703409e0e0703409dee0703449dce0703449dce0703489dae07034c9d8e07034c9d6e0703509d4e0703549d4e0703589d4e07035c9d4e0703609d2e0703649d0e070369589e4f2411cce0703716889371b81c0de5da10d827f1641f059c7916c1dc5c075173381c073275381c071276b81c070278381c06f27a381c06e27bb81c06d27d381c06c27eb81c06c280381c06b281b81c06b283381c06b284b81c06b286381c06b287b81c06c289381c06c28ab81c06d28c381c06e28db81c06f28f381c070290b81c071292381c073293b81c074295381c077296381c079297381c07b298b81c07e299b81c08029ab81c08329bb81c08629d381c08929e381c08c29f381c08f2a0381c0922a1b81c0952a2b81c0992a3c4e26e070274e91148a381c0a13a54562ae070294e97158ab81c0a93a5c562ae0702b8e99168b381c0b33a6c5a2cfb7db81c0b84a6c5a2cfb7db81c0be4a6c5a2cfb7dbb5dae07031169d22913d9d6e07033129d22913ddcae07035529cf91a6be4698f31a6390696e070370a94e07035ca92e070348a90e07033ca8ee07032ca8ce070320a8ae070314a88e07030ca86e070300a82e0702f8a80e0702f0a7ee0702e8a7ae0702e0a78e0702d8a74e0702d0a72e0702cca6ee0702c4a6ce0702c0a68e0702bca64e0702b8a60e0702b4a5ce0702b0a58e0702aca52e0702a8a4ee0702a8a48e0702a8a42e0702a8a3ce0702aca36e0702aca30e0702b0a2ce0702b0a26e0702b4a20e0702b8a1ae0702bca14e0702c0a0ee0702c8a06e0702cca00e0702d49fae0702dc9f4e0702e49eee0702ec9e8e0702f49e2e0703009dce0703089d6e0703149d0e07031c9c8e0703289bccc16eb444000000000000000000000001c0c7172b81c0c0274381c0bb275b81c0b7276b81c0b4277381c0b0278381c0ad278381c0aa278b81c0a8279381c0a5279381c0a3279381c0a0278b81c09e278b81c09c278381c09a277b81c098277381c096276381c094275b81c092274381c090273381c08e271b81c08c26f22c5a48916421c586851602105cae0703758083377b81c0d961a8d468247b381c0d462a8d468047e381c0d46a3399ccb65b2190c562b0984bc5e2c160984c231187fc81381c0c8642bd5e7e484381c0c8642bd5e7d486b81c0ae571f0e24e0702b95c7c38bb81c0ae571ece38e0702b95c7b390b81c0ae571ece4ae0702b95c7c394b81c07d297381c07e299381c07f29b381c08029cb81c08229eb81c0832a0381c0842a2381c0862a3b81c0872a5381c0882a6b81c08a2a8381c08b2a9381c08d2aa381c0902ab381c0922ac381c0942ad381c0972adb81c09a2aeb81c09c2af381c09f2afb81c0a22b0381c0a52b0b81c0a82b1381c0ab2b1b81c0ae2b2381c0b12b2381c0b52b2381c0b82b2b81c0bb2b2b81c0bf2b2b81c0c32b2b81c0c62b2b81c0ca2b2381c0ce2b2381c0d32b1b81c0d72b1381c0de2b0bb06c0f01afc9e4eef70378ebaf073b81c0d53ae47a3cff7fbddeeef77b81c0cf6ad4763afe7f381c0cb4ac47238fe7f381c0c74ab46e36fd7eb81c0c44aa46a34e070304ea3188c381c0be3a745e2ee0702f0e97158ab81c0bb3a445228e0702e4e891289381c0b83a044220e0702dce770d86b81c0b739ac2a14e0702d8e5b0683381c0b638fb81c0b6289381c0b7286b81c0b8284b81c0b9283381c0bb281b81c0bd280b81c0bf27f381c0c127e381c0c427cb81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨240,256,256,288,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28238 :=
  Segment.checked (readColumns 256 0x204e0702f8a02e0702fca02e0702fca00e0703009fee0703049fae0703049f8e0703089f6e07030c9f4e0703109f4e0703109f2e0703149f2e0703189f2e07031c9f2e0703209f2e0703253e8537c381c0ca531fcdf0e070331587a37bb81c0cd589d8dece07033d6a7337a381c0d15c9c0de4e07034d78954a9b51dee0703597e954a9a91d8e07036584954a9a11cce070371886636399059a6216a9805be5f172b81c05e274b81c05d276b81c05c278b81c05b27a381c05b27c381c05a27db81c05a27f381c05a281381c05a282b81c05a284381c05a285b81c05a287381c05b288b81c05c28a381c05c28bb81c05d28d381c05e28eb81c060290381c061291b81c062293381c064294381c066295b81c068297381c06a298381c06d298b81c06f299b81c07229ab81c07529bb81c07729cb81c07a29db81c07e29eb81c08129fb81c0842a0b81c0882a1b81c08b2a2c4a24e07023ce8d1389b81c0933a3c4e26e070260e91148a381c09c3a445228e070288e91148a381c0a73a44ba5d148a3e9f4e0702b56912e9745228fa7d381c0b35a44ba5d148a3e9f4e0702e56912190bede6e0703012912391bfdd8e0703212910173b81c0d23a4400690fc1a3bd868ced1a338c68ae070378a88e070368a86e070358a84e07034ca82e070340a7ee070338a7ce070330a7ae070328a76e070320a74e070318a70e070314a6ee07030ca6ae070308a66e070304a64e070300a60e0702fca5ce0702f8a58e0702f8a54e0702f4a50e0702f4a4ce0702f4a46e0702f0a40e0702f4a3ae0702f4a34e0702f8a2ee0702fca28e070300a22e070304a1ce07030ca16e070310a10e070318a08e070320a02e0703289fce0703349f6e07033c9f0e0703489e8e0703509e2e07035c9dae07036c9d4e070378800000000000000000000001bccf171b81c0c9273b81c0c4275381c0c0276b81c0bc278381c0b8279381c0b527a381c0b127ab81c0ae27bb81c0aa27c381c0a727c381c0a427cb81c0a227cb81c0a027cb81c09d27cb81c09b27cb81c09927c381c09727c381c09527bb81c09327b381c09127ab81c08f27a381c08e279b81c08c278b81c08a277b81c089276b81c087275b81c086274381c085272b81c084271381c08226ea045aa801659fc58a7e1601f85d0e0703717a7d379b81c0d75e9f4df8e070345829f4f9f5206e07031d8eae572552a7c585381c0c763ab95c954a9f1620e07031d8eae572552a7c58b381c0ae571f0e36e0702b95c7b390381c0ae571ece4ae0702b95c7b395381c0ae571f0e5ee0702b95c7c399b81c0af579f4e6ee0701f8a76e070200a7ee070204a84e07020ca8ce070214a92e07021ca98e070220a9ce070228aa2e070230aa8e070238aace070240ab2e070248ab6e070250abae07025cabee070264ac0e070270ac4e07027cac6e070288ac8e070290acae07029cacce0702a8acee0702b4ad0e0702c4ad0e0702d0ad2e0702dcad2e0702e8ad2e0702f8ad2e070304ad2e070310ad2e070320ad2e07032cad0e07033cad0e07034cacee070360acce070374acae51b23bc6c6f51b0be1c4e070378ebf2c963e9cee0703552bb2c963f1d4e07033d2b72c963f5dce07032d2b342a14b2590079381c0c85ab409ece070318ea9057cb81c0c43a8c21f6e070308e9d2c9646e371389c2dfae070305a972d96c7a3d168b43dfce070301a8f147fb81c0bf3a1469fee0702fce792080381c0bf380381c0bf280381c0bf280381c0c0280381c0c0280381c0c0280381c0c1280b81c0c1280b81c0c1281381c0c0281381c0bf281b81c0be281b81c0be281b81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨240,256,256,288,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27380 :=
  Segment.checked (readColumns 256 0x20ce0702e8a0ae0702eca08e0702eca06e0702f0a04e0702f4a02e0702f8a00e0702fc9fce0702fc9fae0703009fae0703049f8e07030c9f6e0703109f6e0703149f6e0703189f4e0703212e8237d381c0c94f9ecdf2e07032d4a7637c381c0cc551c8deee0703395c8e471b91eae070341648f479ad1e6e07034d6c8f479a11e0e070355728f479951d8e0703617863373381c0dc60184d885f1659745a45b16d9685c4e0701649cee0701609d6e07015c9dee0701589e6e0701589ece0701549f2e0701549fae070154a00e070154a06e070154a0ce070154a12e070158a18e070158a1ee07015ca24e070160a2ae070164a30e070168a36e07016ca3ae070174a40e070178a46e070180a4ae070184a50e070190a54e070198a58e0701a4a5ce0701aca5ee0701b8a62e0701c4a66e0701d0a6ae0701dca6ee0701e8a72e0701f4a76e070204a7b0e87381c08539fc3e1ee070220e811088381c08c3a0c4220e070244e851188b81c0953a1cf279369b4aa551188b81c09a6a1cda6d2a9544622e07027d6872a9544622e0702952872a9544622f87c381c0ab5a1caa551188c1208f87c381c0b16a1c9249057bb81c0b74a1c29e2e0702fce870b76381c0c73a1c25cee070348e87061a1c08686fc1a13d0682eb1a0390680e019fb81c0dc29f381c0d929eb81c0d629e381c0d429d381c0d129cb81c0cf29c381c0ce29b381c0cc29ab81c0cb29a381c0c9299381c0c8298381c0c7297b81c0c6296b81c0c5295b81c0c5294b81c0c4293b81c0c4292b81c0c3291b81c0c3290b81c0c328f381c0c428db81c0c428c381c0c528ab81c0c6289381c0c7287b81c0c8286381c0ca284b81c0cb283381c0cd281b81c0cf27fb81c0d127e381c0d327cb81c0d527b381c0d7279381c0da277b81c0dd275b80400000000000000000000000001b4cd1703185c6e0703089cce0702f49d2e0702e49d6e0702d89dae0702c89dce0702b89dee0702ac9e0e0702a49e2e0702989e2e0702909e2e0702889e2e07027c9e2e0702749e2e07026c9e2e0702649e0e07025c9dee0702589dce0702509dae0702489d8e0702409d6e07023c9d2e0702349cee0702309cae07022c9c4e0702289be8916d2205a8871662185888515f21057283174381c0dc5b20cde8e070359668337eb81c0d259a0ce0ae0703356c9d4ea0d218e070319789f4fa09224e07032592b158a69348258c381c0c964ac5629a4d20963ae0702c562994ca351a81591b81c0b158a04e50e0702c56281396b81c0b158a04e62e0702c5628139b381c0b158a04e74e0702c5628239f381c0842a1381c0852a3381c0872a4b81c0892a6381c08b2a7b81c08c2a9381c08e2aab81c08f2ac381c0912ad381c0932aeb81c0952afb81c0972b0b81c0992b1b81c09c2b2381c09f2b3381c0a12b3b81c0a42b4b81c0a72b5381c0aa2b5b81c0ad2b6381c0b02b6381c0b32b6b81c0b62b6b81c0b92b7381c0bc2b7381c0bf2b7381c0c32b7381c0c62b7381c0ca2b6b81c0cd2b6b81c0d12b6381c0d52b6381c0da2b5b806d4e81b4bc46cef81b2bf5c4e070374ec70073b81c0d43b0cc6630275b81c0cf4afcc6630477381c0cb4aecc6630678b81c0c84ad425e8e070314eb145a2cca650c7bb81c0c35aac41f2e070304ea5137db81c0c03a7461fae0702fce951d7f381c0be3a2c89fee0702f8e7d2a80381c0be380b81c0bd280b81c0bd281381c0bd281381c0be281b81c0be282381c0bd282381c0bd282b81c0bd283381c0bc283381c0bb283b81c0ba283b81c0b9283b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨240,256,288,320,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 28191 :=
  Segment.checked (readColumns 256 0x82b81c0bd281b81c0be281381c0c0280b81c0c1280381c0c227fb81c0c327f381c0c427eb81c0c427db81c0c527d381c0c627cb81c0c727bb81c0c827b381c0c927a381c0cb279b81c0cc2793a5d2e070334de2e0703389e0e0703409dee0703449dce07034d4087376b81c0d554200dd6e07035d5e7b374b81c0d95a9dcdcae07037174733609c05906e1679ac5ae6a16f1a05c6e0701989cee0701949d6e0701909dee07018c9e4e0701889eae0701849f0e0701849f6e0701849fce070180a02e070180a08e070180a0ee070184a14e070184a1ae070188a20e070188a26e07018ca2ce070190a32e070194a38e070198a3ee0701a0a44e0701a4a4ae0701aca50e0701b4a54e0701c0a58e0701c8a5ce0701d4a60e0701e0a64e0701e8a68e0701f4a6ee070200a72e07020ca76e07021ca7ae070228a7f0f87b81c08e3a0c4220e070248e871188b81c0953a244a24e070268e8b1289381c09e3a344e26e07028ce8f1389b81c0a73a44ba5d148a3e9f4e0702b56932e9745228fa7d381c0b25a54be5f158abe9f4e0702e56952190be5e8e0702fd29724923f5d8e070321298ff73b81c0d23a63f8696fb1a5bd4694ea1a5384692e07036ca92e07035ca90e07034ca8ee070340a8ce070334a8ae070328a88e070320a86e070314a84e07030ca82e070304a7ee0702fca7ce0702f4a7ae0702eca76e0702e8a74e0702e0a70e0702dca6ce0702d8a6ae0702d0a66e0702cca62e0702c8a5ee0702c8a5ae0702c4a54e0702c0a4ee0702c0a4ae0702c0a44e0702c4a3ee0702c4a38e0702c4a32e0702c8a2ce0702cca26e0702cca20e0702d0a1ae0702d4a14e0702dca0ee0702e0a08e0702e4a02e0702ec9fce0702f49f6e0702fc9eee0703049e8e07030c9e2e0703149dce07031c9d6e0703289d0e0703309c8e0703349bccf16db54400000000000000000000000001b2c116f2ec5c0b7172381c0b3273381c0af273b81c0ac274381c0a9274b81c0a6274b81c0a3275381c0a1275381c09e274b81c09c274b81c09a274381c098273b81c096273381c094272381c092271381c09026fa3c5b68d16aa3059c8a1632245828715e2185cee0703717286379b81c0d75ba18df6e070349729f4fa15204e0703357ca150a11210e07032592c4622f97cb25926d3683787381c0c964ac9649b4da0d626e0702c5628238cb81c0b158a04e3ce0702c16080391b81c0b058200e50e0702c16080396381c0b058200e62e0702c1608039ab81c08129cb81c08229eb81c0832a0b81c0852a2b81c0862a4381c0872a6381c0882a7b81c0892a9381c08b2aab81c08c2ac381c08d2ad381c08f2aeb81c0912afb81c0942b0381c0962b1381c0982b2381c09b2b2b81c09e2b3b81c0a02b4381c0a32b4b81c0a62b5381c0a92b5b81c0ad2b6381c0b02b6b81c0b32b6b81c0b62b7381c0ba2b7381c0bd2b7381c0c12b7381c0c42b7381c0c82b7381c0cc2b7381c0d02b6b81c0d52b6b81c0da2b63846d6ed1b53cc6d32e973d1c4e0703752cf2d96bd1cee07034d2cd2d96bd5dce0703352c9229140602f87c3c1e0e070321ac52190c0200e0703112c1209040200e0703052bd1f8fbfdfee0702f92b91e8f381c0bb3ad4763ae0702e4eaf1b8db81c0b73aac6a34e0702d4ea5198cb81c0b43a745e2ee0702cce97158ab81c0b23a3c4e26e0702c8e851188b81c0b139ec3a1ce0702c4e6b0a85381c0b238c381c0b2289381c0b3287b81c0b4286b81c0b5285b81c0b6284b81c0b7284381c0b8282b81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨240,256,288,320,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27265 :=
  Segment.checked (readColumns 256 0x210e0702e4a0ee0702eca0ce0702f0a0ae0702f4a08e0702f8a04e0702fca02e070300a00e0703049fce0703089fae07030c9f6e0703109f4e0703189f0e07031c9eee0703209eae0703249e8ea75381c0cb379b81c0cc279381c0ce278b81c0d0278381c0d24e200ddce070351487a376381c0d6559d4dd4e0703656271373381c0dc5b9b4d7c6a1631a0598661699905b6621701845cae0701809d2e0701789dae0701789e0e0701749e6e0701709ece0701709f2e07016c9f8e07016c9fee07016ca04e07016ca0ae070170a10e070170a16e070174a1ce070174a22e070178a26e07017ca2ce070180a32e070188a38e07018ca3ee070194a44e07019ca48e0701a4a4ce0701b0a50e0701b8a52e0701c4a56e0701d0a5ae0701dca5ee0701e8a62e0701f4a68e070200a6ce07020ca710c86381c08739d4361ae07022ce790e87381c08f39f43e1ee07024ce7f0f87b81c0973a04ea75349a4a2511088381c09c6a044220e070280e83349a4a2511088381c0a55a1caa551188be1f0e0702ad6892b95c4a24f97cb81c0b15a2c9249037bb81c0b74a341de2e0702f8e8f0876381c0c73a3c1dcee070344e8f041a3c0068efa1a33c868ce81a2b8468ae070370a88e070364a88e070354a86e070348a84e07033ca82e070334a80e07032ca7ee070320a7ce070318a7ae070310a76e07030ca74e070304a72e0702fca6ee0702f8a6ce0702f4a68e0702eca64e0702e8a62e0702e4a5ee0702e0a5ae0702e0a56e0702dca50e0702dca4ce0702dca46e0702dca40e0702dca3ae0702dca36e0702dca30e0702e0a2ae0702e4a24e0702e4a1ee0702e8a18e0702eca12e0702f4a0ce0702f8a06e0702fca00e0703049fae0703089f4e0703109eee0703189e8e0703209e2e0703289dce0703309d6e0703389d0e0703409c8e0703449bad21000000000000000000000000000000693005aeba16d2d45b8b116f2b85beab1702a05c0a517028c5c0a116fa785bc9c16ea685b69916ca5c5aa96168a5059493161a4857a9015ca3c5668e174381c0dc5723cde8e070359568f37e381c0d254a3ce06e070339548e385381c0ca57a793c8d488381c0c45ba89448c48b381c0cb65b0180b55aa8140954aa29e36e0702d56a9f4fa512889590381c0b45a220e4ae0702d16887395381c0b359a18e5ee0702cd668539a381c0b359a14e70e0702cd668639e381c0872a0b81c0882a2b81c0892a4381c08a2a6381c08b2a7b81c08c2a9b81c08d2ab381c08e2acb81c08f2ae381c0912af381c0922b0b81c0942b1b81c0962b2b81c0992b3381c09b2b4381c09d2b5381c0a02b5b81c0a32b6381c0a62b7381c0a82b7b81c0ab2b8381c0af2b8381c0b22b8b81c0b52b9381c0b82b9381c0bc2b9381c0bf2b9b81c0c32b9b81c0c62b9381c0ca2b9381c0ce2b9381c0d22b8b81c0d72b8b81c0dc2b83946deef1b73d86daf871381c0dd3b5cca64fa73b81c0d34b54ca64fb76381c0cd4b44ca64fc79381c0c84b348e470180be1f0f078381c0c46b248a450180b81c0c04b1486430080381c0bd4b0482410080381c0bb4af47e3eff7fb81c0b94adc763afe7f381c0b74ac47238fe7f381c0b54aac6a34e0702d0ea5198cb81c0b33a745e2ee0702c8e95158ab81c0b23a244a24e0702c4e7b218c381c0b1389b81c0b1288b81c0b2288381c0b2287381c0b3286b81c0b3286381c0b4285b81c0b5285381c0b6284b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨240,256,256,288,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26247 :=
  Segment.checked (readColumns 256 0x214e0702d8a12e0702dca10e0702e0a0ee0702e4a0ce0702e4a08e0702e8a06e0702eca04f178b81c0bc380381c0bd27fb81c0bf27fb81c0c027f381c0c127eb81c0c327eb81c0c427e381c0c6479fcdf6e07031d307737d381c0c94f1c8df2e07032d4688441b51f0e0703355089449a91ece07033d5889449991e8e0703496063378b81c0d559984ddae0703616e5e373b81c0dc5e170d845a1649605a05616c1545c054172b81c053274b81c052276b81c051278b81c05127a381c05027c381c05027db81c05027f381c050280b81c050282381c051283b81c051285381c052286b81c052288381c053289b81c05428ab81c05528c381c05728db81c05828eb81c05a290381c05b291381c05d292381c05f293381c062294381c065294b81c067295b81c06a296381c06d297381c070297b81c073298b81c077299b81c07a29ab81c07e29bc2e16e070208e710c86381c08639d4361ae070228e750d86b81c08e39dc361ae07024ce772f97c92490d86b81c09859dcbe5f24924361ae07027567724924361b0180bd9ece07028da77249243a00e0702a5277147d381c0af39e45deae0702d8e791678b81c0bd39ec55dae070318e7b1174381c0d139ec3467b0919ec0c67afc19e3d0676ed19db9c674e219cb80670e070370a6ee070368a6ce070360a6ae070358a68e070350a66e07034ca62e070344a60e070340a5ce07033ca5ae070338a56e070334a52e070330a50e070330a4ce07032ca48e07032ca44e070328a40e070328a3ce070328a36e07032ca30e07032ca2ae070330a24e070334a1ee070338a18e07033ca12e070344a0ce070348a06e070350a00e0703549fae07035c9f4e0703649eee07036c9e6e0703749dee01753904000000000000000000000000000001b2c716eb045c0bc171b81c0b8272b81c0b4273381c0b1273b81c0ae274381c0ac274381c0a9274b81c0a7274b81c0a5274b81c0a2274b81c0a0274b81c09e274381c09d273b81c09b273b81c099273381c097272b81c096271b81c094271381c0932702485ba9116d2405ac8f168a385948d1612305788c15b22c5628b174b81c0db5622cdeae070355508c37f381c0d152a34e0ce070335468d386b81c0c952234e28e070311528d38d381c0be5927d3e8c48fb81c0b65b28542964b22d64ae0702d56aa0502552a8a595381c0b55aa24e5ee0702d1688839a381c0b45a220e72e0702d1688839eb81c0b45a220e84e0702d56a893a2b81c08b2a4b81c08c2a6381c08e2a8381c08f2a9b81c0912ab381c0922acb81c0942adb81c0952af381c0962b0b81c0982b1b81c09a2b2b81c09c2b3b81c09f2b4b81c0a12b5381c0a42b6381c0a62b6b81c0a92b7381c0ac2b7b81c0af2b8381c0b22b8b81c0b52b8b81c0b82b9381c0bb2b9381c0be2b9381c0c12b9381c0c52b9381c0c82b9381c0cc2b9381c0cf2b8b81c0d32b8b81c0d72b8381c0dc2b7b886dceb1b6bd06d8fb1b5401c4e070374ed10473b81c0d43b3421d6e070338ec7369b429dce0703292c3379bc35e2e07031d2bd107a381c0c53ae4de6f137bb81c0c24acd2291389c45df2e0703056ab1b7db81c0bf3a8c7dfae0702f8e9b247f381c0bd3a44ae00e0702f4e7b3680b81c0bc381381c0bc281b81c0bb282381c0bb282b81c0bb283381c0bb283b81c0ba284381c0ba284381c0b9284b81c0b9285381c0b8285381c0b7285b81c0b6285b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨240,248,256,288,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 27260 :=
  Segment.checked (readColumns 256 0x87381c0b2286b81c0b3286381c0b3285b81c0b4285381c0b5284381c0b6283b81c0b7283381c0b8282b81c0b9282b81c0ba282381c0bb281b81c0bd281b81c0be461e8e04e0703012872380b81c0c24d1b4e00e07030d3e84421a11fee0703154885429951fce0703215085429851f8e070329585e37d381c0cd57970deee070341665937a381c0d35b95cddee0703597855374381c0db6094cd925116893c5b24e16f9345c8e0701309d0e07012c9d8e07012c9e0e0701289e8e0701289eee0701249f4e0701249fce070124a02e070124a08e070128a0ee070128a14e07012ca1ae07012ca20e070130a24e070134a2ae070138a30e070140a34e070144a3ae07014ca3ee070150a42e070158a48e070160a4ce07016ca50e070174a52e070180a56e07018ca58e070198a5ae0701a4a5ee0701b0a60e0701bca64e0701c8a690a85381c07639ac2a14e0701e8e6d0b85b81c07e39bc2e16e070208e6f0b85b81c08639c4b65b229143218e07022d6712d96c8a450c86381c09059c48a450c86381c09549c48a450c86381c09a49c47208e070280e711e7f381c0a639c479f4e0702b4e731c7b381c0b439cc69e4e0702f0e751677381c0c539dc45d2e070340e770a19dc10676fd19dbd8674f019d3ac672e719c390670e119bb8066ce070374a6ae07036ca68e070364a64e070360a62e070358a60e070354a5ce070350a5ae07034ca56e070348a54e070344a50e070344a4ce070340a4ae070340a46e07033ca42e07033ca3ee07033ca3ae07033ca34e07033ca2ee070340a2ae070340a24e070344a1ee070348a1ae070348a14e07034ca0ee070350a08e070354a04e0703589fee0703609f8e0703649f2e0703689ece0703709e6e0703789e0e017638840000000000000000000000000001aec716db085bcbe1702e85c0b6171b81c0b3271b81c0b0272381c0ae272b81c0ab272b81c0a9272b81c0a7272b81c0a5272b81c0a3272b81c0a1272b81c09f272381c09d272381c09b271b81c09a271381c09827025c5c09516f2505b89316d2485ae9116a2405a08f16523c5888e15ea3856e8d172b81c0dd58234deae070355528f37fb81c0d152240e0ee0703353e92387381c0c94e250e2ae070315349538db81c0c04e250e42e0702ed4492393b81c0b85c2914890496381c0b75ba8d46994ca39662e0702dd6ea251261308d59b381c0b65b230e76e0702d96c8b3a0381c0b55aa28e88e0702d56a8a3a4381c0b55aa28e98e070230a9ee070234aa6e07023caace070240ab2e070248ab8e07024cabee070250ac4e070258ac8e070260acee070264ad2e070270ad6e070278adae070280adce07028cae0e070294ae2e0702a0ae6e0702a8ae8e0702b4aeae0702c0aece0702ccaece0702d8aeee0702e4aeee0702f0af0e0702fcaf0e07030caf0e070318af0e070328aeee070334aeee070344aeee070354aece070364aeae070374ae8e31b9ba86e4f31b83ec6dd0174381c0d33b6c19d8e070334ed50a78381c0c83b4439e6e070314ecd117b381c0c23b1cee77147cb81c0bf4b04ee77177db81c0bd4aecf2791b7f381c0bb4ad4f2791f80381c0ba4ab526933c9e48e04e0702e56a32881b81c0b83a5cbe0ae0702dce813c83381c0b7383b81c0b6284381c0b6284b81c0b6285381c0b5285b81c0b5286381c0b5286b81c0b4286b81c0b4287381c0b3287381c0b3287b81c0b2287b81c0b1287b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨248,256,256,288,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27227 :=
  Segment.checked (readColumns 256 0x87b81c0b2287381c0b2286b81c0b3286381c0b4285b81c0b4285381c0b5284381c0b6283b81c0b7283381c0b8282b81c0b9282381c0bb281b81c0bc281b81c0bd281381c0bf280b81c0c0469e4e00e0703092a83419c51fee070311366c37f381c0c6501a0dfae070321486437db81c0cb54984df2e0703355a5e37b381c0d05896cde6e07034d6c59377381c0d75d95cdcce070371825436494c5a25116c9405be4f172381c04e274381c04d276381c04c277b81c04b279b81c04b27b381c04b27d381c04b27eb81c04a280381c04b281b81c04b283381c04b284b81c04c286381c04d287b81c04d289381c04e28a381c05028bb81c05128cb81c05228e381c05428f381c056290b81c057291b81c059292b81c05c293b81c05e294381c061295381c064295b81c067296b81c06a297381c06d298381c070299381c074299c2612e0701dce6b0a85381c07b39ac2a14e0701fce6d0b85b81c08339b42e16e07021ce6f2c96486430b85b81c08c59bcb2592190c2e16e070245671229143218e07025926f2190c2e16e07026d26f1a81b81c0a139c475fce07029ce711c7cb81c0ae39cc6deae0702d4e731878b81c0bd39d451dae070318e770f73b81c0d339dc206770219dbec674f419d3b8672e919cb94670e219bb8066ee070374a6ce07036ca6ae070368a66e070360a64e070358a62e070354a60e070350a5ce07034ca5ae070348a56e070344a54e070340a50e07033ca4ce070338a4ae070338a46e070338a42e070334a3ee070334a38e070334a34e070334a2ee070338a2ae070338a24e07033ca20e07033ca1ae070340a14e070344a0ee070348a0ae07034ca04e0703509fee0703549f8e07035c9f2e0703609ece0703649e8e07036c9e2e0703709dae0703789d4e0100000000000000000000000000006ab145b2c016e2f05bcb81702d05c0b11702bc5c4e0702b09c6e0702a89c6e07029c9c6e0702949c6e07028c9c6e0702849c6e07027c9c4e0702749c4e0702709c09a1702605be9716f2585b89416d24c5b09216aa445a490166a405908f160a385748e15aa345d4e07036d5c8e37bb81c0d453a3ce00e0703414291384381c0cc4da50e1ee070320a2ce070310a38e070300a44e0702e93c94394381c0b95ca954a9b4da4565ae0702e170a452269348f599381c0b75ba8944984c23566ee0702d96c8c39e381c0b65b22ce82e0702d56a8a3a2b81c0b55aa28e92e0702d56a8a3a6b81c08c2a8381c08d2aa381c08e2abb81c0902ad381c0912aeb81c0932b0381c0942b1b81c0952b2b81c0972b4381c0992b5381c09b2b6381c09d2b7381c0a02b7b81c0a22b8b81c0a52b9381c0a72ba381c0aa2bab81c0ad2bb381c0af2bbb81c0b22bbb81c0b52bc381c0b92bcb81c0bc2bcb81c0bf2bcb81c0c22bcb81c0c62bcb81c0c92bcb81c0cd2bc381c0d02bc381c0d42bbb81c0d82bbb81c0dd2bb38c6eaeb1b9bcc6e4fb71381c0dc3b8405d2e070348edd0576b81c0cc3b6425e0e07031ced53a9d42de8e0703112d13b9dc39eee0703052cb3a9d441f4e0702f92c73b9dc51fae0702f12c13b9dc5dfee0702e92b91b80b81c0b93acc7e06e0702e0eab2482b81c0b73a8ca60ce0702d8e953084381c0b6384b81c0b5285381c0b5285381c0b5285b81c0b5286381c0b5286381c0b4286b81c0b4287381c0b4287381c0b3287b81c0b3287b81c0b2287b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨240,248,288,320,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28286 :=
  Segment.checked (readColumns 256 0x86381c0b5285b81c0b6285381c0b8284b81c0b9284381c0ba283b81c0bb282b81c0bc282381c0bd281381c0be280b81c0bf27fb81c0c027eb81c0c227e381c0c327dbb5dae070310df2e0703189f0e07031c9eee070325188537b381c0cb4c9e4deae070335407337a381c0cf531bcde4e070349586b378381c0d4589a0dd8e07035d6e65373b81c0db5f188d8c601669785aa5c16d9685c059172b81c058274b81c057276381c056278381c055279b81c05527b381c05427cb81c05427e381c05427fb81c054281381c054282b81c054284381c055285b81c055287381c056288381c057289b81c05828b381c05928cb81c05a28db81c05c28f381c05e290b81c05f292381c062292b81c064293b81c066294b81c069295b81c06c296b81c06f297b81c072298b81c075299b81c07829ac2a14e0701ece6f0b85b81c07f39cc3218e07020ce750d86b81c08739dc361ae07022ce790e87381c08f39ecc6632592c3a1ce07024d67d329949a4d0f87b81c09859fc9e4f0f87b81c09d4a04a2511088381c0a24a0ca251108841208f87c381c0a86a1435f8e0702b8e870e7bb81c0b53a2435e4e0702f0e8b0b76b81c0c53a2c1dd0e070340e8b021a2bec68af31a2bac688e51a2380688e070374a86e070368a84e07035ca84e070350a82e070348a80e07033ca7ee070334a7ce07032ca7ae070324a78e070320a74e070318a72e070310a70e07030ca6ce070308a6ae070300a66e0702fca64e0702f8a60e0702f4a5ce0702f0a58e0702f0a54e0702eca50e0702eca4ae0702eca46e0702e8a40e0702e8a3ce0702eca36e0702eca30e0702eca2ce0702f0a26e0702f0a20e0702f4a1ae0702f8a14e0702f8a0ee0702fca08e070304a04e0703089fee07030c9f8e0703149f2e0703189eae0703209e4e0703249dee07032c9d8e0703349d2e0703389cae070361b0d036fb4c40000000000000000000000000000019cc0169ae85acb516c2c45b4ae16daac5b8a816e2985b8a316e2845b69f16da745b29b16c2645ac98169a5c59e95165a505889315f24857290172b81c0dd59240de6e070359569137e381c0d253a48e08e0703394693385b81c0ca5124ce22e070319489238bb81c0c055240e3ae0702dd6ea351a39246e0702d96ca150a5d2e8c594381c0b65b28542964b22d65ae0702d56a9f4fa51288f47a25a64e0702d1688839b381c0b45a21ce76e0702d1688739fb81c0b45a21ce88e0702d168873a4381c0882a5b81c0892a7b81c08a2a9b81c08b2ab381c08c2acb81c08e2ae381c08f2afb81c0902b1381c0922b2381c0942b3381c0962b4381c0982b5381c09a2b6381c09d2b7381c09f2b7b81c0a22b8b81c0a42b9381c0a72b9b81c0aa2ba381c0ad2bab81c0b02bb381c0b32bbb81c0b62bbb81c0ba2bbb81c0bd2bc381c0c12bc381c0c42bc381c0c82bc381c0cb2bbb81c0cf2bbb81c0d32bb381c0d82bb381c0dd2bab906e8ee1b9bd86e2fb74381c0d33b84da6cfd76381c0cc4b74d66afd78b81c0c64b64d66afe7c381c0c24b54964b02813c5e2e0702f96d1249240a04e0702ed2cd2391c0602e0702e12c9229140602e0702d52c52190c0200e0702cd2bf1f8fbfdfee0702c92b91e8f3fdfee0702c12b31c8e381c0af3ab46e36e0702b8ea5359ac6632e0702b529b168b381c0ad3a44ba5d2190c5228e0702b167f2d8b381c0ac38ab81c0ad289b81c0ad289381c0ad288b81c0ae288381c0af288381c0b0287b81c0b0287381c0b1286381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨248,256,288,320,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 28224 :=
  Segment.checked (readColumns 256 0x21ce0702c8a1ae0702d0a16e0702d8a14e0702dca12e0702e4a10e0702e8a0ee0702eca0ae0702f0a08e0702f4a04e0702f8a02e0702fc9fee0703049fae0703089f8e07030c9f4e0703149f2ec76381c0c637c381c0c827bb81c0ca27b381c0cc48a04de8e0703393878379b81c0d0519c8de2e070349526e377b81c0d5581a8dd6e0703616c67372b81c0dc5e990d8c621669805a85e16d1705be5b172381c05a274381c059275b81c058277b81c057279381c05627ab81c05627c381c05527db81c05527f381c055280b81c055282381c056283b81c056285381c057286b81c057287b81c058289381c05928ab81c05a28c381c05c28d381c05d28eb81c05f290381c060291b81c063292381c065293381c068294381c06a295381c06d296381c070297381c073298381c076299381c07929a42a14e0701f4e6d0b85b81c08039c43218e070210e730c86381c08839d4361ae070230e77359acbe5f24924361ae070241a772f97c92490d86b81c09559e4c2612592c3a1ce07026567b2592c3a1ce07027927f2793c3e1ef77bb81c0a45a04a251108841208f87c381c0a96a0c35f6e0702c0e850e7b381c0b63a1c35e2e0702f8e890a76381c0c73a2419cee07034ce8b001a2be8688f11a23a4688e31a1b80686e070370a84e070364a84e070358a82e07034ca80e070344a80e070338a7ee070330a7ce070328a78e070320a76e070318a74e070314a72e07030ca6ee070308a6ce070300a68e0702fca66e0702f8a62e0702f4a5ee0702f0a5ce0702eca58e0702e8a54e0702e8a4ee0702e4a4ae0702e4a44e0702e4a40e0702e4a3ae0702e4a36e0702e4a30e0702e4a2ae0702e8a26e0702e8a20e0702eca1ae0702f0a14e0702f4a0ee0702f8a08e0702fca02e0703009fce0703049f6e0703089f0e0703109eae0703149e4e07031c9dee0703249d8e0703289d0e0703309c8e0703389becf171381c0d4272381c0da2723804000000000000000000000000000194c11682e45a8b516b2c45aead16c2a85b2a716ca945b2a216ca805b09e16ba705aa9b169a645a09816625858e95160a505769215b2445d2e07036d5e9237ab81c0d55424cdfce0703454695382b81c0cd4fa58e18e0703293c96389381c0c550250e30e0703014c9238f381c0b85c291488f491b81c0b75ba8944984c235652e0702d96ca150a592c8b597381c0b55aa28e66e0702d1689e4f24d268e4722d148879bb81c0b45a21ce78e0702d168873a0381c0b45a21ce88e0702d168883a4381c0892a6381c08a2a8381c08b2a9b81c08c2abb81c08d2ad381c08e2aeb81c08f2b0381c0902b1381c0922b2b81c0932b3b81c0952b4b81c0982b5b81c09a2b6b81c09c2b7b81c09f2b8381c0a12b9381c0a42b9b81c0a72ba381c0aa2bab81c0ad2bb381c0b02bbb81c0b32bc381c0b62bc381c0b92bc381c0bd2bcb81c0c02bcb81c0c42bcb81c0c72bcb81c0cb2bc381c0cf2bc381c0d32bc381c0d82bbb81c0dd2bb3946eaef1ba3d9c4e070370ee6fa74381c0d13b8cda6cfb77381c0ca4b84d66afb7a381c0c54b749e4f0381bc5e2e0703056d949a4c9a4d0381b81c0bd5b54964b0281381c0ba4b4492490281381c0b74b348e470180b81c0b44b1c86430080381c0b24b0c8240e0702c4ebd1f8fb81c0af3adc763ae0702b8eb11c8e381c0ad3aa46a34e0702b0ea1188c381c0ab3a5c562ae0702ace8b2b95c4a24e0702ad2732e8eb81c0ab38c381c0ac28b381c0ac28ab81c0ad289b81c0ad289381c0ae288b81c0af288381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨240,248,288,320,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 26989 :=
  Segment.checked (readColumns 256 0x220e0702c8a1ce0702cca1ae0702d0a18e0702d4a16e0702d8a14e0702e0a12e0702e4a0ee0702e8a0ae0702eca08e0702f0a04e0702f8a00e0702fc9fce0703049faee77381c0c237e381c0c427db81c0c627cb81c0c8459f0df0e0703292c7337bb81c0cc4e9b4deae0703394669379b81c0d154994de2e07034d5e62376b81c0d75a97cdd0e07036d785d3621685965816915c5b25516f1505c6e07014c9cee0701489d4e0701449dce0701409e2e0701409e8e07013c9f0e07013c9f6e07013c9fce07013ca02e07013ca06e07013ca0ce070140a12e070144a18e070144a1ce070148a22e07014ca26e070154a2ce070158a30e070160a36e070164a3ae07016ca40e070174a42e070180a46e070188a48e070194a4ae0701a0a4ee0701aca50e0701b8a52e0701c4a56e0701d4a5b0683381c078397c1e0ee0701f0e610884381c080398c2210e070210e630884381c088398c2210e070230e652793c763b0984b81c091599ca2511e8f42612e07025966b269345e14e07026d26f1d81b81c0a039cc75fee070298e771b7d381c0ac39e465ece0702cce7d1679381c0bb39fc49dce070310e810d74b81c0d03a0420681011a03e8680f21a03b0680e719fb8c67ee019f381c0dc29f381c0da29eb81c0d829e381c0d529db81c0d329db81c0d129d381c0cf29c381c0ce29bb81c0cc29b381c0cb29ab81c0c9299b81c0c8299381c0c7298b81c0c5297b81c0c4296b81c0c3296381c0c3295381c0c2294381c0c1293381c0c1291b81c0c1290b81c0c028f381c0c028e381c0c028cb81c0c128bb81c0c128a381c0c1289381c0c2287b81c0c2286381c0c3284b81c0c3283b81c0c4282381c0c5280b81c0c627f381c0c727db81c0c827c381c0ca27ab81c0cb279381c0cc277b81c0ce276381c0cf274b81c0d1272b81c0d226fb5040000000000000000000000000000000000186c0164adc598b3166abc59cac1672a859ca7166a98596a4164a8c58ca2160a84578a015aa8055ea01542805cae0703749e8e0703549fce070344a0ae070334a1ae070328a26e07031ca32e07030ca3ee0702fca4ae0702e8a54e0702c4a60e0702f178aa55285429d4ea6d349879ab81c0ba5d250e72e0702e5729139f381c0b85c23ce84e0702dd6e8e3a3b81c0b75ba34e96e070238a9ee070238aa4e07023caace070240ab4e070244abae070244ac0e070248ac6e070250acae070254ad0e07025cad4e070264ad8e07026cadce070274ae0e07027cae4e070284ae8e070290aeae07029caece0702a4aeee0702b0af2e0702bcaf2e0702c8af4e0702d4af6e0702e0af6e0702f0af8e0702fcaf8e070308af8e070318af8e070328af8e070334af6e070344af6e070354af4e070368af4e01bcb9c6f0f01bbbe06eafe74381c0d23ba405dae07032cee53a9d40de2e0703192e13a9d411ece0703052dd3a9d419f4e0702f52d9399cc1e00e0702e92d547a3c964b1389c2a150281381c0b77b451a8d249244e270281381c0b56b2c8a451188c0602e0702cd6c52190c42210080381c0b15afc7e3eff7fb81c0af4ae47a3d0e873fdfee0702b96b33a9d472390d86bf9fce0702b5aab3a9d47e2ce0702b12a13b9dc9a2ae0702b12932f8a381c0ac38a381c0ab28a381c0ab289b81c0ac289b81c0ac289b81c0ac289381c0ad289381c0ad289381c0ae288b81c0ae288381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨248,256,288,320,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26955 :=
  Segment.checked (readColumns 256 0x88b81c0af288381c0b1287b81c0b2287381c0b4286b81c0b5285b81c0b6285381c0b8284b81c0b9283b81c0ba282b81c0bb282381c0bd281381c0be280381c0bf27f381c0c127ebb9dce07030cdf6ed76b81c0c437d381c0c627cb81c0c827c381c0ca481e4dece070331327237a381c0cf501b0de4e0703454e68378381c0d456994dd8e07035d6862373381c0dc5d97cd885c1651685a25916c15c5ba56171381c054273381c053274b81c052276b81c052278381c051279b81c05127bb81c05027d381c05027eb81c050280381c050281381c051282b81c051284381c052285b81c053286b81c054288381c055289381c05628ab81c05728bb81c05928d381c05a28e381c05c28f381c05f290381c061290b81c064291b81c066292381c069293381c06c293b81c06f294381c072295381c07629641a0ce0701e4e5d0783b81c07d397c1e0ee070204e5f0783b81c085397c1e0ee070224e5f2a954964b1b8dc1e0ee070239a5f2592c6e370783b81c09259849a4d1c8e42210e07025d6651b84381c09c39a47a04e070288e6f1d7f381c0a839cc71f2e0702b8e77197ab81c0b539e455e2e0702f4e7d1176b81c0c639fc31cee070348e7f0619fc0067ef819fbc067eea19fb9467ee119f381c0de29f381c0db29eb81c0d929eb81c0d729e381c0d429db81c0d229d381c0d029cb81c0ce29c381c0cd29bb81c0cb29b381c0c929a381c0c8299b81c0c7299381c0c5298381c0c4297b81c0c3296b81c0c2295b81c0c1294b81c0c0293b81c0c0292b81c0bf291b81c0bf290381c0bf28f381c0bf28e381c0bf28cb81c0bf28b381c0bf28a381c0bf288b81c0c0287b81c0c0286381c0c1284b81c0c2283381c0c2281b81c0c3280b81c0c427f381c0c527db81c0c727c381c0c827ab81c0c9279381c0ca277b81c0cc275b81c0cd274381c0cf272381c0d026fb445c4e0703589c8e07037080000000000000000000000000000000000188b9163acc592b01652b4594aa164aa058ea6162a94582a415e28c56ca3157a90401d2e07036c9ece0703509fee070340a0ee070334a1ce070324a28e070318a34e07030ca40e0702f8a4ce0702e8a56e0702cca60e0702f57a9a39ab81c0bb5da54e74e0702e5729139fb81c0b85c23ce86e0702dd6e8e3a3b81c0b75ba38e98e070238a9ee07023caa6e070240aaee070240ab4e070244abae070248ac2e07024cac8e070250acce070254ad2e070258ad6e070260adae070268adee070270ae2e07027cae6e070284ae8e070290aece070298aeee0702a4af0e0702b0af4e0702bcaf4e0702c8af6e0702d4af8e0702e0af8e0702ecafae0702fcafae070308afae070318afae070324afae070334afae070344af8e070354af8e070368af6e01bd39c6f2f11bc3e1c4e070370eeefd74b81c0d13bac01dce070328ee93a9d405e4e0703112e53a9d409f0e0703012e1289441209017fbedf6f279381c0bc7b752a952793c0e06e0702e56d949a4c9a4d0381b81c0b65b4c92491389c0a04e0702d16cf2391c0602e0702c92c9229140602e0702c12c52190c0200e0702b92bf1f8fb81c0ad3adc763ae0702b0eaf399cc6e36e0702ad2a7198cb81c0ab3a6c8e3ae0702a8e8b308cb81c0aa38c381c0aa28bb81c0aa28b381c0ab28ab81c0ab28ab81c0ac28a381c0ac289b81c0ad289381c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨240,248,256,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 28156 :=
  Segment.checked (readColumns 256 0x8bb81c0a928ab81c0aa28a381c0ab289381c0ac288b81c0ad287b81c0ae287381c0af286381c0b1285b81c0b2285381c0b3284b81c0b5439e4e10e0702dd1e71383b81c0b84a9b0e0ce0702e934814099d20ae0702f53c64382381c0bf512050260481381c0c153209045d480b81c0c454968dfee07031d585837e381c0ca58154df2e070335665337b381c0d15b944de2e070355784f374b81c0da61134d924b1689285b04916f1205c6e07011c9d0e0701189d6e0701189dee0701149e6e0701149ece0701109f4e0701109fae070110a00e070114a06e070114a0ce070114a12e070118a18e07011ca1ee070120a24e070124a28e070128a2ee07012ca32e070134a38e070138a3ce070140a42e070148a46e070150a4ae07015ca4ee070164a50e070170a54e07017ca56e070184a58e070190a5ae0701a0a5ee0701aca60e0701b8a64e0701c8a66e0701d8a66e0701e8a692e974a6531f8fc2a14e0701f9a6b2a9547e3f0a85381c08259b4ae57209042e16e07021d66d209042e16e07023126f2190c2e16e07024526f1c87381c09739bc7e0ce070270e711f80b81c0a339cc79fae0702a4e731b7cb81c0b039d461e8e0702e0e771478381c0c239e43dd4e070338e790919e40c678fd19dbdc676f219d3b8674ea19cb9c670e519bb8866ce019ab80668e070374a66e07036ca62e070368a60e070364a5ee070360a5ae07035ca58e070358a54e070354a50e070350a4ce070350a4ae07034ca46e07034ca42e07034ca3ee07034ca38e07034ca34e07034ca2ee07034ca2ae070350a24e070350a1ee070354a18e070358a14e070358a0ee07035ca08e070360a02e0703649fce07036c9f6e0703709f0e0703749eae01793805dee2175b90400000000000000000000000000001a2c816b3045b2bd16dae45bab516f2c85beaf16fab45c0aa1702a05c0a617028c5c0a117027c5c09d16fa705bc9a16ea605b89716da545b49416c2485ac91169a405a28f166a3c5928e16223457c8d15ca305cce070375648c37bb81c0d455a34e04e07033d4c8f385381c0cb50a40e24e0703193a9238c381c0c24c258e3ee0702f8a4ae0702e4a56e0702bd4094398381c0b95ca994c9c4e24966ae0702e170a452269349059d381c0b85c291489a4d23d67ee0702dd6ea351a6532944a239a86e070234a90e070234a98e070234aa0e070238aa6e07023caaee070240ab4e070248abae07024cac0e070250ac6e070258acae07025cad0e070260ad6e070268adae070270adee07027cae2e070284ae4e07028cae8e070298aeae0702a0aeee0702acaf0e0702b8af2e0702c4af4e0702d0af6e0702dcaf6e0702e8af8e0702f4af8e070300af8e070310af8e07031caf8e070328af8e070338af8e070348af6e070358af6e070368af4e070378af2e41bc3ac6eef21babe86e90174b81c0d23b9419dae07032cee10a79381c0c63b7439eae070308ed9107cb81c0bf3b4cfa7d137e381c0bc4b3cfa7d167fb81c0ba4b24fa7d1881381c0b84b0cfa7d1c82b81c0b64af4fa7d1f83b81c0b54ad48e12e0702d0ead2785b81c0b33a94b21ae0702c8e9b3287381c0b1388381c0b1288b81c0b0289381c0af289b81c0af28a381c0ae28ab81c0ad28b381c0ac28bb81c0ac28bb81c0aa28c381c0a928c381c0a828c381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨240,248,256,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 27312 :=
  Segment.checked (readColumns 256 0x232e0702a0a2ee0702a4a2ce0702a8a28e0702aca24e0702b0a22f87c381c0ad387b81c0ae287381c0af286381c0b1285b81c0b2285381c0b4421dce12e0702d91a6f384381c0b8499a8e0ee0702e92e7e3f19520ce0702f1387f3f985208e0702f9407f3f979206e070305465b380b81c0c453960dfee070319545537eb81c0ca5714cdf4e070335645137b381c0d15b13cde2e070355764d375381c0da6092cd90491681205ae4716e9145c4e0701149cee0701109d6e07010c9dce07010c9e4e0701089eae0701089f2e0701089f8e0701089fee070108a04e07010ca0ae07010ca10e070110a16e070114a1ce070118a22e07011ca26e070120a2ce070124a30e07012ca36e070130a3ae070138a3ee070140a42e070148a46e070154a4ae07015ca4ce070168a4ee070174a50e070180a52e07018ca54e070198a56e0701a4a58e0701b4a5ae0701c0a5ae0701d0a5ae0701e0a58e0701f0a592793c8a45198cc1a0ce070205a572190c62310582b81c08558d381c08a287b81c090284b81c095282381c09b280381c0a2298c9dfae0702a0e69227cb81c0b039ac79eae0702e0e6f1978381c0c139c44dd4e070334e730c19cc186730119c3ec670f619c3c866eee19b3ac66ce819ab98668e4199b88664e119838065ee070378a5ce070374a58e070370a56e07036ca52e070368a50e070364a4ce070360a48e070360a44e07035ca42e07035ca3ee07035ca3ae070358a36e070358a30e07035ca2ae07035ca26e07035ca20e070360a1ce070360a16e070364a10e070368a0ae07036ca06e070370a00e0703749fae0703789f4e017bb805e8e1178b8c5dae51000000000000000000000000000000006631c5a4bf16aaec5aeb716c2d05b2b116d2bc5b4ac16daa85b6a716da945b6a316d2845b49f16ca785b09c16ba685ac9916aa5c5a696168a5459e9416624c5909316224857e9115ca4456890173381c0dd56a44df0e0703514a94381381c0cf285b81c0ca289381c0c628cb81c0c3290381c0bf293381c0bb296381c0b6298b81c0b029bb81c0a329e381c0bd5eaad56a2512793c996a0381c0bb5daa1509f4fa6934956a2b81c0932a4b81c0922a6b81c0912a8b81c0922aab81c0932ac381c0942adb81c0952afb81c0962b1381c0972b2b81c0982b3b81c0992b5381c09a2b6381c09c2b7b81c09e2b8b81c0a02b9b81c0a22ba381c0a52bb381c0a72bc381c0aa2bcb81c0ac2bd381c0af2bdb81c0b22be381c0b52beb81c0b82beb81c0bb2bf381c0be2bf381c0c12bf381c0c42bf381c0c82bf381c0cb2bf381c0cf2bf381c0d32beb81c0d72beb81c0db2be3806f6e51bd3b06f2f31bc3ec6ed0274b81c0d23ba421dce07032cee50c79381c0c63b8441ece070308edd137cb81c0be3b5c59fae0702f0ed31980381c0b93b3506831c81b81c0b74b1d06831f82b81c0b64b0506832284381c0b44ae49a14e0702cceb12b86381c0b23aa52e9742a14c21ce0702c569d3687b81c0b0388b81c0af289381c0af28a381c0ae28ab81c0ad28b381c0ad28bb81c0ac28bb81c0ab28c381c0aa28cb81c0a928d381c0a728d381c0a628cb81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨248,256,256,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 28130 :=
  Segment.checked (readColumns 256 0x230e0702a4a2ee0702a8a2ce0702aca28e0702b0a24e0702b4a22e0702b8a1ee0702bca1ae0702c0a18e0702c4a16e0702cca14e0702d0a12e0702d8a10e0702e10c79383381c0b9479c4e0ae0702ed2a6b382381c0bd4d19ce06e0703013c63381381c0c251180e00e0703154c5d37f381c0c855168df6e07032d5c5737c381c0ce59154deae0703496c53378381c0d65d944dcee07036d844f3651345a24c16c12c5bc49171b81c048273b81c048275b81c047277b81c047279381c04627b381c04627cb81c04627e381c04627fb81c046281381c046282b81c047284381c047285b81c048287381c049288b81c04a28a381c04b28b381c04d28cb81c04e28db81c05028f381c051290381c053291381c055292381c058293381c05a293b81c05d294b81c060295381c063295b81c066296b81c069297381c06c298381c070298b81c073299381c077299381c07b299cb65b289447a3d0984b81c07f699ca2511e8f42612e07020d6692994c7e3f0a85381c08859b482410b85b81c08d49b482410b85b81c09249bc6e1ae070260e6f1d82b81c09e39c47600e070290e731c7e381c0ab39cc69f0e0702c8e751779b81c0ba39dc4ddce070310e770d74381c0d139e41c6790119dbec676f519dbc0674ec19cba4672e619c38c66ee119b38066ae070374a68e070370a66e070368a62e070364a60e07035ca5ce070358a5ae070354a56e070350a54e070350a50e07034ca4ce070348a48e070348a46e070344a42e070344a3ee070344a38e070344a34e070344a2ee070344a2ae070348a24e070348a1ee07034ca18e07034ca14e070350a0ee070354a08e070358a02e07035c9fee0703609f8e0703649f2e07036c9ece0703709e6e0703749e0e0176b845d2e310000000000000000000000000000067b185a8bf16bae85b2b616dacc5b8b016e2b85baab16f2a45bca616f2905bca216f2805ba9e16ea705b89a16da605b49716ca545b09416b24c5a89116924059e90165a3c58e8e1612345788d15ba305d6e070369608d37cb81c0d354a38e06e0703394690386381c0ca4f248e26e070318a34e070308a40e0702f8a4ce0702e0a58e0702c0a62e0702e974a753a753a9359b381c0b95ca954a9b4da45676e0702e170a452269348f5a0381c0b75ba8d46994ca51288e6a2381c08d2a4b81c08d2a6b81c08d2a8b81c08d2aa381c08f2ac381c0902adb81c0912af381c0922b0b81c0942b2381c0952b3b81c0962b4b81c0982b6381c09a2b7381c09c2b8381c09e2b9381c0a02b9b81c0a32bab81c0a52bbb81c0a82bc381c0ab2bcb81c0ad2bd381c0b02bdb81c0b32be381c0b62be381c0b92beb81c0bc2beb81c0c02bf381c0c32bf381c0c62bf381c0ca2beb81c0ce2beb81c0d12beb81c0d52be381c0d92bdb81c0de2bd3906f4eb1bc3cc6eefb71b81c0dc3bac05d4e070340ee90577381c0ca3b9425e4e070314ee10b7b381c0c13b74f67b0d7d381c0be4b5cf67b0f7f381c0bb4b4cf67b1280b81c0b94b34f67b1482381c0b74b24f67b1783b81c0b64b0d3e9f3d9ec6a12e0702d16bb1e85b81c0b33ad48a1ae0702c8ead2787b81c0b13a94b220e0702c0e993288b81c0b0389381c0af289b81c0af28a381c0ae28ab81c0ae28b381c0ad28b381c0ac28bb81c0ab28c381c0aa28c381c0a928c381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨248,256,256,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27321 :=
  Segment.checked (readColumns 256 0x8d381c0a728cb81c0a828bb81c0a928b381c0aa28a381c0ab289381c0ac288c1208f87c381c0ad487bddeee0702bce1ce0702c0a18e0702c4a16e0702cca14e0702d4a12e0702dd0677384381c0b8461b8e0ce0702e92469382b81c0bd4b994e08e0702fd3861381381c0c250178e02e070311485a37f381c0c754160df8e070329585537cb81c0ce5814cdeae0703456a50378381c0d65d138dcee07036d824c36492c5a04916b9205ba47171381c046273381c045275381c045277381c044278b81c04427ab81c04427c381c04427db81c04427f381c044281381c044282b81c045284381c045285381c046286b81c047288381c048289381c04928ab81c04a28bb81c04c28d381c04e28e381c04f28f381c051290b81c053291381c056292381c058292b81c05b293381c05e293b81c061294381c064294b81c067295381c06a295b81c06e296381c072296381c075296381c079295b81c07e2954964b209045e2f0582b81c082693c8a451e8f4562b0381b81c08768c381c08c287381c091284381c096282381c09c297ca200e07028ce65247e381c0aa39a481f0e0702c4e6b1c7a381c0b939bc5ddee07030ce711174381c0d039cc2c6730519c3fc670f919c3d066ef019bbb466cea19ab9c668e5199b8c664e1198b80660e070378a5ee070374a5ae07036ca58e070368a56e070364a52e070360a4ee07035ca4ce07035ca48e070358a44e070358a40e070354a3ee070354a3ae070354a34e070354a30e070354a2ae070354a26e070354a20e070358a1ae070358a16e07035ca10e070360a0ae070360a06e070364a00e0703689fae07036c9f4e0703709eee0703749eae0178b805dce2175b9040000000000000000000000000000000196c5168af45a6b916a2d85acb216bac05aead16c2a85b0a816c2985b0a416c2885b0a016ba785ac9c16aa6c5a899169a5c5a296167a5459a9416524c58c931612485789115ba4456491176381c0da55248df4e07034d4296382381c0ce286381c0c928a381c0c628db81c0c2290b81c0be293b81c0ba296b81c0b6299381c0b029bb81c0a529e381c0bd5eab158a351a7d3e9d4ea69e82e070258a8ce07024ca94e070248a9ce070244aa4e070244aace070248ab2e07024cabae070250ac0e070254ac6e070258acce07025cad0e070260ad6e070268adce07026cae0e070274ae4e07027cae8e070288aeae070290aeee070298af2e0702a4af4e0702b0af6e0702b8af8e0702c4afae0702d0afce0702dcafee0702e8afee0702f4afee070304b00e070310b00e07031cb00e07032cb00e070338afee070348afee070358afce070368afce01beb946f8ec1bdbd06f2fc71b81c0dc3bc409d4e070340eed0777b81c0ca3ba42de6e070314ee50e7bb81c0c13b8441f4e0702f8edb40a044dfce0702ed2d740a045602e0702e52d140a046208e0702dd2cb1b83b81c0b53b147a12e0702ccebf2186381c0b23ae4961ce0702c4eb12a87b81c0b03a9cbe22e0702bce9b3689381c0af389b81c0ae28a381c0ad28ab81c0ad28b381c0ac28bb81c0ab28c381c0ab28cb81c0aa28cb81c0a828d381c0a728d381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨240,248,288,320,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 28004 :=
  Segment.checked (readColumns 256 0x232e0702a4a2ee0702aca2ce0702b4a2ae0702b8a26e0702c0a22e0702c4a1ee0702c8a1ae0702d0a16e0702d4a12e0702dca0ee0702e0a0af279381c0ba381bc5e2e0702f0e02f078381c0be380381c0c027f381c0c2469ccdfae0703112a6d37db81c0c64d9a0df4e070325406437c381c0cc52984dece07033d565e379b81c0d25816cddee0703556c58374b81c0da5e958d8a541661485a45116c13c5ba4e171381c04d273381c04c274b81c04b276b81c04b278381c04a27a381c04a27bb81c04a27d381c04a27eb81c04a280381c04a281b81c04b283381c04b284381c04c285b81c04d286b81c04e288381c04f289381c05028ab81c05228bb81c05328d381c05528e381c05728fb81c059290381c05c290b81c05e291b81c061292381c064292b81c067293381c06a293b81c06d294b81c070295381c074295b81c078296381c07c296381c080295c160ae070210e57269348643188c4160ae070221a592291466330683381c08d59847a30e070248e672186381c09739b4820ce070274e731e80b81c0a239dc6dfae0702a4e7b187cb81c0b039fc55e8e0702e0e811178381c0c13a0431d4e070334e83061a0c00682fa1a0bcc680ee1a03a4680e61a038867ee019f381c0dd29f381c0db29eb81c0d829e381c0d629db81c0d429d381c0d329cb81c0d129c381c0cf29b381c0ce29ab81c0cc29a381c0cb299381c0ca298b81c0c9297b81c0c8296b81c0c7296381c0c6295381c0c5294381c0c4293381c0c4291b81c0c4290b81c0c328fb81c0c328e381c0c328d381c0c328bb81c0c428a381c0c4289381c0c4287b81c0c5286381c0c5285381c0c6283b81c0c7282381c0c7280b81c0c827f381c0c927db81c0ca27c381c0cb27ab81c0cd279381c0ce277b81c0cf276381c0d1274b81c0d2272b81c0d96cb48dbcd5100000000000000000000000000000000000005faec588b3163ab8590ab1642a0590a6163a9058aa2161a805809f15e2785709d159a7055e9b173381c0dd27bb81c0d4280b81c0cf284b81c0cb288381c0c728bb81c0c428eb81c0c0291b81c0bd294b81c0b8297381c0b2299b81c0a529c381c09b29eb81c0962a1381c0932a3381c0912a5b81c0902a7b81c0902a9b81c0902ab381c0912ad381c0912aeb81c0922b0b81c0932b2381c0932b3b81c0952b4b81c0962b6381c0972b7381c0992b8381c09b2b9381c09d2ba381c0a02bb381c0a22bc381c0a52bcb81c0a72bd381c0aa2be381c0ad2beb81c0b02bf381c0b32bf381c0b62bfb81c0b92c0381c0bc2c0381c0c02c0381c0c32c0381c0c72c0381c0ca2c0381c0ce2c0381c0d22c0381c0d62bfb81c0db2bf3806fce71bebc06f8f81bd3f9d2e070344ef30277381c0c93bbc11e6e07030ceeb3d9ec15f0e0702fd2e93c9e411fce0702ed2e52994c1208e0702dd2e14ca64a2510482381c0b45b6c9a4d0381b81c0b24b5c964b0281381c0af4b4d5eaf46a3492490281381c0ad6b348e470180b81c0ac4b1c8642e0702a8ec12090381c0a93aec7a3ce0702a0eb51d8eb81c0a73ab4e2711b8db81c0a64a8cd269188c381c0a64a64aa44e070294e85388fb81c0a538f381c0a528eb81c0a528e381c0a528e381c0a528db81c0a428d381c0a528c381c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨240,248,288,320,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27303 :=
  Segment.checked (readColumns 256 0x236e0702a0a32e0702a4a30e0702aca2ce0702b0a2ae0702b8a26e0702bca22e0702c4a1ee0702c8a18e0702d0a14e0702d8a10e0702dca0ce0702e4a08f279381c0bb381bc5e2e0702f4e02e0702fc9fee070305187037f381c0c3499a8df8e070319326537d381c0c84f984df0e07032d485e37b381c0ce5496cde6e0703455e58377b81c0d55a958dd2e0703697854362144596501689385ae4d16e1305c04b172b81c04a274b81c049276381c048278381c048279b81c04827b381c04727cb81c04727e381c04827fb81c048281381c048282b81c049283b81c04a285381c04a286381c04c287b81c04d288b81c04e289b81c04f28b381c05128c381c05328d381c05528e381c05728eb81c05a28fb81c05c28fb81c05f290381c062290b81c065290b81c068291381c06b291381c06f291381c072291381c076291381c07a290381c07e28e381c08228b381c087288b81c08c286381c091284381c096282381c09b298ca202e070284e6d227eb81c0a839cc79f2e0702bce77197ab81c0b739e451e0e070304e7b0f75381c0cd39f42467d0419f3f467cf719f3c867ced19f3a467ae619eb8c678e019e381c0de29db81c0dc29d381c0da29cb81c0d829c381c0d629bb81c0d429b381c0d329ab81c0d1299b81c0d0299381c0ce298b81c0cd297b81c0cc297381c0cb296381c0ca295381c0c9294b81c0c8293b81c0c7292381c0c7291381c0c7290381c0c628f381c0c628db81c0c628cb81c0c628b381c0c628a381c0c7288b81c0c7287381c0c7286381c0c8284b81c0c8283381c0c9282381c0c9280b81c0ca27f381c0cb27db81c0cc27c381c0cd27ab81c0ce279381c0cf277b81c0d0276381c0d2274b81c0d3272b81c0d326f358400000000000000000000000000000000000000000170b315cac0570ad15b2b0564ac1000073381c0dd27bb81c0d4280b81c0cf285381c0cb288b81c0c728c381c0c428f381c0c1292381c0bd295381c0ba297b81c0b629ab81c0b129d381c0aa29fb81c0a12a1b81c09b2a4381c0972a6381c0952a8381c0942aa381c0942ac381c0942ae381c0942afb81c0942b1381c0952b3381c0962b4381c0962b5b81c0982b7381c0992b8381c09b2b9381c09d2ba381c09f2bb381c0a12bc381c0a32bd381c0a62bdb81c0a82be381c0ab2bf381c0ae2bfb81c0b12c0381c0b42c0381c0b72c0b81c0ba2c1381c0bd2c1381c0c12c1381c0c42c1381c0c82c1381c0cb2c1381c0cf2c1381c0d32c1381c0d72c0b81c0dc2c0384700e81bfbc46fcf91be3fdd2e070344ef70477381c0c93bcc19e6e07030ceef3f9fc21f0e0702f92ed3f9fc21fae0702e92e93e9f42206e0702dd2e3289445a2d0482381c0b45b7d2e972793c562b0381b81c0b16b6d2693269340e06e0702bd6d52592c0a04e0702b52d1249240a04e0702ad2cb229140602e0702a92c52190c0200e0702a12bf1f8fb81c0a73adc763ae070298eaf399cc6e36e0702992a73d9ec9e46e07029529b3190381c0a438fb81c0a428f381c0a428f381c0a428eb81c0a328eb81c0a328eb81c0a328e381c0a328d381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨248,256,288,320,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27910 :=
  Segment.checked (readColumns 256 0x236e07029ca32e0702a4a30e0702aca2ce0702b0a2ae0702b8a26e0702c0a24e0702c4a1ee0702cca1ae0702d0a16e0702d8a12e0702dca0ee0702e4a0afb7dbc9e4e0702ed206f178b81c0bc380bc1e0e0702f8e00f078381c0c037f381c0c227e381c0c5481c8df6e07031d2e6c37cb81c0ca4e9a0deee070331466437ab81c0cf54980de4e0703495e5d377381c0d65a96cdcee0703717a583629585985416914c5ae5116e1405c04f172b81c04e274381c04d276381c04d277b81c04c279b81c04c27b381c04b27cb81c04b27e381c04b27fb81c04c281381c04c282b81c04d283b81c04d285381c04e286381c04f287b81c050288b81c05128a381c05328b381c05428cb81c05628db81c05828eb81c05a28fb81c05d290381c05f290b81c062291381c065292381c068292b81c06b293381c06e293b81c072294b81c075295381c079295381c07d295381c081294b81c08529448e471f8fc5a2d0482381c08a6934763b148a40e06e0702396532689381c09339848e14e070260e692182b81c09e39bc7a00e070290e731c7e381c0aa39dc61f0e0702c8e7b1479b81c0ba39fc41dee07030ce7f0b74381c0d13a0414680ff1a03e0680f21a03b467ee819fb9467ee119f381c0de29f381c0dc29eb81c0da29e381c0d729db81c0d529d381c0d329cb81c0d229c381c0d029bb81c0ce29b381c0cd29ab81c0cb299b81c0ca299381c0c9298381c0c7297b81c0c6296b81c0c5295b81c0c4294b81c0c4293b81c0c3292b81c0c3291b81c0c2290381c0c228f381c0c228e381c0c228cb81c0c228b381c0c228a381c0c2288b81c0c3287b81c0c3286381c0c3284b81c0c4283381c0c5282381c0c6280b81c0c627f381c0c727db81c0c827c381c0ca27ab81c0cb279381c0cc277b81c0cd276381c0cf274381c0d0272381c0d126fb485c4e0703609c8e0703748000000000000000000000000000000000000180b31612b8588ab1622a0586a6160a9057ea215e284570a015a27c55e9e1552785d6e0703689f2e07034ca04e070338a14e070328a22e07031ca30e07030ca3ce070300a48e0702f0a54e0702e0a5ee0702c8a68e0702a0a72e070270a7ce07025ca86e070250a8ee070248a96e070244a9ee070240aa6e070244aaee070244ab6e070248abce070248ac2e07024cacae070250acee070250ad4e070258adae07025cadee070264ae2e07026cae6e070274aeae07027caeee070288af2e070290af4e07029caf6e0702a4afae0702b0afce0702bcafee0702c8afee0702d4b00e0702e4b02e0702f0b02e0702fcb02e07030cb04e070318b04e070328b02e070338b02e070348b02e070358b00e07036cb00e01bfba06fcf11bebe1c6e070370ef8fe75381c0cf3bd405dee070320ef33d9ec05e8e0703092ef3c9e405f6e0702f92eb2a954160af279381c0ba5b9ca6530482381c0b64b8ca2510482381c0b34b7c9e4f0381b81c0b14b6c9a4d0381b81c0ae4b54964b0281381c0ac4b4492490281381c0ab4b2c8a44e0702a4ec72190b81c0a83afc7e3ee07029ceb91e8f381c0a63ac47238e070294ea91a8d381c0a53a7cce67178bb81c0a44a4cba5d148a381c0a4492381c0a4290b81c0a428fb81c0a428f381c0a428eb81c0a428e381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨248,256,288,320,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27321 :=
  Segment.checked (readColumns 256 0x23ae070294a36e07029ca32e0702a4a30e0702aca2ee0702b0a2ae0702b8a26e0702c0a22e0702c4a1ee0702cca1ae0702d0a14e0702d8a10e0702e0a0ce0702e8a08f279381c0bb3813c5e2e0702f4e02f078381c0bf37fb81c0c2419e4dfae0703111e6f37e381c0c64b1a4df4e070325386537c381c0cc51184deae07033d505e379381c0d25716cddce0703596858373b81c0db5e158d88531659485a05016b13c5b64e1701305c8e07012c9d0e07012c9d6e0701289dee0701289e4e0701249eae0701249f0e0701249f6e0701249fce070124a02e070128a08e070128a0ce07012ca12e070130a16e070134a1ce070138a20e07013ca24e070144a2ae070148a2ee070150a32e070158a36e070160a38e07016ca3ae070174a3ce070180a3ee07018ca40e070198a40e0701a4a40e0701b4a40e0701c0a40e0701d0a40e0701dca3ee0701eca3ae0701fca32e070210a28e070220a1ee070234a16e070248a0ee07025ca06e070274a00e07028ca67237e381c0aa39bc79f0e0702c4e73197a381c0b939dc51dee07030ce790e74381c0d039ec2067b0219ebf067af519ebc067aec19eba0678e519e388676e019db81c0dd29d381c0db29cb81c0d929c381c0d729bb81c0d529b381c0d329ab81c0d129a381c0d0299b81c0ce298b81c0cd298381c0cc297b81c0cb296b81c0ca295b81c0c9295381c0c8294381c0c7293381c0c6292381c0c6291381c0c528fb81c0c528eb81c0c528db81c0c528c381c0c528b381c0c5289b81c0c5288381c0c5287381c0c6285b81c0c6284b81c0c6283381c0c7281b81c0c8280381c0c827eb81c0c927db81c0ca27c381c0cb27ab81c0cc279381c0cd277b81c0cf275b81c0d0274381c0d1272381c0d226fb4c5c4e0703689c8e07037480000000000000000000000000000000000000000000000001d6e0703689f2e07034ca06e070338a16e070328a24e07031ca32e07030ca3ee070300a4ae0702f4a56e0702e8a60e0702d8a6ce0702c4a76e0702b0a80e07028ca88e070270a92e070260a9ae070258aa2e070254aaae070254ab2e070254ab8e070254ac0e070254ac6e070254acce070258ad2e070258ad8e07025cadee070264ae2e070268ae6e070270aeae070278aeee070284af2e07028caf6e070294af8e0702a0afae0702a8afee0702b4b00e0702c0b02e0702ccb04e0702d8b04e0702e8b06e0702f4b06e070300b06e070310b08e07031cb08e07032cb08e07033cb06e07034cb06e07035cb04e070370b04e11c0ba4700f21bfbe5c6e070370efcff75381c0cf3be40ddee070320ef7047a381c0c23bccfe7f057d381c0bd4bbcae570582c0a0500803edf6f279381c0b98bacaa550582b81c0b64b9d3a9d2994c1208e0702cd6e34ca64a2510482381c0b05b7d2e972793c0e06e0702b96d9269340e06e0702b12d52592c0a04e0702a92cf2391b81c0a93b248a44e07029cec32090381c0a63af47e3ee070294eb51d8eb81c0a53ab46e36e070290ea3349a46230e0702912952f93b81c0a3391b81c0a3290b81c0a3290381c0a328fb81c0a228fb81c0a228eb81c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨240,248,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26572 :=
  Segment.checked (readColumns 256 0x234e070298a32e07029ca2ee0702a0a2ce0702a4a28e0702a8a24e0702aca22e0702b4a1ee0702b8a1ce0702bca1ae0702c4a16e0702cd027b3d9d5214e0702d5146d384b81c0b7481f0f867484381c0b94a9f0f863483b81c0bb4c97ce0ae0702f93a5c382381c0c050964e04e07030d4a56380381c0c65414cdfae070325585137d381c0cd58138dece070341684c378b81c0d55c928dd4e070369804836391c59e4516b1105b8431701085cce0701089d4e0701049dce0701009e2e0701009eae0701009f0e0701009f6e0701009fce070100a04e070104a0ae070104a10e070108a14e070108a1ae07010ca20e070110a24e070118a2ae07011ca2ee070124a32e070128a36e070130a3ae070138a3ee070140a42e07014ca44e070154a46e070160a48e07016ca4ae070178a4ae070184a4ae070190a4ae0701a0a4ae0701aca4ae0701bca48e0701cca46e0701dca3ee0701eca34e0701fca2ae070210a20e070224a16e07023ca0ee070250a08e070268a00e0702849fae07029c9f2e0702bc9eae0702dca632078381c0c1399c61d4e070334e6b1119ac2c66b0519abfc66afa19a3d8668f2199bbc666ed1993a8662e819839c65ee5197390658e2195b84654e019438064ee070378a4ae070374a48e070374a44e070370a40e07036ca3ce07036ca3ae07036ca36e070368a30e070368a2ce07036ca26e07036ca22e07036ca1ce070370a18e070370a12e070374a0ce070374a08e070378a02e017f3805f6e117c3885eae31793945dce710000000000000000000000000000000000006630459ebc168ae05a4b4169ac85a8af16a2b05a8aa16a2a05a8a616a2905a6a2169a805a49f168a7459e9c16726859899164a6458c9816125c57c9715ca5c5669715725c5cce070371489b37c381c0da6d35daed56ab4d606e070338a18e070328a26e070318a34e07030ca42e0702fca4ee0702f0a5ae0702e0a64e0702d0a70e0702c0a7ae0702a4a84e070284a8ce070270a96e070260a9ee07025caa6e07025caace07025cab4e070260abae070260ac0e070264ac6e070264acce070268ad2e07026cad8e070270adce070278ae2e07027cae6e070284aeae070290aece070298af0e0702a0af4e0702acaf6e0702b4af8e0702c0afae0702ccafce0702d8afee0702e4afee0702f0b00e0702fcb00e070308b02e070314b02e070324b02e070330b00e070340b00e070350b00e070360afee070370afce11beb986f8ed1bdbd06f4fc1bc411d2e070344eed0977381c0ca3ba439e4e070314ee5127b381c0c13b8455f4e0702f8edb187eb81c0bb3b5c7200e0702e4ed11f81b81c0b73b2d0e872283381c0b54b150e872584381c0b34af50e872985b81c0b24ad512892e86b81c0b14aacce1ee0702c0e9f3a88b81c0af389381c0ae28a381c0ad28ab81c0ad28b381c0ac28bb81c0ab28c381c0aa28cb81c0a928d381c0a828db81c0a728db81c0a528e381c0a428db81c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨240,248,256,272,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27455 :=
  Segment.checked (readColumns 256 0x238e070290a36e070290a32e070294a30e070298a2ee07029ca2ce0702a0a2ae0702a4a28e0702aca26e0702b10471389381c0ae451a8e22e0702bd2065388381c0b14a184e1ee0702cd305d387381c0b64e1ecf659486381c0b8501ecf656485b81c0bb5194ce12e0702f94c51383b81c0c154938e08e070311584c380b81c0c857928dfae070331664837cb81c0d05b918de6e0703517644375b81c0da60908d90411681005ae3f16f0f85c6e0700f49cee0700f09d6e0700f09dee0700ec9e6e0700ec9eee0700ec9f4e0700ec9fae0700eca02e0700f0a08e0700f0a0ee0700f4a14e0700f8a1ae0700f8a20e070100a24e070104a2ae070108a2ee070110a32e070114a36e07011ca3ae070124a3ee07012ca42e070134a44e070140a46e070148a46e070154a48e070160a48e07016ca48e070178a48e070188a46e070194a44e0701a4a42e0701b0a3ee0701c0a38e0701d4a32e0701e4a2ae0701f8a22e07020ca1ae070220a14e070234a0ee07024ca06e070264a00e07027c9fae0702989f2e0702b89eae0702d89e2ee773b1d8e874381c0c0596c79d4e070330e6116198c406630a198c10662ff198bec662f7198bd0660f1197bbc65ced196bac658e9195ba0654e6194b9464ee419338c64ae2191b84642e019038063ce018e380636e070378a32e070378a2ee070378a28e070378a24e070378a1ee0186b80616e018438060ae0181b84600e217eb8c5f6e317c3905eae6178b9c4000000000000000000000000000001a8c616b3085b0be16caec5b4b816dad45b8b216e2c05b8ae16e2b05b8aa16e2a05b6a616da905b4a316ca845b2a016c2785ae9d16b26c5a89a169a645a298167a5c5989616525858c9516125457a9515c254564961562585cee070371469a37cb81c0d3282381c0ce286b81c0ca28ab81c0c628e381c0c2291b81c0bf294b81c0bc297b81c0b929ab81c0b529d381c0b129fb81c0ad2a2381c0a92a4381c0a42a6b81c0a12a8b81c09e2aa381c09d2ac381c09c2ae381c09b2afb81c09b2b1381c09b2b2b81c09c2b4381c09c2b5b81c09d2b7381c09e2b8381c09f2b9b81c0a12bab81c0a22bbb81c0a42bc381c0a62bd381c0a92be381c0ab2beb81c0ad2bf381c0b02bfb81c0b32c0381c0b62c0b81c0b92c1381c0bc2c1381c0bf2c1b81c0c22c1b81c0c62c1b81c0c92c1b81c0cd2c1b81c0d12c1381c0d42c1381c0d82c0b81c0dd2c0388700e71bfbb86faf51be3f46f50474b81c0d13bcc25dce070324eef0e79381c0c43bac49ece070300ee5167d381c0bc3b8465fae0702e4edd1d80b81c0b63b5c8208e0702d0ed12483b81c0b23b24a212e0702c4ec32c86381c0af3aecc21ce0702b8eb13588381c0ad3a8cf224e0702b0e26e0702aca2ae0702a8a2ce0702a8a2ee0702a4a32e0702a0a34e07029ca36e070298a38e070294a38e07030984a438eb81c0a328f381c0a228eb81c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨240,248,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 27482 :=
  Segment.checked (readColumns 256 0x23ae070290a36e070294a34e070298a30e07029ca2f0984bedf6e0702a522afa7d381c0aa389b81c0ab289381c0ad288b81c0ae287b81c0b0287381c0b2409c0e1ae0702d11269386381c0b647990e14e0702e12860384b81c0ba4c170e10e0702f53859383381c0c050158e08e0703094853381381c0c654140dfee070325584e37e381c0cc58130df0e0703416849379381c0d45d120dd4e070369804636391059c4316a9085b6411701005cae0700fc9d2e0700f89dae0700f89e2e0700f89e8e0700f49f0e0700f49f6e0700f89fce0700f8a04e0700f8a0ae0700fca10e0700fca16e070100a1ae070104a20e070108a24e070110a28e070114a2ee070118a32e070120a36e070128a38e070130a3ce070138a3ee070144a40e07014ca42e070158a42e070164a44e070170a44e07017ca42e070188a42e070198a40e0701a4a3ce0701b4a38e0701c4a34e0701d4a2ee0701e4a28e0701f8a22e07020ca1ae070220a14e070234a0ee070248a08e070264a00e07027c9fae0702989f2e0702b49eae0702d8a5f2278bb9dcec763a1d0e070301a671a75381c0cc39ac4c66b0d19ac1c66d0119b3f066cf719abcc66af019abb4668ea199ba0666e6199390662e219838465ee0197381c0de296381c0dd295b81c0db295381c0da294381c0d9293b81c0d8292b81c0d7292381c0d6291381c0d6290381c0d528fb81c0d528e381c0d428d381c0d428c381c0d428b381c0d428a381c0d4288b81c0d4287b81c0d4286b81c0d4285381c0d5284381c0d5282b81c0d5281b81c0d6280381c0d627f381c0d727db81c0d727cb81c0d827b381c0d927a381c0d9278b81c0da277381c0db276381c0dc274b81c0dc273381c0dd27238040000000000000000000000000000018ac0164ae8596b61662cc59ab0166ab459aab166aa459aa7166294598a3165a88594a016427c58a9e161a7857e9d15da7456c9d158278552a01073b81c0dc27cb81c0d3282381c0ce286b81c0ca28ab81c0c628e381c0c3291381c0bf294b81c0bc297381c0b929a381c0b629cb81c0b229f381c0af2a1b81c0aa2a4381c0a62a6381c0a12a8b81c09e2aab81c09c2acb81c09a2ae381c09a2b0381c09a2b1b81c09a2b3381c09a2b4b81c09b2b6381c09b2b7381c09c2b8b81c09d2b9b81c09f2bb381c0a12bc381c0a22bcb81c0a42bdb81c0a72beb81c0a92bf381c0ab2c0381c0ae2c0b81c0b12c1381c0b42c1b81c0b72c1b81c0ba2c2381c0bd2c2381c0c02c2b81c0c42c2b81c0c72c2b81c0cb2c2b81c0cf2c2b81c0d22c2381c0d62c2381c0db2c1b80704e51c0bb0700f41bfbec6fd0274b81c0d03be41ddce070320ef50c79b81c0c33bc43deee0702f8eed127db81c0ba3ba455fee0702dcee51781381c0b43b7d12891a83381c0b14b6d12891c84b81c0af4b5512891f86381c0ad4b3d12892287b81c0ac4b1c9a22e0702a8ec145a2caa26e0702a52b92e8ab81c0a83abcd22ce07029cea33a8c381c0a638cb81c0a628d381c0a528db81c0a528db81c0a428e381c0a428eb81c0a328eb81c0a328f381c0a328f381c0a228eb81c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨248,256,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 26570 :=
  Segment.checked (readColumns 256 0x236e070294a34e070298a32e07029ca2ee0702a0a2ce0702a4a28e0702aca24e0702b0a20e0702b4a1ee0702bca1ce0702c0a18e0702c8a16e0702d0a14e0702d50075384b81c0b7451b0e0ee0702e92067383381c0bc4a988e0ae0702f9325f381b81c0c14f16ce02e070311445837fb81c0c753154df8e070329545337cb81c0cd57940deae070345664e378381c0d55c930dd0e07036d804a36412059e4716b1185b8451701105cae07010c9d2e0701089dae0701089e0e0701089e8e0701049eee0701049f6e0701049fce070104a02e070108a08e070108a0ee07010ca14e070110a18e070114a1ee070118a22e07011ca28e070120a2ce070128a30e07012ca36e070134a3ae07013ca3ee070144a40e070150a42e070158a44e070164a46e070170a48e07017ca48e070188a48e070194a4ae0701a4a48e0701b0a48e0701c0a46e0701d0a42e0701e0a3ce0701f0a32e070204a26e070214a1ee070228a16e070240a0ee070254a06e07026c9fee0702889f8e0702a49f0e0702c0a59267a381c0b9398c75dee07030ce671674381c0d039ac3c66b0919ac0c668fe19a3e4668f419a3c4666ee1993ac664e9198b9c660e5197b9065ae2196384656e0194b81c0de294381c0dd293b81c0dc292b81c0dc291b81c0db291381c0da290381c0da28f381c0d928e381c0d928d381c0d928c381c0d928b381c0d9289b81c0d9288b81c0d9287381c0da286381c0da284b81c0db283381c0db282381c0dc280b81c0dd27f381c0dd27db81c0de27cb805ece0179b885dee3176394400000000000000000000000000000000000190c01662e859cb6167acc5a0b0168ab85a2ab168aa45a2a7168a945a2a316828459e9f16727459a9c16626c5929a163a64588981602605769715b25c56297155a5c5d8e0703689f4e070348a0ae070334a1ae070324a2ae070318a38e070308a44e0702fca50e0702eca5ce0702e0a66e0702d0a72e0702bca7ce0702a8a86e070288a8ee070270a98e070264aa0e07025caa8e07025caaee07025cab6e07025cabce07025cac2e070260acae070264acee070268ad4e070268adae070270adee070274ae4e07027cae8e070284aece07028caeee070294af2e0702a0af6e0702a8af8e0702b4afae0702bcafce0702c8afee0702d4b00e0702e0b02e0702ecb02e0702f8b04e070304b04e070314b04e070320b04e070330b04e07033cb02e07034cb02e07035cb00e07036cb00e01bfb986fced1bebd46f6fd71b81c0dc3bd40dd4e070340ef10877b81c0c93bb431e6e070310ee9107bb81c0c03b944df6e0702f4edf167f381c0ba3b6d0a851880b81c0b84b550a851b82381c0b64b3d0a851e83b81c0b44b248614e0702ccec32586381c0b23aeca61ce0702c0eb32d88381c0af3aacca24e0702b8e9f3989b81c0ae38ab81c0ad28b381c0ac28bb81c0ab28c381c0ab28cb81c0aa28d381c0a928d381c0a828db81c0a728e381c0a528e381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨248,256,256,272,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 27446 :=
  Segment.checked (readColumns 256 0x23ae07028ca38e070290a36e070294a32e070298a30e07029ca2ee0702a0a2ce0702a4a2ae0702a8a28e0702aca26e0702b4a24e0702bd0470388b81c0b0451a4e20e0702c91e64387381c0b44a180e1ae0702dd305c386381c0b94e164e14e0702f14056384381c0bf5194ce0ce0703094e50381b81c0c555138e00e0703255c4b37eb81c0cc59124df0e0703416c47379381c0d55d918dd0e07036d824436490c5a04116b9005ba3f171381c03e273b81c03e275b81c03d277b81c03d279381c03d27b381c03d27cb81c03d27eb81c03d280381c03d281b81c03e283381c03e284b81c03f286381c040287b81c041289381c04228a381c04328b381c04528cb81c04628db81c04828eb81c04a28f381c04c290381c04e290b81c051291381c053291b81c056291b81c059292381c05c292381c05f291b81c063291b81c066291381c06a290381c06e28f381c07228db81c07628c381c07a28a381c07f288381c084286b81c089284b81c08e283381c094281b81c09a27fb81c0a127e381c0a827c381c0af27a381c0b8277b81c0c2297471d2e773391c8e07034166114198c3866308198c08662fd198be4660f51983c8660ef197bb465ceb196ba4658e8195b98654e519438c64ee2193384648e0191b80642e0190381c0de28f381c0dd28e381c0dd28d381c0dd28c381c0dc28b381c0dc28a381c0dc289381c0dc287b81c0dd286b81c0dd285381c0dd284381c0de282b81c0de281b80600e017f3805f6e117c3885eae31793905dee61000000000000000000000000000000693105a8c016b2f05aeb916c2d85b2b316cac45b4ae16d2b05b2aa16caa05b2a616ca945b0a316ba845aea016b2785aa9d16a26c5a49a168a6459e98166a5c59696164258588951602545769515b25456095154a585d8e0703689f8e070348a0ce070334a1ee070324a2ce070314a3ce070308a48e0702f8a54e0702eca60e0702e0a6ce0702d4a76e0702c4a80e0702b4a8ae0702a4a92e070290a9ce070280aa4e070278aace070270ab2e070270abae07026cac0e07026cac6e07026cacee07026cad2e070270ad8e070270adee070274ae2e070278ae8e070280aece070288af0e070290af4e070298af6e0702a0afae0702a8afce0702b4b00e0702bcb02e0702c8b04e0702d4b04e0702e0b06e0702ecb08e0702f8b08e070308b08e070314b08e070324b08e070330b08e070340b08e070350b06e070360b06e070370b04e11c0b9c700ee1bfbd86fcfd71b81c0db3be40dd4e07033cef50977b81c0c83bcc35e6e07030ceef117bb81c0bf3ba451f6e0702ecee5177f381c0b83b846a04e0702d8edb1d82b81c0b43b548210e0702c8ecf45a2c9214e0702c12c945a2c9e1ae0702bd2c145a2cae1ee0702b52b946a34c222e0702b12af3589b81c0ab3a8d1a8d3c8a381c0ab48b381c0aa28bb81c0a928c381c0a828cb81c0a828d381c0a728db81c0a628e381c0a528eb81c0a428eb81c0a328f381c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨248,256,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 27484 :=
  Segment.checked (readColumns 256 0x23ce07028ca3ae070290a38e07030d86a538d381c0a728c381c0a828bb81c0a928ab81c0aa289be5f2e0702b0e24e0702b4a22e0702bca1ee0702c4a1ce0702c8a1ae0702d1066f385b81c0b6451a0e14e0702e52063384b81c0bb4a97ce0ee0702f9325b382b81c0c04f160e06e07030d4455380b81c0c653148dfce070329545037db81c0cd57938deee070345684b378b81c0d55c924dd0e07036d804836391859c4516a90c5b6421701045c8e0701049d0e0701009d8e0700fc9e0e0700fc9e6e0700fc9eee0700fc9f4e0700fc9fce0700fca02e0700fca08e070100a0ee070104a14e070104a18e070108a1ee07010ca22e070114a28e070118a2ce070120a30e070124a34e07012ca38e070134a3ae07013ca3ee070148a3ee070150a40e07015ca40e070168a42e070174a42e070180a40e07018ca40e07019ca3ee0701a8a3ae0701b8a38e0701c8a32e0701d8a2ce0701eca26e0701fca20e070210a1ae070224a12e070238a0ce070250a06e070268a00e0702809f8e07029c9f0e0702bc9e8e0702e0a5f2077b81c0c2399461d2e070340e691119a42c66b0519abfc66afa19abd866af219a3bc668ec199ba4666e7199394662e319838465ee0197381c0de296b81c0dd296381c0db295381c0da294b81c0d9294381c0d8293381c0d7292b81c0d6291b81c0d5291381c0d4290381c0d428f381c0d328e381c0d328d381c0d328c381c0d228ab81c0d2289b81c0d2288b81c0d2287381c0d3286381c0d3285381c0d3283b81c0d3282b81c0d4281381c0d4280381c0d527eb81c0d527db81c0d627c381c0d627b381c0d7279b81c0d8278381c0d8277381c0d9275b81c0da274b81c0db273381c0dc271b804000000000000000000000000000000018cb91642d4592b21652bc594ac1652a8594a8165298592a416428858ea1162a805869f16027857a9e15c2785669e156a80401d8e0703689f6e070348a0ce070334a1ce070324a2ce070314a3ae070308a48e0702fca54e0702f0a60e0702e4a6ae0702d8a74e0702c8a7ee0702b8a88e0702a8a92e070298a9ae070288aa4e070278aace070270ab4e07026cabae070268ac2e070264ac8e070264acee070268ad4e070268adae07026cadee070270ae4e070274ae8e070278aeee070280af2e070288af4e070290af8e070298afce0702a0afee0702acb02e0702b4b04e0702c0b06e0702ccb08e0702d8b0ae0702e4b0ae0702f0b0ce070300b0ce07030cb0ce07031cb0ce070328b0ce070338b0ce070348b0ce070358b0ae070368b08e01c2394706ec1c13d0702fc71b81c0db3bfc09d4e070338efd0777b81c0c73be429e8e070308ef50e7c381c0bd3bc441f8e0702e4eed1280381c0b63ba512891482381c0b34b8d0e871684381c0b04b7d0e871886381c0ae4b650e871a87b81c0ac4b4c7624e0702acecd218ab81c0aa3b1d4ea743a1cce672b95c9e4f258b381c0a88afca630e07029ceb72e8cb81c0a63ab4d234e070298e9f3b8db81c0a538e381c0a528e381c0a428eb81c0a428eb81c0a328f381c0a328f381c0a328f381c0a228f381c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨240,248,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 27014 :=
  Segment.checked (readColumns 256 0x238e070298a36e0702a0a34e0702a4a30e0702aca2ce0703198cac38a381c0ae289381c0af288381c0b1287381c0b3285b81c0b4284b81c0b6283b81c0b8282bc9e4e0702e8e08f279381c0bc381381c0be3f9e0e00e070301166d37fb81c0c34919cdfae070315306337db81c0c84e97cdf2e07032d465b37bb81c0ce54160de8e0703455c56378381c0d55a14cdd2e070369765136193c5944d1681305ac4a16d9245c048172381c047274381c047275b81c046277b81c046279381c04527ab81c04527c381c04527db81c04527f381c046280b81c046282381c047283381c047284b81c048285b81c049287381c04b288381c04c289381c04d28a381c04f28b381c05128c381c05328d381c05528db81c05828e381c05a28e381c05d28eb81c06028eb81c06328eb81c06628eb81c06a28e381c06d28db81c07128d381c07528c381c07928b381c07d289b81c081288381c086286b81c08a285381c08f283b81c095282381c09a280381c0a027eb81c0a7299499f2e0702b8e6d1e7ab81c0b639c465e0e070300e751375381c0cd39dc346770719dc04676fb19dbd4676f119dbb4676ea19d39c674e419cb84672e019c381c0dd29bb81c0db29b381c0d929ab81c0d829a381c0d6299b81c0d5299381c0d3298381c0d2297b81c0d0297381c0cf296381c0ce295b81c0cd294b81c0cc293b81c0cb292b81c0cb291b81c0ca290b81c0ca28fb81c0ca28e381c0c928d381c0c928c381c0c928ab81c0c9289b81c0c9288381c0c9287381c0ca285b81c0ca284b81c0ca283381c0cb281b81c0cb280381c0cc27f381c0cd27db81c0ce27c381c0ce27ab81c0cf279381c0d0277b81c0d2276381c0d3274b81c0d4272b81c0d426f3584000000000000000000000000000000000000000000000000001cce0703749f0e070350a04e07033ca14e07032ca24e07031ca32e070310a3ee070304a4ae0702f8a56e0702eca62e0702e0a6ce0702d0a76e0702c0a80e0702aca8ae070298a92e070284a9ce070274aa4e070268aace070264ab4e070260abae070260ac2e07025cac8e07025cacee070260ad4e070260adae070264ae0e07026cae4e070270ae8e070278aece070280af0e070288af4e070290af8e07029cafae0702a4afce0702b0b00e0702bcb02e0702c8b04e0702d4b04e0702e0b06e0702ecb08e0702f8b08e070308b08e070314b08e070324b08e070330b08e070340b08e070350b08e070360b06e070374b06e21c13a8702f21c03e86fd0074b81c0d03bec15dee070324ef70879b81c0c33bcc2df0e0702f8eef41a0c31f8e0702e92eb40a043202e0702d92e73f9fc320ee0702cd2e34ca64a251168b4361b0482381c0b17b7d2e972793c562b0381b81c0ae6b649a4d148a40e06e0702b16d3249244e270281381c0ab5b3d7abd56ab5168b2391c0602e0702a5ec9229140602e0702a12c12090381c0a73aecf67b2d96c7a3ce0702996b33f9fc9644e0702952a941a0cba40e07029129b368fb81c0a438fb81c0a328fb81c0a328fb81c0a228f381c0a228f381c0a228f381c0a228eb81c0a228e381c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨240,248,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 26816 :=
  Segment.checked (readColumns 256 0x23ce070294a38e070298a36e0702a0a34e0702a4a30e0702aca2ce0703198cb95cab1228e0702b8a22e0702c0a1ee0702c4a1ae0702cca1700803d5eae0702d5212f47a381c0b7383bcde6e0702e4e0af279381c0bb381b81c0bd401cce02e0702fd146a380381c0c248990dfce0703152e6037e381c0c74e170df4e070329445937bb81c0cd53958de8e0703455a53378381c0d559944dd2e070369744e3611305924b1679245aa4816d11c5be46171b81c045273b81c044275b81c044277381c043278b81c04327ab81c04327c381c04327db81c04327f381c043280381c044281b81c044283381c045284381c046285381c047286381c048287b81c04a288b81c04b289b81c04d28a381c04f28b381c05128c381c05328c381c05628cb81c05828cb81c05b28d381c05e28d381c06128cb81c06528cb81c06828c381c06b28bb81c06f28b381c07328a381c077289381c07b288381c080287381c084285b81c089284b81c08e283381c094281b81c099280381c0a027eb81c0a627cb81c0ad27ab81c0b629947de2ee773b1d8e874381c0bf69ac61d4e070330e6f1119bc2c6710519c3fc670fa19c3d4670f119c3b4670ea19bba066ee519b38c66ae119ab80668e070374a66e07036ca64e070368a62e070360a60e07035ca5ce070354a5ae070350a58e07034ca54e070348a52e070344a4ee070340a4ce07033ca48e070338a44e070334a40e070334a3ce070334a36e070330a32e070330a2ee070330a28e070330a24e070330a1ee070330a1ae070330a14e070330a10e070334a0ae070334a06e070334a00e0703389fae07033c9f6e07033c9f0e0703409eae0703449e4e0703489dee07034c9d8e0703509d2e0703549cae0703549bcd7100000000000000000000000000000000000000000000000000073b81c0dc27c381c0d3281381c0ce285b81c0ca289b81c0c728d381c0c4290381c0c1293381c0be296381c0bb299381c0b829bb81c0b629eb81c0b32a0b81c0af2a3381c0ac2a5b81c0a82a7b81c0a42a9b81c0a12abb81c09e2adb81c09c2afb81c09b2b1b81c09a2b3381c09a2b4b81c09a2b6381c09a2b7b81c09b2b8b81c09c2ba381c09e2bb381c09f2bc381c0a12bd381c0a32be381c0a62bf381c0a82bfb81c0aa2c0381c0ad2c1381c0b02c1b81c0b32c2381c0b62c2b81c0b92c2b81c0bc2c3381c0bf2c3381c0c22c3381c0c62c3b81c0c92c3b81c0cd2c3381c0d12c3381c0d52c3381c0d92c2b81c0de2c2b90708eb1c1bcc704fb1c0409d2e070340eff0777b81c0c83bec29e6e070308ef70d7c381c0be3bcc3df8e0702e8eef43a1c4202e0702d92eb43a1c460ae0702cd2e742a144a14e0702c12e1289445a2d1188c361b0482381c0ae7b752a952793c562b0381b81c0ac6b5c964b1389c0a04e0702a96d1249244e270281381c0a95b2c8a451188c0602e07029d6c541a0cc6632190c0200e070299abd42a14d269268fb81c0a55ad50e87379bcb23ee0702916ab338fb81c0a33a7512893b8fb81c0a348fb81c0a228fb81c0a2290381c0a1290381c0a1290381c0a1290381c0a028fb81c0a028eb81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨248,256,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 27107 :=
  Segment.checked (readColumns 256 0x8f381c0a328eb81c0a528db81c0a728d381c0a928c381c0ab28b381c0ac28a381c0ae289381c0b0288381c0b1287381c0b3286381c0b5284b81c0b7283b81c0b8282bc9e4e0702e8e06f178b81c0bc3813c5e2e0702fce00e070305087437f381c0c3471b0dfae0703192a6637db81c0c84d988df2e07032d425e37b381c0ce5396cde6e0703495a58377b81c0d659954dcee07036d76533619445944f1679385aa4c16d12c5be4a171b81c049273b81c048275381c048277381c047278b81c04727a381c04727bb81c04727d381c04727eb81c047280381c047281b81c048282b81c049284381c04a285381c04b286b81c04c287b81c04d288b81c04f289b81c05028ab81c05228bb81c05428cb81c05628d381c05928db81c05c28db81c05e28db81c06128e381c06428e381c06828db81c06b28db81c06e28d381c07228c381c07628bb81c07a28a381c07e289381c082287b81c087286381c08c284b81c091283381c096281b81c09c27fb81c0a227e381c0a929749df0e0702c0e691e7a381c0b839bc61dee070308e731274381c0d039d4306750619d400674f919d3d0674f019d3b0674e819d394672e319c380670e070378a6ee070370a6ce070368a6ae070360a68e07035ca66e070354a64e07034ca62e070348a60e070344a5ce07033ca5ae070338a56e070334a54e070330a50e07032ca4ee070328a4ae070324a44e070324a40e070320a3ce070320a38e070320a32e070320a2ee070320a2ae070320a24e070320a20e070320a1ae070320a16e070320a10e070324a0ae070324a06e070328a00e0703289fae07032c9f4e0703309eee0703349eae0703389e4e07033c9dee0703409d6e0703449d0e0703489c8e0703489bed3171381c0de271b81c0de2000000000000000000000000000000000000000000000000076381c0da27d381c0d2282381c0ce286381c0ca289b81c0c628d381c0c3290381c0c0293381c0bd296381c0ba299381c0b729bb81c0b429e381c0b02a0b81c0ac2a3381c0a72a5381c0a22a7b81c09e2a9b81c09b2abb81c09a2ad381c0992af381c0982b1381c0982b2b81c0982b4381c0982b5b81c0982b7381c0992b8b81c09a2b9b81c09c2bab81c09e2bbb81c0a02bcb81c0a22bdb81c0a42beb81c0a62bf381c0a92c0381c0ab2c0b81c0ae2c1381c0b12c1b81c0b42c2381c0b72c2381c0ba2c2b81c0be2c2b81c0c12c3381c0c52c3381c0c82c3381c0cc2c3381c0d02c2b81c0d42c2b81c0d82c2381c0dd2c2388706ea1c13cc702fa71b81c0db3c0401d4e07033cefd0478381c0c73bec1de8e070308ef741a0c21f2e0702f52f340a0421fee0702e52ef2b95c160ae0702d92eb4fa7caa550582b81c0b35b9d3a9d2994c1208e0702c16e1289441208e0702b92dd2793c0e06e0702b12d72592c0a04e0702a92d3249240a04e0702a12cd2391b81c0a73b1c8642e070298ebf1f8fb81c0a53adcf2791d8eb81c0a44abce6731b8db81c0a34a94d66b2793c6632e07028d6953692381c0a2391381c0a2291381c0a2290b81c0a1290381c0a1290381c0a128fb81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨248,256,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 26911 :=
  Segment.checked (readColumns 256 0x90381c0a228f381c0a428eb81c0a628db81c0a728d381c0a928c381c0ab28b381c0c6632b0e28e07031d8eae388b81c0b0287b81c0b2286b81c0ca652fd7eb3485c0200f57ab81c0b5484381c0b72833cde6e0702e4e0af279381c0bb381bc5e2e0702f8e02e070301067037fb81c0c3469a4dfae070315286337db81c0c84d17cdf2e07032d405c37bb81c0ce52960de6e0703455856377b81c0d55914cdcee07036d74513611385924d16712c5a84a16c9245bc47171381c047273381c046274b81c045276b81c045278381c04427a381c04427bb81c04427d381c04427eb81c04527fb81c045281381c046282b81c046283b81c047284b81c048285b81c04a287381c04b288381c04d289381c04e289b81c05028ab81c05228bb81c05428bb81c05728c381c05a28c381c05c28c381c05f28c381c06328c381c06628c381c06928bb81c06d28b381c07028ab81c074289b81c078288b81c07d287b81c081286b81c086285381c08b284381c090282b81c095281381c09b27fb81c0a127e381c0a827c381c0af27a381c0b8298c79dee070308e691774b81c0d039b44066d0a19bc1066efe19bbe066ef419bbc066eec19bba466ee719b39066ae219ab80668e070378a66e070370a64e070368a62e070364a60e07035ca5ee070358a5ce070350a58e07034ca56e070348a54e070340a50e07033ca4ee070338a4ae070334a46e070334a42e070330a3ee070330a3ae07032ca36e07032ca30e07032ca2ce07032ca28e07032ca22e07032ca1ee07032ca18e07032ca14e07032ca0ee07032ca0ae07032ca04e0703309fee0703309fae0703349f4e0703389eee0703389e8e07033c9e2e0703409dce0703449d6e0703489d0e07034c9c8e07034c9bed41071b8040000000000000000000000000000000000000000000000001d8e0703689f4e070348a08e070334a1ae070324a28e070318a36e07030ca42e070300a4ee0702f4a5ae0702eca66e0702e0a70e0702d4a7ae0702cca84e0702bca8ee0702b0a98e0702a0aa0e070294aa8e070288ab0e07027cab8e070274ac0e070270ac6e07026cacee070268ad4e070268adae070268ae0e07026cae4e070270aeae070274aeee07027caf2e070284af6e07028cafae070294afee07029cb00e0702a8b04e0702b0b06e0702bcb08e0702c8b0ae0702d4b0ce0702e0b0ce0702ecb0ee0702fcb0ee070308b10e070314b10e070324b10e070334b10e070344b0ee070354b0ee070364b0ee070378b0ce41c2bac708f41c1bedc6e07036cf050275381c0ce3c0419e0e07031ceff097a381c0c13bec2df2e0702f4ef743a1c2dfce0702e52f342a143208e0702d52ef2b95c62310e874160ae0702c9aeb4fa7caa55178bc160ae0702c1ae52994c5a2d0482381c0ad5b853299289441208e0702ad6db269340e06e0702a52d52592c0a04e0702a12cf2391c0602e07029d2c92291381c0a53b0c8240e070290ebb3d9ec7a3ce07028d2b13a9d4ae571c8e381c0a35a9cc64ae070288e953c91b81c0a2391b81c0a1291381c0a1291381c0a0290b81c0a0290b81c0a0290381c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨240,256,256,320,32768,98304⟩ := (cutF 65536 (cutF 49152 (cutB 288 b0_ok b1_ok) (cutB 288 (cutF 57344 b2_ok b3_ok) (cutF 57344 b4_ok b5_ok))) (cutF 81920 (cutB 288 (cutF 73728 b6_ok (cutA 248 b7_ok b8_ok)) (cutF 73728 (cutA 248 b9_ok b10_ok) (cutA 248 b11_ok b12_ok))) (cutF 90112 (cutB 288 (cutA 248 (cutF 86016 b13_ok b14_ok) (cutF 86016 b15_ok b16_ok)) (cutA 248 (cutF 86016 b17_ok b18_ok) (cutF 86016 b19_ok b20_ok))) (cutB 288 (cutA 248 (cutF 94208 b21_ok (cutB 272 b22_ok b23_ok)) (cutF 94208 b24_ok (cutB 272 b25_ok b26_ok))) (cutA 248 (cutF 94208 b27_ok b28_ok) (cutF 94208 b29_ok b30_ok))))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
