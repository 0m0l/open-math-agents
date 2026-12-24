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
def b0 : Box := ⟨240,256,320,344,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 27753 :=
  Segment.checked (readColumns 256 0x8ab81c0b0288381c0b5285381c0b9282b81c0bd280381c0c127e381c0c427c381c0c727ab81c0ca279b81c0cc278b81c0ce278381c0d0277b81c0d2277381c0d3276b81c0d3276381c0d4276381c0d5275b81c0d6275381c0d6274b81c0d7274381c0d8273381c0d9272b81c0da272381c0dc271b81c0de2572585768d161a205968416a2045bc7e171b81c07c273b81c07a275b81c078277381c076278b81c07527a381c07427bb81c07327d381c07227eb81c072280381c071281b81c071283381c071284b81c071286381c071287b81c072289381c07228ab81c07328c381c07428db81c07528f381c076290b81c078292381c07a293b81c07c294b81c07e295b81c081297381c083298381c086299381c08829ab81c08b29bb81c08e29d381c09129e381c09429fb81c0972a0c4220e07026ce871188b81c09e3a2c4a24e070288e8d1389b81c0a63a445228e0702ace93148a381c0af3a54562ae0702d0e95158abe9f4e0702e5297158abe9f4e0702fd297158abe9f4ed76b81c0c55a648642f675b81c0cc4a648a44f872b81c0d54a6be869af91a6bcc69ae31a6381c0db2a6381c0d62a6381c0d12a5b81c0cd2a5381c0ca2a5381c0c62a4b81c0c32a4381c0c02a3b81c0be2a3381c0bb2a2b81c0b82a1b81c0b62a1381c0b42a0b81c0b22a0381c0b029f381c0ae29eb81c0ac29db81c0aa29d381c0a929c381c0a729b381c0a629a381c0a4299381c0a3298381c0a2297381c0a2295b81c0a1294b81c0a1293381c0a1291b81c0a0290381c0a028f381c0a028db81c0a128c381c0a128ab81c0a1289381c0a2287b81c0a3285b81c0a3284381c0a4282b81c0a5281381c0a627f381c0a727db81c0a827bb81c0aa27a381c0ab278381c0ad276381c0ae273b81c0b026fac85bcb5172381c0b9274381c0bd275381c0c1276381c0c6276b81c0cb276b81c0d0276381c0d5274b81c0dc20000000000000000000000006db105c0bd171381c0b8272381c0b4272b81c0b1273381c0ad273381c0aa273381c0a8273381c0a5272b81c0a2272381c0a0271381c09e27026c5b899169a5c58e94160a4857c8f15da345cae070375768c377381c0da5ea91488a47ab81c0d560291488847db81c0d061a1ce02e07032994bf5facd6685583381c0c964af97cb25920d618e0702c56282388b81c0b158a04e2ae0702c1608038d381c0b058200e3ee0702c16080391b81c0b058200e50e070200a58e070204a60e070208a68e07020ca70e070210a76e070214a7ee070218a84e070220a8ce070224a92e070228a98e07022ca9ee070230aa4e070238aa8e070240aace070248ab2e07024cab6e070254abae070260abce070268ac0e070270ac2e07027cac6e070288ac8e070294acae0702a0acce0702acacee0702b8acee0702c8ad0e0702d4ad0e0702e4ad2e0702f0ad2e070300ad2e070310ad2e070320ad2e070330ad2e070344ad0e070358ad0e070370aceeb1b3caa54ee2b34a652ed70378ec8ed74b81c0d43b1c864300803c1e0e0703356c52190c0200e0703212c1209040200e07030d2bd1f8fb81c0bf3ae47a3ce0702f0eb51d8eb81c0b93ac381c0b62aab81c0b32a9b81c0b12a8381c0af2a6b81c0ad2a5381c0ab2a3381c0aa2a1b81c0a829fb81c0a729db81c0a629bb81c0a6299b81c0a5297381c0a5294b81c0a5292b81c0a5290381c0a528db81c0a628ab81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨240,256,344,368,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27188 :=
  Segment.checked (readColumns 256 0x256e070274a54e070288a50e07029ca4ae0702b0a42e0702c0a34e0702d4a22e0702e0a10e0702f0a04e0702fc9fae07030c9f0e0703189eae0703249e4e0703309dee0703389dae0703449d8e07034c9d6e0703549d4e0703589d2e0703609d0e0703649cee0703689cae07036c9c8e0703709c4e070378800017697162a445a08c16ca205c085172b81c082274b81c080276381c07e277b81c07c279381c07b27ab81c07a27c381c07927db81c07827f381c078280b81c078281b81c078283381c078284b81c078286381c079288381c079289b81c07a28b381c07b28cb81c07d28e381c07f28fb81c081290b81c083292381c085293381c087294b81c08a295b81c08c297381c08f298b81c09129a381c09429bb81c09729d4361ae070268e790e87381c09e39f43e1ee070284e811088381c0a53a144622e0702a0e871188b81c0ad3a244a24e0702c4e8b1289381c0b53a344e26f97cb81c0ba4a3c4e26f97cb81c0c04a44ce671f8fbdde4e07031969120903e1d4e0703352932190be5cae070359294fb1a53e8694f41a5b94696e070370a96e070358a94e070348a94e070338a94e070328a94e070318a92e07030ca92e0702fca90e0702f0a8ee0702e8a8ee0702dca8ce0702d0a88e0702c8a86e0702c0a84e0702b4a82e0702aca80e0702a4a7ce07029ca7ae070298a76e070290a72e070288a70e070284a6ce07027ca68e070278a62e070274a5ee070270a58e070270a54e07026ca4ee07026ca48e070268a44e070268a3ee070268a38e070268a32e070268a2ce070268a26e070268a1ee07026ca18e07026ca12e070270a0ae070270a04e0702749fce0702789f4e07027c9ece0702809e4e0702849dae0702889d0e07028c9bea416f29c5cae0702a49d4e0702b09dae0702bc9e0e0702cc9e4e0702d89e8e0702e89eae0702f89ece0703089ece0703189eae07032c9e8e0703409e4e0703589dae07037880000000000000000000000000000000000015aa61562885c8e0703795a9f376b81c0da57a6cde6e07035d68a65325d1f2e07034d72a6532753a9357fb81c0ce5ea40e08e07033198c763b158ac2612f57ab75ba36212e0702d96c8b387381c0b55aa24e26e0702d1688738bb81c0b359a18e38e0702cd6686390381c0b359a14e4ae0702cd6685394b81c086296b81c087298b81c08729ab81c08829cb81c08929eb81c08a2a0381c08b2a2381c08c2a3b81c08d2a5381c08e2a6b81c08f2a8381c0902a9b81c0922aab81c0932abb81c0952ad381c0972ae381c0992af381c09b2afb81c09d2b0b81c09f2b1b81c0a22b2381c0a42b3381c0a72b3b81c0aa2b4381c0ad2b4b81c0b02b4b81c0b42b5381c0b72b5381c0bb2b5b81c0bf2b5b81c0c22b5b81c0c72b5b81c0cb2b5b81c0d02b5b81c0d52b5b81c0db2b53a86d52c963b8ad2ec70378ad1249240a04f178ba1d0e07034dacf2391c0602e0703312cd2391c0602e0703192c92291381c0c13b1c8642e0702f4ec32090381c0b93afb81c0b62aeb81c0b22adb81c0af2ac381c0ad2ab381c0aa2a9b81c0a82a8b81c0a62a7381c0a32a5b81c0a22a4381c0a02a2b81c09e2a1381c09d29f381c09b29db81c09a29c381c09929a381c098298b81c097296b81c095294381c0942) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨240,256,320,368,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 26042 :=
  Segment.checked (readColumns 256 0x8f381c0ac28c381c0b1289381c0b5286381c0b8284381c0bb282381c0be280b81c0c127fb81c0c327eb81c0c527e381c0c727d381c0c827cb81c0ca27bb81c0cb27b381c0cc27a381c0ce279381c0cf278b81c0d0277b81c0d1277381c0d3276381c0d4275381c0d6274381c0d8273381c0da271b81c0dc2052a5c5648c15da18586811659f45a27a16b9e05ba76171381c074273381c072274b81c071276381c070277b81c06f279381c06e27a381c06d27bb81c06d27d381c06d27eb81c06d27fb81c06d281381c06d282b81c06e284381c06e285b81c06f287381c070288b81c07128ab81c07328c381c07528db81c07828eb81c07a28fb81c07d290b81c07f291b81c082293381c085294b81c088296381c08b297b81c08e298c2210e070244e690a85381c09439b42e16e070260e710c86381c09b39d4361ae07027ce770d86b81c0a339e43a1ce07029ce7d389c4ca65269343e1ee0702b1a7f3399c9e4f0f87bddeee0702c1a81289444220f87c381c0b55a147a3d0c8640e06ff7fbf5fafb7cb81c0bb8a1c86430078b81c0c24a248e470276381c0c94a340dcee07034ce8f001a43f0690f61a4bac692e11a4b81c0db2a4b81c0d72a4b81c0d32a4b81c0cf2a4b81c0cb2a4381c0c82a3b81c0c52a3b81c0c32a3381c0c02a2b81c0be2a2381c0bc2a1381c0b92a0b81c0b72a0381c0b529f381c0b429eb81c0b229e381c0b029d381c0af29c381c0ad29bb81c0ac29ab81c0ab299b81c0a9298381c0a9297381c0a8295b81c0a8294381c0a7293381c0a7291b81c0a7290381c0a728eb81c0a728d381c0a728bb81c0a828a381c0a8288b81c0a9286b81c0a9285381c0aa283b81c0ab282381c0ac280381c0ad27eb81c0ae27d381c0af27b381c0b1279b81c0b2277b81c0b3275b81c0b5273381c0b626f2e05bcbb171b81c0bf273b81c0c3274b81c0c8275381c0ce275b81c0d2275381c0d7274381c0de20000000000000000000000000000000000000000000073b81c0dc278381c0d727bb81c0d427eb81c0d1281b81c0cd284381c0c95528ce1ce07030d6c99389b81c0ba5d250e30e0702e5729138eb81c0b85c23ce42e0702dd6e8d393381c0b65b230e56e0702d96c8b397b81c0b65b22ce68e07022ca70e070230a78e070230a80e070234a88e070238a90e070238a96e07023ca9ee070240aa4e070240aaae070244ab0e070248ab6e070250abae070258ac0e07025cac4e070264ac8e07026cacce070274ad0e07027cad2e070284ad6e070290ad8e07029cadae0702a8adce0702b4adee0702c0ae0e0702d0ae0e0702dcae2e0702ecae2e0702f8ae2e070308ae4e070318ae4e070328ae4e070338ae2e07034cae2e070360ae2e01b83b06def21b74be5ef171381c0dd4b6cbe5ef174b81c0d24b649a4d0381bc5e2e0703316d52592c0a04e0703192d3249240a04e0703092cf2391c0602e0702f92cd2391b81c0ba3b248a44e0702dcec52190b81c0b43b048240e0702c8ebb1e8f381c0b03adc763ae0702b4eb11c8e381c0ac3aab81c0aa2a9381c0a92a7b81c0a72a6381c0a62a4381c0a52a2381c0a42a0381c0a329e381c0a329bb81c0a2298b81c0a2295b81c0a1292b81c0a028db81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨240,256,320,344,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27428 :=
  Segment.checked (readColumns 256 0x8e381c0aa28bb81c0ae289381c0b1287381c0b5285381c0b7283b81c0ba282381c0bc281381c0be280381c0c027fb81c0c227eb81c0c427e381c0c627d381c0d46a31cdf0e0703249ece0703289eae0703309e6e0703349e2e07033c9dee0703449dae0703489d8e673381c0d4375395cae070358dd0e0703654682372b81c0dc569ecd6c7715f9cc58a701659b45a46b16c1a45bc68171381c066273381c065275381c064276b81c063278b81c06227a381c06127bb81c06127d381c06027eb81c06027fb81c060281381c061282b81c061284381c062285381c062286b81c063288381c064289b81c06528ab81c06628c381c06828db81c06a28eb81c06c28fb81c06e290b81c071291b81c073292b81c076293b81c079294b81c07c295b81c07f297381c082298381c085299c2612e070224e6b0a85381c08c39bc2e16e070240e730c86381c09439d4361ae070260e770d86b81c09d39e43a1ce070288e7b3198c964b0e87381c0a759fc9e4f0f87bddeee0702b16812190c09fce0702c5285249241dece0702e12870a78b81c0bf3a2429d8e07031ce8b0873b81c0d23a341068f001a3be8690f11a439c690e01a4381c0db2a3b81c0d72a3b81c0d32a3b81c0d02a3381c0cd2a2b81c0ca2a2381c0c72a1b81c0c52a1b81c0c32a1381c0c02a0381c0be29fb81c0bc29f381c0ba29eb81c0b829db81c0b729d381c0b529cb81c0b329bb81c0b229ab81c0b129a381c0b0299381c0ae297b81c0ae296b81c0ad295b81c0ad294381c0ac292b81c0ac291b81c0ac290381c0ac28eb81c0ac28d381c0ac28c381c0ad28ab81c0ad289381c0ae287b81c0ae285b81c0af284381c0b0282b81c0b1281381c0b227f381c0b327db81c0b427bb81c0b527a381c0b6278381c0b7276381c0b8273b81c0ba26f2ec5babe171b81c0d168b08dcee07031c9d4e0703309d6e0703449d8e0703549d6e0703689cce2100000000000000000000000000000000632e8594b4165ac0594ad1642ac588a915fa9c574a615a290560a215628041d0e0703709e6e0703589f6e07034ca04e07033ca10e070330a1ce07031ca28e0703095ea4522793c9858d381c0ba5d29d4e9d4ea61309368fb81c0b85c240e48e0702dd6e8e394b81c0b65b230e5ce0702d96c8b399381c0b55aa28e6ee0702d56a8a39db81c08b29fb81c08b2a1b81c08c2a3b81c08d2a5b81c08d2a7381c08e2a9381c08f2aab81c0902ac381c0912adb81c0922af381c0932b0381c0942b1b81c0962b2b81c0982b3b81c0992b4b81c09b2b5b81c09e2b6b81c0a02b7381c0a32b8381c0a52b8b81c0a82b9381c0ab2b9b81c0af2ba381c0b22ba381c0b52bab81c0b92bab81c0bc2bb381c0c02bb381c0c32bb381c0c72bb381c0cb2bb381c0d02bb381c0d42bb381c0da2bab886eaee1ba3d06e7349a3d5c4e0703752e53399bd5d0e0703492e132993d5e0e0703292df2793c0e06fa7d3c5e2e070315adb269340e06e0703012d95aad52693269340e06e0702f1ad52592c0a04e0702e12d12492381c0b53b348e46e0702c8ec92291381c0af3b0c8240e0702b4ebf1f8fb81c0aa3ae47a3ce0702a4eb31c8e381c0a73ab46e36e070294ea5198cb81c0a43a7b81c0a32a5b81c0a22a3b81c0a12a1381c0a029eb81c0a029b381c09f297b81c09f294381c09f291381c09f28db81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨240,256,344,368,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27543 :=
  Segment.checked (readColumns 256 0x270e07025ca6ee070274a6ce07028ca68e0702a0a650984b81c0ac390381c0af289b81c0b3286b81c0b6284381c0b9282381c0bc280b81c0be27f381c0c127db81c0c327cb81c0c627c381c0c827b381c0ca27a381c0cc279381c0ce278381c0d86c340ddce070365b2d2376381c0da6d350dd4e07036db6d96cb591cee0703649c8e07037093a92156a1456c8015e9ec588771659d45a27216b9c05b86e1701b05cae0701ac9d0e0701a89d8e0701a49dee0701a09e4e07019c9eae07019c9eee0701989f4e0701989fae0701989fee07019ca04e07019ca08e0701a0a0ee0701a4a14e0701a8a18e0701aca1ee0701b0a24e0701b8a28e0701c0a2ce0701c8a2ee0701d0a32e0701dca36e0701e4a38e0701f0a3ce0701fca40e070208a44e070214a4ce070220a530482381c08c39641a0ce07023ce5f0783b81c093398c2210e07025ce650984b81c09b399c2612e07027ce6b2f97caa551f8fc2a14e07028da6d2b95c82410b85bd5eae0702a1a711f8fc1a00e0702b52752291429f4e0702cd2792492435eae0702e527d0e78381c0c03a0435d8e070320e850a73b81c0d23a1c18689011a2bec68af21a33a068ce11a3381c0dc2a3b81c0d72a3b81c0d32a3b81c0d02a3b81c0cc2a3381c0c92a3381c0c62a2b81c0c32a2b81c0c12a2381c0be2a1b81c0bc2a1381c0ba2a0b81c0b82a0381c0b629f381c0b429eb81c0b229e381c0b029d381c0ae29cb81c0ad29bb81c0ab29ab81c0aa299b81c0a9298b81c0a8297381c0a7296381c0a7294b81c0a6293b81c0a6292381c0a6290b81c0a528fb81c0a528e381c0a528cb81c0a528b381c0a5289b81c0a6288381c0a6286381c0a6284b81c0a7283381c0a8281381c0a827f381c0a927db81c0aa27bb81c0aa279381c0ab277381c0ac274381c0ad26f2b85bcb0172381c0b3275381c0b7276b81c0ba278381c0be279381c0c2279b81c0c627a381c0c927a381c0cd27a381c0d2279b81c0d7277b81c0de2000000000000000000000000000000000000000073b81c0dc279381c0d727d381c0d3280381c0d0283381c0cd286381c0ca289381c0c728bb81c0c228e381c0bd290b81c0bf5fadd6eb359ab95c9d693381c0bc5e25ce56e0702e97494398381c0b95ca48e68e0702e5729139cb81c0b95ca44e7ae070244a82e070244a8ae070244a92e070248a98e070248aa0e070248aa6e07024caace07024cab4e070250abae070254abee070258ac4e070260ac8e070264acce07026cad0e070274ad4e07027cad8e070284adce07028cae0e070294ae2e0702a0ae6e0702a8ae8e0702b4aeae0702c0aece0702d0aece0702dcaeee0702ecaeee0702f8af0e070308af0e070318af0e070328af0e070338af0e07034caf0e070364af0e01bbbb46eef31bb4d66af471381c0dd4bacd268f374b81c0d14ba4aa550582bc9e4e0703256e52994c1208e07030d2e3289441208e0702f92e1289441208e0702e92dd2793b81c0b53b649a4ce0702c8ed52592b81c0ae3b449248e0702acecd2391b81c0a83b248a44e070298ec32090381c0a33afb81c0a12ae381c09f2acb81c09d2ab381c09b2a9b81c0992a7b81c0972a6381c0952a4381c0942a2381c0922a0b81c09029e381c08e29c381c08b298b81c0892) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨240,256,368,392,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27538 :=
  Segment.checked (readColumns 256 0x26ee070244a6ee070258a6ee070268a6ee07027ca6ce07028ca6ce07029ca6ce0702aca6ae0702bca6ae0702cca690a85381c0b739a42a14e0702e8e670984b81c0be399c5a04e070304e652592c65f6e0703112631a7b381c0c739846de4e070328e5b1c77b81c0cd394c81d8e070340dd4e07034c9d0e0703549cee07035c9cce0703649c8e07036c9c4e070374800000001769e164a585a89116e2345c4e0702289cce07021c9d4e0702149dae0702109e0e0702089e6e0702049ece0702009f0e0702009f6e0702009fce070200a02e070200a08e070200a10e070200a16e070204a1ce070208a22e070210a28e070218a2ce070220a32e070228a36e070230a3ce070238a42e070244a48e07024ca50e070258a56e070260a5f0783b81c09b39942612e070278e6b0a85381c0a139bc2e16e070290e730c86381c0a839dc361ae0702ace7b0e87381c0af39f43e1ee0702cce7f0f87bddeee0702dd28110883e1f0e0702f1283108841208fe7f3e1f0e070305a84fa77b81c0c73a1c7e3efb74b81c0ce4a248240fc72381c0d64a33f468cfb1a3bd868ee81a3b81c0dd2a4381c0d82a4381c0d32a4381c0cf2a4381c0cb2a4381c0c72a4381c0c42a3b81c0c12a3b81c0bd2a3b81c0ba2a3381c0b72a3381c0b42a2b81c0b12a2381c0af2a2381c0ac2a1381c0aa2a0b81c0a82a0381c0a629fb81c0a429eb81c0a229e381c0a029d381c09e29c381c09c29b381c09b29a381c09a299381c099297b81c098296b81c097295381c097294381c096292b81c095291381c09528fb81c09528e381c09428cb81c09428b381c094289b81c094287b81c094286381c094284381c095282381c095280b81c09527eb81c09627c381c09727a381c097277b81c098274b81c09926fa685be9c172b81c09e275b81c0a0278381c0a2279b81c0a527b381c0a827c381c0ab27d381c0ae27e381c0b127eb81c0b427f381c0b727fb81c0bb27fb81c0bf27fb81c0c327f381c0c727eb81c0cc27db81c0d127bb81c0d82783844000000000000000000000000000000001c8e0703789d6e07036c9e2e0703609eee0703549f8e070348a02e07033560a1383381c0c85ba68e16e0703399cbb5da5921ee0702e5729238a381c0b85c240e30e0702dd6e8e38eb81c0b75ba34e42e0702dd6e8d393381c08c295381c08d297381c08d299381c08e29b381c08e29d381c08f29eb81c08f2a0b81c0902a2381c0912a4381c0912a5b81c0922a7381c0932a8b81c0952a9b81c0962ab381c0982ac381c09a2ad381c09b2ae381c09d2af381c09f2b0381c0a12b0b81c0a32b1b81c0a62b2b81c0a82b3381c0ab2b3b81c0ae2b4381c0b02b4b81c0b32b5381c0b72b5b81c0ba2b6381c0be2b6381c0c22b6b81c0c62b6b81c0ca2b6b81c0cf2b6b81c0d42b6b81c0db2b6ba86d8ed1b64ae56eb70378ed72592c0a04f178ba1d0e070349ad52592c0a04e07032d2d3249240a04e0703152d12492381c0c03b348e46e0702ececb2291381c0b73b1b81c0b32b0b81c0b02afb81c0ac2aeb81c0a92adb81c0a62ac381c0a42ab381c0a12a9b81c09f2a8b81c09c2a7381c09a2a5b81c0982a4b81c0962a3381c0942a1b81c0932a0381c09129eb81c08f29d381c08d29bb81c08b299b81c08a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨240,256,392,416,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 28077 :=
  Segment.checked (readColumns 256 0x9f381c08929fb81c08d2a0381c0922a0381c0962a0b81c09a2a0b81c09e2a0b81c0a22a1381c0a62a1381c0a92a1381c0ad2a1b81c0b12a1b81c0b42a1c4622e0702e0e871188b81c0bb3a244a24e0702fce871188be1f0e0703092872391c4e27037e381c0c55a141de8e070324e830778381c0cc3a041dd8e07033ce7d0774b81c0d239ec8a450773381c0d649dc21c8e070364e750771381c0dd39c41466d0219a400662ff1973fc6550019341063d0a10000061a7c59c9816c24c5be90172381c08e273b81c08c275381c08b276b81c08a278381c089279b81c08927b381c08827cb81c08827e381c08927fb81c08a281381c08c282381c08d283381c08f284381c091285b81c093286b81c095287b81c097289381c09928ab81c09b28d381c09e290442210080381c0a0492c4e270281381c0a3494c1208e070294e590683381c0a8397c1e0ee0702ace630884381c0af399c2612e0702c8e6b0a85381c0b639b42e1700803d5eae0702e96711b8dc32190582c0602fe7c381c0be79cbfde4e07030ce771d8ebfddae0703212791e8f401d0e07033d27d1f8fc01c8e07035d27f001a03f4682f81a13b0686e01a1b81c0d92a2381c0d52a2381c0d12a2381c0cd2a2b81c0c92a2b81c0c62a2b81c0c22a2b81c0bf2a2381c0bc2a2381c0b92a2381c0b62a2381c0b32a1b81c0b02a1381c0ad2a1381c0aa2a0b81c0a82a0381c0a529fb81c0a329f381c0a029eb81c09e29db81c09d29d381c09b29c381c09929b381c09829a381c097298b81c096297b81c095296381c094295381c093293b81c092292381c091291381c09128fb81c09028e381c09028c381c09028ab81c08f289381c08f287381c08f285b81c08f283b81c08f281b81c08f27fb81c08f27d381c09027ab81c090278381c090275381c09126fa485be93173381c095276b81c097278b81c09927ab81c09b27cb81c09d27e381c09f27f381c0a2280381c0a4281381c0a7282381c0aa282b81c0ac283381c0af283b81c0b2284381c0b5284381c0b9284381c0bc284381c0c0283b81c0c4282b81c0c8281b81c0cd280381c0d327e381c0da27939040000000000000000000000000001c8e0703789d2e07036c9dee0703649e6e07035c9f0e0703549fae070348a04e07033ca0ce07032ca16e070318a1ee0703015ea738a381c0bf5fabd5e9e48c381c0bd5eab1589a48eb81c0bc5e260e42e0702ed7696393381c096295381c096297381c096299381c09529b381c09529d381c09529eb81c0962a0b81c0962a2b81c0962a4381c0972a5b81c0972a7381c0992a8b81c09a2a9b81c09b2aab81c09d2ac381c09f2ad381c0a02ae381c0a22af381c0a42afb81c0a62b0b81c0a82b1b81c0aa2b2381c0ad2b3381c0af2b3b81c0b22b4381c0b52b4b81c0b82b5381c0bb2b5b81c0be2b6381c0c22b6b81c0c62b6b81c0ca2b7381c0cf2b7381c0d42b7381c0da2b73a46dd2d96bb4adaeb70378adb49a4c9a4d0381bc5e2e070349ad9269340e06e0703292d72592c0a04e0703112d52592b81c0bf3b4c9248e0702e8ecf2391b81c0b63b3381c0b12b2381c0ae2b1381c0aa2b0381c0a72af381c0a42ae381c0a12ad381c09e2abb81c09b2aab81c0982a9b81c0962a8381c0942a7381c0912a5b81c08f2a4b81c08d2a3381c08b2a1b81c0892a0b81c08729f381c08529db81c0832) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨240,256,368,416,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26331 :=
  Segment.checked (readColumns 256 0xa0b81c08b2a0b81c0912a1381c0972a1b81c09d2a1b81c0a22a2381c0a62a2381c0ab2a2381c0ae2a2c4a24e0702c8e8b1289381c0b63a2c4a24e0702e4e8d1389be5f2e0702f128d2c9644e08e0702fd28b167f381c0c23a245df4e070314e87177b381c0c83a1461e6e070328e811978b81c0cd39f4e673359acb2591b77b81c0cf69dcb2591d76b81c0d249cc7dd6e070350e6f1f74b81c0d639ac79cee070364e691c72381c0dc399c5c6651219745464b1c1000000582645789016222c596871692105b08116e9fc5c4e0701f89cae0701f49cee0701f09d4e0701f09dae0701f09dee0701f09e4e0701f09eae0701f09eee0701f09f4e0701f89fae0702049fee07020ca02e070214a04e070220a08e070228a0ae070234a0ce07023ca0ee070248a10e070250a12e07025ca12e070268a12e070274a12e070280a12e07028ca0ee070298a3f1082381c0a9391c3e02e0702b4e4b0e7eb81c0b1393c39f4e0702d4e552391c72390f7b381c0ba59747e3f1079381c0bf499441dce070310e6b0e75b81c0cb39cc2dcce070350e770619ec0067efa1a03c4682e61a1380684e070368a86e070358a88e070348a88e070338a88e07032ca88e070320a88e070310a88e070304a88e0702f8a88e0702eca88e0702e0a86e0702d4a86e0702cca84e0702c0a82e0702b4a80e0702aca7ee0702a4a7ae07029ca78e070298a74e070290a72e070288a6ce070284a68e070280a64e07027ca5ee070278a5ae070274a54e070274a4ee070270a4ae070270a44e07026ca3ee07026ca38e07026ca32e07026ca2ae07026ca24e07026ca1ee07026ca16e07026ca10e07026ca08e07026ca00e0702709f8e0702709f0e0702749e6e0702749dce0702789d2e07027c9bea016f2885cae0702909d6e0702989dee0702a49e4e0702b09eae0702bc9eee0702c89f2e0702d49f4e0702e09f6e0702f09f8e0702fc9fae07030c9f8e07031c9f8e07032c9f6e0703409f2e0703589eae070374800000000000000000000000000000000001cce0703709dae0703609e6e0703549f0e07034c9fae070344a04e07033ca0ce070334a16e070328a20e070320a2ae070310a32e070300a3ce0702eca46e0702c8a4ee070298a58e070284a60e070278a6ae070274a72e070270a7ae07026ca82e070268a8ae070268a92e070268a9ae070264aa0e070268aa6e070268aaee070270ab2e070274ab8e070278abce070280ac0e070284ac4e07028cac8e070294acce070298ad0e0702a0ad4e0702a8ad6e0702b4adae0702bcadce0702c8adee0702d0ae2e0702dcae4e0702e8ae6e0702f4ae6e070300ae8e070310aeae070320aeae070330aeae070344aeae070358aeae070374aeaeb1babc06e93198bbdc4e0703752e7309843a1cfd7ebd5eaf178bbddeed76381c0d19b94a65304823c9e4e0703256e3289441208e07030d2e1289441208e0702f92df2793b81c0b93b6c9a4ce0702d4ed92693381c0b13b5381c0ad2b4381c0aa2b3381c0a72b2381c0a42b1381c0a12afb81c09f2aeb81c09c2ad381c09a2ac381c0982aab81c0952a9381c0932a8381c0912a6b81c08e2a5381c08c2a3b81c08a2a2381c0872a0381c08429db81c0812) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨240,256,368,392,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28266 :=
  Segment.checked (readColumns 256 0xa1b81c0892a1b81c08f2a2381c0942a2b81c09a2a3381c09f2a3381c0a32a3c4e26e07029ce91148a381c0ab3a4c5228e0702bce93148a381c0b23a54562ae0702d8e95329946a12e0702e52971c81b81c0bc3a5471fce0702fce951d7db81c0c23a4c75f0e070314e911e7ab81c0c73a3cce671f79b81c0ca4a347de2e070334e8b1f77381c0cf3a2479d8e070348e871c75381c0d53a1465cee07035ce831672381c0db3a044867f0e19ec3c6751019b4494c91299455648829646976822611f85927b1681e05ac7516d9cc5c072172381c070273b81c06f275381c06e276b81c06e278381c06d279381c06d27ab81c06d27bb81c06d27d381c06e27e381c06e27f381c06f280b81c070281b81c071283381c072284381c074284b81c076285b81c079286381c07b286b81c07d287381c080287b81c083288381c086288381c089288b81c08c288b81c08f288381c092288381c096287381c09928f45a16e070274e431583b81c0a1391c5606e070298e4b2190c763b167fb81c0aa594c8241187db81c0af497465eee0702d0e651879b81c0ba39b455dee070304e731276381c0c839e439cee070348e7d0919fc0c680fd1a0bd4684eb1a1b8c686e070374a88e070364a88e070354a8ae070344a8ae070338a8ae070328a8ae07031ca8ae070310a88e070304a88e0702f8a86e0702eca86e0702e4a84e0702d8a82e0702d0a80e0702c8a7ee0702c0a7ce0702b8a78e0702b0a76e0702a8a72e0702a4a70e07029ca6ce070298a68e070294a62e070290a5ee07028ca5ae070288a54e070284a4ee070284a4ae070280a44e070280a3ee070280a38e07027ca32e07027ca2ce07027ca26e07027ca1ee07027ca18e07027ca10e070280a0ae070280a02e0702809fae0702849f2e0702849e8e0702889dee0702889d2e07028c9bea416f2985cae0702a09d6e0702a89dee0702b49e6e0702c09ece0702cc9f0e0702d89f4e0702e49f6e0702f49f8e0703009fae0703109fae07031c9fae07032c9f8e0703409f4e0703549eee0703709dce810000000000000000000000000000000000073b81c0dc278b81c0d727c381c0d327f381c0d1282381c0cf285381c0cc287b81c0ca28a381c0c728cb81c0c428f381c0c0291b81c0bb294381c0b4296b81c0a8298b81c0c06027ce6ce070270a74e07026ca7ce070264a84e070264a8ce070260a94e070260a9ae07025caa2e07025caa8e07025cab0e070260ab6e070260abce070268ac0e07026cac6e070270acae070278acee07027cad2e070284ad6e07028cadae070294adee07029cae0e0702a4ae4e0702b0ae6e0702b8ae8e0702c4aeae0702d0aece0702dcaeee0702e8af0e0702f8af2e070304af2e070314af4e070324af4e070338af4e070348af4e070360af4e01bcbb46f2f31bc4d66af271381c0dd4bbcd268f274b81c0d04bb4ae570582bc9e4e0703216eb2a954160ae0703092e92a954160ae0702f52e72994c1208e0702e12e32894381c0b33b84a250e0702bcedd2793b81c0ab3b6381c0a82b5381c0a52b4381c0a22b2b81c09f2b1b81c09c2b0b81c0992af381c0972adb81c0952ac381c0922aab81c0902a9381c08e2a7b81c08b2a6381c0892a4b81c0862a3381c0842a1381c08129eb81c07f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨240,256,392,416,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28940 :=
  Segment.checked (readColumns 256 0x292e070204a96e070218a98e070228a9ae07023ca9ce070250a9ee070264aa0e070274aa2e070284aa4e070294aa7198cb81c0a93aa46a34e0702b4eab1a8d381c0b03aac6a34e0702d0eab1a8d3f5fae0702dd2ad1b8dc3218fd7eb81c0bb5aacc6631f8fc5a2d0e7fb81c0be6aac3df4e070304eab43a1cca650f7b381c0c55aa441e4e070320ea93299441dee07032d2a71076b81c0ce3a943dd4e070348ea50d74381c0d63a8c25c8e070368ea1051a7c0069cfd1a6bec696f91a4be068ef81a2be4686fb52260a80fd59a30a7aff5e21ca750261a08a6f05651fca6709681f0a5d0d6a9e8a4f146d1e09be77171b81c076273381c075274381c075275381c074276b81c074277b81c075279381c07527a381c07627b381c07627cb81c07827db81c07a27e381c07c27f381c07e27fb81c080280381c082280b81c085281381c088281b81c08a281b81c08d282381c090281b81c093281b81c096281381c099280b81c09d280381c0a027f381c0a427e381c0a827d381c0ad27bb81c0b127ab81c0b6279381c0bc277b81c0c2295c71d6e070324e651473b81c0d339b4346710719d400678f819ebb867ce619fb80680e07036ca82e07035ca82e07034ca84e070340a84e070330a84e070324a84e070318a84e07030ca84e070300a84e0702f4a82e0702e8a82e0702dca82e0702d4a80e0702c8a7ee0702c0a7ce0702b4a7ae0702aca78e0702a4a76e07029ca72e070294a6ee070290a6ae070288a66e070284a62e070280a5ee07027ca58e070278a54e070274a4ee070274a48e070270a44e07026ca3ee07026ca38e07026ca32e070268a2ae070268a24e070268a1ce070268a16e070268a0ee070268a06e0702689fee0702689f4e0702689ece0702689e0e07026c9d4e07026c9be9c16f2745cce07027c9d8e0702849e2e07028c9eae0702989f0e0702a09f6e0702ac9fce0702b4a00e0702c0a04e0702cca06e0702d8a0ae0702e4a0ce0702f0a0ce0702fca0ce070308a0ce070318a0ae070328a08e07033ca04e0703509fee0703689f4e21000000000000000000000000000000073b81c0dc277b81c0d727b381c0d427e381c0d1280b81c0cf283381c0cd285b81c0cc288b81c0ca28b381c0c828db81c0c628fb81c0c3292381c0c0294b81c0bc297381c0b7299381c0b229bb81c0ad29db81c0a829fb81c0a42a1b81c0a22a3b81c0a02a5b81c09e2a7381c09e2a9381c09d2aab81c09d2ac381c09d2adb81c09e2af381c09f2b0381c0a02b1b81c0a12b2b81c0a32b3b81c0a42b4b81c0a62b5b81c0a82b6b81c0a92b7b81c0ac2b8381c0ae2b9381c0b02b9b81c0b32ba381c0b52bab81c0b82bb381c0bb2bbb81c0be2bc381c0c22bcb81c0c62bcb81c0c92bd381c0ce2bd381c0d22bdb81c0d82bdb806f4ec1bd3c86f5369b3c9c4e0703752f3359abc5d4e0703412f12c9641a0cf379b81c0c85bbcae570582b81c0c14bb4ae570582b81c0bb4bacaa54e0702d8ee92a95381c0b23b94a652e0702b4ee32894381c0a93b7b81c0a52b6b81c0a22b5b81c09f2b4b81c09b2b3381c0982b2381c0952b1381c0932afb81c0902ae381c08d2ad381c08b2abb81c0882aa381c0852a8b81c0832a7381c0802a5b81c07d2a4381c07b2a2381c0782) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨240,248,320,368,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26621 :=
  Segment.checked (readColumns 256 0x238e0702aca2ee0702b8a26e0702c4a20e0702cca1ae0702d8a14e0702e0a10e0702e8a0ce0702f0a08e0702f8a06e070300a02e0703049fee070349a4c337eb81c0c527db81c0d369b18df2e0703209eee0703289eae07032c9e6e0703349e2e07033c9dee0703449dae07034c9d6e0703549d2e472381c0d8492391cae07036d4c7e3599e0576741609c058e6d1669ac5a66916c19c5ba651701905cae0701889d0e0701849d6e0701849dce0701809e2e07017c9e8e07017c9ece07017c9f2e07017c9f6e07017c9fce07017ca00e070180a06e070180a0ae070184a10e070188a16e07018ca1ae070190a20e070198a26e0701a0a2ae0701a8a2ce0701b4a30e0701bca32e0701c8a36e0701d4a38e0701e0a3ae0701eca3ee0701f8a42e070204a4b0281381c085393c0e06e070220e530482381c08c3954160ae070240e570582b81c094395c160ae070260e570582b81c09c396c964b1d8ec3a12e0702856612391c5e04e0702992671a7f381c0ab39b465f2e0702c4e73177ab81c0b739e451e2e0702f8e7d1076b81c0c63a0429d0e070344e83041a13f4686f41a23ac688e51a2b8068ae070370a8ae070360a8ae070354a8ae070348a88e07033ca88e070334a86e070328a84e070320a82e070318a80e070310a7ee070308a7ce070300a7ae0702f8a78e0702f0a74e0702eca72e0702e4a6ee0702e0a6ce0702d8a68e0702d4a64e0702d0a60e0702cca5ce0702c8a58e0702c4a52e0702c4a4ee0702c0a48e0702c0a44e0702c0a3ee0702c0a38e0702c0a34e0702c0a2ee0702c0a28e0702c0a22e0702c4a1ce0702c4a16e0702c8a10e0702c8a0ae0702cca02e0702d09fce0702d49f6e0702d89eee0702dc9e6e0702e49e0e0702e89d8e0702ec9cee07033d9ebd36fafc5c4e0703089cee0703189d2e0703249d6e0703349d8e0703489d8e0703589d4e070370800000000000000000000000000000000000000000001cae0703749e2e0703589f2e070348a00e07033ca0ee070330a1ae070324a24e07031ca30e07030ca3ae0702fca44e0702e8a4ee0702cca58e0702fd7e9e398b81c0bc5e260e6ce0702ed769539db81c0ba5d24ce7ee0702e572923a1b81c0b95ca44e8ee070244a96e070248a9ee070248aa6e070248aace07024cab4e07024cabae070250ac0e070254ac6e070258acae070260ad0e070264ad4e07026cad8e070274adce07027cae0e070280ae4e07028cae6e070294aeae0702a0aece0702acaeee0702b8af0e0702c4af2e0702d0af2e0702dcaf4e0702ecaf4e0702f8af6e070308af6e070314af6e070324af6e070334af6e070344af4e070358af4e07036caf2e21bc3b46f0f41bb3e1d0e070348eeb369b3e1dce0703292e92a954160afb7dbc9e4e070315ae52994c1208e0703012e34ca64a2510482381c0bb5b7c9e4f0381b81c0b84b6c9a4d0381b81c0b44b5c964ae0702c4ed32492381c0af3b3c8e46e0702b0ecb2291381c0aa3b148642e0702a0ebf1f8fb81c0a73ae47a3ce070294eb31c8e381c0a43aac6a34e07028cea3188c381c0a23a6c5a2ce070284e91148a381c0a03a1c4622e07027ce770d86b81c09f398b81c09f294381c09e291b81c09e28f381c09e28cb81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨248,256,320,368,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 26607 :=
  Segment.checked (readColumns 256 0x246e07028ca3ce0702a0a32e0702b0a2ae0702bca22e0702c8a1ce0702d0a16e0702dca12e0702e4a0ce0702eca0ae0702f4a06e0702fca02e0703049fee07030c9fae07034da6c537db81c0d369b18df2e0703209eee0703289eae070359acd168b2d1e6e0703349e2e07033c9dee0703449dae07034c9d6e874395cae0703551d0e0703609c8e07037142853579f056e7815f1d0588711651b85a06b16a9a45b46816f9985c6e0701949cce07018c9d4e07018c9dae0701889e0e0701849e4e0701849eae0701809eee0701809f4e0701809f8e0701849fee070184a02e070188a08e07018ca0ce070190a12e070194a18e070198a1ee07019ca22e0701a8a26e0701b0a2ae0701b8a2ce0701c4a2ee0701d0a32e0701d8a34e0701e4a36e0701f0a3ae070200a3ce07020ca430080381c08639240a04e070228e4d0381b81c08d393c0e06e070244e4f0381b81c095393c0e06e070264e4d148a40e06e07027924d1e8f45a0ce0702892571e80b81c0a7398475f8e0702b4e691b7c381c0b239bc61e8e0702e4e751478381c0c039e43dd8e070320e7d0973b81c0d43a0408682fb1a13cc684ea1a1b90686e01a2381c0db2a2381c0d82a2381c0d42a2381c0d12a2381c0cf2a1b81c0cc2a1381c0ca2a0b81c0c72a0b81c0c52a0381c0c329fb81c0c129f381c0bf29e381c0bd29db81c0bb29d381c0ba29c381c0b829bb81c0b729ab81c0b529a381c0b4299381c0b3298381c0b2297381c0b1295b81c0b0294b81c0b0293381c0af292381c0af290b81c0af28fb81c0ae28e381c0ae28cb81c0ae28b381c0af289b81c0af288381c0af286b81c0b0285381c0b0283b81c0b1282381c0b2280b81c0b327eb81c0b427d381c0b527b381c0b6279b81c0b7277b81c0b8275b81c0b9273381c0bb26faf45c8e0702fc9d0e07030c9d6e0703189dae0703289dce0703389dce0703489dce07035c9d8e07037480000000000000000000000000000000000000000001d0e07036c9e6e0703549f6e070348a02e070338a0ee070330a1ae070324a26e070318a30e07030ca3ce070300a46e0702eca50e0702d4a5ae07030984a3399381c0bd5ea68e6ce0702ed769639db81c0ba5d250e7ee0702e974933a2381c0932a4381c0932a6381c0932a8381c0932a9b81c0932abb81c0932ad381c0942aeb81c0952b0381c0952b1b81c0972b3381c0982b4381c09a2b5381c09b2b6b81c09d2b7b81c09f2b8b81c0a12b9381c0a32ba381c0a52bb381c0a82bbb81c0aa2bc381c0ae2bcb81c0b12bd381c0b42bd381c0b72bdb81c0bb2bdb81c0be2be381c0c22be381c0c52be381c0c92be381c0cd2be381c0d12bdb81c0d62bdb81c0db2bd38c6f4ee1bcbd5c4e070370ef1379bbddd2e0703412ed369b3d9e0e0703252eb2a954160af279381c0c35b9ca6530482381c0be4b94a6530482381c0ba4b84a2510482381c0b74b749e4ee0702ccedb2693381c0b03b5c964ae0702b8ed12492381c0ab3b348e46e0702a4ec72190b81c0a73b0c8240e070294ebd1f8fb81c0a43ad4763ae070288eaf1b8db81c0a13a9b81c0a02a846230e07027ce97158ab81c09e3a344e26e070278e831088381c09d39d381c09d299381c09c295381c09c292381c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨240,248,320,344,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 27610 :=
  Segment.checked (readColumns 256 0x238e0702a0a32e0702aca2ce0702b4a26e0702bca20e0702c4a1ae0702d0a16e0702d8a12e0702dca10e0702e4a0ce0702eca08e0702f4a04e0702fca00e070345a2c137f381c0c327e381c0c527d3cde6ed76b81c0d369b359ac667c3c9e4ec76381c0d46a3399cc867b3add6e070355aad0683359aca67a3a9d4e070334de6e974b81c0cf4b1e51e2e0703453e72377b81c0d4539b4dd8e07035d5c69373b81c0db5b198d7c631629845965e1689745ae5b16e1645c058172b81c057274381c056276381c055277b81c054279381c05427ab81c05427c381c05427db81c05427f381c054280b81c054281b81c054283381c055284381c056285b81c057286b81c058287b81c059289381c05b28a381c05c28b381c05e28cb81c06028d381c06228db81c06528e381c06728eb81c06a28f381c06d28fb81c070290381c073290b81c076291381c07a29240a04e0701f4e4b0281381c08139340e06e070214e4d0381b81c089392c0a04e070234e3b1889b81c092385b81c097283381c09c281381c0a1298c91fce07029ce6b207d381c0ad39c471ece0702d0e771879381c0bb39ec51dce070310e7f0e74b81c0d03a0420683011a0be4684f11a13a8686e51a1b84684e070374a84e070368a84e07035ca82e070354a82e070348a80e070340a80e070334a7ee07032ca7ce070324a7ae07031ca78e070314a76e07030ca74e070304a70e070300a6ee0702f8a6ce0702f4a68e0702eca66e0702e8a62e0702e4a5ee0702e0a5ae0702dca56e0702d8a52e0702d8a4ce0702d4a48e0702d4a44e0702d4a3ee0702d0a3ae0702d0a34e0702d0a2ee0702d0a2ae0702d4a24e0702d4a1ee0702d4a18e0702d8a12e0702d8a0ce0702dca06e0702e09fee0702e49f8e0702e89f0e0702ec9eae0702f09e2e0702f49dae0702f89d0e070341a0bf36fb045c4e0703109cee0703209d4e0703309d8e07033c9d8e07034c9d8e0703609d2e010000000000000000000000000000000000000000000072b81c0dd27a381c0d527eb81c0d1282b81c0ce286381c0cb289381c0c828c381c0c528f381c0c1292381c0be294b81c0b9297381c0b3299b81c0c361a94e70e0702f57a9a39eb81c0bb5da58e82e0702e974933a2b81c0b95ca48e94e0702e572923a7381c0922a8b81c0922aab81c0922acb81c0932ae381c0932afb81c0942b1381c0952b2b81c0962b4381c0972b5381c0982b6b81c09a2b7b81c09b2b8b81c09d2b9b81c09f2bab81c0a22bb381c0a42bc381c0a72bcb81c0a92bd381c0ac2bdb81c0af2be381c0b22beb81c0b52bf381c0b92bf381c0bc2bfb81c0c02bfb81c0c32bfb81c0c72bfb81c0cb2bfb81c0cf2bfb81c0d32bfb81c0d82bf381c0dd2bf3906faef1be3d86f6fb74381c0d13bccee76fd77381c0c94bc4ea74fd7a381c0c34bbcae570582bedf6f279381c0be6bacaa550582b81c0b94b9d3a9d2994c1208e0702d56e3289441208e0702c92df2793c0e06e0702bd2db269340e06e0702b12d72592b81c0a93b449248e07029cecd2391b81c0a53b1c8642e07028cec12090381c0a13ae47a3ce070280eb11c8e381c09f3aa46a34e070278ea1188c381c09d3a54562ae070270e871188b81c09c39bb81c09c295381c09c292b81c09c291381c09c28fb81c09d28db81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨240,248,344,368,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 28207 :=
  Segment.checked (readColumns 256 0x274e070268a70e070278a6ce070288a56e070298a40e0702a4a32e0702b0a28e0702bca20e0702c4a18e0702d0a12e0702d8a813b83381c0b939fcf208e0702ece04e0702f49fee0703009fae0703089f6e070310a7b3b7c381c0c73a04d9ece070324e83337a381c0d66b32d2852f78b81c0d76bb392852c77b81c0d86c3412852876b99cce070369b4d348a15a852475395cae07036db6d6501e5a851f7338dc6e07036d56735a0c75686f29fc75766b29e479826829cc818e6629ac8d9a642691885ae6016e1785c05d172381c05c274381c05b275b81c05a277381c05a278b81c05927a381c05927b381c05927cb81c05927e381c05927f381c05a280381c05a281381c05b282b81c05c283b81c05d284b81c05e285b81c060286b81c061287b81c063288381c065289381c068289381c06a289b81c06d28a381c07028a381c07228a381c07628a381c07928a381c07c289b81c080289381c083288381c087287381c08b286381c08f284b81c094283381c098281b81c09d27fb81c0a327e381c0a827cb81c0ae29649dece0702d4e691e79381c0bc39c45ddce070314e751174b81c0d039e42867d0319fbec680f21a03ac682e61a1384684e070374a84e070368a86e07035ca86e070350a84e070344a84e070338a84e070330a82e070324a80e07031ca80e070314a7ee070308a7ce070300a7ae0702f8a78e0702f4a74e0702eca72e0702e4a70e0702dca6ce0702d8a6ae0702d0a66e0702cca62e0702c8a5ee0702c4a5ae0702c0a56e0702bca50e0702bca4ce0702b8a46e0702b8a42e0702b4a3ce0702b4a38e0702b4a32e0702b4a2ce0702b4a26e0702b4a20e0702b4a1ae0702b4a14e0702b8a0ce0702b8a06e0702bc9fee0702bc9f6e0702c09eee0702c49e6e0702c89dce0702cc9d2e0702d09beb5171b81c0b8274b81c0bb276b81c0bd278381c0c1279381c0c4279b81c0c727a381c0cb27ab81c0cf27a381c0d3279b81c0d927738440000000000000000000000000000000000000001cae0703749e6e0703589f8e070344a06e070338a14e07032ca20e070324a2ce070318a38e070310a44e070304a4ee0702f8a58e0702e8a62e0702d8a6ce0702c4a76e0702a8a7ee070284a88e0702f97c9c3a4381c09a2a6381c0982a8381c0972a9b81c0972abb81c0972adb81c0972af381c0972b0b81c0972b2381c0982b3b81c0992b4b81c09a2b6381c09b2b7381c09d2b8381c09f2b9381c0a02ba381c0a22bb381c0a42bc381c0a62bd381c0a92bdb81c0ab2be381c0ae2beb81c0b12bf381c0b42bfb81c0b72c0381c0bb2c0381c0be2c0b81c0c22c0b81c0c62c0b81c0c92c0b81c0cd2c0b81c0d22c0b81c0d62c0381c0dc2c038c6feee1bfbd46fcfa74381c0d13becee76fa77381c0c84bdcb65b06833f1f8f379b81c0c26bd4b65b06833cde6e0702f16f32c9641a0ce0702dd2ef51a8cae570582b81c0b35bacaa550582b81c0af4b9ca652e0702acee32894381c0a83b7c9e4ee070294edb2693381c0a23b5c964ae070280ed12492381c09d3b2c8a44e07026cec52190b81c0993afc7e3ee07025ceb91e8f381c0953ac381c0942aa46a34e070248ea1188c381c0903a6381c08f2a3381c08d2a0b81c08c29db81c08929a381c087296381c0862) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨248,256,320,368,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26015 :=
  Segment.checked (readColumns 256 0x240e07028ca3ae07029ca32e0702a8a2ce0702b4a26e0702c0a20e0702c8a1ae0702d0a16e0702d8a12e0702e0a10e0702e8a0ce0702f0a08e0702f8a04e070300a00e070345a2c237f381c0d269310df6e0703189f2e0703209eee0703289eae070359acd168b2d1e6e0703389e0e0703409dce0703489d8e673381c0d5374b91c8e0703612088472381c0dc519e8d607415b9c057a6c1619a8592671679945a86316c9845ba6017017c5cae0701789d0e0701749d6e0701709dce07016c9e2e07016c9e8e07016c9ece07016c9f0e07016c9f6e0701709fae0701709fee070174a02e070178a08e07017ca0ce070180a10e070184a16e07018ca1ae070194a1ce07019ca1ee0701a8a20e0701b4a22e0701bca22e0701c8a22e0701d4a22e0701e4a22e0701f0a22e0701fca20e07020ca1ee070218a1ae070228a18e070238a12e070248a0ee07025ca08e07026ca02e0702809fce0702949f6e0702ac9f0e0702c49eae0702dca572578b81c0be399c69dae07031ce6f1173b81c0d339d4246770219e3e867af219f3ac67ee519fb84680e070374a80e070368a80e07035ca80e070350a7ee070348a7ee07033ca7ce070334a7ae07032ca7ae070324a78e07031ca76e070314a74e07030ca70e070304a6ee0702fca6ce0702f8a6ae0702f0a66e0702eca62e0702e8a60e0702e4a5ce0702dca58e0702dca54e0702d8a4ee0702d4a4ae0702d4a44e0702d0a40e0702d0a3ae0702d0a36e0702d0a30e0702d0a2ae0702d0a26e0702d0a20e0702d0a1ae0702d4a14e0702d4a0ee0702d8a08e0702d8a00e0702dc9fae0702e09f4e0702e49ece0702e89e6e0702ec9dee0702f09d6e0702f49cce0702f89bec0172381c0c3274381c0c6275b81c0ca276b81c0cd277381c0d1277381c0d5276b81c0da273b8c40000000000000000000000000000000000000000001d2e07036c9e8e0703549f8e070344a06e070338a12e07032ca1ee070320a2ae070318a36e070310a40e070304a4ce0702f8a56e0702eca60e0702dca6ae0702cca74e0702b8a7ce0702a0a86e070288a8ee070278a96e07026ca9ee070268aa6e070264aaee070260ab4e070260abce070260ac2e070260ac8e070264acee070268ad4e07026cad8e070270adee070278ae2e07027cae6e070284aeae07028caeee070294af0e07029caf4e0702a4af6e0702b0af8e0702bcafae0702ccafce0702d8afce0702e4afee0702f0afee070300b00e07030cb00e07031cb00e07032cb00e07033cb00e07034cafee070360afee070374afce51bf3c06faf771381c0dc3bdbedd2e070340ef53a9d3eddee0703252f3399cbe9eee07030d2ef2b95c160af279381c0be5bb542a12b95c160ae0702e96e92a954160ae0702d92e52994c1208e0702cd2e1289441208e0702c12dd2793b81c0ad3b649a4ce0702aced32492381c0a93b3c8e46e07029cec92291381c0a53b0c8240e070290ebb1e8f381c0a23ad4763ae070284ead1b8db81c0a03a946632e07027ce9b168b381c09f3a3c4e26e070278e7f0f87b81c09e399b81c09e295b81c09d293381c09d291381c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨240,248,320,344,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 27085 :=
  Segment.checked (readColumns 256 0x23ae070298a34e0702a4a2ee0702aca2ae0702b4a24e0702bca20e0702c4a1ce0702cca18e0702d4a14e0702dca10e0702e4a0ce0702e8a08e0702f0a04e07033d9ebe380381c0d068300dfce070345a2c237e3d5eaee77381c0d2693115f4ed76b81c0c737c3b1d8e070324deceb75b81c0cb449ed1e8ea75381c0d76bb49a4cd4a9c59e4e0703413c6b378381c0d35299cddae0703595863374381c0db5a180d785d16196c5925916795c5aa5516d1505be53171b81c051273b81c051275381c050277381c04f278b81c04f27a381c04f27bb81c04e27d381c04e27e381c04f27fb81c04f280b81c050282381c050283381c051284381c052285381c053286b81c055287b81c056288381c058289381c05a28a381c05c28ab81c05e28b381c06128b381c06328bb81c06628bb81c06928bb81c06c28b381c06f28b381c07328ab81c07628a381c07a289381c07e288381c082287381c086285b81c08b284b81c08f283381c094281b81c09a280381c09f27eb81c0a527d381c0ab27b381c0b2279b81c0ba29947ddee07030ce6d1774b81c0cf39cc3c6750919dc04678f919ebc467cec19f39c67ce319f38067ce070374a7ae070368a7ae070360a7ae070358a78e07034ca76e070344a76e07033ca74e070334a72e07032ca70e070324a6ee07031ca6ce070318a6ae070310a66e07030ca64e070304a60e070300a5ee0702fca5ae0702f8a56e0702f4a52e0702f0a4ee0702eca4ae0702eca46e0702e8a40e0702e8a3ce0702e8a38e0702e4a32e0702e4a2ce0702e4a28e0702e4a22e0702e8a1ce0702e8a16e0702e8a10e0702eca0ae0702eca04e0702f09fee0702f49f8e0702f49f0e0702f89eae0702fc9e2e0703009dae0703049d0e070345a2c236fb105c4e07031c9cee07032c9d4e07033c9d6e0703489d8e0703589d4e0703708000000000000000000000000000000000000000000001cae0703749eae0703549fce070340a0ce070334a1ae070328a28e07031ca34e070310a40e070308a4ce0702fca58e0702f0a62e0702e4a6ce0702d4a76e0702c4a80e0702b0a88e07029ca92e070284a9ae070274aa2e07026caaae070268ab2e070264ab8e070260ac0e070260ac6e070260acce070260ad2e070264ad8e070268adce07026cae2e070270ae6e070278aeae07027caeee070284af2e070290af4e070298af8e0702a4afae0702acafce0702b8b00e0702c4b00e0702d0b02e0702dcb04e0702ecb04e0702f8b06e070304b06e070314b06e070324b06e070334b06e070344b06e070354b06e070368b04e01c0b9c702f11c03e06fefe74b81c0d13bec05dce070324ef93f9fc0de6e0703092f53e9f40df2e0702f52f32c9641a0cfc7e3cde6e0702e5aef2b95c160ae0702d52eb4fa7caa550582b81c0b15b9d3a9d2994c1208e0702b96e1289441208e0702ad2dd2793c0e06e0702a52d92693381c0a63b4c9248e070290ecd2391b81c0a33b1c8642e070284ebf1f8fb81c0a03adc763ae07027cead1b8db81c09e3a8c6230e070274e95158ab81c09c39dc92490d86b81c09c494381c09c292b81c09c291b81c09c290b81c09d28fb81c09e28e381c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨240,248,344,368,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 28192 :=
  Segment.checked (readColumns 256 0x9a381c09b298381c09f294b81c0a2291381c0a528eb81c0a828c381c0ab28a381c0ad288b81c0b0287381c0b2285b81c0b4284381c0b7283381c0b9282381c0bb280b81c0be2a2cfdfee070300e8f3c7e381c0c23a4ce1f4e070314e95357bb81c0c73a5cc9eae070355aaca4a5cb9e6ee773a5d2e070359accc6a64a9e0e070361b0cf4a6499dce773b81c0d96cb492c786a6489d6e572b81c0db6db5542716a6475cee371b81c0dd6eb69546c6a646966682a546574642a4c6580622a3c658c5f2a2c65985d2a1c69a25b2a0c71ac5a29f475b45829dc7dbe5729b48dc6e070158e5f2a73381c055375381c055276b81c054278381c054279b81c05427ab81c05427c381c05427d381c05427e381c05527f381c055280381c056281381c057282381c058283381c05a284381c05b285381c05d285b81c05f286381c061286b81c063287381c066287381c069287381c06c287b81c06f287b81c072287381c075287381c079286b81c07c286381c080285b81c084284b81c088283b81c08d283381c091281b81c096280b81c09b27fb81c0a027e381c0a627cb81c0ac27b381c0b3279b81c0bb277b81c0c4298471d2e07033ce691219bc2c6710319d3ec676f319e3b467ae819f39067ce019fb81c0dd29fb81c0d929fb81c0d729fb81c0d429f381c0d229f381c0cf29eb81c0cd29eb81c0ca29e381c0c829db81c0c629d381c0c429cb81c0c229c381c0c129bb81c0bf29b381c0bd29a381c0bc299b81c0ba298b81c0b9297b81c0b8296b81c0b7295b81c0b6294b81c0b5293b81c0b4292b81c0b3291381c0b3290381c0b228eb81c0b228db81c0b228c381c0b228ab81c0b1289381c0b1287b81c0b2286381c0b2284b81c0b2283381c0b2281b81c0b327fb81c0b327db81c0b427bb81c0b5279b81c0b5277381c0b6274b81c0cc662dcdbeb9171b81c0bb274b81c0be276b81c0c1277b81c0c4278b81c0c7279b81c0cb27a381c0cf27a381c0d3279381c0d8277b80400000000000000000000000000000000000000001cae0703749e8e0703549fae070344a0ae070334a18e070328a24e070320a30e070314a3ce07030ca48e070304a54e0702fca5ee0702f0a68e0702e8a72e0702dca7ce0702cca84e0702bca8ee0702aca96e07029ca9ee07028caa6e070280aaee070278ab6e070274abce070270ac4e07026cacae07026cad0e07026cad6e070270adae070274ae0e070278ae4e07027cae8e070284aece07028caf0e070290af4e070298af8e0702a0afce0702acafee0702b4b00e0702c0b02e0702ccb04e0702d8b06e0702e4b08e0702f4b08e070300b0ae070310b0ae07031cb0ae07032cb0ae07033cb0ae070350b0ae070360b08e070378b08e51c1bc0704f71c0bf5d2e070340f00ff77381c0c83bfcfe7eff7a381c0c14bf4be5f0783bf5faf379b81c0bb6be4ba5d0783b81c0b74bd4b65b0683381c0b24bcd4aa52c9641a0ce0702b96ef51a8cae570582b81c0ab5bacaa550582b81c0a84b9ca652e070294ee12894381c0a23b749e4ee07027ced72592b81c09d3b449248e07026cecb2291381c0993b148642e07025cebd1f8fb81c0953ad4763ae070250ead1b8db81c0923a8c6230e070244e99168b381c0903a2b81c08e29f381c08d29bb81c08b298381c08a295381c0892) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨248,256,320,344,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27139 :=
  Segment.checked (readColumns 256 0x242e070284a3ce070290a36e07029ca30e0702a4a2ae0702aca26e0702b8a20e0702c0a1ce0702c8a18e0702d0a14e0702d8a10e0702e0a0ce0702e8a08e0702f0a04e0702f8a00e070341a0c037f381c0d168b08df6e070349a4c437cb81c0d369b18deeeb75b81c0c937b3add6e070359acd168b2d5e8ea75381c0ce481dd1e4e974b81c0d86c351a8d04d1c19dee070369b4d76bb4d466a576381c0d755998dcce070371666335d9805845d16416c59c5916995c5b05616e9545c053172b81c052274b81c052276381c051277b81c051279b81c05027ab81c05027c381c05027db81c05027f381c051280381c051281b81c052282b81c053283b81c054284b81c055285b81c056286b81c057287b81c059288b81c05b289b81c05d28a381c05f28a381c06228ab81c06528ab81c06728ab81c06a28ab81c06d28ab81c07128a381c07428a381c078289381c07b288b81c07f287b81c083286b81c088285381c08c283b81c091282b81c096281381c09b27fb81c0a127e381c0a727cb81c0ad27b381c0b4279381c0bc29847ddce070314e6b1674381c0d239bc3c6730819d400676f719e3c0678eb19eb9867ae219eb8067ae070370a78e070368a78e07035ca78e070354a76e070348a74e070340a74e070338a72e070330a70e070328a6ee070320a6ce07031ca6ae070314a68e07030ca64e070308a62e070300a60e0702fca5ce0702f8a58e0702f4a54e0702f0a50e0702eca4ce0702e8a48e0702e8a44e0702e4a40e0702e4a3ae0702e0a36e0702e0a30e0702e0a2ce0702e0a26e0702e0a20e0702e0a1ae0702e0a16e0702e4a10e0702e4a0ae0702e8a04e0702e89fce0702ec9f6e0702f09eee0702f49e8e0702f49e0e0702f89d8e0702fc9cce0703009bec2172381c0c4274b81c0c8276381c0cb276b81c0cf277b81c0d3277b81c0d7276b81c0dd20000000000000000000000000000000000000000000075381c0da27bb81c0d4280381c0d0283b81c0cc287381c0c928ab81c0c628db81c0c4290b81c0c2293b81c0bf296381c0bc299381c0b929bb81c0b629e381c0b22a0381c0ad2a2b81c0a82a4b81c0a42a7381c09f2a9381c09d2aab81c09b2acb81c09a2aeb81c0992b0381c0992b1b81c0992b3b81c0992b5381c0992b6381c09a2b7b81c09b2b8b81c09d2ba381c09e2bb381c0a02bc381c0a12bd381c0a32bdb81c0a62beb81c0a82bf381c0ab2bfb81c0ae2c0381c0b12c0b81c0b42c1381c0b72c1b81c0ba2c1b81c0be2c2381c0c12c2381c0c52c2381c0c82c2381c0cc2c2381c0d02c2381c0d52c2381c0da2c1b80706e71c13c8702f971381c0dc3c03f9d4e07033ceff0077b81c0c73becfa7d007ab81c0c14be4ba5d0783c0a04fd7ebcde6e0702f1ef52d96c1a0ce0702e12f152a94b2590683381c0b45bb4ae570582b81c0b04ba4aa550582b81c0ad4b94a6530482381c0aa4b84a2510482381c0a84b6c9a4ce070298ed72592b81c0a43b449248e070288ec92291381c0a03b0c8240e07027cebb1e8f381c09e3acc7238e070274ea91a8d381c09c3a7c5e2ee07026ce8f1389b81c09b39d381c09b296b81c09b294381c09b292b81c09b291381c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨248,256,344,368,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 28329 :=
  Segment.checked (readColumns 256 0x272e070244a6ce07025ca64e070270a56e070280a48e07028ca3ce070298a32e0702a4a2ae0702aca22e0702b8a1ce0702c4a16e0702cca12e0702d8a0ce0702e0a894282381c0ba3a34fe02e0702f4e913c7fb81c0bf3a54e5f8e070308e97367d381c0c43a64cdeee07031ce99307ab81c0c93a6cb1e4e070359accc4a6ca5e0e874381c0d86c33d69b2476b99cce070365b2d246a09a9d2075395cae07036db6d64e9d9a9d1b72b89c4e070379bcdb541c1a9b18589aca99175b9a0a95175e994a931661988a8f1764980a8b1767178a871869970a811a6c16ca7d1b6e164a751e70160a6d2172381c057398499d0e07015cdd6e0701589dce0701589e2e0701549e8e0701549ece0701549f2e0701589f6e0701589fae07015c9fee070160a02e070164a06e070168a0ae07016ca0ce070170a10e070178a14e070180a16e070188a16e070194a18e07019ca1ae0701a8a1ae0701b4a1ae0701c0a1ae0701cca1ae0701d8a18e0701e8a18e0701f8a16e070204a12e070214a10e070228a0ce070238a08e07024ca04e07025ca00e0702749fce0702889f6e0702a09f0e0702b89eae0702d49e4e0702f49dae070318a591d74381c0d23994486690a19b408670fa19cbc8674ec19db9c678e319eb8067ae070370a7ae070364a7ae070358a7ae07034ca7ae070344a7ae070338a78e070330a76e070328a76e070320a74e070318a72e070310a70e070308a6ee070300a6ce0702f8a6ae0702f0a66e0702eca64e0702e4a60e0702e0a5ce0702dca58e0702d8a54e0702d4a50e0702d0a4ce0702cca48e0702cca42e0702c8a3ee0702c4a38e0702c4a34e0702c4a2ee0702c4a28e0702c0a24e0702c0a1ee0702c0a16e0702c4a10e0702c4a0ae0702c4a04e0702c89fce0702c89f4e0702cc9ece0702cc9e4e0702d09dae0702d49cee0702d89beb7172b81c0b9275b81c0bc277381c0bf278b81c0c227a381c0c527ab81c0c827b381c0cc27bb81c0cf27b381c0d427ab81c0d9278b8040000000000000000000000000000000000000001d4e0703689ece0703509fce070340a0ce070334a1ae070328a26e07031ca32e070314a3ee07030ca4ae070304a54e0702fca60e0702f0a6ae0702e8a74e0702dca7ce0702d0a86e0702c0a8ee0702b4a98e0702a4aa0e070294aa8e070288ab0e070280ab6e070278abee070274ac4e070270acae070270ad0e070270ad6e070270adce070274ae0e07027cae6e070280aeae070284aeee07028caf2e070294af6e070298afae0702a0afce0702acb00e0702b4b02e0702c0b04e0702ccb06e0702d8b08e0702e4b0ae0702f0b0ae070300b0ce070310b0ce07031cb0ce07032cb0ce07033cb0ce070350b0ce070364b0ae070378b0ae61c23c4706f871381c0dc3c13f1d4e070338f033f9fbf5e0e0703193013e9f3f1f0e0703012ff2f97c1e0ef379b81c0ba5becba5d0783b81c0b64be556ab2e9741e0ee0702c56f52d96c1a0ce0702b52f12c9641a0ce0702a92ed2b95b81c0a73ba4aa54e070290ee52994b81c0a13b7c9e4ee07027ced92693381c09c3b54964ae070268ecd2391b81c0983b1c8642e070258ec12090381c0953ae47a3ce07024ceb11c8e381c0923aa46a34e070240e9f178bb81c08f3a5381c08d2a2381c08c29eb81c08a29bb81c0882) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨240,248,320,368,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 26907 :=
  Segment.checked (readColumns 256 0x254e070280a4ae07028ca42e070298a3ce0702a0a36e0702a8a30e0702b4a2ce0702bca26e0702c4a22e0702cca1ce0702d4a18e0702dca12e0703359ab9383381c0ce672f0e08e07033d9ebe380b81c0d068300dfce070345a2c237e381c0d269310df2e07031c9eef178badd6e070355aacf67b259e8e0703309e4e974b81c0cf469d91dee773b81c0d24c9b91d8e673381c0d5511a12773473b8dc6e070369586459f4b96c6029d4c5785d26116c58e5916615c5a25616a9505b25316e9485c051172b81c050274381c050275b81c04f277381c04f278b81c04f279b81c04f27b381c04f27c381c04f27d381c05027e381c05127f381c052280381c053281381c054282381c055283381c057284381c058285381c05b285b81c05d285b81c060286381c063286b81c066286b81c069287381c06c287381c06f287381c072287381c076286b81c07a286b81c07e286381c082285b81c086284b81c08a284381c08f283381c093282381c098280b81c09e27fb81c0a327e381c0aa27c381c0b027ab81c0b8278381c0c129846dd4e070334e6b1119bc246730319d3f0676f519e3c067aeb19f39c67ce419f38467ae070378a7ae070370a78e070364a78e07035ca76e070354a74e07034ca74e070344a72e07033ca70e070334a6ee07032ca6ae070328a68e070320a66e070318a64e070314a60e070310a5ee070308a5ae070304a56e070300a52e070300a4ce0702fca48e0702f8a44e0702f8a3ee0702f4a3ae0702f4a36e0702f4a30e0702f4a2ae0702f0a26e0702f0a20e0702f4a1ae0702f4a14e0702f4a0ee0702f4a08e0702f8a02e0702fc9fce0702fc9f6e0703009eee0703049e8e0703089e0e0703089d8e07030c9cee070349a4c436fb185c4e0703249cce0703349d2e0703449d4e0703549d4e0703649cee0100000000000000000000000000000000000000000000073381c0dd27b381c0d427fb81c0cf283b81c0cb287381c0c828a381c0c528db81c0c3290381c0c0293381c0be296381c0bc298b81c0ba29b381c0b829db81c0b62a0381c0b32a2b81c0b02a5381c0ad2a7381c0aa2a9381c0a72ab381c0a42ad381c0a12af381c0a02b1381c09e2b2b81c09e2b4381c09d2b5b81c09d2b7381c09d2b8b81c09e2ba381c0a02bb381c0a12bc381c0a22bd381c0a42be381c0a52bf381c0a72c0381c0aa2c0b81c0ac2c1381c0af2c1b81c0b22c2381c0b52c2b81c0b92c3381c0bc2c3381c0bf2c3b81c0c32c3b81c0c62c3b81c0ca2c3b81c0ce2c3b81c0d22c3b81c0d62c3b81c0db2c338070ce71c2bc4708f91c1bfdd2e070340f030277b81c0c83c050a85047ab81c0c14bfd0683037db81c0bc4becba5d0783bcde6e0702e16f72d96c1a0ce0702d12f352a94b2590683381c0b05bbcae570582b81c0ad4bacaa550582b81c0aa4b9ca6530482381c0a84b8ca250e070298edd2793b81c0a43b649a4ce070288ed32492381c0a03b348e46e070278ec72190b81c09d3afc7e3ee070270eb71d8eb81c09b3abc6e36e070264ea7198cb81c0983a6c5a2ce07025ce8d1389b81c09639c381c095297b81c093295381c091292381c0912) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨240,248,320,368,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 26969 :=
  Segment.checked (readColumns 256 0x254e07027ca4ce070288a44e070290a3ee07029ca38e0702a4a32e0702aca2ee0702b8a2ae0702c0a24e0702c8a20e0702d0a1ae0702d8a14e07033198b8383b81c0cd66ae8e0ae07033d9ebd381381c0d0682fcdfee070345a2c137eb81c0c427d381c0d369b359ac647bb81c0c927abbddeea75381c0d66b345a2cb6793a5d2e07035daed369b391c716783a1d0e070365b2d56ab45326a6a14d9d8e673381c0d55119568d2d74391c8e07036956605a3ca16a5d2a2ca5785a2a1ca982582a04ad8e5629ecb5965429bcc9a05326a1445b25016e93c5c04e172381c04d274381c04d275b81c04c277381c04c278381c04c279b81c04c27ab81c04c27bb81c04d27cb81c04e27db81c04e27eb81c04f27fb81c050280b81c052281b81c053282381c055283381c056284381c059284b81c05b285381c05e285b81c061285b81c064286381c067286381c06a286b81c06d286b81c071286381c074286381c078286381c07c285b81c080285381c084284b81c089283b81c08d283381c092282381c097281381c09d27fb81c0a227e381c0a927cb81c0b027ab81c0b7278381c0c0275381c0cd297c5c6670e19ac1c66f0019c3e8672f419d3bc676eb19e39c676e419db88676e019d381c0dd29d381c0da29cb81c0d829c381c0d629c381c0d429bb81c0d229b381c0d029ab81c0ce29a381c0cd299b81c0cb299381c0ca298381c0c8297b81c0c7296b81c0c5296381c0c4295381c0c3294381c0c3292b81c0c2291b81c0c1290b81c0c128fb81c0c028e381c0c028d381c0bf28bb81c0bf28ab81c0bf289381c0bf287b81c0bf286b81c0bf285381c0bf283b81c0bf282381c0c0280b81c0c027f381c0c127db81c0c227bb81c0c227a381c0c3278381c0c4276381c0c4273b81c0d369b14dbec7171381c0ca273381c0ce274381c0d2274b81c0d6274b81c0db2000000000000000000000000000000000000000000000073381c0dc27b381c0da6d35daed3480381c0d76bb4da6d168b39610e07032ca1ee070320a2ae070314a38e070308a44e070300a4ee0702f8a5ae0702f0a64e0702e8a70e0702e4a7ae0702dca84e0702d4a8ee0702c8a96e0702c0aa0e0702b4aa8e0702a8ab0e0702a0ab8e070294ac0e07028cac6e070284acee070280ad4e07027cadae07027cae0e07027cae6e070280aeae070284af0e070288af4e07028caf8e070294afce07029cb00e0702a0b04e0702acb06e0702b4b08e0702c0b0ae0702ccb0ce0702d8b0ee0702e4b10e0702f4b10e070300b12e070310b12e07031cb12e07032cb12e07033cb12e07034cb12e07035cb12e070370b10e11c43a070ef11c33e870b0075381c0d03c1c11dee07031cf05067ab81c0c13c050e87067d381c0bc4bfcbe5f0783c0a04fd7ebcde6e0702ddefb2e9741e0ee0702cd2f754aa4b65b0683381c0b05bcd4aa52c9641a0ce0702b56ef2b95c160ae0702a92eb2a954160ae07029d2e52994c1208e0702952e12894381c0a33b6c9a4ce070284ed72592b81c0a03b449248e070278ec92291381c09d3b0c8240e07026cebb1e8f381c09a3ac47238e070264ea91a8d381c0983a745e2ee07025ce891289381c096399b81c095297381c093295381c091292b81c0922) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨248,256,320,368,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26977 :=
  Segment.checked (readColumns 256 0x98b81c098296381c09d293b81c0a1291381c0a428fb81c0a728db81c0a928c381c0ac28b381c0ae28a381c0b0288b81c0b2287381c0b5286381c0b7284b81c0b9283381c0ce672ece08e07033d9ebd380b81c0d068300dfce070345a2c237e381c0d269310df2e070351a8c737b381c0d56ab24de8ef77ba9d4e070359accc578ba1d0e07033cddee773b81c0d96cb492873575b95cae070359406c4a0cb5cce371b81c0db5519d6832a5a18ca7f2b5d180a772d5f97898a5c16516859c581699585ae5516d9505be53171b81c052273381c051275381c051276b81c051277b81c050279381c05027a381c05127b381c05127c381c05227d381c05227e381c05327f381c054280381c055281381c057282381c058283381c05a284381c05c284b81c05f285381c061285b81c064285b81c067286381c06a286381c06d286b81c070286b81c074286381c077286381c07b285b81c07f285b81c083285381c087284381c08b283b81c090282b81c095281b81c09a280b81c09f27f381c0a527db81c0ab27bb81c0b227a381c0ba277b81c0c3296c6dd0e070340e671019ac2466f0219c3ec672f519d3c0676eb19e39c678e319eb80678e070374a78e07036ca76e070364a76e070358a74e070350a72e070348a72e070340a70e070338a6ee070330a6ce070328a68e070324a66e07031ca64e070318a62e070310a5ee07030ca5ce070304a58e070300a54e0702fca50e0702fca4ce0702f8a46e0702f4a42e0702f4a3ee0702f0a38e0702f0a34e0702f0a2ee0702eca28e0702eca24e0702eca1ee0702eca18e0702f0a12e0702f0a0ce0702f0a06e0702f4a00e0702f49fae0702f89f4e0702f89ece0702fc9e6e0703009dee0703049d6e0703089cce0703089bec4172381c0c7274381c0ca275b81c0ce276381c0d1276b81c0d5276b81c0da275384400000000000000000000000000000000000000000001d6e0703689f0e070365b2d66b349202e070338a10e07032ca1ee070320a2ae070314a36e070308a42e070300a4ee0702f8a58e0702f0a64e0702e8a6ee0702e0a78e0702d8a82e0702d0a8ce0702c4a94e0702b8a9ee0702acaa6e0702a0aaee070294ab6e07028cabee070284ac4e07027cacce070278ad2e070278ad8e070278adee070278ae4e07027cae8e070280aeee070284af2e07028caf6e070290afae070298afee07029cb00e0702a4b04e0702b0b06e0702bcb08e0702c8b0ae0702d4b0ce0702e0b0ee0702ecb0ee0702fcb10e070308b10e070318b10e070328b10e070338b10e070348b10e070358b10e07036cb0ee01c3ba070cf11c2be5c6e07036cf08fe75b81c0ce3c1c05e0e070318f0341a0c05ece070301301309842210fe7f3d1e8e0702edafd2f97c1e0ee0702dd2fb2e9741e0ee0702cd2f754aa4b65b0683381c0af5bcd4aa52c9641a0ce0702b16ef2b95c160ae0702a92eb2a954160ae07029d2e52994b81c0a53b84a250e07028cedb2693381c0a13b5c964ae07027ced12492381c09e3b248a44e070270ec32090381c09b3af47e3ee070268eb51d8eb81c0983aac6a34e07025cea3188c381c0963a5c562ae070254e891289381c09439d381c091298381c08e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨248,256,320,368,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27038 :=
  Segment.checked (readColumns 256 0x98381c098295b81c09c293b81c0a0291b81c0a328fb81c0a628e381c0a828d381c0aa28bb81c0ad28ab81c0af289381c0b1288381c0b3286b81c0b6285381c0b8283b81c0cd66ae8e0ae0703399cbc381381c0d0682fcdfee070345a2c137e381c0d26930cdf4e07034da6c637bb81c0d56ab24deaef77ba9d4e070359accb5793a5d2e07035daece429ed5dee773b81c0d96cb452a6f5a34c5d8e673381c0db6db5540686a44a5cce371b81c0db55191691265a180a8f265c974a8b275f96ca872762164a81296495ca7b2b67154a712e6914c9ae5216d9445be50171381c04f273381c04f274b81c04e276381c04e277b81c04e278b81c04e27a381c04e27b381c04f27c381c04f27d381c05027e381c05127eb81c05227fb81c053280b81c054281b81c056282b81c058283381c05a284381c05d284381c05f284b81c062285381c065285b81c068285b81c06b285b81c06f285b81c072285b81c076285b81c079285b81c07d285381c081284b81c086284381c08a283b81c08f282b81c094281b81c099280b81c09e27f381c0a427db81c0aa27c381c0b127a381c0b9277b81c0c3273391c8e070340e59171984386650719a40066cf919bbd0670ef19cbac674e719d390674e119d381c0de29cb81c0dc29cb81c0da29c381c0d729bb81c0d529bb81c0d329b381c0d129ab81c0cf29a381c0ce299b81c0cc299381c0ca298b81c0c9297b81c0c7297381c0c6296381c0c4295b81c0c3294b81c0c2293b81c0c2292381c0c1291381c0c0290381c0bf28f381c0bf28db81c0be28cb81c0be28b381c0be28a381c0be288b81c0be287b81c0be286381c0be284b81c0be283381c0be281b81c0bf280381c0bf27eb81c0c027d381c0c027b381c0c1279b81c0c2277b81c0c2275b81c0c3273381c0c426fb145c8e0703209d0e07032c9d4e07033c9d8e07034c9dae0703589d8e07036c8000000000000000000000000000000000000000000001d6e0703689f0e070348a02e070338a12e070328a20e07031ca2ce070310a38e070308a44e070300a50e0702f8a5ce0702f0a66e0702e8a70e0702e0a7ce0702dca84e0702d4a8ee0702cca98e0702c0aa0e0702b8aaae0702acab2e0702a4abae070298ac0e070290ac8e070288ad0e070284ad6e070280adce070280ae2e070280ae8e070284aece070284af0e070288af6e070290afae070294afee07029cb02e0702a0b04e0702a8b08e0702b4b0ae0702c0b0ce0702ccb0ee0702d8b10e0702e4b12e0702f0b12e070300b14e07030cb14e07031cb14e07032cb14e070338b14e07034cb14e07035cb14e070370b12e11c4ba4710f21c3be9c6e07036cf0d0075b81c0ce3c2c0de0e070318f0743a1c11ece07030130542a1409fae0702ed301309842210f47a381c0b65bf4be5f0783b81c0b34be4ba5d0783b81c0af4bdd52a92d96c1a0ce0702b16f12c9641a0ce0702a52ed2b95c160ae07029d2e92a95381c0a43b94a652e070288edf2793b81c0a13b649a4ce07027ced32492381c09d3b348e46e070270ec72190b81c09b3afc7e3ee070264eb71d8eb81c0983ab46e36e07025cea3188c381c0963a5c562ae070254e871188b81c09439bb81c092297b81c08f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨240,248,368,416,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 27920 :=
  Segment.checked (readColumns 256 0xa3b81c08b2a4381c0922a4b81c0982a5381c09d2a5c562ae070284e99168b381c0a53a6c5a2ce0702a4e9d178bb81c0ac3a7c5e2ee0702c0ea1188c381c0b33a8cd2691789b81c0b64a8cda6d2994c7214e0702e56a31d82b81c0bb3a8c7a02e0702f8ea31e7eb81c0c13a8479f4e070310e9f1f7c381c0c63a74da6d1f7b381c0c94a747de6e07032ce9b1e78b81c0ce3a6c75dce070340e991a75b81c0d33a6459d0e070358e971172b81c0da3a5c2c695081a442068d081a24246850a51a3ca7f0c57a14a790e5ba00a73105f1f0a6b14621e4a5f18651d899e7316a1c85b27016e9bc5c06e172381c06d273b81c06c274b81c06c275b81c06c276b81c06c278381c06c279381c06d27a381c06d27bb81c06e27cb81c06f27e381c07127eb81c07327fb81c076280381c078280b81c07b281381c07e281b81c080282381c083282b81c086282b81c089282b81c08c282b81c090282381c093281b81c097281381c09a280b81c09e27fb81c0a227eb81c0a627db81c0ab27cb81c0af27b381c0b427a381c0ba278b81c0c0276b81c0c8298455d0e070348e6b0a19bc08672fa19dbc4678ea19eb9067ce019fb81c0dc2a0381c0d82a0b81c0d52a0b81c0d22a0b81c0ce2a1381c0cb2a1381c0c82a1381c0c52a1381c0c32a0b81c0c02a0b81c0bd2a0b81c0ba2a0381c0b829fb81c0b629f381c0b429eb81c0b229db81c0b029d381c0ae29c381c0ad29bb81c0ab29ab81c0aa299b81c0a9298381c0a8297381c0a7296381c0a6294b81c0a5293b81c0a4292381c0a4290b81c0a328fb81c0a328e381c0a228cb81c0a228b381c0a2289381c0a2287b81c0a2286381c0a2284381c0a3282381c0a3280b81c0a427eb81c0a427c381c0a527a381c0a5277b81c0a6274b81c0a726faa45c8e0702a89d4e0702b49dce0702bc9e4e0702c49eae0702d09eee0702dc9f2e0702e89f4e0702f49f8e0703009f8e07030c9fae07031c9f8e07032c9f6e0703409f4e0703589ece0703708000000000000000000000000000000000001c8e0703749dee07035c9ece07034c9f8e070340a04e070338a0ee07032ca18e070328a22e070320a2ce070318a36e070310a40e070308a4ae070300a54e0702f4a5ee0702e8a68e0702d8a72e0702c4a7ae0702b0a82e07029ca8ce07028ca94e070284a9ce07027caa2e070278aaae070274ab0e070274ab8e070274abee070278ac4e07027cac8e070280acee070284ad2e07028cad6e070290adae070298adee07029cae2e0702a4ae6e0702acae8e0702b4aece0702bcaeee0702c8af0e0702d0af4e0702dcaf6e0702e8af8e0702f4af8e070300afae070310afce07031cafce07032cafce07033cafce070350afce070364afce01bebb06f8f31be4e270f574381c0d14bdcb65b06833cde6e0703216f52d96c1a0cf379b81c0c25bccb2590683381c0bc4bbcae570582b81c0b74bb4ae570582b81c0b34ba4aa54e0702bcee72994b81c0ab3b8ca250e07029cedf2793b81c0a43b6c9a4ce070284ed72592b81c09e3b4b81c09c2b3381c0992b2381c0972b0b81c0942af381c0922adb81c0902ac381c08d2aab81c08b2a8b81c0892a7381c0862a5381c0832a3b81c0802a1381c07d29e381c07a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨248,256,368,416,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 28016 :=
  Segment.checked (readColumns 256 0x28ee070208a90e070224a92e07023ca94e070254a96e070268a99168b381c09f3a6c5a2ce07028ce9d178bb81c0a73a7c5e2ee0702a8ea1188c381c0ae3a8c6230e0702c4ea5359ac66330a853f1f8e0702d1aa5369b4a2511b85b81c0b75a94720ae0702e8ea51c80b81c0bd3a8c75fce070300ea31d7db81c0c33a8479f0e070314ea1379bc79eae07032129f1e79b81c0cb3a7c75e0e070334e9d1b77381c0d03a7461d6e07034ce9b1474381c0d63a6c3dc8e07036ce9b081a5c18695061a441868d061a241c6830853238a7f0a58a18a790c5ca00a710f601f0a6912631e4a5f17659dca4d20689d09aa7316d1c45bc70171381c06f272381c06e273b81c06e274b81c06e275b81c06e277381c06e278381c06e279b81c06f27ab81c07027bb81c07127d381c07327db81c07527eb81c07827f381c07a280381c07d280b81c07f281381c082281381c085281b81c088281b81c08b281b81c08e281b81c091281b81c095281381c098280b81c09c280381c09f27f381c0a327e381c0a827d381c0ac27c381c0b127b381c0b6279b81c0bc278381c0c2276381c0ca296c55cee070350e650a19ac0866efa19c3c4674e919db90678e019eb81c0dc29f381c0d829fb81c0d529fb81c0d12a0381c0ce2a0381c0cb2a0381c0c82a0381c0c52a0381c0c22a0381c0c02a0381c0bd29fb81c0ba29fb81c0b829f381c0b529eb81c0b329e381c0b129d381c0af29cb81c0ae29bb81c0ac29b381c0aa29a381c0a9299381c0a8298381c0a7296b81c0a6295b81c0a5294b81c0a4293381c0a3291b81c0a3290b81c0a228f381c0a228db81c0a228c381c0a128ab81c0a1289381c0a1287381c0a1285b81c0a1283b81c0a2282381c0a2280381c0a227e381c0a327c381c0a3279b81c0a4277381c0a5274381c0a626fa9c5cce0702a49d8e0702ac9e0e0702b49e6e0702c09ece0702c89f2e0702d49f6e0702dc9fae0702e89fce0702f89fee0703049fee0703109fee0703209fee0703309fce0703449f8e07035c9f0e070378800000000000000000000000000000000001d0e07036c9e2e0703589eee0703489fae070340a04e070334a0ee07032ca18e070324a22e070320a2ee070318a38e070310a42e07030ca4ce070300a56e0702f8a5ee0702eca68e0702dca72e0702cca7ae0702bca84e0702a8a8ce070298a94e07028ca9ce070284aa4e07027caaae07027cab2e070278ab8e070278abee07027cac4e070280acae070284acee070288ad2e07028cad8e070294adce070298ae0e0702a0ae2e0702a8ae6e0702b0aeae0702b8aece0702c0af0e0702c8af2e0702d4af4e0702dcaf6e0702e8af8e0702f4afae070304afce070310afce070320afee07032cafee070340afee070350afee070368afce11bf3b46faf371381c0dc3bece270f375381c0cf4be4ba5d0783bcde6e07031d6f72d96c1a0cf379b81c0c15bccb2590683381c0bb4bc4b2590683381c0b64bbcae56e0702c8eeb2a95381c0ae3ba4aa54e0702a8ee52994b81c0a63b84a250e07028cedd2793b81c0a03b6381c09d2b5381c09b2b3b81c0982b2b81c0962b1381c0932afb81c0912ae381c08f2acb81c08c2ab381c08a2a9b81c0882a7b81c0852a6381c0822a4381c07f2a2381c07c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨240,248,368,416,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 28074 :=
  Segment.checked (readColumns 256 0x290e070234a92e07024ca94e070264a99168b381c09d3a6c5a2ce070284e9d178bb81c0a53a846230e0702a4ea3188c381c0ac3a946632e0702bcea93a9d4822ae0702c92a93b9dc8e1ce0702d52ab2484b81c0b73aac920ae0702e8eab2481381c0bd3aac91fee0702fcea9247e381c0c23aa4f279247d381c0c54aa491eee07031cea9237a381c0ca3a9c85e4e070330ea71f77b81c0cf3a9c71d8e070348ea71774b81c0d53a9c49cae070368ea70b1a94246a1081a7c1c69b0751218a9707561fca93085a1e8a8f095d9d8a8b0a609cca870c631c0a810e661b8a7b10681b0a75136a9a8a6b176c9a4a611b6e9a09c067172381c066273381c066274381c066275381c066276381c066277b81c067278b81c067279b81c06827ab81c06927c381c06a27d381c06c27db81c06e27eb81c07127f381c073280381c076280b81c079280b81c07c281381c07f281b81c082281b81c085281b81c089281b81c08c281b81c090281381c093280b81c097280381c09b27fb81c09f27eb81c0a427db81c0a827cb81c0ad27bb81c0b327a381c0b8278b81c0bf277381c0c7274381c0d1294c5c65f0c199410668fb19b3c8670ec19cb9c676e219e381c0de29eb81c0db29eb81c0d729f381c0d429f381c0d129f381c0ce29fb81c0cb29fb81c0c829fb81c0c529f381c0c329f381c0c029f381c0bd29eb81c0bb29e381c0b929db81c0b729cb81c0b529c381c0b429bb81c0b229ab81c0b0299b81c0af298b81c0ae297b81c0ad296b81c0ac295b81c0ab294381c0aa293381c0a9291b81c0a9290b81c0a828f381c0a828db81c0a728c381c0a728ab81c0a7289381c0a7287b81c0a7285b81c0a7284381c0a7282381c0a8280b81c0a827eb81c0a827c381c0a927a381c0aa277b81c0aa274b81c0ab26fab45c8e0702b89d4e0702c49dce0702cc9e4e0702d89e8e0702e09eee0702ec9f0e0702f89f4e0703049f6e0703149f6e0703209f6e0703309f6e0703449f2e0703589ece07037480000000000000000000000000000000000001cae0703749e2e0703589f0e0703489fce07033ca06e070334a12e070328a1ce070320a28e07031ca32e070314a3ce070310a46e070308a52e070304a5ce0702fca66e0702f0a6ee0702e8a78e0702dca82e0702d0a8ae0702c0a92e0702b4a9ae0702a4aa2e070298aaae070290ab2e07028cab8e070288ac0e070284ac6e070284acce070288ad0e07028cad6e070290adae070294adee07029cae2e0702a0ae6e0702a4aeae0702acaeee0702b4af2e0702bcaf4e0702c4af6e0702d0afae0702d8afce0702e4afee0702f0b00e0702fcb00e070308b02e070314b04e070324b04e070334b04e070344b04e070358b04e07036cb02e21c0bb4700f51bfbe5d0e070344efd3b9dbe1dee0703212fb2e9741e0ef379b81c0c15be4ba5d0783b81c0bb4bdd52a92d96c1a0ce0702d96f32c9641a0ce0702c92f12c96381c0ae3bb4ae56e0702a8ee92a95381c0a73b9ca652e070290ee12894381c0a13b749e4ee070278ed92693381c09b3b4c9248e070264ecd2391b81c0963b1b81c0942b0381c0922aeb81c0902ad381c08d2abb81c08b2a9b81c0892a7b81c0862a5b81c0832a3b81c0802a1381c07c29db81c0792) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨248,256,368,416,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 28159 :=
  Segment.checked (readColumns 256 0x28ee070208a92e070228a94e070240a96e070258a99168b381c09b3a745e2ee07027ce9f178bb81c0a33a8c6230e07029cea5198cb81c0aa3a9c6632e0702b4ea9399cc7a2ee0702c12ab3b9dcba5d2287b81c0b35ab48e14e0702d8ead2382b81c0b93ab48e04e0702f0eab237fb81c0be3aac8df8e070304eab3c9e48df4e0703112ab237bb81c0c73aa489e8e070324ea92079381c0cc3aa479dee07033cea91a76381c0d23aa459d2e070354ea91072381c0db3aa4246a7071a8c186a1051a741469b0552a18a9705571fca93065b1e8a8f075e1d8a8909611cca850b641c4a7f0d669bca790f691b4a73126b1aca6b156d1a8a611a6f1a49c4e0701a09c8e0701a09cce0701a09d0e0701a09d6e0701a09dae0701a09dee0701a49e2e0701a89e8e0701a89ece0701b09f0e0701b89f4e0701c09f6e0701cc9fae0701d49fce0701e09fee0701eca00e0701f8a02e070204a02e070210a04e07021ca04e070228a04e070238a02e070244a02e070254a00e0702649fee0702749fce0702849f8e0702949f6e0702a89f2e0702bc9ece0702d09e8e0702e89e0e0703049dae0703249cee07034ca491919643465f041993e8668f219b3b066ee719cb88674e070378a76e07036ca76e07035ca78e070350a78e070344a7ae070338a7ae07032ca7ae070320a7ae070314a7ae07030ca7ae070300a78e0702f4a78e0702eca76e0702e4a74e0702dca70e0702d4a6ee0702cca6ce0702c4a68e0702c0a64e0702b8a60e0702b4a5ce0702b0a58e0702aca54e0702a8a4ee0702a4a4ae0702a4a44e0702a0a40e07029ca3ae07029ca34e07029ca2ee070298a28e070298a22e070298a1ce070298a16e070298a0ee070298a06e07029ca00e07029c9f8e07029c9eee0702a09e6e0702a09dce0702a49d0e0702a89beab173381c0ad275b81c0af278381c0b1279b81c0b427b381c0b627cb81c0b927db81c0bc27e381c0bf27eb81c0c227f381c0c527f381c0c927f381c0cd27eb81c0d227db81c0d727c381c0de200000000000000000000000000000000000074381c0db279381c0d527cb81c0d127fb81c0ce282381c0cc284b81c0ca287b81c0c828a381c0c628cb81c0c528f381c0c3292381c0c2294b81c0c1297381c0bf299b81c0bd29c381c0bb29e381c0b82a0b81c0b52a2b81c0b22a5381c0af2a7381c0ab2a9381c0a82ab381c0a62acb81c0a42aeb81c0a32b0381c0a22b1b81c0a22b3381c0a32b4b81c0a42b5b81c0a52b7381c0a62b8381c0a72b9381c0a92ba381c0aa2bb381c0ac2bbb81c0ae2bcb81c0b02bdb81c0b22be381c0b42beb81c0b72bf381c0b92bfb81c0bc2c0381c0bf2c0b81c0c22c1381c0c62c1381c0c92c1b81c0cd2c1b81c0d12c1b81c0d62c1b81c0dc2c138c704ef1c0bd5c4e070370f00f875381c0cf3bfcea74f679381c0c64bf4be5f0783bcde6e0703016fb2e9741e0ee0702e92f955aacba5d0783b81c0b55bd4b65b0683381c0b14bccb258e0702b4eef2b95b81c0a93bacaa54e070298ee92a95381c0a33b8ca250e070280edf2793b81c09d3b6c9a4ce070268ed52592b81c0983b4381c0952b2b81c0932b1381c0912afb81c08f2adb81c08c2ac381c08a2aab81c0882a8b81c0852a6b81c0822a4b81c07f2a2b81c07b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨240,256,368,416,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 26014 :=
  Segment.checked (readColumns 256 0xa1381c0912a1381c0972a1381c09c2a144622e070280e871188b81c0a43a2cae571289381c0a74a3cda3ee0702a8e95378c381c0ad3a6cde26e0702c0ea13687381c0b33a8cd614e0702d4ea53383b81c0b83a9cce08e0702e8ea73280b81c0bd3a9cc9fce070300ea742a14c9f8e0703092a7327cb81c0c53a9cc5eee07031cea7307a381c0ca3aa4b5e4e070334ea92a77b81c0cf3aa49dd8e070348eab2274b81c0d53aac75cae070368eab171ab4446ab0f1a9c386a50d1a8c353a832a7c354e7b2a6c355e762a64356c722a5439786e2a3c3d846c2a2c41906a2a1c499a682a0451a26629ec59ac6529d461b46429ac6dbc63297c85c062271b81c062272b81c062273b81c063274b81c063275b81c064276b81c065277b81c066278b81c067279b81c06927ab81c06c27bb81c06e27c381c07127d381c07427db81c07727e381c07a27eb81c07e27eb81c08127f381c08427f381c08827f381c08c27f381c08f27f381c09327f381c09727eb81c09b27eb81c09f27db81c0a427d381c0a827c381c0ad27b381c0b227a381c0b8278b81c0bf277381c0c6274b81c0d120000092428654fe196bd4660ee1993a4666e419ab8066ce070370a6ce070364a6ee070358a70e070348a70e07033ca70e070330a70e070324a70e070318a70e070310a6ee070304a6ee0702fca6ce0702f4a68e0702f0a66e0702e8a64e0702e0a60e0702dca5ce0702d8a58e0702d4a54e0702d0a50e0702cca4ce0702c8a46e0702c4a42e0702c4a3ce0702c0a38e0702c0a32e0702c0a2ce0702bca26e0702bca20e0702bca1ae0702bca14e0702bca0ee0702bca06e0702c09fee0702c09f8e0702c09f0e0702c09e6e0702c09dce0702c09d2e0702c09bcb116eacc5c8e0702d49d4e0702e49dce0702f09e2e0703009e6e07030c9eae0703189ece0703249eee0703349eee0703409eee0703549eae0703689e2e1100000000000000000000000000000000000000074381c0db279381c0d527cb81c0d127fb81c0ce282b81c0cc285381c0ca287b81c0c828ab81c0c728d381c0c6290381c0c5292b81c0c4295381c0c3298381c0c229ab81c0c129d381c0bf29fb81c0be2a2381c0bc2a4381c0b92a6b81c0b72a8b81c0b52aab81c0b22acb81c0b02aeb81c0ae2b0b81c0ac2b2381c0aa2b3b81c0aa2b5381c0aa2b6b81c0aa2b7b81c0ab2b8b81c0ab2ba381c0ac2bb381c0ad2bc381c0af2bcb81c0b02bdb81c0b22be381c0b42bf381c0b72bfb81c0b92c0381c0bc2c0b81c0be2c1381c0c12c1b81c0c42c2381c0c82c2b81c0cb2c2b81c0cf2c2b81c0d42c2b81c0d92c2b8070ae81c23cc708fa1c1bf9c4e070374f050074b81c0d03c0d06830177381c0c84bfd0281017ab81c0c14bf4be5f0783bf5faf379b81c0bc6bed56ab2e9741e0ee0702dd6f72d96c1a0ce0702cd2f32c9641a0ce0702bd2ef2b95c160ae0702b12eb2a95381c0a93b9ca652e070298ee32894381c0a33b749e4ee070280ed72592b81c09e3b449248e070270ecb2291381c09a3b148642e070260ebf1f8fb81c0963adc763ae070250eaf1b8db81c0923a9b81c0902a7381c08e2a5381c08b2a2b81c0882a0381c08429bb81c0802) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨240,256,368,416,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 26104 :=
  Segment.checked (readColumns 256 0x27ee07024ca7ae070260a74e070270a64e070280a50e07028ca42e070298a38e0702a4a2ee0702b0a9b4189b81c0ae3a8cfa1ee0702c4ea73c85b81c0b43aacea10e0702d8ead3982b81c0b93ab4e606e0702f0ead3880381c0be3ab4e1fce070304eaf377db81c0c33ac4d5f0e070318eb3337b381c0c93accc1e6e07032ceb52c78381c0ce3adca1dae070344eb72475381c0d53ae479cae070364eb9181ae4446b9101adc386b50d4c9f0ab30c521d4aaf0b559c0aad0b591b0aab0b5c1a4aa70b5f19caa30b62190aa10c64988a9d0c66984a990d6917ca950e6b178a8f106d174a8b116f174a851370170a7d1871b81c05c39cc75cae070174e612773b81c05d374b81c05e275b81c05f276b81c05f277b81c061278b81c062279b81c06427ab81c06727bb81c06a27c381c06d27d381c07027db81c07327e381c07627eb81c07a27f381c07d27fb81c08127fb81c08427fb81c08827fb81c08c27fb81c09027fb81c09427f381c09827f381c09d27e381c0a127db81c0a627cb81c0ab27bb81c0b127ab81c0b7279381c0bd277381c0c5274b81c0d02000000090c1464efa1953cc65aee197ba4660e4198b80664e070374a66e070364a68e070358a68e07034ca6ae070340a6ae070334a6ae070328a6ae07031ca68e070314a66e07030ca64e070304a62e070300a60e0702f8a5ce0702f0a58e0702eca54e0702e8a50e0702e4a4ce0702e0a48e0702dca44e0702dca40e0702d8a3ae0702d4a36e0702d4a30e0702d4a2ae0702d0a26e0702d0a20e0702d0a1ae0702d0a12e0702d0a0ce0702d0a06e0702d09fee0702d09f6e0702d09eee0702d09e6e0702d09dce0702d09d2e0702d09bcb416ead85c8e0703359ab9375381c0bc277381c0c0278b81c0c4279b81c0c727a381c0ca27b381c0cd27b381c0d127b381c0d527a381c0da278b8440000000000000000000000000000000000000001d2e0703689e8e0703509f6e070340a02e070334a0ee07032ca18e070324a24e07031ca2ee070318a3ae070310a44e07030ca50e07030ca5ce070308a66e070304a70e070304a7ae070300a84e0702fca8ee0702f8a98e0702f0aa0e0702e8aaae0702e0ab2e0702d8abae0702d0ac2e0702c8acae0702c0ad0e0702b8ad6e0702b8adce0702b4ae2e0702b4ae6e0702b4aeae0702b8af0e0702bcaf4e0702c0af8e0702c4afce0702c8afee0702d0b02e0702d8b04e0702e0b06e0702ecb08e0702f4b0ce070300b0ce07030cb0ee070318b10e070328b10e070334b12e070344b12e070358b12e07036cb12e11c4bac710f51c43f070f0071381c0dc3c3411d2e07033cf0945a2c19dce07031d30745a2c1de8e07030530545a2c21f4e0702f130143a1c964b168b43a1d0781381c0b77bf4be5f0783b81c0b34be4ba5d0783b81c0af4bd4b65b0683381c0ac4bc4b2590683381c0a84bb4ae56e070298ee92a95381c0a33b8ca250e070280edd2793b81c09e3b5c964ae070270ed12492381c09a3b248a44e070260ec32090381c0963ae47a3ce070250eb11c8e381c0923a9c6632e070240e9d178bb81c08e3a4381c08c2a1b81c08a29eb81c08629a381c0832) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨240,256,416,440,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 28142 :=
  Segment.checked (readColumns 256 0x288e070210a8ae07021ca8ce07022ca8ee07023ca8ee07024ca90e07025ca92e070268a94e070278a94e070288a96e070298a98e0702a4a98e0702b4a9ae0702c4a9ae0702d0a9b168b381c0b83a745e2ee0702f0e9d178bb81c0bf3a745e2ee07030ce9b168b42210fb7db81c0c75a6c8e470e8741208fa7ab81c0ca6a63f1dce070338e96fc74b81c0d23a548a44fb72b81c0d74a4c8a44fb71381c0dc4a43ec68ef71a2bcc686ee1a0ba467ee519eb8c676e219c38c66ce4199b98660ea1963b8650f41913e86350310060a945909f171381c0de67a6cdc6e070375b098372381c096272b81c094274381c094275b81c093276b81c094278381c096279b81c09727ab81c09927bb81c09a27cb81c09c27d381c09d27e381c09f27eb81c0a127f381c0a327fb81c0a5280381c0a7280381c0a9280381c0ab27fb81c0ad27f381c0b027eb81c0b328fc41f4e0702d8e470d7c381c0b939342deae0702f4e530a79381c0c1395c25dce070314e5d1b8dc25d6e0703292631d8ec25d0e0703412690872381c0d739b4146710119cbf0676f219e38c67ae070370a7ce07035ca7ce07034ca7ee07033ca80e070330a80e070320a82e070314a82e070304a82e0702f8a82e0702eca82e0702e0a82e0702d4a82e0702c8a80e0702bca80e0702b0a7ee0702a8a7ee07029ca7ce070290a7ae070288a78e070280a76e070274a74e07026ca70e070264a6ce07025ca6ae070258a66e070250a60e07024ca5ce070248a56e070244a52e070240a4ce07023ca46e070238a40e070234a3ae070234a34e070230a2ee070230a28e07022ca20e07022ca18e07022ca10e070228a08e070228a00e0702289f8e0702289eee0702289e2e07022c9d4e07022c9be8b16fa305cce0702389dae07023c9e6e0702449eee07024c9f6e0702549fce07025ca02e070264a08e07026ca0ce070274a10e07027ca14e070288a18e070290a1ae070298a1ee0702a4a1ee0702b0a20e0702bca22e0702c4a22e0702d0a22e0702e0a22e0702eca20e0702fca1ee070308a1ce07031ca18e07032ca14e070340a0ce070358a00e0703708000000000000000000000001c6e0703789d0e07036c9d6e0703649dee0703609e6e07035c9f0e0703549f8e07034ca00e070344a0ae07033ca12e070330a1ce070320a26e07030ca2ee0702f4a38e0702d0a40e0702a8a4ae070294a52e070288a5ae070280a62e07027ca6ae070278a72e070274a7ae070274a82e070274a88e070274a8ee070274a96e070278a9ae07027caa0e070280aa4e070284aaae07028caaee070290ab2e070298ab6e07029cabae0702a4abee0702acac0e0702b4ac4e0702bcac6e0702c4acae0702d0acce0702dcacee0702e4ad0e0702f0ad2e070300ad4e07030cad6e07031cad8e07032cad8e07033cadae070350adae07036cadaea1b74b65aed2b6badc0de2b6c9a4d0381bc5e2e0703496db269340e06e0703292d9269340e06e0703112d72592b81c0be3b54964ae0702e4ed32492381c0b43b3b81c0b02b3381c0ac2b2381c0a82b1381c0a52b0381c0a12afb81c09e2ae381c09b2ad381c0982ac381c0952ab381c0932aa381c0902a8b81c08e2a7b81c08b2a6b81c0892a5381c0862a4381c0842a2b81c0822a1b81c0802a0381c07e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨240,256,440,464,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 28144 :=
  Segment.checked (readColumns 256 0xa4381c0802a4b81c0832a5381c0872a5b81c08a2a6381c08e2a6b81c0912a7381c0952a7b81c0992a8381c09c2a8b81c0a02a9381c0a42a9b81c0a82aa381c0ab2aa381c0af2aab81c0b32aab81c0b72ab46e36e0702ecead1b8db81c0be3ab46e36e070308eab1a8d3f5fae07031d2ab1a8d3f5fae07032d2a8f576b81c0cf3aa49248f573b81c0d54a9c8e46f471b81c0db4a93d46a2f21a83b469ee31a6b81c0de2a6381c0db2a5381c0d92a4381c0d82a3381c0d72a2381c0d62a1381c0d62a0381c0d629f381c0d629db81c0d729c381c0d929b381c0da299b81c0dd297b80656e71933bc640f971381c0de38b41dc6e070374dc8e0703709cae07036c9cce0703689cee0703656cae374381c0d8602a8dd2e070369b4d369b198cab574b81c0ab275381c0ab275b81c0ac275b81c0ac276b81c0ac277381c0ac278381c0ad278b81c0ae279381c0af279b81c0b027a381c0b127a381c0b327a381c0b527a381c0b7279b81c0b9279381c0bb278b81c0be277b81c0c1277381c0c4276381c0c8274b81c0cc273b81c0d2272381c0d82934406570919740c660fb1993b0668e019ab81c0db29bb81c0d729c381c0d329cb81c0cf29d381c0cc29db81c0c829db81c0c529e381c0c229e381c0be29eb81c0bb29eb81c0b829eb81c0b529eb81c0b229eb81c0af29e381c0ac29e381c0aa29db81c0a729db81c0a429d381c0a229cb81c09f29c381c09d29bb81c09b29ab81c099299b81c097299381c095298381c094297381c092296381c091295381c08f293b81c08e292b81c08d291381c08c28fb81c08b28e381c08a28c381c08928ab81c089288b81c088287381c088285381c087283381c087280b81c08727eb81c08627bb81c086279381c086275b81c08626fa1c5be87173b81c089277381c08a27a381c08b27cb81c08d27eb81c08e280381c090282381c092283b81c093284b81c095286381c097287381c099288381c09b289381c09e28a381c0a028ab81c0a228b381c0a428bb81c0a728c381c0a928cb81c0ac28cb81c0af28d381c0b228d381c0b528d381c0b828cb81c0bb28cb81c0bf28c381c0c228b381c0c7289b81c0cb288381c0d0286381c0d5283b81c0da27fb8440000000000000000001c6e1703789cce07036c9d0e0703649d6e0703609dae07035c9e0e0703589e8e0703549f0e0703549f8e070350a02e070348a0ce070340a16e070338a1ee07032ca28e070320a32e070310a3ce0702fca44e0702e8a4ee0702d0a56e0702bca60e0702b0a68e0702a4a70e07029ca78e070298a7ee070294a86e070294a8ce070294a92e070298a98e070298a9ce07029caa2e0702a0aa6e0702a4aaae0702a8aaee0702b0ab2e0702b4ab6e0702bcabae0702c0abee0702c8ac0e0702d0ac4e0702dcac6e0702e4ac8e0702f0acce0702f8acee070304ad0e070314ad2e070320ad2e070330ad4e070340ad6e070354ad6e07036cad8ea1b64b258ed2b63adc0de2b649a4d0381bc5e2e0703496d9269340e06e07032d2d72592c0a04e0703112d72592b81c0be3b54964ae0702e4ed32492381c0b43b4381c0af2b3b81c0ab2b2b81c0a72b2381c0a32b1381c0a02b0381c09c2af381c0992ae381c0962ad381c0932ac381c0902ab381c08d2aa381c08b2a9381c0882a8381c0862a6b81c0832a5b81c0812a4b81c07e2a3381c07c2a2381c07a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨240,256,416,440,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 27472 :=
  Segment.checked (readColumns 256 0x28ce07020ca8ee07021ca90e070230a92e070240a94e070250a96e070260a98e070270a9ce07027ca9ee07028caa0e07029caa3188c381c0aa3a946632e0702b8ea7198cb81c0b13aa46a34e0702d4eab1a8d381c0b83aac6a34fd7eb81c0bc4ab4be5f1c8e42600e0702fd6ad0b7c381c0c33aac2de6e070318eab0a77b81c0ca3aacbe5f0976381c0ce4aa4ba5d0974b81c0d24aa421cce070358ea70671b81c0db3a9c086a4fd1a8be46a0f51a7bc069aec1a63a8694e91a43a068ce81a23a4684ea1a03b067aef19d3c866ef55ca5ca68f961244a5efd64a34a550466a28a430e682209c6e070375aa87372381c0de6db55aaca652cd6685673381c085273b81c084274381c084275381c085276381c086277381c088278381c08a278b81c08c279b81c08e27a381c09127ab81c09327b381c09527bb81c09827c381c09a27c381c09d27c381c09f27c381c0a227c381c0a527c381c0a827bb81c0ab27b381c0ae27ab81c0b2279b81c0b5278b81c0b9278381c0be276b81c0c3275b81c0c8274b81c0ce272b81c0d6200914586530b196bf8660ef199394668e019b381c0da29bb81c0d629c381c0d329cb81c0cf29d381c0cc29d381c0c929db81c0c629db81c0c229db81c0bf29e381c0bd29e381c0ba29db81c0b729db81c0b429db81c0b129d381c0af29d381c0ac29cb81c0aa29c381c0a829bb81c0a529ab81c0a329a381c0a2299381c0a0298b81c09f297381c09d296381c09c295381c09b293b81c09a292b81c099291381c09928fb81c09828eb81c09728cb81c09728b381c096289b81c096288381c095286381c095284381c095282381c095280381c09527db81c09527bb81c095278b81c095275381c09526fa545bc96173381c098276b81c09a279381c09b27bb81c09d27d381c0a027f381c0a2280b81c0a4281b81c0a6282b81c0a9283b81c0ab284b81c0ad285381c0b0286381c0b3286381c0b5286b81c0b8286b81c0bb287381c0bf286b81c0c2286b81c0c6286381c0ca285381c0ce284381c0d3282381c0d827fb804000000000000000000000000001cae0703749d4e0703649dee07035c9e6e0703549eee07034c9f6e070348a00e070344a0ae070340a14e07033ca1ee070334a28e070330a32e070328a3ce07031ca46e070310a50e070304a58e0702f4a62e0702e8a6ae0702d4a74e0702c4a7ce0702b8a84e0702aca8ce0702a0a92e070298a9ae070294aa0e070294aa8e070294aace070294ab2e070298ab6e07029cabce0702a0ac0e0702a4ac4e0702a8ac8e0702b0acce0702b4ad0e0702bcad2e0702c4ad6e0702ccad8e0702d4adce0702e0adee0702e8ae0e0702f4ae2e070300ae4e07030cae6e07031cae6e070328ae8e070338ae8e07034caeae070360aeae01babb86eaf31bacce66f270378ee8f274b81c0d13ba4aa550582bc9e4e0703256e72994c1208e07030d2e52994c1208e0702f52e32894381c0b83b84a250e0702ccedd2793b81c0af3b6381c0ab2b5b81c0a72b4b81c0a42b3381c0a02b2381c09d2b1381c09a2afb81c0972aeb81c0952ad381c0922ac381c08f2aab81c08d2a9381c08a2a8381c0882a6b81c0852a5381c0832a3b81c0812a2381c07e2a0b81c07c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨240,256,440,464,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 27858 :=
  Segment.checked (readColumns 256 0xa5381c07e2a5b81c0822a6b81c0862a7381c08a2a8381c08e2a8b81c0922a9381c0952aa381c0992aab81c09d2ab381c0a12ac381c0a42acb81c0a82ad4763ae0702b0eb71d8eb81c0af3ae47a3ce0702ccebb1e8f381c0b73aec7a3cff7fb81c0ba4af47e3eff7fb81c0be4af47e3f0f87bfdfee0703096bd47a3cc261027a381c0c65aec09dee070328ebb2f97c05d4e07033d2bb2e97401cee0703512baff71b81c0da3ae3f46b6f81adbcc6b4ec1ac3946aee01ab381c0de2aab81c0dc2a9b81c0db2a8b81c0da2a8381c0da2a7381c0d92a6381c0da2a5381c0da2a4381c0db2a3381c0dc2a2381c0de2a0b8067ce519dba866ef171b81c0dd57a85266f872381c0dc5b26925d0073381c0da5d25924f0973b81c0d95f2511d2e07035d8692375381c0d664a44dd6e07035daecd66ae57292576381c0d76bb359aba5d2515dae0702589dce0702609dee0702689dee0702709e0e0702789e2e0702809e2e0702889e4e0702909e4e0702989e6e0702a09e6e0702a89e6e0702b09e6e0702bc9e6e0702c49e4e0702d09e2e0702dc9e2e0702e89dee0702f49dce0703049dae0703149d6e0703289d2e0703409cae07035c8000023f01192bbc652e5196b8065ee07036ca62e07035ca64e070350a68e070340a6ae070334a6ce070324a6ce070318a6ee07030ca6ee070300a70e0702f4a70e0702e8a70e0702dca70e0702d0a70e0702c8a6ee0702bca6ee0702b0a6ce0702a8a6ae07029ca68e070294a66e07028ca62e070288a60e070280a5ce070278a58e070274a54e07026ca50e070268a4ce070260a46e07025ca42e070258a3ce070254a36e070254a30e070250a28e07024ca22e07024ca1ae070248a14e070248a0ae070244a02e0702449fae0702449eee0702409e4e0702409d6e0702409be9016f2445cee0702489dce0702509e8e0702549f0e07025c9f8e070264a00e07026ca06e070274a0ce07027ca12e070284a16e07028ca1ae070294a1ee07029ca20e0702a4a24e0702b0a26e0702b8a28e0702c4a2ae0702cca2ae0702d8a2ce0702e4a2ce0702f0a2ce0702fca2ae07030ca28e070318a26e070328a22e070338a1ee07034ca16e070364a0ce017e3a840000000000000000000001c8e0703749d2e0703649d8e07035c9dee0703549e4e0703509eae07034c9f2e0703489fae070344a04e070340a0ee07033ca18e07033ca22e070338a2ce070334a38e07032ca42e070328a4ce07031ca56e070314a60e070308a68e0702f8a72e0702eca7ae0702e0a82e0702d0a8ae0702c4a92e0702bca98e0702b4aa0e0702b4aa6e0702b4aaae0702b4ab0e0702b4ab4e0702b8ab8e0702b8abee0702bcac2e0702c0ac6e0702c4acae0702ccacce0702d4ad0e0702d8ad2e0702e0ad6e0702e8ad8e0702f4adae0702fcadce070308adee070314ae0e070320ae2e070330ae4e07033cae4e070350ae6e070364ae6e01b9bb86e8f31b9cce66f370378ee73399bcdd0e0703492e72994c1208fb7dbc9e4e070329ae52994c1208e07030d2e52994c1208e0702f92e32894381c0b83b84a250e0702ccedf2793b81c0af3b6b81c0aa2b6381c0a62b5381c0a22b4381c09f2b3381c09b2b2381c0982b0b81c0952afb81c0922aeb81c08f2ad381c08c2ac381c08a2aab81c0872a9b81c0842a8381c0822a7381c07f2a5b81c07d2a4381c07a2a2b81c0782) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨240,256,464,512,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 26356 :=
  Segment.checked (readColumns 256 0xa5381c07d2a5b81c0812a6b81c0842a7381c0882a7b81c08b2a8b81c08f2a9381c0932a9b81c0962aa381c09a2aab81c09e2ab381c0a12abb81c0a52ac381c0a92acb81c0ad2ad381c0b12ad381c0b52adb81c0b82adc763ae0702f0eb91e8f381c0c13ae47a3ce070314eb71d8ebf9fce0703252b71d8ebf9fcef77b81c0ce5ad3c5d2e070350eb4f171b81c0da3acbc46b2f01ac3a46ace070378aaae070368aa8e07035caa4e070354aa2e07034ca9ee070344a9ce070340a98e07033ca94e07033ca90e070338a8ce070338a88e070338a82e07033ca7ee070340a78e070344a72e07034ca6ce070354a66e070360a60e070368a58e070370a4f0381bc5e2e874391c8e07036da44f173381c0da38cc05cee070364dd0e0703609d0e07035c9d2e07035c9d4e0703589d4e0703589d4e0703589d6e0703549d6e0703549d6e0703549d8e0703549d8e0703549d8e0703549d8e0703549d8e070369b4d4376381c0da6d34cdd8e0703449d8e0703409d6e07033c9d6e07033c9d4e07033c9d4e0703409d2e0703489d0e0703509cce0703589c8e070368800000022ae918e380642e070370a48e070360a4ee070350a52e070340a56e070334a5ae070328a5ce070318a5ee07030ca60e070300a62e0702f4a64e0702e8a64e0702d8a64e0702cca64e0702c0a64e0702b4a64e0702a8a64e0702a0a62e070294a60e070288a5ee070280a5ce070278a58e070270a56e070268a52e070260a4ee070258a4ae070250a46e07024ca42e070244a3ee07023ca3ae070238a34e070230a2ee07022ca28e070228a22e070220a1ce07021ca14e070218a0ce070214a04e0702149fae0702109f0e0702109e4e0702109d6e0702109be8416fa105cee0702149dee0702189e8e07021c9f2e0702249fce070228a02e070230a0ae070234a10e07023ca16e070240a1ce070248a20e070250a24e070258a28e07025ca2ce070264a30e07026ca34e070278a36e070280a38e070288a3ce070290a3ee07029ca3ee0702a4a40e0702b0a42e0702bca42e0702c4a42e0702d0a42e0702e0a42e0702eca3ee0702fca3ce07030ca38e070318a34e070328a2ee070338a28e070348a20e07035ca14e070370a04e3100000000000000071381c0de272b81c0db273b81c0da274381c0d8274381c0d8274b81c0d7275381c0d6275381c0d6275381c0d5275b81c0d5275b81c0d5275b81c0d4275b81c0d427739dcee070350de4e0703509f2e070350a02e070350a10e070350a20e07034ca2ee070340a3ce070334a48e070328a54e070318a60e070308a6ae0702fca72e0702f8a7ae0702f0a80e0702eca84e0702eca8ae0702e8a90e0702e8a94e0702e8a98e0702e8a9ee0702ecaa2e0702ecaa6e0702f0aaae0702f4aace0702f8ab0e070300ab4e070304ab6e07030cabae070314abce07031cabee070328ac0e070330ac4e070340ac4e07034cac6e07035cac8e070374acaeb1b2bbc6cd2994bb5c0de3b348e470180bc1e0ec753a1d0e070351ecd2391c0602e0703352cd2391c0602e07031d2cd2391b81c0c13b2c8a44e0702f0ecb2291381c0b83b2381c0b32b1b81c0af2b1381c0ab2b0b81c0a72b0381c0a32af381c09f2aeb81c09b2ae381c0972ad381c0932acb81c0902abb81c08c2aab81c0892a9b81c0872a8b81c0842a7b81c0822a6b81c07f2a5b81c07d2a4381c07a2a3381c0782) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨240,256,464,488,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 27796 :=
  Segment.checked (readColumns 256 0x29ae0701eca9ee0701fcaa0e070208aa4e070218aa8e070224aaae070234aaee070244ab0e070250ab4e070260ab6e070270abae070280abce07028cabee07029cac0e0702acac32090381c0af3b148642e0702ccec72190b81c0b73b248a44e0702ecec9229140602e0702fd2c9229140602e07030d2c92f97c562b088440602fb7a381c0c87b24c260fc76b81c0cd4b24be5efb74381c0d34b24be5efa71b81c0da4b1be46c6f51b13bc6c2e51b0381c0de2afb81c0db2af381c0d82aeb81c0d62adb81c0d42ad381c0d32ac381c0d12abb81c0d12aab81c0d02a9b81c0d02a8b81c0d02a7b81c0d02a6b81c0d12a5b81c0d22a4b81c0d42a3381c0d62a1b81c0d82a0381c0da29eb81c0da29d381c0d929b42e16f57aba9d4e572b81c0d8698c2210f47a3a9d4e070359656f975b81c0d5390425d8e070350ddae07034c9dce0703489dce0703489dee0703449e0e070359accc378381c0d168b08de2e0702ec9e2e0702e49e2e0702e09e2e0702dc9e4e0702dc9e4e0702e09e2e0702e49e2e0702e89e2e0702f09e0e0702f89e0e0703009dee0703089dce0703149d8e0703249d6e0703349d0e0703449cae07035c8000000228f818eba8644e3193381c0de294381c0da295b81c0d6296b81c0d2297381c0cf298381c0cb298b81c0c8299381c0c5299381c0c2299b81c0bf299b81c0bc29a381c0b929a381c0b629a381c0b3299b81c0b0299b81c0ad299381c0ab298b81c0a8298381c0a6297b81c0a4297381c0a2296381c0a0295381c09f294b81c09d293b81c09b292b81c09a291381c098290381c09728f381c09628db81c09428c381c09328ab81c092289381c091287381c090285381c08f283381c08f281381c08e27eb81c08e27c381c08d279381c08d275b81c08d26fa345bc8d173b81c08e277b81c09027ab81c09127cb81c09227f381c094281381c095282b81c097284381c099285b81c09b287381c09c288381c09e289381c0a028a381c0a228b381c0a428c381c0a628cb81c0a828d381c0ab28db81c0ad28e381c0b028eb81c0b228eb81c0b528f381c0b828f381c0bb28eb81c0be28eb81c0c128e381c0c528db81c0c828cb81c0cc28b381c0d1289b81c0d5287b81c0da285380600eb100000000000000000071b81c0dd273b81c0d9275395cae07035cdd6e0703549dae673381c0d4377b9dcee07034cde2e874381c0d237a381c0d127bb81c0d127db81c0d027fb81c0d0282b81c0cf285b81c0cf288b81c0cf28bb81c0cf28eb81c0ce291b81c0cd294381c0cb296b81c0c9299381c0c729bb81c0c429db81c0c12a0381c0be2a2381c0bb2a4381c0b92a5b81c0b72a7381c0b62a8b81c0b52a9b81c0b52ab381c0b52ac381c0b52adb81c0b52aeb81c0b62afb81c0b62b0b81c0b82b1381c0b92b2381c0ba2b3381c0bc2b3b81c0be2b4b81c0c02b5381c0c22b5b81c0c52b6381c0c72b6b81c0ca2b7381c0cd2b7b81c0d12b8381c0d52b8381c0da2b8b886e2ef1b8bd06e332993d1c0de3b8cca64f474381c0d24b8ca25104823edf6f279381c0cb6b84a2510482381c0c44b84a2510482381c0bf4b7c9e4ee0702e4edd2793b81c0b43b6c9a4ce0702c0ed92693381c0ab3b5b81c0a72b4b81c0a32b4381c09f2b3381c09b2b2381c0972b1381c0942b0381c0902af381c08d2ae381c08a2ad381c0872abb81c0852aab81c0822a9381c07f2a8381c07c2a7381c07a2a5b81c0772a4381c0752) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)

def b35 : Box := ⟨240,256,488,512,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b35c0 : Segment b35 0 256 27921 :=
  Segment.checked (readColumns 256 0xa7b81c0792a8b81c07c2a9b81c07f2aab81c0832ab381c0862ac381c08a2ad381c08d2adb81c0912aeb81c0952afb81c0982b0381c09c2b1381c0a02b1b81c0a32b2381c0a72b3381c0ab2b3c8e46e0702bced12492381c0b33b449248e0702e0ed3249240a04e0702f12d3249240a04e0703052d3249240a04f178b81c0c65b4cc2611389c160afe7f3e9f4f778381c0cb8b4bddd2e070344ed330983ddc6e0703652d2f71b4bcc6d0ec1b3b806cce07036cacae07035cac8e070350ac6e070344ac4e07033cac2e070334abee070330abce070328ab8e070324ab6e070320ab2e070320aaee07031caaae07031caa6e070320aa2e070320a9ce070324a98e07032ca92e070334a8ce07033ca86e070344a80e07034ca7ae070354a70e070354a66e070350a58e07034ca4ae070348a32fc7e3b9dce0703451eaea75381c0d13783b1d8e874381c0d0478381c0d0278381c0d0278381c0d0278b81c0d86c351a8d26933d5e2e07035daed369b391e2e070359accc378b81c0d56ab28de2e0703209e2e07031c9e0e07031c9e0e07031c9dee07031c9dce0703249dae0703289d8e0703349d4e07033c9d0e07034c9cae0703608000000000222ed18c39063ae0190b81c0da292381c0d6293381c0d3294381c0cf295381c0cb295b81c0c8296381c0c5296b81c0c1297381c0be297b81c0bb297b81c0b8297b81c0b5297b81c0b2297b81c0af297381c0ad296b81c0aa296381c0a8295b81c0a6294b81c0a4294381c0a2293381c0a0292b81c09e291b81c09d290b81c09b28fb81c09928e381c09828d381c09628bb81c09528a381c094288b81c092287381c091285381c090283b81c08f281381c08e27f381c08d27cb81c08c279b81c08b275b81c08b26fa2c5bc8b173b81c08c277b81c08d27ab81c08e27d381c08f27fb81c090281b81c092283381c093285381c094286b81c096288381c098289381c09928ab81c09b28bb81c09d28cb81c09e28db81c0a028eb81c0a228f381c0a4290381c0a6290b81c0a8291381c0ab291b81c0ad292381c0b0292381c0b2292b81c0b5292b81c0b7292b81c0bb292381c0be291b81c0c1291381c0c5290b81c0c828fb81c0cc28eb81c0d028d381c0d428bb81c0d9289381c0dd286390604ef10000000000000071b81c0dc273b81c0d7274b81c0d4275b81c0da6d34cdd8e070365b2d2376b81c0d96cb48ddce070365b2d56ab451deed76badd6e773b81c0d96cb55aad1777b81c0d12783b1d8e874381c0d0478ba1d0e070340de6e974b81c0d037b3add6e070340df8e07033ca08e07033ca18e070340a2ae070340a38e070340a46e070340a52e070340a5ee07033ca68e070334a72e07032ca7ae070320a82e070318a8ae07030ca92e070304a96e070300a9ce0702f8aa2e0702f4aa6e0702f4aaae0702f4ab0e0702f4ab4e0702f4ab8e0702f4abce0702f8abee0702fcac2e070304ac6e070308ac8e070310acce070318acee070320ad0e070328ad2e070334ad4e070340ad6e07034cad8e07035cad8e070370adae41b73c06dcf51b74c662f570378edd32993d9cee07034d2dd3198c4e2704823f1f8f87c3d5dee0703322dd4aa549e4f0381bc5e2e070315adb269340e06e0703012db269340e06e0702ed2d92693381c0b63b5c964ae0702c8ed52592b81c0ad3b4b81c0a92b4381c0a52b3381c0a12b2b81c09d2b1b81c0992b0b81c0952afb81c0922af381c08e2ae381c08b2ad381c0872ac381c0842ab381c0802aa381c07d2a9381c07b2a7b81c0782a6b81c0752a5381c0732) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b35_ok : Covered b35 := finish b35c0 (by decide)

def b36 : Box := ⟨240,256,416,464,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b36c0 : Segment b36 0 256 27549 :=
  Segment.checked (readColumns 256 0xa8381c07c2a8b81c0812a9b81c0862aa381c08b2ab381c0902abb81c0952ac381c0992ad381c09d2adb81c0a12ae47a3ce070294ebb1e8f381c0a93afc7e3ee0702b0ebf1f8fb81c0b03b048240e0702ccec3209040200e0702dd2c3209040200e0702e92c3369b48241158ac2e02e0702f9ac30d7db81c0c13b0d3299379bc35ece0703116c3369b431e4e0703212c1369b431dee0703312c1369b431d6e0703412c10b74381c0d43b0421c8e070368ebf031afbf06bcf81aebcc6b8f01adbb46b2eb1ac3a86ace91aaba46a6e91a8ba869eec1a6bb4696ef1a43c468cf455250a86f659a34a80fb5c224a79005e21ca710671b81c0dd5f2152690c73381c0da60a0d25d1374381c0d861a091d4e0703598e81376381c0d465a04ddce070351a8c8642c16080577b81c0d56ab2592b158a095e2e070355aaca652cd6685579381c0d56ab2994b45a2215e6e07022c9e8e0702389eae0702409ece07024c9eee0702589f0e0702649f0e07026c9f2e0702789f2e0702809f2e07028c9f2e0702949f2e0702a09f0e0702ac9f0e0702b89eee0702c49ece0702d09eae0702e09e6e0702f09e2e0703009dee0703149d8e07032c9cee07034c8000023d06192be4652f01963a465ce4198380664e07036ca66e07035ca68e070350a6ae070340a6ce070334a6ee070328a6ee07031ca70e070310a70e070304a70e0702f8a70e0702eca70e0702e0a6ee0702d4a6ee0702cca6ce0702c0a6ae0702b4a68e0702aca66e0702a4a62e07029ca60e070298a5ce070290a58e070288a54e070284a50e070280a4ae07027ca44e070278a3ee070278a38e070274a32e070274a2ce070270a26e070270a1ee07026ca18e07026ca10e07026ca08e070268a00e0702689f6e0702689ece0702689e2e0702689d4e0702689be9b16f2705cce0702749dae07027c9e4e0702849ece07028c9f4e0702949fae0702a0a00e0702a8a04e0702b0a08e0702bca0ce0702c4a10e0702d0a12e0702dca14e0702e4a16e0702f0a16e0702fca16e07030ca16e070318a16e070328a14e07033ca10e07034ca0ce070364a04e017dba440000000000000000000000000001cce371b81c0db376b81c0d6279381c0d327ab81c0d127cb81c0cf27e381c0ce280381c0cc282381c0cb284b81c0ca287381c0c9289b81c0c928c381c0c828eb81c0c8291b81c0c7294381c0c7296b81c0c6299381c0c529bb81c0c329e381c0c12a0b81c0bf2a2b81c0bc2a4b81c0b92a7381c0b72a9381c0b42aab81c0b22acb81c0b12ae381c0b12af381c0b12b0b81c0b12b1b81c0b12b2b81c0b22b4381c0b22b5381c0b32b6381c0b42b6b81c0b62b7b81c0b72b8b81c0b92b9381c0bb2b9b81c0bd2bab81c0bf2bb381c0c22bbb81c0c42bc381c0c72bcb81c0ca2bd381c0ce2bd381c0d22bdb81c0d62bdb81c0db2be38c6f8ef1be3d46f8f771381c0dd3bdce270f674b81c0d04bdcb65b06833f1f8f77bbcde6e070321ef52d96c1a0cf379b81c0c15bd54ea72d96c1a0ce0702ed6f32c9641a0ce0702d52f12c96381c0b03bbcae56e0702b0eeb2a95381c0a83ba4aa54e070290ee52994b81c0a03b8381c09d2b7381c0992b5b81c0962b4b81c0932b3b81c0902b2381c08d2b1381c08a2afb81c0882ae381c0852acb81c0822abb81c07f2aa381c07c2a8b81c0792a7381c0762a4b81c0732) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b36_ok : Covered b36 := finish b36c0 (by decide)

def b37 : Box := ⟨240,256,416,464,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b37c0 : Segment b37 0 256 27687 :=
  Segment.checked (readColumns 256 0xa8b81c07b2a9b81c0812aa381c0862ab381c08c2ac381c0912acb81c0952adb81c09a2ae381c09e2af47e3ee070284ebf1f8fb81c0a53b0c8240e0702a4ec52190b81c0ac3b1c8642e0702c0ec9229140602e0702cd2c92291446230180b81c0b65b2cee772693472391282381c0ba6b2c4dfce0702f4ecb137d381c0c03b2cf279137b381c0c44b2cee771279381c0c74b2cee771277b81c0cb4b2c45d8e07033cecb0e74b81c0d33b2c2dcae070364ec9061b23fc6c6fa1b1bd86c4f21b0bbc6beed1af3b06baeb1adba86b4ea1ac3a86aceb1aabb46a6ee51a44aa0f057220a9cf25aa0ca98f45da00a92f85f1f8a8cfd601f0a870172381c0dc611ed27f0673381c0da621e92770c74381c0d7631e926d1275381c0d5651e52611a76b81c0d3679e51dee070351a8c763ab55a79578b81c0d46a31d8eae571ed5e4e070351a8c8642bd5e7e57a381c0d56ab2592b158a055eae0702109ece07021c9eee0702289f0e0702349f2e0702409f2e07024c9f4e0702589f4e0702649f4e0702709f6e07027c9f6e0702889f4e0702949f4e0702a09f2e0702ac9f0e0702b89eee0702c89ece0702d89e8e0702e89e4e0702f89e0e0703109dae0703289d0e070348800000023900191bd464eee1953a0658e3197380660e07036ca62e07035ca64e070350a66e070340a68e070334a68e070328a6ae07031ca6ae070310a6ae070304a6ae0702f8a6ae0702eca6ae0702e0a68e0702d8a66e0702cca64e0702c4a62e0702bca60e0702b4a5ce0702aca5ae0702a4a56e0702a0a52e070298a4ee070294a48e070290a42e070290a3ee07028ca38e070288a32e070288a2ce070284a24e070284a1ee070280a16e070280a10e070280a08e07027ca00e07027c9f6e07027c9ece07027c9e2e07027c9d4e07027c9bc9f16f2805cce0702889dae0702909e4e0702989ece0702a09f2e0702a89f8e0702b49fee0702bca02e0702c8a06e0702d0a0ae0702dca0ee0702e4a10e0702f0a12e0702fca12e070308a12e070314a12e070324a12e070334a10e070344a0ce070358a06e0703709fce4100000000000000000000000000000073b81c0db277b81c0d627a381c0d227c381c0d027db81c0ce27fb81c0cc281b81c0cb283b81c0ca286381c0c9288b81c0c828b381c0c728e381c0c7290b81c0c6293b81c0c6296381c0c6298b81c0c629b381c0c529db81c0c42a0381c0c32a2b81c0c12a5381c0bf2a7381c0bd2a9381c0bb2ab381c0b82ad381c0b62aeb81c0b52b0381c0b42b1b81c0b42b2b81c0b42b4381c0b42b5381c0b42b6381c0b52b7381c0b52b8381c0b62b9381c0b82ba381c0b92bab81c0bb2bbb81c0bd2bc381c0bf2bcb81c0c12bd381c0c42bdb81c0c62be381c0c92beb81c0cc2bf381c0d02bf381c0d42bfb81c0d82bfb81c0de2c0398700f11c03e0700fa71381c0dd3bfcf67afb74b81c0d04bfcf67afb78381c0c74bf4be5f0783bf5faf379b81c0c06becba5d0783b81c0ba4be4ba5d0783b81c0b54bdcb65b0683381c0b04bd4b65ae0702acef12c96381c0a73bbcae56e07028ceeb2a95381c0a03b9ca652e070270ee32894381c0993b7381c0962b6381c0932b4b81c0902b3b81c08d2b2381c08a2b0b81c0872af381c0842adb81c0812ac381c07e2aab81c07b2a9381c0782a7b81c0742a5381c0712) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b37_ok : Covered b37 := finish b37c0 (by decide)

def b38 : Box := ⟨240,256,416,464,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b38c0 : Segment b38 0 256 27866 :=
  Segment.checked (readColumns 256 0xa9381c07b2aa381c0812ab381c0872ac381c08d2ad381c0912adb81c0962aec7a3ce070268ebf1f8fb81c09e3b0c8240e070288ec52190b81c0a53b248a44e0702a4ecb2291381c0ac3b348e470180b81c0af4b3c8e47128940602e0702cd6d140a04b259229146610e0702d9ad11981381c0b93b4d56ab41a0c65fce0702f16d341a0c65f4e0703012d340a0461ece07030d2d340a0461e6e07031d2d31778381c0ca3b5455dae070338ed51274b81c0d33b5435cae070364ed5081b4c046d2fc1b43e06cef41b33c46caef1b23b46c6ec1b13ac6c0eb1afbac6baeb4c244ab8ec53a10ab4ed579fcab0ee5b1ecaacf05d9e0aa6f25f9d8aa2f6611d4a9cfa71381c0de619d1296fe72381c0dc629cd2910373381c0d9639cd28b0874b81c0d7649c92830d75b81c0d4661c927b1277381c0d369b158aaa551cda6f1978381c0d369b158aaa551cda5f2279381c0d369b198cab559d59e8e07034da6c6632b1587857ab81c0d46a31d8eae571ed5ece0701f89eee0702049f0e0702109f2e07021c9f4e07022c9f6e0702389f6e0702449f8e0702509f8e0702609f8e07026c9f8e0702789f8e0702849f6e0702949f6e0702a09f4e0702b09f2e0702bc9eee0702cc9eae0702e09e6e0702f49e2e0703089dae0703249d0e070348800000000236fd190bd0648ee193ba0654e319638065ae07036ca5ee07035ca60e070350a62e070344a62e070334a64e070328a64e07031ca64e070310a64e070304a64e0702f8a64e0702eca62e0702e4a60e0702d8a5ee0702d0a5ce0702c8a5ae0702c0a56e0702b8a54e0702b4a50e0702aca4ce0702a8a46e0702a4a42e0702a4a3ce0702a0a36e07029ca30e070298a2ae070298a24e070294a1ee070294a16e070294a0ee070290a08e0702909fee0702909f6e07028c9ece07028c9e2e07028c9d4e07028c9bca316f2905cce0702989dae0702a09e4e0702a89ece0702b49f2e0702bc9f8e0702c89fee0702d0a02e0702dca06e0702e4a08e0702f0a0ce0702f8a0ee070304a0ee070310a0ee070320a0ee07032ca0ee07033ca0ce070350a08e070364a00e017d3a440000000000000000000000000000001cee07036c9e0e0703549eae070365b2d56ab451f4e07033c9fce070334a04e07032ca0ce070328a14e070320a1ee07031ca28e070318a34e070318a3ee070314a4ae070314a54e070310a60e070310a6ae070314a76e070314a80e070314a8ae070310a92e07030ca9ce070308aa4e070300aace0702f8ab4e0702f0abce0702e8ac4e0702e4acae0702e0acee0702dcad4e0702d8ad8e0702d8adce0702d8ae2e0702dcae6e0702dcaeae0702e0aece0702e4af0e0702ecaf2e0702f4af6e0702fcaf8e070304afae07030cafee070314b00e070320b00e07032cb02e070338b04e070348b04e070358b06e070368b06e01c1ba4708f31c23e8706fd71381c0dd3c1c01d2e07033cf0541a0c01dee07031d30540a03fdece070301303309842210f47a381c0ba5c0562b1309842210e0702d16ff57abcbe5f0783b81c0af5becba5ce0702acef92e97381c0a73bd4b65ae07028cef12c96381c09f3bb4ae56e070270ee92a95381c0993b8ca250e070258edf2793b81c0933b6381c0902b4b81c08d2b3381c08a2b1b81c0872b0381c0842aeb81c0812ad381c07e2abb81c07b2a9b81c0772a8381c0732a5b81c0702) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b38_ok : Covered b38 := finish b38c0 (by decide)

def b39 : Box := ⟨240,256,416,464,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b39c0 : Segment b39 0 256 28031 :=
  Segment.checked (readColumns 256 0x2a6e0701f0aaae070208aaee070220ab2e070238ab71d8eb81c0923aec7a3ce07025cebf1f8fb81c09a3b0c8240e070278ec72190b81c0a23b2c8a44e070294ecf2391b81c0a83b4492490281381c0ac4b550e87309847628e0702bd6d72086381c0b23b5c820ee0702d4ed91f81381c0b83b647dfce0702f0edb45a2c79f4e0702fd2db45a2c79eee0703092dd1d7a381c0c63b746de2e070328edd1877381c0ce3b7455d4e070348edf1072b81c0d93b7c286df031b73f86dafa1b6bd86d8f31b5bc06d4ee1b4bb46d0ec1b3bac6caeb4fa08ac8eb541ecac4ec579dcac0ec5a9d0abeed5d1c4abaef5f9bcab6f0619b8ab0f4621b4aacf871381c0de631b12a6fc72381c0dc639b12a10073b81c0d9649ad29b0475381c0d6659b12930976381c0d4679b128d0e77381c0d26930d86a6531b1a851378b81c0d26931188a7539b5a7b1879b81c0d26931188a8541bda67237ab81c0d369b158aa9549c99ece07034da6c6632ad567557c381c07827cb81c07b27d381c07e27db81c08227e381c08527e381c08927eb81c08c27eb81c09027eb81c09327f381c09727eb81c09a27eb81c09e27eb81c0a127e381c0a527db81c0a927d381c0ad27c381c0b127b381c0b627a381c0bb278b81c0c1277381c0c8274b81c0d12000000000008bbf863cf51913b864ae9193b90652e0195b81c0dc296381c0d8297381c0d4297381c0d1297b81c0cd297b81c0ca298381c0c7298381c0c4298381c0c1297b81c0be297381c0bc297381c0ba296381c0b8295b81c0b6295381c0b4294381c0b2293b81c0b0292381c0af291381c0ae290381c0ad28eb81c0ad28d381c0ac28c381c0ab28ab81c0ab289381c0aa287381c0aa285b81c0a9283b81c0a9281b81c0a827fb81c0a827db81c0a727b381c0a7278b81c0a7275381c0a626f2985baa8173381c0aa276381c0ac278b81c0ae27ab81c0b127cb81c0b427e381c0b627f381c0b9280381c0bb281381c0be281b81c0c0282381c0c3282b81c0c6283381c0ca282b81c0cd282b81c0d1282381c0d6280b81c0dc27eb8c4000000000000000000000000000000001d0e070375b8da378b81c0d427bb81c0d86c351a8d047e381c0d76bb49a4cd480381c0d66b345a2ce6732d608e070328a12e070320a1ae07031ca24e070318a30e070314a3ae070310a46e070310a52e07030ca5ce07030ca68e07030ca72e07030ca7ee070310a88e070310a92e070310a9ce070310aa4e07030caace070308ab6e070300abee0702fcac4e0702f4acce0702ecad2e0702e8ad8e0702e4adce0702e4ae0e0702e0ae6e0702e0aeae0702e4aeee0702e4af2e0702e8af6e0702ecaf8e0702f4afce0702f8afee070300b00e070308b04e070314b06e07031cb08e070328b0ae070334b0ae070340b0ce070350b0ce070360b0ee070370b0ee31c3bb070ef51c3bf070f0071381c0dc3c340dd2e07033cf0d45a2c15dee07031d30b45a2c15e8e07030130944a2411f8e0702e93073198c2210e0702d130559accc6630884381c0af5c04c2610884381c0ab4bfcbe5f0783b81c0a74becba5ce07028cef72d96b81c09f3bccb258e070270eed2b95b81c0993ba4aa54e070258ee32894381c0933b749e4ee070240ed92693381c08d3b4381c08a2b2b81c0882b1381c0852afb81c0822adb81c07e2ac381c07b2aa381c0772a8b81c0732a5b81c06f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b39_ok : Covered b39 := finish b39c0 (by decide)

def b40 : Box := ⟨240,256,464,488,65536,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b40c0 : Segment b40 0 256 27684 :=
  Segment.checked (readColumns 256 0xa7b81c07b2a8b81c07f2a9b81c0832aa381c0872ab381c08a2ac381c08e2ad381c0922ae381c0962af381c0992b0381c09d2b148642e070280ec92291381c0a43b2c8a44e0702a0ecf2391b81c0ab3b449248e0702bced3249240a04e0702cd2d52592c0a04e0702dd2d72592c4e270281381c0ba5b5ce6732090452290e87421f6e0702fded93a9d421eae07030d2d9399cc1de0e07031d2d9399cc19d8e0703312d90574381c0d23b640dc8e070364ed8ff1b63e86d8f41b5bb06d4e41b4b806d0e070374acee070368acce070360acae070358ac8e070354ac4e070350ac2e07034cabee07034cabce070348ab8e07034cab4e07034cab0e070350aace070358aa6e07035caa2e070364a9ce07036ca96e070365469a3a4381c0d754a54e8b12893e5f2ec76399cce07035558927a0c4220f87c3b1d8e0703515c9169e43a1cf77bbadd6e070349629069b3dde0ee773b1d8e874381c0d15924de5d0478381c0d05925d1e2e07033d6a9b379381c0d56ab41a0ca5ea7d5e6e070345a2c26128d1e6e070349a4c361a951e8e070349a4c46229d1e8e0702a09eae0702a89eae0702ac9eae0702b09eae0702b89eae0702c09eae0702c89eae0702d09e8e0702d89e8e0702e09e6e0702ec9e4e0702f89e0e0703049dee0703149dae0703289d4e07033c9cee0703588000000000022af018dba0640e2191b81c0de293381c0da294381c0d6295381c0d2295b81c0cf296381c0cb296b81c0c8297381c0c5297b81c0c2297b81c0be297b81c0bc297b81c0b9297b81c0b6297381c0b3296b81c0b1296381c0af295b81c0ad295381c0ab294381c0a9293b81c0a7292b81c0a6291b81c0a4290b81c0a328fb81c0a128eb81c0a028d381c09e28bb81c09d28a381c09c288b81c09b287381c09a285381c099283381c098281381c09827eb81c09727c381c097279381c096275b81c09626fa585bc96173b81c097277381c09927a381c09a27cb81c09c27eb81c09e280b81c09f282381c0a1283b81c0a3285381c0a5286381c0a7287b81c0a9288b81c0ab289381c0ad28a381c0af28ab81c0b128b381c0b428bb81c0b628c381c0b928cb81c0bc28cb81c0be28cb81c0c228c381c0c528c381c0c828bb81c0cc28b381c0d028a381c0d4288381c0d928638060ce71000000000000000000000072381c0de6f36cdd4e572b81c0db6db591dae673381c0da6d34d1e0e874381c0d96cb491e4e974b81c0d86c351a8d057aba9d4e070361b0d46a33d5eeeb75b81c0cf37db81c0ce27f381c0cd281381c0cc283b81c0cc286b81c0cb28a381c0cb28d381c0cb290381c0cb293b81c0cb296381c0cb299381c0cc29bb81c0cb29e381c0ca2a0b81c0c82a2b81c0c72a4b81c0c52a6b81c0c22a8b81c0c02aab81c0be2ac381c0bc2adb81c0bb2aeb81c0ba2b0381c0ba2b1381c0b92b2381c0b92b3381c0ba2b4381c0ba2b5381c0bb2b6381c0bd2b6b81c0be2b7b81c0c02b8381c0c12b9381c0c42b9b81c0c62ba381c0c82bab81c0cb2bb381c0ce2bbb81c0d12bbb81c0d52bc381c0d92bc3806f2e91bcbd06f2fa1bcbf1c4e070374ef13a9d3f5cee0703492f13b9dbf9dae0703292eefe7a381c0c43bbd46a32b95c160af279381c0be6bb4ae570582b81c0b94bacaa550582b81c0b44ba4aa54e0702bcee72994b81c0ab3b8ca250e07029cedf2793b81c0a33b749e4ee07027ced92693381c09b3b4b81c0972b3b81c0932b2b81c0902b1381c08d2b0381c08a2aeb81c0872ad381c0842abb81c0812aa381c07f2a9381c07c2a7b81c0792a6381c0762a4b81c0732) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b40_ok : Covered b40 := finish b40c0 (by decide)

def b41 : Box := ⟨240,256,488,512,65536,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b41c0 : Segment b41 0 256 27508 :=
  Segment.checked (readColumns 256 0x2a2e0701e0aa6e0701f0aaae0701fcaaee07020cab2e07021cab8e070228abce070238ac0e070248ac4e070254ac8e070264acce070270acf2391b81c0a03b4c9248e070290ed72592b81c0a83b649a4ce0702acedb2693381c0af3b749e4f0381b81c0b34b7c9e4f0381b81c0b74b84a2510482381c0bc4b84e6731d8ec3e1f0884409f4e070301ee33a9d40de4e0703152e3399cc09dae07032d2e3399cc05d0e0703452e50072381c0d93b93f46e2f81b8bc46e0e71b83806dee07036cadce070360adae070354ad8e07034cad6e070344ad4e07033cad0e070338acee070330acae07032cac8e07032cac4e070328ac0e070328abce07032cab8e07032cab4e070334aaee070338aaae070340aa4e070348a9ee07034ca98e070350a92e070350a8ae070348a80e070344a76e070340a6ae07033ca5d0783bcde6e974b81c0ce59240a04f178b81c0cd4863d9eceb75b81c0cd47c3b1d8e070330decf0783add6e0703311eaf2793bddeea75381c0d56ab41a0ca77ab81c0d46a31cdeae070349a4c437ab81c0d168b08deae070341a0c037ab81c0bf27a381c0bf27a381c0bf279b81c0c0279381c0c2278b81c0c4278381c0c6277b81c0c9276b81c0cc275381c0d0273b81c0d620000000000000833e8624ec18c394638e0190381c0db291381c0d7292381c0d3293381c0cf293b81c0cb294b81c0c8294b81c0c4295381c0c1295381c0be295b81c0bb295381c0b8295381c0b6294b81c0b3294381c0b1293b81c0af293381c0ad292381c0ab291b81c0a9290b81c0a728fb81c0a528eb81c0a428db81c0a228cb81c0a028b381c09f289b81c09e288b81c09c286b81c09b285381c099283381c098281381c09727f381c09627cb81c095279b81c094275b81c09426fa4c5bc94173b81c095277b81c09627ab81c09727d381c09927f381c09a281381c09b283381c09d284b81c09f286381c0a0287b81c0a2288b81c0a4289b81c0a528b381c0a728bb81c0a928cb81c0ab28db81c0ad28e381c0af28eb81c0b228f381c0b428fb81c0b628fb81c0b9290381c0bc290381c0bf290381c0c228fb81c0c528fb81c0c828eb81c0cc28db81c0d028cb81c0d428b381c0d9289b81c0de286b9060aee100000000000000000072381c0da274b81c0d42763a5d2e673381c0d14773a9d4e773b81c0d76bb395dee07035daecd378bb1d8e874381c0d66b3315e4ed76ba5d2e070359accc57a3a9d4e070359accc47aba9d4e070359accc47bbadd6e070359acd168b315f2ec76381c0cc37e3b9dce070330e04f178b81c0cc384b81c0cc288b81c0cc28d381c0cc291381c0cc294b81c0cc297b81c0cd29ab81c0ce29d381c0ce29fb81c0ce2a2381c0ce2a4381c0cc2a6381c0ca2a8381c0c82a9b81c0c72ab381c0c52ac381c0c32adb81c0c22aeb81c0c12b0381c0c12b1381c0c02b2381c0c12b3381c0c12b4381c0c22b4b81c0c32b5b81c0c42b6381c0c62b7381c0c72b7b81c0c92b8381c0cb2b8b81c0ce2b9381c0d12b9b81c0d42ba381c0d72ba381c0db2bab846eaeb1bb3d46ecfb1bb3f9c4e070374eeb3a9d3fdcee0703492eb3a9d401d8e07032d2eb3b9dc05e4e0703152e9399cc6e370c864160afe7eb81c0bf7b9ca6530482381c0ba4b9ca6530482381c0b64b94a652e0702c4ee32894381c0ad3b7c9e4ee0702a4edd2793b81c0a53b649a4ce070284ed52592b81c09d3b4381c0992b3381c0952b2381c0922b1381c08e2afb81c08a2aeb81c0872adb81c0832ac381c0802ab381c07d2a9b81c07a2a8b81c0772a7381c0742a5b81c0712) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b41_ok : Covered b41 := finish b41c0 (by decide)

def b42 : Box := ⟨240,256,464,512,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b42c0 : Segment b42 0 256 27514 :=
  Segment.checked (readColumns 256 0xacb81c0722adb81c0762af381c07b2b0381c0802b1381c0842b2381c0892b3381c08d2b4381c0912b54964ae070254ed72592b81c0993b6c9a4ce070274edf2793b81c0a13b84a250e070294ee32894381c0a93b94a6530482381c0ad4b9ca6530482381c0b04ba4aa55178bc160ae0702d16eb4fa7caa55178bc160ae0702e1aeb0a7eb81c0bc3bac29eee070304eed40a0429e4e0703152ed40a0429dce0703292ed0875381c0d03bb415cae070360eed011bb3e86ecf41babb46e8e71ba38c6e6e01b9381c0dd2b8b81c0da2b8381c0d92b7381c0d72b6b81c0d62b6381c0d52b5381c0d52b4381c0d52b3b81c0d52b2b81c0d52b1b81c0d62b0b81c0d72afb81c0d92ae381c0db2ad381c0da2abb81c0d72aa46a34fd7ebb9dce773b81c0d54da51ea3188c3f1f8ee77381c0d35023da9d178bbedf6ed76b81c0d051235a95158abe9f4ed76b81c0ce52231a8912893e5f2ec76381c0cd51241a7d0f87bddeef178badd6e07032da6d0b85c0200f57ab81c0ca595c35f0f2793b1d8e0703255f0f57abc9e4ec76381c0c957c381c0d46a3399ccb65b1d5f2e07034da6cc663151f2e070341a0c037d381c0ce672ecdf4e07033198b737d381c0cb65ad4df4e07032994b437d381c0ca652d0df4e07032994b437d381c0b527cb81c0b627c381c0b827bb81c0ba27b381c0bc27a381c0bf279381c0c2278381c0c6276b81c0cb274381c0d3200000000000000089bd4632ec18eb98640e0191b81c0dc292b81c0d8293381c0d4294381c0d0294b81c0cc294b81c0c8295381c0c5295381c0c2295381c0bf294b81c0bc294381c0ba293b81c0b7293381c0b5292b81c0b3292381c0b1291381c0af290b81c0ad28fb81c0ab28eb81c0a928db81c0a828cb81c0a628b381c0a4289b81c0a3288b81c0a2286b81c0a0285381c09f283381c09e281381c09d27eb81c09c27c381c09c279381c09b275b81c09b26f2685bc9b173381c09c277381c09e27a381c09f27cb81c0a127eb81c0a3280381c0a5282381c0a7283b81c0a9284b81c0ab286381c0ad287381c0af288381c0b1288b81c0b3289b81c0b528a381c0b828ab81c0ba28b381c0bd28b381c0c028bb81c0c328bb81c0c628bb81c0c928b381c0cd28ab81c0d128a381c0d5289381c0da287b80614e71803cc400000000000000000000001cae070375bad9376399cce070365b2d24783a1d0e07035daece479ba5d2e070359accc47aba9d4e070355aaca47bbadd6e070355aac947cbb1d8e070355aacf67b255f6ed76b81c0d46a3399cc857f3bddee070351a8ce67321600f078381c0d46a3399ccb65b1da08f279381c0c7384bd1e8e07031ce1ef77bb81c0c638b3edf6ed76b81c0c648eb81c0c6292b81c0c6296381c0c7299381c0c729c381c0c829f381c0c82a1b81c0c92a4381c0cb2a6b81c0cc2a9381c0cc2ab381c0cc2ad381c0cb2aeb81c0c92b0381c0c82b1381c0c72b2b81c0c52b3b81c0c42b4b81c0c42b5b81c0c32b6b81c0c32b7b81c0c42b8b81c0c52b9b81c0c62ba381c0c72bab81c0c82bbb81c0ca2bc381c0cc2bcb81c0ce2bd381c0d02bdb81c0d32be381c0d62beb81c0da2beb81c0de2bf3906fcec1bf3d46fefc1bf401c4e070374efd0374b81c0d13bf502810377381c0c94bed02810379b81c0c34bed0281037db81c0bd4be556ab2e9741e0ee0702e16f72d96c1a0ce0702cd2f52d96c1a0ce0702b92f32c96381c0aa3bc4b258e070294eef2b95b81c0a13bb4ae56e070274ee92a95381c0983b94a652e070250ee12894381c0903b7381c08c2b6381c0882b5381c0842b3b81c0802b2b81c07d2b1381c0792afb81c0762ae381c0732acb81c06f2abb81c06c2a9b81c0692) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b42_ok : Covered b42 := finish b42c0 (by decide)

def b43 : Box := ⟨240,256,464,512,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b43c0 : Segment b43 0 256 27812 :=
  Segment.checked (readColumns 256 0xadb81c0712aeb81c0762afb81c07b2b1381c0802b2381c0852b3381c0892b4381c08e2b5381c0922b649a4ce070258edd2793b81c09a3b84a250e070278ee52994b81c0a13b9ca652e070294eeb2a95381c0a93bb4ae570582b81c0ac4bbcae570582b81c0b04bbcae57188c43a1d0582b81c0b46bc44202e0702e0ef344a2441f6e0702f12f344a2441eee0703012f544a243de4e0703152f50e77381c0ca3bd431d4e070340ef70872b81c0d83bdc0c6f6fc1bd3d86f4ef1bcba46f0e51bc3846eee01bb381c0dc2bab81c0da2ba381c0d92b9381c0d82b8b81c0d72b7b81c0d62b7381c0d62b6381c0d62b5b81c0d62b4b81c0d72b3b81c0d82b2381c0da4e234ec4e07036d42883afb81c0d952214ebae07035d4c833ad4763afe7f3bddee773b81c0d454209eaf1b8dbf5faee77381c0d254a05aa91a8d3f5faee77381c0cf55205aa1188c3f1f8ee77381c0cd55a05a97158abe9f4ed76b81c0cb55a0da8b12893e5f2f2793b1d8e070329528879f43e1ef77bb81c0c95323d66d0b85bd5eae0703214498594445f8f57abb9dce07034da6cd66b2994c687dbd1e8ed76b81c0d168b2994c267dbddeef47a3b5dae0703359aba67db81c0c964ac8df8f87c3d5eaee77381c0c8642bd9f8e07031d8eae37e381c0c763ab4df8e07031d8eae37e381c0c763ab8df8e0702bc9f6e0702c09f6e0702c89f4e0702d09f2e0702dc9eee0702e49ece0702f09e8e0703009e2e0703109dce0703289d2e07034880000000000000000224f518c3b0638e618fb80642e070370a46e07035ca4ae07034ca4ce07033ca4ee070330a4ee070320a4ee070314a4ee070308a4ce070300a4ce0702f4a4ae0702eca48e0702e0a46e0702d8a42e0702d0a40e0702c8a3ce0702c0a38e0702b8a34e0702b0a30e0702aca2ce0702a4a26e0702a0a20e070298a1ae070294a14e07028ca0ce070288a04e0702849fae0702849f0e0702809e4e07027c9d6e0702789bc9e16f27c5cce0702809dce0702889e8e0702909f0e0702989f8e0702a0a00e0702a4a06e0702aca0ce0702b4a12e0702bca16e0702c4a1ae0702cca1ee0702d8a20e0702e0a22e0702e8a26e0702f4a26e070300a28e070308a28e070318a28e070324a28e070330a26e070340a24e070350a22e070364a1ce070378a16e41823b840000000000000000000000001cce471b81c0dd6eb651dae673381c0d96cb451e2e874381c0d76bb351eaea75381c0d56ab291f0ec76381c0d46a3211f4ed76b81c0d46a31d1f8ee77381c0d369b191feef77b81c0d369b15204f178b81c0d369b3198c5582bc9e4e07034da6cc66315612f47a381c0d369b3198c964b15a1cf77bb81c0c538abe9f4e070314e38fe7f3bddee070315246e070314a54e070314a62e070314a70e070318a7ce070318a86e07031ca90e070320a9ae070324aa4e07032caace070330ab6e070334abce070330ac4e07032cac8e070328acee070320ad2e07031cad8e070318adce070314ae0e070314ae4e070314ae8e070314aece070318aeee07031caf2e070320af4e070328af6e07032caf8e070334afce070340afee070348afee070354b00e070360b02e070370b02e01c139c704ef1c13dc704fe1c140dc4e070374f050774b81c0d03c0c21dce070324f0345a2c25e6e07030930144a2425f2e0702f52ff43a1c964b168b43e1f0b85c2202e0702de2ff57abcbe5f0783b81c0b25bf55aad2f97c1e0ee0702b96fb69b4d56ab2e9741e0ee0702a5af72d96b81c0a53bd4b65ae070284ef32c96381c09c3bbcae56e070260eeb2a95381c0943b9ca652e070240ee32894381c08c3b7381c0882b6381c0832b4b81c0802b3b81c07c2b2381c0792b0b81c0762af381c0722adb81c06f2ac381c06b2aa381c0682) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b43_ok : Covered b43 := finish b43c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨240,256,320,512,32768,98304⟩ := (cutB 416 (cutF 65536 (cutB 368 (cutF 49152 (cutB 344 b0_ok b1_ok) (cutF 57344 b2_ok (cutB 344 b3_ok b4_ok))) (cutF 49152 (cutB 392 b5_ok b6_ok) (cutF 57344 b7_ok (cutB 392 b8_ok b9_ok)))) (cutB 368 (cutF 81920 (cutF 73728 (cutA 248 b10_ok b11_ok) (cutA 248 (cutB 344 b12_ok b13_ok) b14_ok)) (cutF 90112 (cutA 248 (cutB 344 b15_ok b16_ok) (cutB 344 b17_ok b18_ok)) (cutA 248 (cutF 94208 b19_ok b20_ok) (cutF 94208 b21_ok b22_ok)))) (cutF 81920 (cutF 73728 (cutA 248 b23_ok b24_ok) (cutA 248 b25_ok b26_ok)) (cutF 90112 b27_ok b28_ok)))) (cutF 65536 (cutB 464 (cutF 49152 (cutB 440 b29_ok b30_ok) (cutB 440 b31_ok b32_ok)) (cutF 49152 b33_ok (cutB 488 b34_ok b35_ok))) (cutB 464 (cutF 81920 (cutF 73728 b36_ok b37_ok) (cutF 90112 b38_ok b39_ok)) (cutF 81920 (cutB 488 b40_ok b41_ok) (cutF 90112 b42_ok b43_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
