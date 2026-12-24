import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
def b0 : Box := ⟨112,128,256,288,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 28203 :=
  Segment.checked (readColumns 256 0x218e0701a0a14e070198a10e070190a0ce070188a06e070180a00e0701789fae0701709f2e07016c9eae0702753a59378381c0be5f2713858474b81c0cf67af97c9c4e15d5b65616d9545cae0701549d8e0701509e2e0701509ece0701509f6e0701509fee070150a06e070150a0ee070150a16e070154a1ce070154a24e070158a2ae07015ca30e070160a38e070164a3ee070168a44e07016ca4ae070174a50e070178a54e070180a5ae070184a60e07018ca64e070194a68e07019ca6ce0701a8a70e0701b0a72e0701bca76e0701c8a78e0701d4a7ce0701e0a7ee0701eca80e0701fca82e070208a86e070218a88e070228a8ae070238a8ce070248a8ee070258a90e070268a93148a381c09f3a54562ae07028ce95158ab81c0a83a54562ae0702b0e95158ab81c0b13a54562afa7d381c0b64a550e873c9e4be5f158abe9f4e0702ede93148a3e9f4e070305290fa78381c0c73a448a44fc75381c0cd4a3c8a44fe73381c0d54a3bfc68cfd1a2be0686f21a0ba067ee119eb81c0dd29db81c0db29cb81c0d929bb81c0d729ab81c0d6299b81c0d5298381c0d4297381c0d3296381c0d3294b81c0d3293381c0d3292381c0d4290b81c0d428f381c0d528db81c0d728bb81c0d828a381c0db288381c0dd285b8060ae617d3c04000000000000001bcd8172381c0d3273b81c0d1274b81c0d1275381c0d1275b81c0d2275381c0d3273b81c0d6272381c0d9200803c4608e8184381c0dc285b81c0d8287381c0d4288381c0d1289b81c0cd28ab81c0ca28bb81c0c728cb81c0c428d381c0c028e381c0bd28eb81c0ba28f381c0b728fb81c0b4290381c0b1290381c0ae290b81c0ab290b81c0a8290b81c0a5290b81c0a2290b81c0a0290b81c09d290b81c09a290381c09828fb81c09528f381c09328eb81c09128e381c08f28d381c08e28cb81c08c28bb81c08a28ab81c089289b81c087288b81c086287b81c085286b81c083285b81c082284381c081283381c080281b81c07f280381c07e27eb81c07d27cb81c07c27b381c07b279381c07b276b81c07a274381c0792701e45a2791671e45c6e0692994c79377b81c0d46a31d8ead56a4d267967c381c0c763ab55a7a47f381c0c763ab55a7a482381c0c763ab95c7b484b81c0ae571ece1ce0702b95c7c389b81c0af579f4e2ee0702c1607f38db81c0b058200e3ce070208a44e07020ca4ae070214a50e07021ca58e070224a5ce07022ca62e070234a68e07023ca6ce070244a72e07024ca76e070254a7ae07025ca80e070264a84e070270a88e070278a8ae070284a8ee070294a8ee0702a0a90e0702b0a90e0702bca92e0702c8a92e0702d4a92e0702e4a92e0702f0a92e0702fca90e070308a8ee070314a8ee070324a8ae070330a88e07033ca86e07034ca82e070358a7ee070368a7ae070378a74e419bbb0666f719740464d0c100072381c0db273381c0d9274381c0d8274b81c0d7275b81c0d6276381c0d5276b81c0d4277381c0d2277381c0d1277b81c0d0278381c0d0278b81c0cf278b81c0ce279381c0cd279b81c0cc27ab81c0cb27bb81c0cb27d381c0ca27eb81c0c9281381c0c8283381c0c5286381c0c228a381c0bf28e381c0bc292b81c0b9296b81c0b6299381c0b429b381c0b229d381c0b129f381c0b02a1381c0af2a2b81c0af2a4381c0af2a5b81c0af2a7381c0b02a8b81c0b02a9b81c0b12ab381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨112,128,256,288,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27153 :=
  Segment.checked (readColumns 256 0x85b81c060285381c05e284381c05c283381c05a281b81c058280381c05627eb81c09a4d150df2e070269345337ab81c0994c944de0e0702f178984c1411d2e0703399cbc5e261304f56c9385b293499349c8e0701349d6e0701309e0e0701309eae0701309f4e0701309fce070130a04e070130a0ce070134a12e070134a1ae070138a20e070138a26e07013ca2ee070140a34e070144a3ae07014ca40e070150a46e070154a4ae07015ca50e070164a54e070168a5ae070170a5ee070178a62e070184a66e07018ca68e070198a6ce0701a0a6ee0701b0a70e0701bca72e0701c8a74e0701d8a76e0701e4a78e0701f4a7ce070204a7ee070214a80e070224a84e070234a871188b81c0923a244a24e070258e891289381c09b3a2c4a24e070280e8b1289381c0a43a244a24e0702a4e8912894160af97cb81c0ae5a1c9249158ac361b0984c1dfce0702cde872693425eee0702e52852793c31e4e0702fd2850f77381c0c53a1441d6e07032ce850e73b81c0d33a142c683071a040c67cfe19e3e0674f019cbac66ee719ab90666e2198b8065ee0196b81c0de295381c0de294381c0de293381c0de291b81c0de290b8063ce018db84630e218a394620e81863ac60af11000000000000000006f34c5c6e07033c9cae0703389cee0703389cee07033c9cee0703409cee0703489cae0703549c6e070360800001f2e0703789fee070364a04e070354a0ce070348a10e070338a16e07032ca1ae070320a1ee070314a20e070308a24e0702fca26e0702f0a28e0702e4a2ae0702d8a2ce0702cca2ee0702c0a2ee0702b4a2ee0702a8a30e0702a0a30e070294a30e070288a30e070280a2ee070274a2ee07026ca2ce070264a2ae07025ca26e070254a24e070250a22e070248a1ee070240a1ce07023ca18e070238a14e070230a10e07022ca0ce070228a08e070224a04e0702209fee07021c9f8e0702189f4e0702149eee0702149e6e0702109e0e07020c9d8e07020c9cee0702089c08116aa04594811632045c6e0703798e81378381c0d8652994c8247cb81c0d56ab3d9ccc6632592b158a693482880381c0c964ac9649b4da0d60ce07032592b25926d368f47a0da18e0702c96484388b81c0b259210e2ce0702cd668538d381c0b359a18e3ce0702d16887391381c0b45a220e4ce0702d56a8a394b81c08c296b81c08e298381c08f299b81c09129b381c09329cb81c09529db81c09729f381c0992a0381c09b2a1b81c09d2a2b81c09f2a3b81c0a12a4b81c0a32a5b81c0a72a6381c0aa2a6b81c0ad2a7381c0b12a7381c0b42a7b81c0b72a7b81c0ba2a7b81c0bd2a7b81c0c02a7b81c0c42a7381c0c72a6b81c0ca2a6b81c0cd2a6381c0d12a5381c0d42a4b81c0d82a3b81c0dc2a2b80684e61a03b8678f719c4006670a1954584001cce0703649d0e07035c9d4e07036db6d5376381c0d4277381c0d96cb48ddee0703449e0e0703409e4e07033c9e6e0703349e8e0703309eae07032c9ecf0783add6e0703291eef178badd6e0703211f0ec76381c0c737d381c0c627db81c0c527eb81c0c527fb81c0c4281381c0c4282b81c0c4284b81c0c3286b81c0c1289b81c0bf28db81c0bd293381c0bc298381c0ba29b381c0b829db81c0b72a0381c0b52a2381c0b42a4381c0b32a6381c0b22a7b81c0b22a9381c0b22aab81c0b22ac381c0b22adb81c0b32aeb81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨112,128,288,320,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28459 :=
  Segment.checked (readColumns 256 0x208e0701c8a06e0701bca02e0701b4a00e0701a89fce0701a09f8e0701989f2e0701909ece0702854262379381c0a050180ddce07030180a05017d1d0e070341a0c06027d3e5e56d9705b49b4d96c9cae07016c9d6e0701689e0e0701649e8e0701649f0e0701649f8e070160a00e070160a08e070160a10e070164a16e070164a1ce070168a24e070168a2ae07016ca30e070170a38e070174a3ee070178a44e07017ca4ae070180a50e070184a54e07018ca5ae070194a60e070198a66e0701a0a6ae0701a8a70e0701b0a74e0701bca78e0701c4a7ce0701d0a7ee0701d8a82e0701e4a86e0701f4a88e070200a8ce070210a8ee07021ca92e07022ca94e07023ca96e07024ca9ae07025ca9ce070270a9f178bb81c0a03a846230e070294ea1188c381c0a93a8c6230e0702b8ea3188c381c0b33a8c6230fc7e381c0b94a8cd269188c3f1f8e0702f96a1188c3f1f8f57abb9dce070315aa12391bddd8e07032d2a124923e5cce07035129efa1a7be469cf41a6bac696e01a5381c0db2a4381c0d82a3b81c0d52a2b81c0d22a2381c0d02a1381c0ce2a0381c0cc29f381c0ca29e381c0c929db81c0c829cb81c0c729bb81c0c629a381c0c5299381c0c5298381c0c4297381c0c4296381c0c4294b81c0c4293b81c0c5292381c0c5290b81c0c628f381c0c728db81c0c828bb81c0ca289b81c0cc287b81c0cf285b81c0d2283381c0d5281381c0d827eb81c0db27bb805dee610000000000713805c4e0703789c4e0703789c4e07037880000001d6e017a381c0d927cb81c0d527f381c0d1281381c0ce282b81c0cb284381c0c7285b81c0c4286b81c0c1287b81c0be288b81c0ba289381c0b7289b81c0b428a381c0b128ab81c0ae28b381c0ab28bb81c0a828bb81c0a528bb81c0a228bb81c09f28bb81c09d28b381c09b28b381c09828ab81c09628a381c094289b81c092288b81c091288381c08f287b81c08d286b81c08c285b81c08a284b81c089283b81c087282b81c086281b81c085280381c08327eb81c08227db81c08127bb81c08027a381c07f278381c07e276381c07d273b81c07c2701ec5a27a1671e45c6e0692994c79378381c0da6d34da6c6632b1587867c381c0c6632b1587847fb81c0c6632b15878482b81c0ac561e0e16e0702b15878388381c0ad569e4e28e0702b55a7a38cb81c0ae571ece3ae0701f0a42e0701f8a4ae0701fca50e070204a56e070208a5ee070210a64e070218a6ae07021ca70e070224a74e07022ca7ae070234a7ee07023ca84e070244a88e07024ca8ce070254a90e07025ca94e070268a98e070274a9ae070280a9ce070290a9ee07029ca9ee0702a8aa0e0702b4aa0e0702c0aa2e0702ccaa2e0702dcaa2e0702e8aa2e0702f4aa0e070300aa0e07030ca9ee07031ca9ce070328a9ce070334a98e070344a96e070350a94e070360a90e070370a8ce11a23a8684f519fbf06770319b42c65f1472b81c0d9373b81c0d6274b81c0d3275381c0d2275b81c0d1276b81c0d0277381c0d0277b81c0d0277b81c0d0278381c0d0278b81c0d0279381c0d0279381c0cf279b81c0ce279b81c0cd27a381c0cc27a381c0cc27a381c0cc27a381c0cb27a381c0cb27ab81c0cb27ab81c0cb27b381c0ca27bb81c0cb27d381c0cb27f381c0cb281b81c0c9285381c0c828db81c0c6294381c0c4298381c0c229ab81c0c029d381c0bf29f381c0be2a1381c0bd2a3381c0bc2a4b81c0bc2a6381c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨112,128,288,320,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27625 :=
  Segment.checked (readColumns 256 0x81381c069281381c066280b81c06427fb81c06227f381c05f27e381c09f4f974df2e0702793c5b37b381c09d4e968de6e0702f97c9c4e1611dce0702f97c9c4e15d1d0e070361b0cf67af97c9b4d9559b05416c14c5c6e0701489d4e0701489dee0701449e6e0701449eee0701409f6e0701409fee070140a06e070140a0ce070144a12e070144a1ae070148a20e070148a26e07014ca2ce070150a32e070154a38e070158a3ee07015ca44e070164a4ae070168a4ee070170a54e070178a5ae07017ca5ee070184a64e070190a68e070198a6ce0701a0a70e0701aca74e0701b8a76e0701c4a7ae0701d0a7ce0701dca80e0701eca82e0701f8a86e070208a8ae070218a8ce070228a90e07023ca93148a381c0933a54562ae070260e97158ab81c09c3a645a2ce070284e99168b381c0a63a645a2ce0702ace993e9f4c663168b3edf6e0702c5a993198c5a2d088440602fb7db81c0b67a649e4f037b381c0bc4a64a2510578381c0c34a641dd6e070328e990773b81c0d23a6414699021a5bf4692f61a43b468ee51a2b80688e070374a86e070368a82e070360a7ee070358a7ce070350a78e07034ca76e070344a72e070340a6ee07033ca6ae070338a66e070338a62e070334a5ee070334a5ae070334a56e070334a52e070334a4ce070338a48e070338a44e07033ca3ee070340a36e070344a30e07034ca28e070354a20e07035ca18e070364a10e07036ca08e0703789fee117cb905e2eb1000000000071381c0de271b81c0de271b81c0de271381c0dd2000000000074b81c0de278b81c0d727ab81c0d327cb81c0cf27eb81c0cb27fb81c0c8281381c0c4282381c0c1283381c0be283b81c0bb284b81c0b8285381c0b5285b81c0b2286381c0af286b81c0ac286b81c0a9287381c0a6286b81c0a3286b81c0a1286b81c09f286381c09d285b81c09b285381c099284b81c097284381c096283b81c094282b81c093282381c091281381c090280381c08f27f381c08d27e381c08c27d381c08b27bb81c08a27a381c089278b81c088277381c087275381c086273381c0852702105a88316520858c81171b81c0de63a04de2e07036194a6532051f4e070351a8ce6732190b0582613080780b81c0c8642c160984c201610e07032190b05820121ae0702c16080389b81c0b158a04e2ee0702c5628138e381c0b158a08e40e0702c96483392381c0b259210e50e070214a58e07021ca60e070220a66e070228a6ce070230a72e070234a78e07023ca7ee070244a84e07024ca88e070250a8ee070258a92e070260a96e070268a9ce070270aa0e07027caa2e070288aa4e070294aa6e0702a4aa8e0702b0aaae0702bcaaae0702c8aace0702d4aace0702e0aace0702ecaace0702f8aace070304aace070314aaae070320aaae07032caa8e07033caa6e070348aa4e070358aa0e070368a9ee070378a9ae31a5bac692f41a33f46870419fc3067316173381c0d8274381c0d4275b81c0d1276b81c0cf277381c0ce278381c0cd278b81c0cc279381c0cc27a381c0cb27ab81c0cb27b381c0d66b32cdeee070355aaca37bb81c0ca27c381c0c927cb81c0c827cb81c0c727d381c0c627d381c0c627d381c0c527db81c0c527db81c0c427db81c0c427e381c0c427eb81c0c427fb81c0c5281381c0c6282b81c0c6284b81c0c5287b81c0c52954160ae070310e6d0b85b81c0c339eb81c0c12a1381c0c02a3381c0bf2a5381c0bf2a7381c0be2a8b81c0be2aa381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨112,120,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27655 :=
  Segment.checked (readColumns 256 0x21ce070154a18e07014ca14e070144a10e07013ca0ce070134a06e0701309fee0702552a4a37db81c0954a924deee0702e974944a1211e2e0702e97493499b4da46575381c0d76bb359aba5d24d264566c9145c4e0701109d4e0701109dee07010c9e8e07010c9f2e07010c9fae07010ca02e07010ca0ae07010ca10e070110a18e070110a1ee070114a26e070118a2ce07011ca32e070120a38e070124a3ee070128a42e070130a48e070134a4ce07013ca52e070144a56e07014ca5ae070154a5ee07015ca60e070168a64e070170a66e07017ca68e070188a6ce070194a6ce0701a4a6ee0701b0a70e0701c0a72e0701cca74e0701dca76e0701eca78e070200a7d0f87b81c08439fc3e1ee070220e7f0f87b81c08d39fc3e1ee070248e7f0f87b81c09639f49a4d1a8d43e1ee07026d67b3399ca6531585381c0a059e4aa551981b81c0a549e479fce0702ace77217d381c0b039dc89ece0702d8e792179b81c0bc39e479e0e070308e7b1b76381c0c939f459d0e070348e7d0f19f4286790519dc00672fa19c3d466cf019abb4666eb198ba8660e819739c658e7195398650e6193398646e7190b9c63ce818dba8630eb18abb4622f0186bcc60ef810000000000000006f3245c4e07031c9cce0703189d0e0703189d2e0703189d4e07031c9d4e0703249d2e07032c9d0e0703389cce0703489c8e0703589c0de10007bb805f6e07036c9fee070360a02e070354a08e070344a0ce070338a10e07032ca12e070320a16e070314a18e070308a1ae0702fca1ce0702f4a1ee0702e8a20e0702dca20e0702d0a22e0702c8a22e0702bca22e0702b4a22e0702a8a22e0702a0a22e070294a22e07028ca20e070284a1ee07027ca1ee070274a1ce07026ca1ae070264a16e070260a14e070258a12e070250a0ee07024ca0ce070248a08e070244a04e070240a00e07023c9fce0702389f8e0702349f2e0702309eee07022c9e8e07022c9e2e0702289dce0702249d6e0702249d0e0702209c6e0702209bc88169a2059288161a245e0e070365808937cb81c0d35fa28e02e0703318aa85422d210e07032d96b65b285428b587381c0cb65ad96ca150a31626e0702d96ca150a5d2e8c58c381c0b65b28542974ba49248c68eb81c0b75ba34e42e0702dd6e8d392b81c0b75ba34e52e0702dd6e8e396b81c0b85c23ce62e0702e5729139a381c09229bb81c09429db81c09629eb81c0972a0381c0992a1b81c09b2a3381c09d2a4381c09f2a5381c0a12a6381c0a32a7381c0a62a8381c0a82a9381c0ab2a9b81c0ae2aa381c0b22aab81c0b52aab81c0b82ab381c0bb2ab381c0be2ab381c0c12ab381c0c42aab81c0c72aab81c0cb2aa381c0ce2a9b81c0d22a9381c0d52a8b81c0d92a8381c0dd2a7384698e61a4bb068cf31a1bec67f0419cc346631910073381c0d8275381c0d4276381c0d1277bb5daeb75b9dcee070361b0cf678381c0d76bb38de4e07035daecd37a381c0d66b330deae070355aad0683291eee0703249f0e0703209f4ed76b81c0c637e3b9dce070314dfaee77381c0c437fb81c0c2280b81c0c1281b81c0c0282b81c0bf283b81c0bf285381c0be286b81c0be288b81c0bd28ab81c0bc28db81c0bb291b81c0ba297381c0b829c381c0b729fb81c0b52a2381c0b42a4b81c0b32a6b81c0b22a8b81c0b12aab81c0b02ac381c0af2adb81c0af2af381c0af2b0b81c0af2b2381c0af2b3381c0b02b4b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨120,128,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27779 :=
  Segment.checked (readColumns 256 0x21ce070160a1ae070158a16e070150a12e070148a0ee070140a0ae070138a04e0702592c4c37f381c0964b12cdf4e0702552a4a37b381c0ba5d2512848478381c0cd66ae974944a11d5d0e07035daecd66ae97493499199b045172381c045275381c044278381c04427a381c04427cb81c04427eb81c044280b81c044282b81c044284381c044286381c045287b81c046289381c04628b381c04728cb81c04828e381c04a28f381c04b290b81c04c292381c04e293381c050294b81c051295b81c053296b81c055297b81c058298b81c05a299381c05d29a381c05f29ab81c06229b381c06629bb81c06929c381c06c29cb81c07029d381c07429db81c07829e381c07c29eb81c08029f43e1ee070210e7f0f87b81c0893a044220e070234e811088381c09239fc3e1ee07025ce7f399ccce672793c3e1ee070271a7d3399ca2511385381c0a159ecaa551781b81c0a649ecb2591c7f381c0ab49ec7df2e0702c4e7b207b381c0b639ec7de4e0702f4e7b1c77b81c0c339f465d8e07032ce7f1373b81c0d439fc3467d0819ec0c676fd19d3dc672f219bbb866ceb19a3a4664e7198b9865ee5196b90656e4194b8c64ee3192b90644e419039463ae618d39c630e918a3ac622ed186bc060ef510000000000000006fb305c6e0703249cae0703209cee0703249d0e0703289d0e07032c9d0e0703349cee0703409cce07034c9c8e07036080001e8e017cb81c0db27e381c0d827fb81c0d4280b81c0d1282381c0ce282b81c0cb283b81c0c8284b81c0c5285381c0c2285b81c0bf286381c0bd286b81c0ba287381c0b7287381c0b4287b81c0b2287b81c0af287b81c0ad287b81c0aa287b81c0a8287b81c0a5287b81c0a3287b81c0a0287381c09e286b81c09d286381c09b285b81c099285381c097284b81c096283b81c094283381c093282381c092281b81c090280b81c08f27fb81c08e27eb81c08d27db81c08c27c381c08c27b381c08b279b81c08a278381c08a276b81c089275381c089273381c088271381c08826e21c5a087163a1c5c8e0703798488379381c0d85fa20df6e0703497e89381b81c0cb62aa1508a484b81c0cb65ad56aa05022961ee07032d96b65b285428b58ab81c0b65b28542964b22d634e0702d96c8b38f381c0b65b22ce46e0702d96c8c393b81c0b65b230e56e0702dd6e8d397b81c0b75ba38e64e0702e1709039b381c09129cb81c09329e381c09529fb81c0962a1381c0982a2381c09a2a3b81c09c2a4b81c09e2a6381c0a02a7381c0a22a8381c0a42a9381c0a72aa381c0aa2aab81c0ad2ab381c0b02ab381c0b42abb81c0b72abb81c0ba2ac381c0bd2ac381c0c02ac381c0c32abb81c0c62abb81c0c92ab381c0cd2ab381c0d02aab81c0d42aa381c0d72a9381c0db2a838069ee41a63a4694f01a3be06870019fc246731219748041cee07035c9d4e07034c9dae0703449dee07033c9e2e07035daecd379b81c0d66b330de8e070359accb37b381c0d56ab28deee0703249f0e0703209f4f379bb5dae0703191f6ed76b81c0c537ebb9dce070310dfcef77b81c0c2380381c0c1281381c0c0282381c0bf283381c0bf284381c0be285b81c0be287381c0bd289381c0bd28b381c0bc28eb81c0ba294381c0b929a381c0b829db81c0b72a0b81c0b62a3b81c0b42a5b81c0b32a7b81c0b22a9b81c0b12abb81c0b12ad381c0b02aeb81c0b02b0381c0b02b1b81c0b02b2b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨112,128,288,320,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26444 :=
  Segment.checked (readColumns 256 0x202e0702854261380b81c09f4f978e00e0702793c5c37fb81c09d4e964dfae070271385737db81c09b4d954df2e070269345337b381c0994c944de4e0702f178984c1411dce0703399cbc5e25d2e4e574381c0da6b134dac4c16b12c5c04a174b81c049277381c049279381c04927b381c04827d381c04827f381c048280b81c048282b81c049284381c049285b81c04a287381c04b288b81c04b28a381c04c28bb81c04e28d381c04f28e381c05028fb81c052291381c053292381c055293381c057294b81c059295b81c05b296b81c05d297b81c05f298b81c062299381c06529a381c06829ab81c06b29b381c06e29bb81c07229c381c07529d381c07929db81c07d29eb81c08229fc3e1ee070218e831088381c08b3a144622e07023ce871188b81c0943a1c4622e070264e871188b81c09e3a1ca6531c8e4562b128943e14e07028de892b95c4e04e0702a12892d96c59f8e0702b92892e97461f0e0702d128b1a7a381c0ba3a2c65e0e070304e8d1876381c0c83a3451d0e070344e8f101a3c3068d071a2c04688fb1a1bcc682ed1a03a067ee519f388678e019db81c0de29cb81c0dc29c381c0db29b381c0d929ab81c0d8299b81c0d8299381c0d7298381c0d6297381c0d6296381c0d6295381c0d6294381c0d6293381c0d6292381c0d7290b81c0d728fb81c0d828db81c0d928c381c0da28ab81c0dc288b81c0dd286b80614e118338c602e617e3a45e8ee100000000071381c0de271b81c0de271b81c0dd271b81c0dd271b81c0dc20000000000000072b81c0dc276b81c0d4278b81c0cf27a381c0cb27bb81c0c727cb81c0c427db81c0c127eb81c0bd27f381c0ba27fb81c0b7280381c0b4280b81c0b1281381c0ae281381c0ab281381c0a9281381c0a7281381c0a5280b81c0a3280b81c0a1280381c09f27fb81c09e27f381c09c27eb81c09b27db81c09927d381c09827c381c09727b381c09627a381c095279381c094277b81c093276b81c092275381c092273381c091271b81c09026ea3c5a88f1642385828d15ea305c6e070379768c379381c0d85da2cdf6e07034d7ca552a2d206e07033188a85422d214e07032d96b55aa81408a588381c0cb65ad96c8b48ab81c0b65b22ce34e0702d96c8b38fb81c0b65b22ce48e0702d96c8b394381c0b65b230e58e0702dd6e8d398381c0b75ba38e68e07023ca6ee070244a76e070248a7ce070250a82e070254a88e07025ca8ee070260a92e070268a98e070270a9ce070278aa2e07027caa6e070284aaae070290aace07029cab0e0702a8ab2e0702b4ab2e0702c0ab4e0702ccab6e0702d8ab6e0702e4ab8e0702f0ab8e070300ab8e07030cab6e070318ab6e070324ab6e070334ab4e070340ab2e070350ab0e07035caaee07036caaae01aa3946a4ec1a83d069afc1a541068f0b1a145067520173b81c0d7275381c0d2276b81c0cf277b81c0cd278b81c0cb279b81c0ca27a381c0c827b381c0c827bb81c0c727cb81c0c627d381c0d369b18df6e07034da6c537e381c0d269310dfae0703109fce07030c9fee0703089fee0703049fee070300a00e070300a00e0702fca02f87c3c1e0e0702fd202f078381c0bf381381c0bf281b81c0bf282b81c0bf283381c0c0284381c0c1285381c0c1287381c0c228a381c0c229e43a1ce070304e891289381c0c13a54562ae070300e9d178bb81c0c03a946632e0702fcead1b8db81c0bf3acc7238e0702fceb91e8f381c0bf3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨112,120,256,288,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 28786 :=
  Segment.checked (readColumns 256 0x87b81c04c287381c04a286381c048284b81c047283b81c045282381c0924910ce00e070245224237e381c09148904df0e0702e17090481011e4e07033198b85c241203f575381c0d66b33198b85c23d1e3e66c0f45c4e0700f09d2e0700f09dee0700f09e8e0700ec9f0e0700ec9f8e0700eca02e0700eca0ae0700f0a10e0700f0a18e0700f4a1ee0700f8a26e0700f8a2ce0700fca32e070100a38e070108a3ee07010ca44e070114a48e070118a4ee070120a52e070128a58e070130a5ce070138a60e070140a62e07014ca66e070154a68e070160a6ce07016ca6ee070178a70e070184a72e070194a74e0701a4a76e0701b0a78e0701c0a7ae0701d0a7d0f87b81c07839fc3e1ee0701f4e7f0f87b81c08139f43e1ee070218e7d389c4ca65269343e1ee07022da7b3198c964b0e87381c08f59ecc6632592c3a1ce0702516792b95c6e1ae0702692792483b81c09f39e49a04e070290e79257f381c0aa39ec91f6e0702c0e7d217bb81c0b639fc79e6e0702f4e811977b81c0c53a0451d4e070338e830d1a0c1c67f0219f3f867afa19e3d8674f419cbc866ef019b3b8668ed1993b4660ec1973b0658ec1953b0650ec192bb0646ed1903b863cef18dbc462ef3189bd461ef91843f840000000000001aec716f30c5c4e0703089cae0703049cee0703089d0e07030c9d2e0703109d2e0703189d2e0703249d0e0703309cee0703409cae0703549c0dd100077b9c5ece017cb81c0db27e381c0d827f381c0d5280381c0d1281381c0ce282381c0cb282b81c0c8283b81c0c5284381c0c3284b81c0c0284b81c0bd285381c0ba285b81c0b8285b81c0b5285b81c0b2286381c0b0286381c0ad286381c0ab286381c0a8285b81c0a6285b81c0a3285381c0a1285381c09f284b81c09e284381c09c283b81c09a283381c098282381c097281b81c095280b81c094280381c09327f381c09227e381c09127d381c09027c381c08f27ab81c08e279b81c08d278b81c08c277381c08c275b81c08b274381c08a272381c08a2702285b48a1692285928a161a2c5e4e07035d7c8b37e381c0d25e230e0ae070331788d385b81c0cc662dd6e8e489381c0b85c291488f48bb81c0b85c291489048e381c0b95ca954a9b4da45642e0702e572a552a6d3691593381c0b95ca48e54e0702e57292397381c0b95ca48e64e0702e9749339b381c0ba5d250e72e0702ed769639eb81c0972a0381c0992a1b81c09a2a3381c09c2a4381c09e2a5b81c0a02a6b81c0a22a8381c0a42a9381c0a62aa381c0a82ab381c0aa2abb81c0ae2ac381c0b12acb81c0b42ad381c0b72adb81c0ba2adb81c0bd2ae381c0c02ae381c0c32ae381c0c62ae381c0ca2adb81c0cd2adb81c0d02ad381c0d42acb81c0d72ac381c0db2abb806aae31aa3a06a4ed1a7bcc69af91a53fc68d061a1434679161974a05d0e472381c0d5376ba5d2e673381c0d04783b1d8e874381c0cc479bb9dce974b81c0d56ab295eaef77ba9d4e070351a8c857c3b1d8e07034da6c647d3b5dae07034da6c547e3b9dce070349a4c447f3bddee070345a2c24803c1e0e070345a2c964b05604f178b81c0d06832190bf5823c9e4e0702f8e0cf379b81c0bc384b81c0ba285b81c0b9286b81c0b7288381c0b6289b81c0b528b381c0b428d381c0b328fb81c0b3293b81c0b2298b81c0b229db81c0b12a1b81c0b02a5381c0af2a7381c0af2a9381c0ae2aab81c0ae2acb81c0ad2ae381c0ad2afb81c0ad2b1381c0ac2b2b81c0ac2b4381c0ad2b5b81c0ad2b6b81c0ad2b7b81c0ae2b9381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨112,120,256,288,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27892 :=
  Segment.checked (readColumns 256 0x21ee070124a1ae07011ca16e070114a12e07010ca0ee0702452241382381c09048100e00e07023d1e3e37e381c08f478f4df0e0702dd6e8e470f11e4e07033198b75ba391c3b575b81c0d66b33198b75ba351a3a66ba2110392700e45d2e0700e09dce0700e09e6e0700e09f0e0700e09f8e0700e0a00e0700e0a08e0700e0a10e0700e4a16e0700e4a1ce0700e8a24e0700eca2ae0700f0a30e0700f4a36e0700f8a3ce070100a40e070104a46e07010ca4ae070110a50e070118a54e070120a58e07012ca5ae070134a5ee07013ca60e070148a64e070154a64e070160a66e07016ca68e07017ca68e070188a6ae070198a6ae0701a8a6ce0701b4a6ee0701c8a6f0b85b81c07639bc2e16e0701e8e6d0b85b81c07f39a42a14e070210e5d249247e3f1c8e46a350783b81c088789381c08d286b81c092284b81c098282b81c09d281381c0a327f381c0a827db81c0ae27c381c0b529c4a1e8e0702f0e752178381c0c439e469d0e572b81c0cd49ec4c67b0d19e4206770419d404672fd19bbec66cf819a3d8666f5198bd0660f31973cc658f21953c8650f21933c8646f3190bd063cf518dbd8630f718abe4622fc185404400000000000001aec416f3045c4e0703009cae0703009cee0703009d0e0703089d0e07030c9d2e0703149d0e0703209d0e07032c9cee07033c9cae0703549c4e070374800001e2e117ab81c0dc27bb81c0d927d381c0d527e381c0d227eb81c0cf27fb81c0cc280381c0c9280b81c0c6281381c0c4281b81c0c1282381c0be282b81c0bb282b81c0b9283381c0b6283381c0b4283381c0b1283381c0af283381c0ac283381c0aa283381c0a7282b81c0a5282381c0a3282381c0a2281b81c0a0281381c09e280b81c09d27fb81c09b27f381c09a27eb81c09827db81c09727cb81c09627bb81c09527ab81c094279b81c093278b81c092277b81c091276381c091275381c090273b81c090272381c08f27023c5b88f16b23c59a8f162a3c57e90179b81c0d75ca44dfae0703496a92382b81c0cd59a50e1ae07031d6895389b81c0bb5daa5529648cb81c0bc5e2a9549748f381c0bc5e2a954a150a61646e0702f178aa552854298594381c098296381c098298381c09829a381c09829c381c09929db81c09a29fb81c09b2a1381c09c2a2b81c09e2a4381c09f2a5b81c0a12a6b81c0a32a8381c0a42a9381c0a62aa381c0a82ab381c0aa2ac381c0ad2ad381c0b02adb81c0b32ae381c0b62aeb81c0b92af381c0bc2af381c0bf2af381c0c22afb81c0c52afb81c0c82af381c0cc2af381c0cf2af381c0d22aeb81c0d62ae381c0da2adb81c0de2ad3886b0e61ab3ac6a8f01a93d46a0fb1a6c08693091a2c4067f181984ac5d2e472381c0d537739dcee07033cde2e874381c0cb37a3a9d4e070351a8c847bbadd6e07034da6c647cbb1d8e07034da6c547e3b9dce070349a4c347f3bddee070345a2c24803c1e0e070341a0c04813c5e2e070341a0c8642fd60af279381c0cf67b198cbd583bcde6e0702f0e12f47a381c0ba385b81c0b8287381c0b7288381c0b5289b81c0b428ab81c0b228cb81c0b128eb81c0b1291381c0b0294b81c0b0299381c0b029eb81c0af2a3381c0af2a6b81c0ae2a8b81c0ae2aab81c0ae2acb81c0ae2ae381c0ae2b0381c0ad2b1b81c0ad2b3381c0ad2b4b81c0ad2b5b81c0ad2b7381c0ae2b8b81c0ae2b9b81c0af2bab81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨120,128,256,288,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28869 :=
  Segment.checked (readColumns 256 0x220e07013ca1ce070134a1ae07012ca16e070124a10e07011ca0ce07024d2646381b81c09249110dfee070249244337db81c09148908deee0702e17090481a0d040578b81c0cc662e17090480fd5d2e07036db6d96cb59accc662e1708f478fa1ae3e171b81c03d275381c03d277b81c03c27a381c03c27c381c03c27eb81c03c280b81c03c282381c03c284381c03d286381c03e287b81c03e289381c03f28b381c04028cb81c04128e381c04228fb81c044290b81c045292381c047293b81c048294b81c04a295b81c04c297381c04e298381c051298b81c053299b81c05629a381c05829b381c05b29bb81c05f29c381c06229cb81c06529d381c06929db81c06d29e381c07129eb81c07529f43e1ee0701e4e7f0f87b81c07d39fc3e1ee070208e7f0f87b81c08639f43e1ee07022ce7d329949a4d0f87b81c09059ecc6632592c3a1ce07025567b2b95c661ae07026927b2283381c09f39ec9204e070294e7d237f381c0ab39f489f4e0702c4e7f1f7b381c0b73a0471e6e0702f8e811777381c0c63a0c49d2e070340e830b1a0c146810019fbf067af819e3d0676f219cbbc670ee19b3b0668eb199ba8662ea197ba465ae9195ba4652e91933a8648ea1913ac63eec18e3b4632ef18b3c4624f31873d860efc100000000000006c3285bec6171381c0c5272b81c0c5273381c0c5273b81c0c7274381c0c9274381c0cb273b81c0ce273381c0d2272381c0d720000079b805eee07036c9f4e0703609f8e0703509fce070344a00e070338a04e07032ca06e070320a08e070314a0ce070308a0ce070300a0ee0702f4a10e0702e8a12e0702dca12e0702d4a14e0702c8a14e0702bca14e0702b4a14e0702a8a14e0702a0a14e070298a12e07028ca12e070284a10e07027ca0ee070274a0ce070270a0ae070268a08e070260a06e07025ca02e070254a00e0702509fce07024c9f8e0702449f6e0702409f2e07023c9ece0702389e8e0702349e4e0702349dee0702309dae07022c9d4e07022c9cce0702289c6e0702289be8916c22459e89163a245cae070375828a37ab81c0d65ea28dfce070345768b383381c0ca5ea30e1ae07033198b75ba89448d589b81c0b75ba8d468e48cb81c0b85c291488f48f381c0b85c291489a4d241646e0702e170a4522693490593b81c0b95ca44e58e0702e57291398381c0b95ca44e68e070248a6ee0702e9749339db81c0bb5da54e7ce070258a82e070260a88e070264a8ee07026ca94e070274a98e07027ca9ee070284aa2e07028caa6e070294aaae07029caaee0702a4ab2e0702b0ab4e0702bcab6e0702ccab8e0702d8abae0702e4abae0702f0abce0702fcabce070308abce070314abce070320abae07032cabae07033cab8e070348ab8e070358ab6e070368ab2e070374ab0e21ab3986aaeb1a93c06a0f61a6bf0695031a34286851119d4785d2e673391c8e0703511dae07033c9e0e0703309e6ee773a5d2e0703251eae070351a8c737c3c9e4ec76381c0d369b195f4f379bb5dae070349a4c457e3d5eaee77381c0d26930d5fcef77b81c0d168b09200f078381c0d168b2592c15813c5e2e070341a0c8642fd608f279381c0be3833cde6e0702f0e10f47a381c0ba385381c0b9286381c0b7287381c0b6288b81c0b528a381c0b428bb81c0b328e381c0b2291381c0b2295b81c0b229bb81c0b12a0b81c0b12a4381c0b02a6381c0b02a8381c0af2aa381c0af2abb81c0af2adb81c0ae2af381c0ae2b0b81c0ae2b2381c0ae2b3b81c0ae2b4b81c0ae2b6381c0ae2b7381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨120,128,256,288,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27983 :=
  Segment.checked (readColumns 256 0x21ee070130a1ce070128a18e070120a14e070118a10e0702492444383381c09148908e06e070245224137fb81c090480fcdf6e0702e1708f478f91eee0702e1708f478f51e2e07033198b75ba391c3c574b81c0da6c0ecdae3a171381c039274b81c039277b81c039279b81c03827c381c03827e381c038280381c039282381c039283b81c039285b81c03a287381c03b288b81c03b28ab81c03c28c381c03e28db81c03f28eb81c040290381c042291b81c043292b81c045293b81c047295381c049296381c04b297381c04d297b81c050298381c053299381c055299381c058299b81c05c29a381c05f29ab81c06229ab81c06629b381c06a29b381c06e29bb81c07229c43218e0701d8e710c86381c07b39bc2e16e0701fce6b0a85381c084398472390884381c089489b81c08e286b81c093284b81c098282b81c09e280b81c0a327f381c0a927db81c0af29b4adeee0702d8e752579b81c0bd39e47ddee070314e7b1874b81c0d039f44067d0b19ec186770219d3f8672fb19c3e066cf619abd0666f31993c8660f11973c065af0195bbc652ef193bc0648f01913c0640f118ebc8634f318bbd4628f71883e8614fe1000000000000006cb1c5bec4171381c0c3272b81c0c3273381c0c4273b81c0c6273b81c0c7273b81c0ca273b81c0cd273381c0d1272381c0d6200000076b885e4e0703749eae0703649eee0703549f2e0703489f6e07033c9fae0703309fce0703249fee070318a00e07030ca02e070304a04e0702f8a06e0702eca06e0702e4a08e0702d8a08e0702cca08e0702c4a08e0702b8a08e0702b0a08e0702a8a08e07029ca06e070294a06e07028ca04e070284a02e070280a00e0702789fee0702709fce07026c9fae0702649f6e0702609f4e07025c9f0e0702589ece0702549e8e0702509e4e07024c9e0e0702489dce0702449d6e0702409d2e0702409cce07023c9c6e07023c9be8e16d2385a68e165a385868e172b81c0dd5ea3cdeae070359709037fb81c0d15aa44e0ee0703316693387381c0c65a250e28e0702ed76a854255234e0702ed76a954a5923ee0702f178aa552854297592381c0bc5e2a954a150a5d652e07025ca5ae07025ca64e07025ca6ce07025ca72e07025ca7ae070260a80e070268a86e07026ca8ee070274a92e070278a98e070280a9ee070284aa2e07028caa8e070294aace07029cab0e0702a4ab4e0702acab8e0702bcabae0702c8abce0702d4abee0702e0abee0702ecac0e0702f8ac0e070304ac2e070310ac2e07031cac2e070328ac0e070334ac0e070344abee070350abce070360abae070370ab8e01adb906b2e91abbb86aaf31a9be46a0ff1a6c186930c1a2c5067b20175395cae07034cddce773b81c0ce378bb1d8e874381c0ca47a3bddeea75381c0c847bbc5e2eb75b81c0d369b195f2f2793b1d8e070349a4c457e3b9dce070345a2c247f3bddee070345a2c14803c1e0e070341a0c04813c5e2e07033d9ebe4823c9e4e07033d9ec6632f560cf379b81c0bc3843d1e8e0702e8e14f57ab81c0b8386381c0b7287b81c0b5288b81c0b428a381c0b228b381c0b128d381c0b128f381c0b0292381c0b0296b81c0b029cb81c0af2a1b81c0af2a5381c0af2a7b81c0af2a9b81c0af2abb81c0af2adb81c0ae2af381c0ae2b1381c0ae2b2b81c0ae2b4381c0ae2b5381c0ae2b6b81c0af2b8381c0af2b9381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨112,120,288,320,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 26773 :=
  Segment.checked (readColumns 256 0x82b81c09a4d150e08e0702653252381b81c0984c140e04e07025d2e4e380381c0964b130dfce0702552a4a37db81c0944a120df0e0702e974944a11d1eae0702e97493499151e0e0703359ab95ca492444574b81c0d96b90cdac4216f9045cee0701009dae0701009e2e0700fc9eae0700fc9f2e0700fc9fae0700fca02e0700fca08e0700fca10e070100a16e070100a1ce070104a22e070108a28e07010ca2ce070110a32e070114a38e07011ca3ce070120a40e070128a46e07012ca4ae070134a4ee07013ca52e070144a56e070150a58e070158a5ce070164a5ee070170a60e07017ca62e070188a64e070194a64e0701a0a66e0701b0a66e0701c0a66e0701d0a68e0701e0a6d209042e16e0701f526f2190c2e16e070205271229143218e07021926f218d381c08b39ac9622e070240e18e070254a0ee070268a06e07027c9fee070294a6d347db81c0ab39dcb5f0e0702c4e7d297ab81c0b73a0495e4e0702f8e832077381c0c63a1c69d2e070340e89131a2434687071a1c04684fb1a0bd4680f019fbb467cea19eb9c678e519db8c674e219cb8066ee019b381c0de29a381c0dd299b81c0dd298b81c0dc298381c0dc297381c0db296381c0db295381c0db294381c0db293381c0db292381c0dc291381c0dc28fb81c0dd28e381c0de28cb81c0de28b380626e0188388618e3184b9060ae6180ba05f8ea17abbc400001c4e0703789c6e0703749cae0703709cae070371b8d7372b81c0d5272b81c0d6272381c0d92703784000000000000001cce07035c9d6e0703489dce0703349e0e0703249e4e0703189e8e07030c9eae0702fc9eee0702f09f0e0702e49f0e0702dc9f2e0702d09f2e0702c49f2e0702bc9f2e0702b49f2e0702ac9f2e0702a49f0e07029c9f0e0702949eee07028c9ece0702889eae0702809e8e07027c9e4e0702789e2e0702749dee0702709dae07026c9d8e0702689d2e0702649cee0702609cae0702609c4e07025c9bc9616ca585a496163a5457e9415d2505e2e0703616a9437db81c0d459250e08e07033d6494385b81c0c95aa50e22e0703359ac4622e974a753a51a2ee0702e974a753a5123ae0702e974a753a753a93591381c0ba5d24ce4ce0702e57292395b81c0b95ca48e5ee0702e57292399b81c0b95ca48e6ee0702e9749339db81c0ba5d250e7ce070254a84e070258a8ae07025ca90e070264a96e070268a9ce070270aa0e070278aa6e07027caaae070284aaee07028cab4e070298ab6e0702a0abae0702acabce0702b8abee0702c4ac0e0702d0ac2e0702dcac2e0702e8ac4e0702f4ac4e070300ac4e07030cac4e070318ac4e070328ac2e070334ac2e070344ac0e070350abee070360abce070370abae01adb906b4ea1ac3c06aaf71a9bfc6a1071a643c68f1819f499cee070358dd6e0703409dce0703309e2e0703249e6e07031c9ece0703149eee07030c9f2e0703089f6e0703049f8e0703009fce0702fc9fee070341a0bf380381c0cf67af8e02e07033d9ebe381381c0cf67af4e08fb7dbc9e4e0703399cc562af1a08e0702f0a0ae0702eca0cf379b81c0ba383bcde6e0702e8e10f47a381c0b9384b81c0b9285b81c0b9286381c0b9287381c0b9288381c0b9289b81c0ba28b381c0bb28f381c0bb2a144622e0702f0e95158ab81c0bc3a846230e0702f0eab1a8d381c0bb3acc7238e0702ecebb1e8f381c0bb3b048240e0702ecec72190b81c0bb3b348e46e0702eced32492381c0bb3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨120,128,288,320,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26767 :=
  Segment.checked (readColumns 256 0x208e0702713858382381c09b4d958e06e0702693453381381c0994c944e02e070261304f37fb81c0974b934dfae0702592c4b37d381c0bb5da552a4947bb81c0ba5d2512848479b81c0cd66ae97493499195dee0703359aba5d24d2645573b81c0dc6a910daa431701085d0e0701049dae0701049e2e0701009eae0701009f2e0701009fae070100a02e070100a08e070100a0ee070104a14e070104a1ae070108a20e07010ca26e070110a2ce070114a30e070118a36e07011ca3ae070124a40e070128a44e070130a48e070138a4ce070140a50e070148a54e070150a58e07015ca5ae070164a5ce070170a60e07017ca62e070188a64e070194a64e0701a4a66e0701b4a66e0701c0a68e0701d4a6ae0701e4a6f2190c2e16e0701f5271229143218e070209271229143218e07021926f2a9548e47209047638e07022da6d3399cc6632c9648e22e070241a672c85b81c095383b81c09b281381c0a027f381c0a629ccbdf6e0702b0e792b7bb81c0b239fc9de8e0702e0e812378b81c0c03a1479dae070320e871874381c0d23a24446890b1a1c18684ff1a13e0682f31a03b867eeb19f3a067ae619e390676e219d380672e019bb81c0de29b381c0dd29a381c0dc299b81c0db298b81c0db298381c0da297381c0da296381c0da295381c0d9294381c0d9293381c0da292381c0da291381c0da28fb81c0db28e381c0db28cb81c0dc28b381c0dd289b81c0de28838061ae018538860ce3181b945fee617d3a05e6ed10000071b81c0dd272381c0dc272b81c0dc272b81c0dd6eb64dcae0703609c8e070368800000000000000001cae0703549d4e07033c9dae07032c9dee07031c9e2e0703109e4e0703009e8e0702f49eae0702e89ece0702dc9eee0702d09eee0702c89eee0702c09eee0702b89eee0702ac9eee0702a49ece07029c9ece0702989eae0702909e8e0702889e6e0702849e4e07027c9e2e0702789dee0702749dce0702709d8e07026c9d4e0702689d0e0702649cce0702649c6e0702609c09716e25c5ae961672585889515ea545c8e0703797094379b81c0d759a54dfae07034d6095382b81c0ce58254e18e0703216894389b81c0cd66b1188ba5d29d4e9368cb81c0ba5d29d4e9348f381c0ba5d29d4e9d4ea4d646e0702e572a65327138974ba49a50e0702e57292396381c0b95ca44e62e0702e5729139ab81c0b95ca44e70e0702e5729239e381c0ba5d24ce80e070250a86e070254a8ce07025ca92e070260a98e070268a9ee07026caa4e070274aa8e07027caaee070280ab2e070288ab6e070294abae0702a0abce0702a8abee0702b4ac2e0702c0ac2e0702ccac4e0702d8ac6e0702e4ac6e0702f0ac8e0702fcac8e070308ac8e070314ac8e070324ac6e070330ac6e07033cac4e07034cac2e07035cac0e070368abee070378abce31ae3a06b4ee1ac3d86acfd1a9c146a10c1a5c5868b2274381c0d4376381c0cf277b81c0cb278b81c0c827a381c0c627b381c0c427c381c0c227d381c0c127db81c0c027eb81c0bf27f381c0bf280381c0be280b81c0cf67af8e04e07033d9ebd381b81c0cf67af4e08e0703399cbc382c0200fb7dbc9e4e0703399cc562aede0ae0702eca0cfc7e3cde6e0702e920ef379b81c0b9383bcde6e0702e4e10f47a381c0b9384b81c0b8285381c0b8286381c0b9286b81c0b9287b81c0ba288b81c0bb28a381c0bc28d381c0bc2a344e26e0702f0e9b168b381c0bc3a946632e0702f0eaf1b8db81c0bc3adc763ae0702f0ebd1f8fb81c0bc3b148642e0702f0ecb2291381c0bc3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨112,128,320,352,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 28466 :=
  Segment.checked (readColumns 256 0x7bb81c0b058200df0e0702b95c7c37c381c07927bb81c07627bb81c0aa551ccdece0702a5527137a381c0a7539b8de4e0702994c6c377b81c0c361a954a6a476381c0c2612914868473b81c0d96cb45a2c26128d466666c9945b29e4f18c9c6e0701889d2e0701849dae0701809e2e0701809eae07017c9f2e07017c9fae070178a00e070178a06e070178a0ee070178a14e07017ca1ae07017ca20e07017ca28e070180a2ee070184a34e070184a3ae070188a40e070190a46e070194a4ce070198a52e07019ca58e0701a4a5ee0701aca64e0701b0a68e0701b8a6ee0701c4a72e0701cca76e0701d8a7ae0701e0a7ee0701eca82e0701f8a86e070204a8ae070210a8ee07021ca92e070228a96e070238a9ae070244a9ee070254aa0e070264aa5198cb81c09e3a9c6632e070288ea91a8d381c0a73aa46a34e0702b0eab1a8d381c0b13aac6a34fd7eb81c0b74aac6a34fd7eb81c0bd4aac6a34fd7eb81c0c34aac9248f477381c0ca4aac964af673b81c0d34aac9a4cf72aabdc6a8f21a9b986a4e070374aa2e070360aa0e070350a9ee070344a9ae070338a98e07032ca96e070324a92e070318a90e070310a8ce070308a88e070304a86e0702fca82e0702f4a7ee0702f0a7ae0702eca76e0702e8a72e0702e4a6ee0702e0a6ae0702dca66e0702dca62e0702d8a5ce0702d8a58e0702d8a52e0702d8a4ae0702d8a44e0702dca3ee0702e0a36e0702e4a30e0702eca2ae0702f0a22e0702f8a1ce070300a14e070308a0ee070314a06e07031ca00e0703289f8e0703389f0e0703449e8e0703509e0e0703609d8e0703749cae010703785c4e0703789c4e0703789c4e0703788000000000000001d2e0703609e0e0703449ece0703309f4e0703209fae070310a00e070300a06e0702f0a0ae0702e4a0ee0702d4a10e0702c8a12e0702bca14e0702aca16e0702a0a16e070298a16e07028ca16e070284a16e070278a14e070270a12e070268a12e070260a10e070258a0ee070250a0ae070248a08e070244a04e07023ca00e0702349fce0702309f8e0702289f4e0702249f0e07021c9eae0702189e4e0702149dce07020c9d4e0702089cce0702049ba7f1681f859a7d171b81a0a6531f0ddee070359a6a8541f11eee07031d8eae572552a7b57f381c0c763ab95c7b482381c0c763ab55a7a485381c0ad569e8e1ee0702b55a7a38a381c0ad569e8e32e0702b95c7b38f381c07b291381c07c293381c07d295381c07e297381c080298b81c08129a381c08229bb81c08429d381c08629eb81c0872a0381c0892a1381c08b2a2b81c08d2a3b81c08e2a5381c0902a6381c0932a7381c0952a7b81c0982a8b81c09b2a9381c09e2a9b81c0a12aa381c0a42aab81c0a72ab381c0aa2ab381c0ad2abb81c0b02abb81c0b32abb81c0b72abb81c0ba2abb81c0bd2abb81c0c02abb81c0c42ab381c0c72ab381c0cb2aab81c0ce2aa381c0d22a9b81c0d62a9381c0da2a8b8069eea1a73d0698fa1a4bf868d0172b81c0d83a1c8e470474381c0d24a048e470775381c0cf49e429d8e070330e710e77381c0c9399c51e0e070320e551c78b81c0c6379381c0c5279b81c0c527a381c0c427a381c0c427a381c0c527a381c0c627a381c0c727a381c0c827ab81c0c927ab81c0ca27ab81c0cb27ab81c0cc27ab81c0cc27ab81c0cb27ab81c0cb27ab81c0cb27ab81c0cb27ab81c0cb27ab81c0cb27a381c0cc27a381c0cd279b81c0cd279b81c0ce279b81c0cf279b81c0d027ab81c0d027c381c0cf294c51fae070338e650984b81c0cc39c43218e07032ce790e87381c0ca3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨112,128,320,352,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 27589 :=
  Segment.checked (readColumns 256 0x7bb81c0ab559d8deee0702a5527237bb81c0a8541bcdeee0702994c6c37b381c0a5529a4deae070291486737a381c0c26128d4665479381c0c160a894463477b81c0c160a854261476381c0d06830180a05017d5cee07036dac5d36b9705ae5a1701645d0e0701609d8e0701609e0e07015c9e8e0701589f0e0701589f6e0701589fee070158a04e070158a0ae070158a10e070158a16e07015ca1ce07015ca22e070160a28e070164a2ee070168a34e07016ca3ae070170a40e070174a46e07017ca4ce070180a50e070188a56e070190a5ce070198a60e0701a0a66e0701a8a6ae0701b4a6ee0701c0a72e0701c8a76e0701d4a7ae0701e0a7ee0701eca82e0701fca86e070208a8ce070218a90e070224a94e070234a99168b381c0913a6c5a2ce070254e9d178bb81c09a3a7c5e2ee07027cea1188c381c0a43a846230e0702a4ea342a14d269188c3f1f8e0702bdaa3349a46230fc7e381c0b45a949e4f1188c1a0d0180bf9fcfc7db81c0bb8a94a6530078b81c0c14a94aa550276381c0c94a9411cee070348ea5021a93fc6a4fa1a8bc86a0e71a7b8069ce070370a98e070360a96e070354a94e070348a92e070340a8ee070338a8ce070330a8ae070328a86e070320a84e070318a80e070314a7ce070310a7ae07030ca76e070308a72e070304a6ee070300a6ae0702fca66e0702fca62e0702f8a5ee0702f8a5ae0702f8a54e0702f8a4ee0702fca46e070300a40e070304a3ae070308a34e07030ca2ee070310a26e070318a20e07031ca1ae070324a12e07032ca0ce070334a04e0703409fee0703489f6e0703549eee07035c9e8e0703689dee0703789d2e01703785c4e0703789c4e0703789c4e0703749c4e07037880000000000000000001cee0703509dae0703349e4e0703209eae07030c9f0e0702fc9f4e0702ec9f8e0702e09fce0702d09fee0702c4a00e0702b8a00e0702b0a00e0702a4a00e07029ca00e070290a00e070288a00e0702809fee0702789fce0702709fae07026c9f8e0702649f4e07025c9f2e0702589eee0702509eae07024c9e6e0702489e2e0702409dce07023c9d6e0702389d0e0702309c8e07022c9ba8a168224590871622185c6e0703798a86378381c0d86429d4e8547cb81c0d0662a15084480381c0c964ac96484483b81c0c964ac96483486381c0b158a08e24e0702c5628238bb81c0b158a04e38e0702c56281390b81c0b158a08e4ce0702c56282395381c083297381c084299381c08629ab81c08729c381c08829e381c08a29fb81c08b2a1381c08d2a2381c08f2a3b81c0902a5381c0922a6381c0942a7b81c0962a8b81c0982a9b81c09a2aab81c09d2ab381c0a02abb81c0a32ac381c0a62acb81c0a92ad381c0ac2adb81c0af2ae381c0b22ae381c0b52ae381c0b82ae381c0bb2aeb81c0be2ae381c0c22ae381c0c52ae381c0c82adb81c0cc2adb81c0cf2ad381c0d32acb81c0d72ac381c0db2abb806aae91aa3cc6a4fb1a840469b081a4c35cce07035ce8b1374b81c0d13a0c65d6e070334e751f76b81c0ca377b81c0c8278b81c0c6279b81c0c427a381c0c327ab81c0c227b381c0c227bb81c0c127c381c0c227cb81c0c227cb81c0c227d381c0c327db81c0c327db81c0c427db81c0c527db81c0d369b14df6e07034da6cc663151f6e0703149f6e0703149f6e0703149f6e0703149f6e0703149f6e0703149f4e0703189f4e07031c9f2e0703209f2e0703249f0e0703289f0e07032c9f2e07032c9f4e070330a691f7e381c0cc39e44dfee07032ce851188c1208f87c381c0ca5a344e26f97cb81c0ca4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨112,128,352,384,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 28385 :=
  Segment.checked (readColumns 256 0x75b81c0d4275381c0d454260dd6e070351668e375b81c0d35d224dd8e07034980a2512111d8e0703458cb55aa8d4680576381c0d46a3399cc8642bd5e7d676381c0d46a31d8ead569e95d4e07034da6c6632b15877574381c0d76a33d9ec964af57aa5529d5dcae070375aa7236b9c05aea3519b89c06d173381c06b275381c06a277381c069278b81c06827a381c06727c381c06627db81c06627f381c065280b81c065282381c065283b81c065285381c065286b81c066288381c06628a381c06728bb81c06828d381c06828eb81c069290381c06a291b81c06c293381c06d294b81c06e296381c070297b81c072299381c07429a381c07629bb81c07929cb81c07b29db81c07e29eb81c0812a0381c0842a1381c0872a2381c08a2a3381c08d2a4b81c0902a5b81c0932a6b81c0972a7b81c09b2a8c6230e07027cea7198cb81c0a33aa46a34e07029ceab1a8d381c0ab3ab46e36e0702c0eaf1b8dbf5fae0702d92b11c8e3f9fce0702ed2b11c8e3f9fce0703092b31c8e3f9fcf67b3c9e4ef77b81c0c97acc9a4cf473b81c0d24acc9e4ef62acbd86b0f11ac38c6aee07036caace070358aaae070348aa8e070338aa6e07032caa4e070320aa0e070314a9ee070308a9ce070300a9ae0702f8a96e0702eca94e0702e4a90e0702dca8ce0702d8a8ae0702d0a86e0702c8a82e0702c4a7ee0702c0a7ae0702b8a76e0702b4a72e0702b0a6ee0702aca6ae0702a8a64e0702a8a5ee0702a8a58e0702a8a52e0702a8a4ce0702a8a46e0702aca3ee0702aca38e0702b0a32e0702b4a2ce0702b8a24e0702bca1ee0702c4a16e0702c8a10e0702d0a0ae0702d8a02e0702e09fce0702e89f4e07033d9ebd37bb81c0d068300de6e07034da6c5377b81c0d76bb34dd8e0703649d0e0703709c8e0703788000000000000000000000001d0e0703389dce07031c9e4e0703049ece0702f09f0e0702e09f4e0702d49f6e0702c49f8e0702b89fae0702ac9fae0702a49fae0702989fae07028c9fae0702849f8e07027c9f8e0702749f6e07026c9f4e0702649f0e07025c9eee0702549eae07024c9e6e0702449e2e07023c9dce0702389d6e0702309d0e0702289c6e0702249b087167214596841713819ca954a0cddce070361a2aa552091ece07032592b158a051fae07032190b058201206e07032190b0581fd210e0702bd5e7e386b81c0af579f8e24e0702bd5e7e38bb81c0af579f8e38e0702bd5e7e390381c07f292381c07f294381c080296381c081298381c08229a381c08329bb81c08429db81c08529f381c0862a0b81c0872a2381c0892a3b81c08a2a4b81c08c2a6381c08e2a7381c0902a8381c0922a9381c0942a9b81c0972aab81c09a2ab381c09d2abb81c0a02acb81c0a32acb81c0a62ad381c0a92adb81c0ac2ae381c0af2ae381c0b22aeb81c0b52aeb81c0b92aeb81c0bc2aeb81c0bf2aeb81c0c32aeb81c0c62ae381c0ca2ae381c0ce2adb81c0d22adb81c0d62ad381c0db2acb8c6b0f01ab3d86aaf81a9c964af872b81c0d64a8c964afa74b81c0d04a7cea752592beddce07032d698fc79b81c0c73a54562b0783c0200fa7d381c0c46a4452290783be9f4e07030568b12894160af97cb81c0be5a144622f87c381c0bc49f43e1ef77bb81c0ba49d4361af67b381c0b949ac7e3f148a43e1f0a85381c0b769748e471883381c0b6482b81c0b6281b81c0b5281381c0b5280b81c0b527fb81c0b627eb81c0b727e381c0b927d381c0bb27cb81c0bd27bb81c0c027b381c0c327ab81c0c627ab81c0c927a381c0cb27a381c0cc279b81c0cc279b81c0cd279381c0cd279381c0ce278b81c0cf278381c0d0278381c0d1277b81c0d1277381c0d2277381c0d3276b81c0d42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨112,128,352,384,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27205 :=
  Segment.checked (readColumns 256 0x1dce0703413093376b81c0d15321cddae0703495c81376b81c0d25a1f0ddae0703497278376b81c0d35f1d4dd8e07034d8672376381c0d5639bcdd4e07035d966c374381c0da671a8dcae070375a2683699985a86416e98c5cae0701849d2e0701809dae07017c9e0e0701789e6e0701749ece0701749f2e0701709f8e0701709fee070170a04e070170a0ae070170a10e070174a16e070174a1ce070178a22e07017ca28e07017ca2ce070180a32e070184a38e07018ca3ee070190a44e070198a4ae07019ca50e0701a4a56e0701aca5ae0701b4a5ee0701c0a64e0701cca68e0701d4a6ce0701e0a70e0701eca76e0701f8a7ae070204a80e070214a84e070220a8ae07022ca8ee07023ca95158ab81c0933a645a2ce07025ce9b168b381c09b3a7c5e2ee07027cea1188c381c0a43a950e87359ac6632e0702a16a7369b46632fc7e381c0ae5aa4de6f1a8d3f5fae0702cd6ab379bc6a34fd7eb81c0b95aaca652fe79b81c0c04ab4ae570076381c0c84ab405cee070344ead001ab3f46acf81aabbc6aae31aa381c0dd2a9b81c0d92a9381c0d52a8b81c0d22a8381c0cf2a7b81c0cc2a7381c0c92a6b81c0c72a6381c0c42a5381c0c22a4b81c0c02a3b81c0be2a3381c0bd2a2381c0bb2a1b81c0ba2a0b81c0b829fb81c0b729f381c0b629e381c0b529d381c0b429c381c0b329ab81c0b2299b81c0b2298381c0b2296b81c0b2295381c0b2293b81c0b2292381c0b3290b81c0b328f381c0b428db81c0b528c381c0b628a381c0b7288b81c0b8287381c0ba285381c0bb283b81c0bd282381c0bf280381c0c027e381c0d269310df2e070351a8c837ab81c0cf278b81c0d7276b81c0da274b81c0dd272b81c0de2000000000000000000000000000071381c0cc273b81c0c5275381c0c0276b81c0bc277b81c0b8278381c0b4278b81c0b1279381c0ae279381c0ac279381c0aa279381c0a7278b81c0a5278381c0a3277b81c0a1277381c0a0276b81c09e275b81c09c274b81c09a273381c099271b81c09726fa545ae94165a4858a90160a3c5c6e070379808e377b81c0d961aa1508d47c381c0d3642a9548b47fb81c0cb65ad56aa05022960ae07032d96b55aa25216e0702d16888388381c0b45a21ce2ae0702cd668638d381c0b359a14e3ee0702cd6685392381c0b359a14e50e070218a58e070218a60e07021ca68e070220a70e070224a78e070228a7ee070228a86e070230a8ce070234a92e070238a98e07023ca9ce070244aa2e07024caa6e070254aaae07025caaee070264ab0e070270ab4e07027cab6e070288ab8e070290abce07029cabee0702a8abee0702b4ac0e0702c0ac2e0702ccac2e0702dcac4e0702e8ac4e0702f4ac4e070300ac4e070310ac4e07031cac2e07032cac2e07033cac0e07034cac0e07035cabee07036cabce21aebb06b8f61ad3f06b1011ab415cce070354ea92d96c1dd2e07033d2a32d96c25dae07032929d2c9642de0e0703192972c96439e6e070309291117b381c0bf3a2451f0e0702f4e81187d381c0bb39dc79f8e0702e4e65277eb81c0b737f381c0b627fb81c0b527fb81c0b4280381c0b4280381c0b3280381c0b427fb81c0b427f381c0b527f381c0b727eb81c0b827eb81c0ba27e381c0bc27e381c0bf27e381c0c127db81c0c227d381c0c427d381c0d369b3198c547cb81c0c627c381c0c727c381c0c827bb81c0c927b381c0ca27ab81c0cb27a381c0cc27a381c0cd279b81c0ce279381c0cf278b81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨112,128,320,352,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 26498 :=
  Segment.checked (readColumns 256 0x7bb81c0c361a994c6c47bb81c0c361a954a6947bb81c0c26128d466647b381c0c160a89446347b381c0c060281406047ab81c0c06027d3e5e479b81c0bf5fa793c5c479381c0d0682fd7e9d4e9695dee07033d9ebe5f2713858576381c0d568b2994c2612cd66944a159dcee070371a493499511a65316a1485bc51173381c050275b81c04f277b81c04e279b81c04e27bb81c04d27d381c04d27eb81c04d280381c04d281b81c04e283381c04e284b81c04f286381c04f287b81c050289381c05128ab81c05228bb81c05328d381c05528e381c05628fb81c058290b81c059292381c05b293381c05d294b81c05f295b81c061296b81c064297381c067298381c06a299381c06d299b81c07029ab81c07329bb81c07629cb81c07a29e381c07d29fb81c0812a144622e070214e891289381c0893a344e26e070234e8f1389b81c0923a445228e07025ce9342a14ee772e9745228e070271a953c9e4be5f158ab81c0a15a54be5f158ac3a1d0783be9f4e070299e972c96439fee0702b12992e97441f4e0702c9299127ab81c0b83a6c4de0e0702fce9d1276b81c0c73a743dd0e070344e9f0b1a7c1c69d021a6bf0698f31a63ac696e51a5380692e070374a90e070368a8ee070360a8ae070358a88e070350a86e070348a84e070340a80e070338a7ee070334a7ae070330a78e07032ca74e070328a72e070324a6ee070320a6ae07031ca66e07031ca62e070318a5ee070318a5ae070318a54e070318a4ee07031ca4ae07031ca44e070320a3ee070324a38e070328a30e07032ca2ae070330a24e070334a1ee07033ca18e070340a10e070348a0ae070350a04e0703549fce07035c9f6e0703649eee07036c9e4e0703789dae0171381c0de271381c0dd271b81c0dd271b81c0dd271b81c0dd200000000000000000000000072381c0cd274b81c0c7276b81c0c2277b81c0be278b81c0ba279381c0b7279b81c0b4279b81c0b227a381c0af27a381c0ad27a381c0aa27a381c0a8279b81c0a6279b81c0a5279381c0a3278b81c0a2277b81c0a0277381c09f276381c09e275381c09c274381c09b272b81c09a271381c09926fa605b0971672585889515f25057492171b81c0de5ba48de2e0703616c9137d381c0d45d2994c91481381c0ce602a15090484b81c0cc6630984b75ba8d468e687b81c0cc662dd6ea251261308d68ab81c0b65b230e34e0702d96c8b38fb81c0b55aa28e48e0702d56a8a394b81c0b55aa28e5ce0702d56a8a399381c0b65b22ce6ce070230a72e070234a7ae07023ca80e070240a86e070244a8ce07024ca92e070250a98e070258a9ee07025caa2e070264aa8e07026caace070270ab0e07027cab4e070288ab6e070294ab8e07029cabce0702a8abce0702b4abee0702c0ac0e0702ccac2e0702d8ac2e0702e4ac2e0702f0ac4e070300ac4e07030cac2e070318ac2e070324ac2e070334ac0e070344abee070350abee070360abce070374ab8e11adba06b2f11ac3e86ad011a9c206a1101a645dcee070354e8f1f75381c0d03a04a1dae070330ddee0703209e4e0703189e8e0703109eae0703089eee0703009f0e0702fc9f4e0702fc9f6e0702f89f8e0702f89fae0702f89fce0702f89fee0702f8a00e0702f8a00e0702f8a02e0702fca02e070341a0bf380b81c0c0280b81c0c0280b81c0bf280b81c0bf280b81c0bf280b81c0bf280381c0c0280381c0c127fb81c0c227f381c0c327f381c0c427eb81c0c527eb81c0c627eb81c0c727eb81c0c829fc99fce070324e8f1c7fb81c0c93a645600e070324ea10c81b81c0c93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨112,120,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27864 :=
  Segment.checked (readColumns 256 0x1e6e0703295475379381c0cb581c4de4e07032d6a91489b51e2e0703317492491a91e2e0703317ea954a4d2667578b81c0cd622b55a954a9955e0e07033990bc5e2bd5e954a9899dee07034196c562af97cb158a592c60776b81c0d466978dd4e070361a05c373381c0dc692592c5a46a1645b857172381c056274381c055276381c054278381c053279b81c05227b381c05227cb81c05227e381c05127fb81c051281381c051282b81c052284381c052285b81c053286b81c053288381c054289b81c05528b381c05628c381c05728db81c05828eb81c05a290381c05b291b81c05d292b81c05f294381c061295b81c063296b81c066297381c068298381c06b299381c06e29ab81c07129bb81c07429cb81c07829e381c07b29fb81c07f2a144622e070208e891289381c0863a344e26e070228e91148a381c08e3a54562ae070248e97158ab81c0963a6cfe7f3198c5a2ce07026d69d329945e2ee0702812a1349a46230fc7e381c0a55a8cd269188c42a14fc7e381c0aa6a94ba5d0a7e381c0b04a9c31ece0702dcea70d78b81c0be3aa42ddae070318eab0774381c0d03aac086aafd1aabd06a8ea1aa38c6a6e01a9b81c0db2a9381c0d82a8b81c0d52a8381c0d22a8381c0d02a7b81c0cd2a7381c0cb2a6b81c0c92a5b81c0c72a5381c0c52a4b81c0c32a3b81c0c22a3381c0c02a2381c0bf2a1b81c0bd2a0b81c0bc29fb81c0bb29eb81c0ba29e381c0b929d381c0b829bb81c0b829ab81c0b7299381c0b7298381c0b7296b81c0b7295381c0b7293b81c0b7292381c0b8290b81c0b828f381c0b928db81c0ba28c381c0bb28ab81c0bc288b81c0bd287381c0bf285b81c0c0283b81c0c2281b81c0d269310e00e070351a8c837e381c0d76bb34df0e0703509e8e0703609e0e0703689d6e07036c9cee0703709c4e010000000000000000000000000000006fb205c6e0703089cae0702f49cee0702e49d0e0702d89d2e0702cc9d4e0702c09d4e0702b89d4e0702ac9d2e0702a49d2e07029c9d0e0702949cee07028c9cae0702889c8e0702809c4e07027c9be9d16da6c5a89a1652605869715ea585dee070365729537c381c0d45c250e00e07033d78a85424d20ce0703359ac361ae572a653249a1ae07033198b85c2914890589381c0b85c23ce30e0702dd6e8d38eb81c0b65b230e44e0702d96c8b393b81c0b55aa28e56e0702d56a8a398381c0b55aa28e68e070228a70e07022ca78e07022ca80e070230a86e070234a8ee070238a94e07023ca9ae070240aa0e070248aa4e070250aaae070254aaee07025cab2e070264ab8e07026cabae070278abee070280ac0e07028cac4e070298ac6e0702a4ac8e0702acacae0702b8acce0702c4acce0702d0acee0702dcacee0702ecad0e0702f8ad0e070304ad0e070310ad0e070320acee07032cacee07033cacce07034cacce07035cacae07036cac8e01b1b986c2ef1b03e06bd001ae41dcce070354eb50c75381c0ce3abc45dce070320ea91578b81c0c43a8465e6e070300e9b1d7b381c0bc3a4489f0e0702e4e85287d381c0b737e381c0b527f381c0b327fb81c0b1280381c0b0280b81c0af281381c0ae281381c0ae281b81c0ae281b81c0ae281b81c0ae281b81c0af281b81c0b0281b81c0b2281381c0b4281381c0b5281381c0b7281381c0b9280b81c0bb280b81c0bd280381c0bf27fb81c0c027fb81c0c127f381c0c227eb81c0c327e381c0c427db81c0c527d381c0c727cb81c0c827c381c0c929fc95eee07032ce8d1d7bb81c0cc3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨120,128,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27737 :=
  Segment.checked (readColumns 256 0x7a381c0ca4f1f8de6e07032d4a78379381c0cc561d0de2e0703356270378b81c0ce5b1b0de0e07033d7669378381c0d05f99cddee0703498664377381c0d463988dd8e0703599660374b81c0d967178dcae070375a05c3699685ba59172381c057274381c056276381c055277b81c054279381c05427b381c05327cb81c05327e381c05327fb81c052280b81c053282381c053283b81c053285381c054286b81c054287b81c055289381c05628ab81c05728bb81c05828d381c05928e381c05b28fb81c05c291381c05e292381c060293b81c062295381c064295b81c067296b81c069297b81c06c298b81c06f29a381c07229b381c07529c381c07929db81c07c29f381c07f2a0c4220e07020ce871188b81c0873a2c4a24e07022ce8f1389b81c08f3a4c5228e07024ce95158ab81c0973a64fa7d3198c5a2ce07027169b3198c5a2ce07028529f3399c5e2f0984bedf6e070299aa12b95c1e06e0702b12a32d96c29f6e0702c52a50c7ab81c0b83a9c31e0e0702fcea90a76381c0c83aa419cee070348ea9011aa3ec6a8f21aa3a46a6e21a9b81c0de2a9381c0da2a8b81c0d72a8b81c0d42a8381c0d12a7b81c0cf2a7381c0cc2a6b81c0ca2a6381c0c82a5b81c0c62a5381c0c42a4381c0c22a3b81c0c12a3381c0bf2a2381c0be2a1381c0bc2a0b81c0bb29fb81c0ba29eb81c0b929db81c0b829cb81c0b729bb81c0b629a381c0b6299381c0b6297b81c0b6296381c0b6295381c0b6293b81c0b6292381c0b6290b81c0b728f381c0b828db81c0b828c381c0b928a381c0ba288b81c0bc287381c0bd285381c0be283b81c0c0281b81c0c2280381c0d369b14df8e070355aac937c381c0d027a381c0d7277b81c0da275b81c0db273381c0dd2000000000000000000000000000000006e3205c0c2171b81c0bd272b81c0b9273381c0b5273b81c0b2273b81c0b0273b81c0ad273b81c0ab273381c0a9273381c0a7272b81c0a5271b81c0a3271381c0a226fa805b89e16ba7459e9b16326858098172381c0de5da5cde2e0703616e9737d381c0d45b258e02e07033974a753a51210e0703359ac4622e974a753a4da1ce0703359ab95ca954a91589b81c0b85c291489a4d23d632e0702dd6e8e38f381c0b65b230e46e0702d96c8b394381c0b55aa28e58e0702d56a8a398b81c0b55aa28e6ae070228a72e07022ca7ae070230a80e070230a88e070234a8ee070238a96e07023ca9ce070240aa2e070248aa6e07024caace070254ab0e07025cab6e070264abae07026cabce070278ac0e070280ac2e07028cac6e070294ac8e0702a0acae0702acacce0702b8acee0702c4ad0e0702d0ad0e0702dcad2e0702e8ad2e0702f4ad2e070304ad2e070310ad2e07031cad2e07032cad0e07033cad0e070348acee070358acce07036cacae01b23986c6ef1b13e06c1001af419cee07034ceb90b75b81c0cc3acc41dce07031cead1378b81c0c23a9c59e8e0702fcea1359ac69eee0702ed299349a475f2e0702e128f349a489f8e0702d9283349a4a1fce0702d11fee0702c8a02e0702c0a04e0702bca06e0702b8a06e0702b4a08e0702b0a08e0702b0a08e0702b0a08e0702b0a08e0702b4a08e0702b8a06e0702c0a06e0702c4a06e0702cca04e0702d4a04e0702dca02e0702e8a02e0702f0a00e0702f89fee070341a0bf37fb81c0c127f381c0c127eb81c0c327e381c0c427db81c0c527d381c0c627cb81c0c827c381c0c927bb81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨112,120,320,352,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27077 :=
  Segment.checked (readColumns 256 0x7e381c0c06027d3e5d47db81c0bf5fa793c5b47db81c0be5f271385847d381c0be5f26d365647cb81c0bd5ea69345347c381c0bd5ea65325147b381c0bc5e261304f47a381c0bc5e25d2e7239180c04d678b81c0ce672ed76964b1315dce07035daece672ed76954a9299d0e07036da64936a1205ba47173381c046275381c045277b81c044279381c04427b381c04427d381c04327eb81c043280381c043281b81c044283381c044284b81c045286381c045287b81c046288b81c04728a381c04828bb81c04928cb81c04b28db81c04c28f381c04e290381c04f291381c051292381c053293381c055294381c058295381c05a295b81c05d296381c060296b81c063297381c066297b81c069298b81c06d299381c07029a381c07429bb81c07829d48e470d86b81c07c49ec964b0e87381c08049fc9e4f0f87b81c08449fc9e4f0f87b81c0894a04d2692894472391088381c08e6a0cba5d1b89381c0934a14c2611f85b81c0984a248a0ce070274e8b2480b81c0a33a348dfae0702a4e91227cb81c0af3a4c81eae0702d8e951d79381c0bd3a5c65dce070314e991374b81c0cf3a6c3469b071a6404698f91a5bc8696ec1a53a0692e41a4b84690e070378a8ee070370a8ce070368a8ae070360a88e07035ca86e070354a84e07034ca80e070348a7ee070344a7ae070340a78e07033ca74e070338a72e070334a6ee070330a6ae070330a66e07032ca64e07032ca5ee07032ca5ae07032ca54e07032ca50e07032ca4ae07032ca44e070330a3ee070334a38e070334a34e070338a2ee07033ca28e070340a20e070344a1ae070348a14e070350a0ee070354a06e07035ca00e0703649f8e0703709f0e0703789e6e0703709d8e67338dc6e07036d1cae07036c9cae07036c9cae07036c9c8e0703708000000000000000000000000001becc171b81c0c6272b81c0c2273b81c0be274381c0ba274b81c0b7275381c0b4275b81c0b2275b81c0b0275381c0ae275381c0ac275381c0aa274b81c0a8274381c0a7273b81c0a5272b81c0a4272381c0a3271381c0a22702845baa016d27c5a89e1662745849d15da7056a9b178381c0d857a70df4e070351589d381b81c0cf55a70e14e0703295e9a388b81c0c25eaad569848bb81c0bb5daa5529648e381c0ba5d29d4e9e4f251644e0702e572a65327138974ba49a4ee0702e57291396381c0b85c240e60e0702e1708f39ab81c0b85c23ce72e0702e1708f39eb81c0b85c240e80e070244a88e070248a8ee070250a94e070254a9ae070258aa0e070260aa6e070264aaae07026cab0e070274ab4e07027cab8e070284abce07028cac0e070298ac2e0702a4ac6e0702acac8e0702b8acae0702c4acce0702d0acce0702dcacee0702e8acee0702f4ad0e070300ad0e07030cad0e07031cacee070328acee070334acee070344acce070354acae070360ac8e070370ac6e01b13986c0ec1af3d06b8fc1ad4106af0c1aa451cee070354ea11d75b81c0ce3a5499dee070324e813379381c0c537a381c0c227b381c0c027cb81c0bd27d381c0bc27e381c0ba27f381c0b927fb81c0b8280b81c0b7281381c0b7281b81c0b7282381c0b7282b81c0b7282b81c0b7283381c0b7283381c0b8283b81c0cc662e0e0ee0703359ab9383b81c0cd66b0d86b9483b81c0b9283b81c0b9283b81c0b9283b81c0b9283bf5faf379b81c0ba483381c0bb2833cde6e0702f0e0ce0702f4a0ce0702f8a0ce0702fca0ee070304a932883b81c0c23a7c7e12e070308ea91586381c0c33ac47238fe7f381c0c34ae47a3cff7fb81c0c44afc7e3eff7fb81c0c44) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨120,128,320,352,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26919 :=
  Segment.checked (readColumns 256 0x7db81c0c160a85426247db81c0c060281405f47d381c0bf5fa793c5c47d381c0bf5fa753a5a47cb81c0be5f271385747c381c0be5f26d365547bb81c0bd5ea69345347ab81c0cf67af57a994c9455e6e0703399cbc5e261304f578381c0ce672f178974b9355d8e07035da04c373381c0dc692391c4a46a1245bc48173381c047275381c046277381c046279381c04527b381c04527cb81c04427eb81c044280381c044281b81c045283381c045284b81c046285b81c046287381c047288b81c048289b81c04928b381c04a28c381c04b28db81c04d28eb81c04f28fb81c050290b81c052291b81c054292b81c056293b81c059294b81c05b295381c05e295b81c061296381c064296b81c067297b81c06a298381c06e298b81c071299b81c07529b381c07929d48e470d86b81c07c49e4964b0e87381c08049f43e1ee070214e7f2793c3e1ee070225281349a4a2511c8e44220e070239a832e9746e22e07024d285309847a14e0702652872282b81c09e3a2c8e00e070290e8d237e381c0aa3a3c85f0e0702c0e931f7ab81c0b73a5471e2e0702f8e971776b81c0c73a6449d0e070344e990c1a6418698ff1a5bdc696f01a53ac694e61a4b8c690e01a3b81c0dd2a3381c0db2a3381c0d92a2b81c0d72a2381c0d62a1381c0d42a0b81c0d22a0381c0d129fb81c0d029eb81c0cf29e381c0cd29d381c0cd29c381c0cc29bb81c0cb29ab81c0ca299b81c0ca298b81c0c9297b81c0c9296381c0c9295381c0c9293b81c0ca292b81c0ca291381c0ca28fb81c0cb28e381c0cb28cb81c0cc28b381c0cd289b81c0ce288381c0cf286b81c0d0285381c0d2283b81c0d3282381c0d5280381c0d727e381c0d927c381c0dc27a381c0dd277b81c0dc274391c8e07036cdcae371381c0db372381c0db271b81c0dc200000000000000000000000000006e32c5c0c5171b81c0c1272b81c0bd273381c0b9273b81c0b6274381c0b4274381c0b1274381c0af274381c0ad273b81c0ab273b81c0a9273381c0a8272b81c0a6271b81c0a5271381c0a427028c5bca216da845aea0168a7c58e9f15f2785709d172381c0de59274de6e07035d569f37e381c0d352a88e08e07033d4aa1385b81c0ca55a74e24e07030972aa55269230e0702f178aa55285429758eb81c0bb5daa1509f4fa55646e0702e97493394381c0b95ca44e5ae0702e17090398b81c0b85c23ce6ce0702e1708f39d381c0b85c23ce7ce0702e170903a0b81c0912a2b81c0922a4381c0932a5b81c0942a7381c0962a8b81c0972aa381c0992abb81c09a2acb81c09c2ae381c09e2af381c0a02b0381c0a32b0b81c0a52b1b81c0a82b2381c0ab2b2b81c0ae2b3381c0b02b3b81c0b32b4381c0b62b4381c0b92b4b81c0bc2b4b81c0c02b4b81c0c32b4b81c0c62b4b81c0c92b4b81c0cd2b4381c0d02b4381c0d42b3b81c0d82b3381c0dc2b2b806c8e51b13ac6c2f31afbf06bb031ad42c6af1474381c0d33a9c6dd8e070334e9d2377b81c0c83a3cb1e4e070310deae0703049eee0702fc9f2e0702f09f6e0702ec9fae0702e49fce0702e0a00e0702dca02e0702d8a04e0702d8a06e0702d8a08e0702d8a0ae0702d8a0ce0702d8a0ce0702d8a0ee0702dca0ee0702dca0ee07033198b8383b81c0cc662e0e0ee0702e4a0ee0702e4a0ee0702e4a0ee0702e4a0ce0702e8a0ce0702eca0ae0702f0a0ae0702f4a0ae0702f8a08e0702fca08e070304a853282381c0c23a649e0ae07030cea31f82b81c0c33ab45e0ce070310eb50c85b81c0c43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨112,120,352,384,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 26399 :=
  Segment.checked (readColumns 256 0x1ece07031d4c6a37a381c0c856198de8e070329628a4518d1e6e07032d6a60379381c0cc5d174de2e0703397c5b378381c0d061160ddee0703498a56376b81c0d564a3d1e54475b81c0d86614cdcee0703719e5136913c5b44e171b81c04d273b81c04c275b81c04b277b81c04a279381c04a27ab81c04927c381c04927db81c04927f381c049280b81c049281b81c049283381c04a284381c04b285b81c04b286b81c04c288381c04d289381c04e28a381c05028bb81c05128cb81c05328db81c05428eb81c05628fb81c058290b81c05a291b81c05d292381c060292b81c062293381c065293b81c068293b81c06c294381c06f294b81c072295381c076296381c07a298381c07e29b482410b85b81c08149cc8a450c86381c08649dc92490d86b81c08a49f4e271329949a4d209046a350f87b81c08e8a04ba5d1c88b81c0934a1cc2611d85b81c0984a347e0ce070274e912081381c0a23a5c7dfce0702a0e991d7d381c0ae3a6c71ece0702d4e9f1979381c0bc3a8455dce070310ea31074b81c0cf3a8c286a5051a8bf46a2f51a8bb46a2e81a838c6a0e01a7b81c0dc2a7b81c0da2a7381c0d72a6b81c0d52a6381c0d22a5b81c0d02a5381c0ce2a4b81c0cc2a4381c0cb2a3b81c0c92a3381c0c72a2381c0c62a1b81c0c52a0b81c0c32a0381c0c229f381c0c129e381c0c029d381c0bf29c381c0bf29b381c0be299b81c0be298b81c0be297381c0bd295b81c0be294b81c0be293381c0be291b81c0be290381c0bf28eb81c0c028d381c0c028bb81c0c128a381c0c2288381c0c3286b81c0c5284b81c0c6283381c0d46a320e04e070359accc37f381c0d227d381c0d627b381c0d9278b81c0da276381c0db274381c0dc271380400000000000000000000000000000000000001a8c216b2f85aebb16c2e05aeb616b2d05a8b31692c859ab1162ac840001e0e0703609f4e070350a02e070340a12e070330a1ee07031ca2ae07030984bb5dacd66ab55a9d4ea378db81c0be5f2b55aa552a85429c690381c0bd5ea64e4ae0702ed7696395381c0ba5d250e5ee0702e57292399b81c0b95ca48e70e0702e5729139e381c0b95ca44e80e070248a88e070248a8ee07024ca96e070250a9ce070250aa2e070258aa8e07025caaee070260ab2e070268ab8e070270abce070278ac0e070280ac4e070288ac8e070294acae0702a0acee0702a8ad0e0702b4ad2e0702c0ad4e0702ccad6e0702d8ad6e0702e4ad8e0702f0ad8e0702fcad8e070308ad8e070314ad8e070324ad8e070330ad8e070340ad6e07034cad6e07035cad4e07036cad2e01b43946ceec1b2bd46c8fe1b14146bf0d73b81c0d43aec51d8e070330eb31a77b81c0c73ab47de4e070308ea5257ab81c0be3a64b1eee0702ece87367d381c0b837e381c0b527f381c0b3280381c0b1280b81c0af281381c0ae282381c0ad282b81c0ac283381c0ab283381c0ab283b81c0ab283b81c0ab283b81c0ac284381c0ad284381c0ae284381c0af284381c0b1283b81c0b2283b81c0b4283b81c0b5283381c0b7282b81c0cd66ae4e08e0702eca08e0702f0a06e0702f4a04e0702f8a02e0702fca00e0703049fee0703089fae070310a89307e381c0c63a6499f6e07031cea5207d381c0c93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨120,128,352,384,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 26191 :=
  Segment.checked (readColumns 256 0x1eee07031d387237ab81c0c8511b4de8e0703295069379b81c0cb56994de4e0703316462378b81c0ce5b97cde2e070341765d378381c0d25f968ddce0703518658376381c0d663158dd4e070365948f479511cae0703759a523691445b44f171381c04e273b81c04d275b81c04c277381c04c278b81c04b27a381c04a27bb81c04a27d381c04a27eb81c04a280381c04a281381c04b282b81c04b283b81c04c285381c04c286381c04d287b81c04e288b81c04f289b81c05128b381c05228c381c05428d381c05528e381c05728f381c059290381c05b291381c05e291b81c060292381c063292381c066292b81c069293381c06d293381c070293b81c073293b81c077294381c07b296381c07f299ca2511e8f42612e07020966f2190c2e16e07021d273229143218e07022d2771d8ab81c08f39f4ba5d1e87b81c0944a0cc2612085381c0994a24860ae070278e8f2180b81c0a33a4c81fae0702a4e971d7cb81c0af3a6c6deae0702d8e9d1878b81c0bd3a7c51dae070318ea10f74381c0d13a8c246a3031a8bf06a0f31a83b06a0e61a7b8869ee01a7381c0dc2a7381c0d92a6b81c0d62a6381c0d42a6381c0d22a5b81c0cf2a5381c0cd2a4b81c0cc2a3b81c0ca2a3381c0c82a2b81c0c62a2381c0c52a1381c0c42a0b81c0c229fb81c0c129eb81c0c029e381c0bf29d381c0be29c381c0bd29ab81c0bd299b81c0bd298381c0bc297381c0bc295b81c0bc294381c0bc292b81c0bd291b81c0bd290381c0bd28eb81c0be28d381c0bf28b381c0c0289b81c0c1288381c0c2286b81c0c3284b81c0c4282b81c0c6281381c0d56ab24dfce0703389f4e0703509eae0703609e2e0703689d8e07036c9cee070370800000000000000000000000000000000000000001a0c11692f45a4ba168ae459eb7165adc586b91000072381c0de279381c0d727db81c0d3281b81c0d0285381c0cc288381c0c628b381c0be5b2a8e38e070301809f390b81c0bd5ea68e4ce0702f17897395b81c0ba5d250e60e0702e9749339a381c0b95ca48e72e0702e5729139eb81c0b95ca44e82e070248a8ae070248a90e07024ca98e070250a9ee070250aa4e070254aaae07025cab0e070260ab6e070268abae07026cabee070274ac2e07027cac6e070288acae070290acce07029cad0e0702a8ad2e0702b0ad4e0702bcad6e0702c8ad8e0702d4ad8e0702e0adae0702ecadae0702f8adce070308adce070314adce070320adce070330adae07033cadae07034cad8e07035cad8e07036cad6e01b53946d0ec1b3bd46ccfe1b24146c30d74381c0d23afc4dd8e07032ceb91878381c0c53acc79e6e070304eab237b381c0bd3a84a1f0e0702e4e952f7d381c0b637eb81c0b427fb81c0b2280381c0b0281381c0ae281b81c0ac282381c0ab282b81c0aa283381c0aa283b81c0a9283b81c0a9284381c0a9284381c0aa284381c0ab284381c0ac284381c0ad284381c0af284381c0b1283b81c0b2283b81c0b4283381c0b6282b81c0b8282381c0cd66ae8e08e0703399cc562aed206e0702f4a04e0702f8a02e0702fc9fee0703049fce0703089fae0703109f8e070318a912c7db81c0c73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨112,128,384,416,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 28173 :=
  Segment.checked (readColumns 256 0x76381c0d5275b81c0d5275381c0d6274b81c0d7274381c0d8273b81c0d9273381c0da272b81c0db59a54dc8e070371788e371b81c0dd61a24dc4e0703799285366a9d4e812691f85b27b1701e45cae0701dc9d0e0701d49d6e0701d09dce0701c89e2e0701c49e8e0701c09ece0701bc9f2e0701bc9f8e0701b89fee0701b8a04e0701b8a0ae0701b8a10e0701b8a16e0701b8a1ce0701b8a22e0701bca28e0701bca2ee0701c0a34e0701c4a3ce0701c8a42e0701cca48e0701d4a50e0701d8a56e0701e4a5ae0701eca60e0701f4a64e070200a6ae070208a6ee070214a74e070220a78e070228a7ee070234a82e070240a88e07024ca8ce07025ca92e070268a97158ab81c09d3a6c5a2ce070284e9f178bb81c0a53a8c6230e0702a4ea5198cb81c0ad3aa46a34e0702c8eab1a8d3f5fae0702dd2ad1b8dbf5fae0702f52af399cc6e36fd7eb81c0c35ac492490a853f5faf77bbd1e8f178381c0ca8acc9a4cf473b81c0d24acc9e4ef62ad3d86b4f01ad3886b2e070368ab2e070354ab0e070344aaee070334aace070324aaae070318aa8e07030caa6e070300aa4e0702f4aa2e0702e8aa0e0702e0a9ce0702d4a9ae0702cca96e0702c4a94e0702bca90e0702b4a8ee0702aca8ae0702a8a86e0702a0a82e070298a7ee070294a7ae070290a76e070288a70e070284a6ce070284a66e070280a60e070280a5ae070280a54e070280a4ee070280a48e070280a40e070280a3ae070280a34e070284a2ee070288a26e070288a20e07028ca18e070290a12e070294a0ae070298a02e0702a09fce0703158aa937d381c0c6632b0dece07031d8eae379381c0c964ac4ddae070359accb65ad51d0e070369b0ba369308400000000000000000000000000000001c4e0703249cee0703049d4e0702f09d8e0702e09dae0702d09dce0702c49dee0702b89dee0702ac9dce0702a09dce0702989dae07028c9d8e0702849d4e0702789d0e0702709cce0702689c6e07025c9ba95168a4c59490163a3c5c4e0652b1588d376b81c0d966ab55a8c47ab81c0d66b345a2ce6732d96b55aa29df6e07032994b45a221202e07032994b45a21d20ce0702cd6686385b81c0b359a14e20e0702c9648438ab81c0b259210e32e0702c9648438eb81c084291381c084293381c084295381c085297381c085298b81c08629ab81c08729cb81c08829e381c08829fb81c0892a1b81c08a2a3381c08b2a4b81c08d2a5b81c08e2a7381c08f2a8b81c0912a9b81c0932aab81c0952ab381c0982ac381c09a2acb81c09d2adb81c0a02ae381c0a32aeb81c0a62af381c0a92afb81c0ac2b0381c0af2b0381c0b22b0b81c0b52b0b81c0b92b0b81c0bc2b1381c0c02b1381c0c32b1381c0c72b0b81c0cb2b0b81c0cf2b0b81c0d42b0381c0d92b03806beee1af3d06bb28943d0ab72793bd1cce0703552b52793bd1d8e0703392b11c8e3f9fcf67b3bddee070321aad1b8dbf5fae0703112ab1a8d3f5fae0703012a7198cb81c0bc3a8c6230e0702e4e9d178bb81c0b63a645a2ce0702cce93148a381c0b13a344e26e0702b8e871188b81c0ac39fb81c0aa29db81c0a929b381c0a7298b81c0a6295b81c0a5291b81c0a428e381c0a328b381c0a2289381c0a1287381c0a1285b81c0a0284381c09f282381c09f280b81c09f27eb81c0a227db81c0a927c381c0b527ab81c0be279b81c0c5278b81c0ca278381c0cd277b81c0cf277381c0d0277381c0d1276b81c0d2276381c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨112,128,416,448,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 28237 :=
  Segment.checked (readColumns 256 0x2630e79381c0d2397c45dce070350e591375b81c0d6394459d4e070360dd0e0703649cee0703649cce0703689cae07036c9c8e0703709c6e0703749c4e0703788158a615f25c58e911682305b2881702145c8e0702089cee0702009d2e0701f89d6e0701f49dce0701ec9e2e0701e89e6e0701e49ece0701e49f2e0701e09f8e0701e09fce0701dca02e0701dca08e0701e0a0ee0701e0a14e0701e0a1ce0701e4a22e0701e4a28e0701e8a30e0701eca38e0701f4a40e0701fca44e070204a4ae07020ca50e070218a56e070220a5ae07022ca60e070234a66e070240a6ce070248a74e070254a7ae070260a7ee07026ca851188b81c09e3a2c4a24e070284e8f1389b81c0a53a4c5228e0702a0e97158ab81c0ac3a6c5a2ce0702c0e9f178bb81c0b43a846230fc7e381c0b94a8c6230fc7e381c0be4a9cda6d198cbf1f8e0703116a924923d5dae07032d2ab2592bd9cce07034d2ad26933dcaaef71abbc46aee41abb81c0db2abb81c0d62abb81c0d12abb81c0cd2ab381c0c92ab381c0c52ab381c0c22aab81c0be2aa381c0bb2a9b81c0b82a9381c0b52a8b81c0b32a8381c0b02a7b81c0ae2a6b81c0ac2a6381c0a92a5381c0a72a4b81c0a52a3b81c0a42a2b81c0a22a1b81c0a02a1381c09e29fb81c09d29eb81c09c29d381c09b29c381c09a29ab81c099299381c098297b81c098296381c097294b81c097293381c097291b81c09728fb81c09728e381c09728cb81c09728ab81c097289381c098287381c098285381c099283381c099281381c09a27f381c0be5f26cdf4e0702fd7e9d37ab81c0bf5fa78de0e070345a2c160a851d4e070345a2c26128d1c4e06d2989acc0602a49aaac1702c05cae0702d09cee0702e49d2e0702f49d2e0703089d2e07031c9d0e0703309cae07034c800000000000000000000000000000001a8cd16cb105b6bf16d2ec5aeb61682c8590ad1622a0582a415f2845c4e05fa7c9d8e07036988b0582711e6e070359909937c381c0ce6732994c562aed769667f381c0cd66ae97493481b81c0b95ca44e10e0702e1708f386381c0b75ba34e22e0702d96c8c38ab81c0b65b230e34e0702d96c8b38f381c08b291381c08b293381c08b295381c08b297381c08c299381c08c29ab81c08c29cb81c08d29e381c08d2a0381c08e2a1b81c08f2a3381c0902a4b81c0912a6381c0922a7b81c0942a8b81c0962a9b81c0972aab81c0992abb81c09c2acb81c09e2adb81c0a02ae381c0a22af381c0a52afb81c0a72b0381c0aa2b0b81c0ad2b1381c0b02b1b81c0b32b2381c0b72b2381c0ba2b2381c0be2b2b81c0c12b2b81c0c52b2b81c0c92b2b81c0cd2b2b81c0d22b2b81c0d72b2381c0de2b23b06c6f21b14a652f12b0bc5cee070350ec1209040200f078381c0cc5afc7e3eff7fb81c0c64aec7a3cff7fb81c0c14ae47a3cff7fb81c0bc4ad4763ae0702e0eb31c8e381c0b43abc6e36e0702c4ea91a8d381c0ae3a9381c0ab2a7b81c0a82a6b81c0a52a5381c0a32a3b81c0a02a2381c09e2a0b81c09c29eb81c09a29d381c09829b381c096299381c094297b81c092295b81c090293b81c08e291b81c08c28f381c08a28cb81c08928ab81c088288381c088286381c088284b81c088282b81c088281381c08827fb81c08827e381c08927cb81c0b55aa24dece0702d56a8a379b81c0b65b230de0e07031d6e8d3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨112,128,384,416,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 26986 :=
  Segment.checked (readColumns 256 0x77b81c0d1277381c0d2276381c0d3275b81c0d4275381c0d6274b81c0d74ea58dcee0703615689373381c0d959a0cdcae07036d747e372381c0dc602753a7a471b81c0de629dcd92741679c45ac6f16f9b45c8e0701ac9cee0701a89d4e0701a09dae07019c9e0e0701989e4e0701949eae0701949f0e0701909f4e0701909fae0701909fee070190a04e070190a0ae070194a10e070194a14e070198a1ae070198a20e07019ca26e0701a0a2ae0701a4a30e0701a8a36e0701b0a3ce0701b4a44e0701bca4ae0701c8a4ee0701d0a52e0701dca56e0701e8a5ae0701f0a60e0701fca66e070208a6ce070214a72e070220a78e07022ca7ee07023ca851188b81c0923a2c4a24e070258e8f1389b81c09a3a4c5228e070274e97158ab81c0a23a645a2ce070298e9d178bb81c0aa3a7c5e2efb7db81c0af4a8cd269188c3f1f8e0702d56a5359ac66330a8540e06ff7fbf1f8e0702ea2a72994bfde4e0703052ab2a95401d8e0703212ad0173b81c0d13abc006aefd1abbdc6aeed1abb886aee070370aace07035caaae07034caaae070340aa8e070330aa6e070324aa4e070318aa2e070310aa0e070304a9ee0702fca9ce0702f0a9ae0702e8a96e0702e0a94e0702d8a90e0702d0a8ee0702c8a8ae0702c4a86e0702bca84e0702b8a80e0702b0a7ce0702aca78e0702a8a72e0702a4a6ee0702a0a68e0702a0a62e0702a0a5ce07029ca56e07029ca50e07029ca4ae0702a0a44e0702a0a3ee0702a0a38e0702a4a30e0702a4a2ae0702a8a24e0702aca1ce0702b0a16e0702b4a0ee0702b8a06e0702bc9fee07032592b137db81c0ca652d0deee07033198b7379b81c0ce672ecddce070365b2d56ab45a2c2574b81c0dc2000000000000000000000000000000000000006bb285b8c316faf85c0ba1702dc5c0b41702c45beaf16e2b45b2aa168aa058ea5160a8c57aa015ca785c6e070379709c377381c0da5ca68dece0703557eac562611fae07033d8aae572894496581b81c0cd66b1188ba5d24d610e0702e57291387381c0b85c23ce26e0702dd6e8d38c381c0b65b230e38e0702d96c8b390b81c0b65b22ce4ae0702d96c8b395381c08b297381c08b299381c08c29b381c08c29d381c08d29eb81c08d2a0b81c08e2a2381c08f2a3b81c0902a5b81c0912a7381c0922a8381c0932a9b81c0942ab381c0962ac381c0982ad381c09a2adb81c09c2aeb81c09f2af381c0a22b0381c0a42b0b81c0a72b1381c0aa2b1b81c0ad2b2381c0b02b2381c0b32b2b81c0b62b2b81c0ba2b3381c0bd2b3381c0c12b3381c0c42b3381c0c82b3381c0cb2b3381c0cf2b2b81c0d42b2b81c0d82b2381c0de2b1ba06c6f31b13e46c0fd1afcbe5eff73381c0d44aecba5cff75b81c0cd4adcb65b0077b81c0c74accb65b017a381c0c24abd06832c96409f4e0702f96ab46a34de6f1a8d42e16fd7eb81c0ba7a9466330a853f1f8e0702dd6a1188c3f1f8e0702d129b168b381c0b13a54562ae0702bce8d1389b81c0ad3a14a6531188b81c0ab49ec964b0e87381c0a949b482410b85b81c0a748bb81c0a6289b81c0a4288b81c0a3287b81c0a2286b81c0a2285b81c0a1285381c0a1284381c0a0283381c0a0282b81c0a0281381c0a0280381c0a127f381c0a827e381c0b127d381c0b827c381c0be27bb81c0c227ab81c0c627a381c0c9279b81c0cb279b81c0cc279381c0cd278b81c0ce278381c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨112,128,416,448,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 27361 :=
  Segment.checked (readColumns 256 0x27d1579b81c0d039ec59e0e070348e791677381c0d439d459d8e070354e711775b81c0d639ac65d2e07035ce611c74381c0d9394489cee070368dcae07036c9c8e0703709c4e0703789628e15e21c586831651fc5a27c16c1e45be77171b81c075273381c073274381c071275381c070276b81c06f277b81c06f278b81c06e27a381c06e27b381c06d27cb81c06d27db81c06d27f381c06e280381c06e281b81c06f283381c06f284381c070285b81c071287381c072288b81c07328a381c07528bb81c07828c381c07a28d381c07d28e381c07f28f381c082290b81c085292381c087293b81c08a295b81c08d298381c09029ac7e3f0a85381c09349cc3218e07025ce790e87381c09a39fc3e1ee070274e831088381c0a13a244a24e070294e8d1389b81c0a93a3c4e2706833e5f2e0702b5693148a41e0efa7d381c0b25a5cc261158ac1e0f0381c0200fa7d381c0b78a6c9e4f027b381c0bc4a7ca6530378381c0c24a84aa550476381c0c94a9411cee070348ea7011aa3f86aaf91aabbc6aae31aab81c0dc2aab81c0d82aab81c0d32aab81c0cf2aab81c0cc2aa381c0c82aa381c0c52a9b81c0c22a9b81c0bf2a9381c0bc2a8b81c0ba2a8381c0b72a7381c0b52a6b81c0b32a6381c0b02a5381c0ae2a4b81c0ac2a3b81c0ab2a3381c0a92a2381c0a72a1381c0a62a0381c0a429f381c0a329e381c0a229cb81c0a129b381c0a029a381c0a0298b81c09f297381c09f295b81c09f294381c09f292381c09e290b81c09e28f381c09e28d381c09f28bb81c09f289b81c09f288381c0a0286381c0a0284381c0a1282381c0c160a88e00e07030984a337db81c0c361a94dece07031188a7378b81c0d369b158aaa475b81c0d46a31d8eae471381aab22672d859abb167b085b8c91703385c0d21000000000000000000000000000000000000000000000071381c0de276b81c0da27a381c0d727d381c0d3280381c0ce5c2a8e0ae07031586c160afd7ebb5dac964a1785b81c0bf5fa74e20e0702f57a9938a381c0bc5e25ce32e0702ed769538f381c0ba5d24ce44e0702e97493393381c0b95ca48e54e070248a5ee070248a66e070248a6ce070248a74e070248a7ce07024ca82e07024ca8ae070250a90e070250a96e070254a9ce070258aa2e07025caa8e070264aace070268ab0e070270ab4e070278ab8e070280abce070288abee070294ac2e07029cac4e0702a4ac8e0702b0acae0702b8acce0702c4acee0702d0ad0e0702e0ad0e0702ecad2e0702f8ad2e070308ad2e070318ad2e070324ad2e070334ad2e070348ad2e070358ad0e070370ad0e51b3bc46cef81b33e86c92f97bedcce07034d2c72f97bedd8e07032d2c52e973ede6e0703152c1209040200f078381c0c05af47e3eff7fb81c0bb4aec7a3cff7fb81c0b74adc763ae0702cceb31c8e381c0af3abc6e36e0702b0ea91a8d381c0a93a8c6230e070298e9d178bb81c0a33a5c562ae070284e8ee070278a88e070270a7ee070264a74e07025ca6ae070254a5ee07024ca52e070244a48e07023ca40e070234a3ae07022ca34e070224a2ce070218a24e070210a1ee07020ca18e07020ca12e070208a0ce070208a06e070204a00e0702049fce0702c1608037db81c0b058200df2e0702c1608037b381c0c8642c1608047a381c0c357a04de4e0703255a813) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨112,128,384,416,57344,63488⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 28181 :=
  Segment.checked (readColumns 256 0x7a381c0cd279381c0ce278381c0cf277b81c0d14da20ddae070349487f375b81c0d4559e8dd4e0703556276374381c0d75b9c8dcee070365786f372b81c0db602592c6c472381c0dd629a8d92671679945ac6316e9885c6e0701809cee07017c9d4e0701789d8e0701749dee0701709e4e07016c9e8e07016c9eee07016c9f2e07016c9f8e07016c9fee07016ca02e07016ca08e070170a0ee070170a12e070174a18e070178a1ee07017ca22e070180a28e070184a2ee070188a34e070190a3ae070194a42e07019ca48e0701a8a4ce0701b0a50e0701bca54e0701c8a5ae0701d4a60e0701e0a66e0701eca6ce0701f8a72e070204a78e070210a7f0f87b81c0883a144622e070230e891289381c08f3a344e26e07024ce91148a381c0973a54562ae070270e993e9f4c663168b381c0a05a74ca65178bbedf6e07029569f3399c5e2efb7db81c0aa5a8cd269188c3f1f8e0702bd6a528943fdf8e0702d92a92c96415e8e0702f12ab0677b81c0c43ab415d2e070338eaf021ac3f86b0f81ac3bc6b0e61ac3806aee07036caaee07035caace07034caace070340aaae070334aa8e070328aa6e07031caa4e070314aa2e070308aa0e070300a9ee0702f8a9ce0702eca98e0702e8a96e0702e0a92e0702d8a90e0702d0a8ce0702cca88e0702c4a86e0702c0a82e0702bca7ee0702b8a78e0702b4a74e0702b0a6ee0702b0a68e0702aca62e0702aca5ce0702aca56e0702aca50e0702aca4ae0702b0a44e0702b0a3ee0702b0a36e0702b4a30e0702b8a28e0702b8a22e0702bca1ae0702c0a12e0702c4a0ce0702cca04e07032d96b537eb81c0cc662e0df2e0703399cbb37a381c0d168b04de0e07035c9d4e0703709c4e010000000000000000000000000000000000000000663245a6bf16aaec5aab716a2d05a4b1167ab8594ac1622a457ca715da9056aa3172381c0de58290de2e07036158a437cb81c0d457288e00e07033d70ab55a7920ee07031d88b0582994c9b586b81c0ce672f17898489381c0bb5da54e2ee0702e9749338e381c0b95ca44e42e0702e17090393381c0b85c23ce54e0702dd6e8e397b81c0b75ba38e66e07023ca6ee07023ca76e07023ca7ee070240a84e070240a8ce070244a92e070248a9ae07024caa0e07024caa6e070250aaae070258ab0e07025cab6e070260abae070268abee070270ac0e07027cac4e070284ac6e070290acae07029cacce0702a4acee0702b0ad0e0702bcad2e0702c8ad2e0702d4ad4e0702e4ad6e0702f0ad6e0702fcad6e07030cad6e070318ad6e070328ad6e070338ad6e070348ad6e070358ad4e07036cad4e11b4ba86d0f31b3be86ccff1b2409d0e070348ec50476b81c0ca3b0cca650478b81c0c44afcc663047b381c0bf4aecc261047e381c0ba4ad4ee771d8ec361b0582bf9fce0702d9eb11c8e3f9fce0702c92ad1b8dbf5fae0702bd2a7198cbf1f8e0702b12a3188c381c0a93a745e2ee07029ce97158ab81c0a43a3c4e26e070288e872a9544622e07028127f2793c3e1ee07027926f2190c2e16e070271232e07026ca2ce070264a28e07025ca24e070258a20e070250a1ee070248a1ae070240a16e070234a12e070224a0ee070218a0ae0702cd6686381b81c0b359a18e02e0702cd668637fb81c0b359aa1509d4ea195fce0702d93a8637e381c0bc4d218df6e0703012e8737d381c0c24b21cdf2e070311268a37bb81c0c627b381c0c827ab81c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨112,128,384,416,63488,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 27608 :=
  Segment.checked (readColumns 256 0x7b381c0cb27a381c0cd279381c0ce48224de0e0703413a7d377381c0d1529e0dd8e07034d5673375381c0d5581bcdd2e0703596a6c373b81c0d85d1a4dcce0703697e67372381c0dd61990d90621671805aa5e16e1705c4e07016c9cce0701689d2e0701649d8e0701609dee07015c9e2e07015c9e8e0701589ece0701589f2e0701589f6e0701589fae070158a00e07015ca04e07015ca0ae070160a0ee070164a14e070168a18e07016ca1ee070170a24e070174a28e070178a2ee070180a34e070188a3ae070190a3ee070198a42e0701a4a44e0701b0a48e0701bca4ce0701c8a50e0701d4a56e0701e0a5ce0701eca64e0701f8a6f0b85b81c08239d4361ae070218e7b0e87381c0893a044220e070234e851188b81c0913a244a24e070254e8d399ccb2591389b81c09a5a44ba5d148a381c09e4a5cc261158abe9f4e07028d69b3198c5a2d08843edf6e0702a1a9f2c96429fee0702b92a10e7cb81c0b43a9439e8e0702ecea70c77b81c0c33aac25d4e070334ead051abc046aefb1abbcc6aeeb1abb906aee01ab381c0da2ab381c0d72aab81c0d32aa381c0d02aa381c0cd2a9b81c0cb2a9381c0c82a8b81c0c62a8381c0c32a7b81c0c12a6b81c0bf2a6381c0bd2a5b81c0bb2a4b81c0ba2a4381c0b82a3381c0b62a2b81c0b52a1b81c0b42a0b81c0b229fb81c0b129eb81c0b029d381c0b029bb81c0af29ab81c0af299381c0af297b81c0af296381c0af294b81c0af293381c0af291b81c0af28fb81c0b028e381c0b028cb81c0b128ab81c0b2289381c0b2287381c0b3285381c0b4283381c0cb65ad8e04e07033198b837f381c0ce672ecdf4e070341a0c037ab81c0d46a320de0e0703609d4e0703709c4e01000000000000000000000000000000000000000000000000000072381c0de278b81c0d827d381c0d4280b81c0d0284381c0cb287381c0c45e298e26e070301809f38cb81c0bd5ea68e3ce0702f17897391b81c0bb5da54e50e0702e97494396381c0ba5d24ce62e0702e5729239ab81c09229cb81c09329eb81c0932a0b81c0932a2b81c0942a4381c0942a6381c0952a7b81c0952a9381c0962aab81c0972ac381c0982adb81c0992aeb81c09b2afb81c09d2b0b81c09f2b1b81c0a12b2381c0a32b3381c0a62b3b81c0a92b4381c0ac2b4b81c0ae2b5381c0b12b5b81c0b42b6381c0b82b6381c0bb2b6b81c0be2b6b81c0c12b6b81c0c52b7381c0c82b7381c0cc2b6b81c0d02b6b81c0d42b6b81c0d92b6381c0de2b63906d6ed1b53d86d2fd1b44086cd0674381c0d13b2425dae070324ec50b78b81c0c33b04da6d0c7ab81c0be4af4d66b0c7d381c0b94ae4d2690d7f381c0b54accce670e81b81c0b24ab43e10e0702b8ea945a2cde6f1a8d44a250b85bf5fae0702ae2a3188c42a14fc7e381c0a85a745e2efb7db81c0a64a54be5f22914562ae07028d68d2c9647e3f198cc4e26e070285a8532994aa55228bb81c09f59d4ae2ce070274e2ce07026ca28e070264a26e070260a24e070258a22e070254a20e07024ca1ee070244a1ae070238a18e07022ca14e07021ca10e0702c96483383b81c0b25920ce0ae0702c56282381b81c0b158a08e04e0702b14081380381c0b54d204dfee0702e92e8137eb81c0bd4b200df8e0703012a8037db81c0c34a204df2e070315268237c381c0c749210dece07032120873) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨112,128,416,448,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 26622 :=
  Segment.checked (readColumns 256 0x2951a7ab81c0ce3a5469e4e070340e931978381c0d13a4461dce07034ce8f1876b81c0d43a3461d6e070358e891875381c0d73a1465d0e070360e811973381c0da39f461cae07036d448749e45dc6e0703755a7f49d4596c7a29bc617e76298c718a732659c05a26e16c1b05bc6a171381c068272b81c067273b81c066274b81c065275b81c064277381c064278381c064279381c06327a381c06327b381c06427cb81c06427db81c06427eb81c06527fb81c066280b81c067282381c068283381c069284381c06a285381c06c286381c06e287381c070287b81c073288381c076288b81c079288b81c07c289381c07f289381c082289381c085289381c088289381c08b288b81c08f287b81c092287381c096285b81c09a296c9a12e070274e672082b81c0a139bc7604e070298e792b95c6dfee0702a927f2d96c6df6e0702bd2871a7bb81c0b43a3465e8e0702e8e931778381c0c03a5c51d8e07031ce9b1074381c0d13a7c2c6a3061a8c046a4f91a93bc6a4e61a9b806a6e07036caa6e07035caa6e07034caa6e07033caa6e070330aa4e070324aa4e070318aa2e07030caa0e070304a9ee0702f8a9ce0702f0a9ae0702e8a98e0702dca96e0702d4a92e0702cca90e0702c8a8ce0702c0a8ae0702b8a86e0702b4a82e0702aca7ee0702a8a78e0702a4a74e0702a0a6ee0702a0a6ae07029ca64e070298a5ee070298a58e070298a52e070298a4ce070294a46e070294a40e070298a38e070298a32e070298a2ae070298a24e070298a1ce07029ca14e0702a0a0ae0703158aa9380b81c0c6632acdf8e07031d8ead37bb81c0c8642c0de4e070355aaca652d11d8e070369a6ba37138040000000000000000000000000000000000000000000000000001c6e0703789dce0703649ece0703589f8e070350a04e070344a10e070334a1ae070324a26e07030ca30e07031d8ebb5dae170b55aab9a3ae07030d86a5390b81c0c060280e4ce0702fd7e9e395381c0be5f270e5ee0702f97c9b399b81c09a29bb81c09929db81c09929fb81c0992a1b81c0992a3381c0992a5381c0992a6b81c09a2a8381c09a2a9b81c09b2ab381c09c2acb81c09d2adb81c09f2aeb81c0a12afb81c0a32b0b81c0a52b1b81c0a72b2381c0a92b3381c0ab2b3b81c0ae2b4b81c0b02b5381c0b32b5b81c0b62b5b81c0b92b6381c0bc2b6b81c0bf2b6b81c0c32b6b81c0c62b6b81c0ca2b6b81c0ce2b6b81c0d22b6b81c0d62b6b81c0db2b63886d8ec1b5bd86d4fd1b4c046d10573b81c0d33b34da6d0676381c0ca4b24d66b0778381c0c44b14d66b087ab81c0bf4b0cd66b097d381c0ba4af4ce671e8f44e270e8742600e0702d5eb91e8f43a1cff7fb81c0b15ad4763afe7f381c0ae4ac47238fe7f381c0aa4aac6a34e07029cea5198cb81c0a43a7c5e2ee070284e9730984562ae07027d28d2c9644e26e07027127f0f87b81c09a39ac2a14e07025ce46e070254a3ce07024ca38e070244a34e07023ca30e070234a2ce07022ca2ae070220a26e070214a22e070208a1ce070200a18e0701fca14e0701f8a0ee0701f4a0ae0701f0a06e0702b95c7b380b81c0ad569e8dfce0702b55a7937e381c0ac561e0df4e0703198cb95cacd66ac561dd9f0e0702f9527737b381c0c3539d8de8e0703214c763) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨112,128,384,416,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 27238 :=
  Segment.checked (readColumns 256 0xa14b9eee070328e81307ab81c0cb39ecc9e6e0703352c7c478b81c0cf4f1d4ddee0703414871376b81c0d2551b4dd6e0703515e69374b81c0d65a198dd0e070361728e4718d1cce0703697a61372381c0dd6117cd8e5c1669685a85916d95c5c056172b81c055274b81c054275b81c053277381c052278b81c052279b81c05227ab81c05227c381c05227d381c05227e381c05227fb81c053280b81c053281b81c054283381c055284381c056285381c057286b81c058287b81c059288b81c05b28a381c05c28b381c05e28c381c06028d381c06328e381c06628eb81c06928f381c06c28f381c06f28fb81c072290381c075290b81c078291381c07c292381c07f297492491a8d41e0ee07020d6691f8fc2a14e07021d26f0b85b81c08b39d4361ae07023ce7b3198c964b0e87381c0935a04d269289444220e0702616892b95c4e18e07027528d2e9745a0ce0702892931880b81c0a73a6461fae0702b4e9d177c381c0b33a8455e8e0702e8ea51278381c0c23a9c39d4e070334eab091aac146acff1ab3dc6acef1ab3a06aae31aab81c0de2aab81c0db2aa381c0d72aa381c0d42a9b81c0d12a9381c0ce2a8b81c0cc2a8381c0c92a7b81c0c72a7381c0c52a6b81c0c32a6381c0c12a5b81c0bf2a4b81c0bd2a4381c0bb2a3381c0ba2a2b81c0b82a1b81c0b72a0b81c0b629fb81c0b529eb81c0b429d381c0b329c381c0b329ab81c0b2299381c0b2298381c0b2296b81c0b2295381c0b2293b81c0b2292381c0b3290381c0b328eb81c0b328d381c0b428b381c0b5289b81c0b5287b81c0b6285b81c0b7283b81c0cd66ae4e06e0703399cbb37fb81c0d0682fcdf6e07034da6c537b381c0d3278b81c0d9275b81c0dc27138040000000000000000000000000000000000000000000000000001c8e0703789e4e07035c9f6e070350a04e070340a12e070334a1ee070320a2ae070308a34e07031188a8390381c0c160a84e4ae0702fd7e9d395381c0bd5ea68e5ce0702f17898399b81c0bc5e25ce6ee0702f1789739db81c09729fb81c0962a1b81c0972a3b81c0972a5381c0972a7381c0972a8b81c0982aa381c0992abb81c0992ad381c09a2aeb81c09b2afb81c09d2b1381c09f2b2381c0a12b2b81c0a32b3b81c0a62b4381c0a82b5381c0ab2b5b81c0ae2b6381c0b12b6b81c0b42b7381c0b72b7381c0ba2b7b81c0bd2b7b81c0c02b8381c0c42b8381c0c72b8381c0cb2b8381c0ce2b8381c0d22b7b81c0d72b7b81c0db2b73806dce71b6bc06d8f81b5bfc6d3051b4429d2e070344ecd0e77381c0c93b2445e4e070308ec3137ab81c0bd3afce673147cb81c0b84aece673157eb81c0b44ad4e2711780b81c0b14abce2711982381c0ad4aa5168b379bc6e0ee0702a96a11d85381c0a73a6c821ae070294e932487b81c0a23a24aa22e070280e753489381c09d389b81c09b289b81c099289b81c098289381c096289381c095288b81c093288381c091287b81c08f287381c08d286b81c089286381c084285381c0b158a04e10e0702c16080383b81c0b0581fce0ae0702bd5e974b9f9208e0702b1367d381381c0b34b9f0e02e0702e12a7b37fb81c0bb4a1ecdfce0702f9287a37e381c0c1499e8df6e07030d267b37cb81c0c5499ecdf0e07031d267c3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨112,128,384,416,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 26937 :=
  Segment.checked (readColumns 256 0x2972d7c381c0c83a54b5ece0703291a7c4a44b5e8e0703312e734a3cb9e4e0703393c6e4a2cbde0e070341486a4a1cbddce0703455288441996832f76381c0d35718d27f2e75381c0d559a29146059ecb5d0e0703616e5e49dcb5cee070369785b49ccb1c8e0703718259499cc18c572669545a85416d1485c051172b81c050274381c04f275b81c04e277381c04e278381c04d279381c04d27ab81c04d27bb81c04d27cb81c04e27db81c04e27eb81c04e280381c04f281381c050282381c051283381c052284381c053285b81c054286b81c056287b81c057288b81c059289b81c05b28ab81c05d28b381c06028bb81c06328c381c06628c381c06928cb81c06c28cb81c06f28cb81c07228cb81c07628c381c07928bb81c07d28b381c08128ab81c085289b81c089288381c08d286b81c091285381c09629c4be0ee07026ce812981b81c0a03a249600e070294e91227e381c0ab3a5c7df2e0702c8e9b1b7ab81c0b93a7c5de0e070304ea31275b81c0cc3a9c346a9081aa40c6aafc1aabd06aaed1aa39c6a8e31aa3806a6e07036caa6e070360aa4e070354aa2e070348aa2e070340aa0e070334a9ee07032ca9ce070324a9ae070318a98e070310a96e07030ca92e070304a90e0702fca8ce0702f4a8ae0702f0a86e0702eca84e0702e4a80e0702e0a7ae0702dca76e0702dca70e0702d8a6ce0702d8a66e0702d4a60e0702d4a5ae0702d4a54e0702d4a4ee0702d4a48e0702d8a42e0702d8a3ce0702d8a36e0702dca2ee0702dca28e0702e0a20e0702e4a18e0702e4a10e0703399cbb382381c0cf67af8e00e070349a4c337db81c0d66b345a2cb47b381c0d5278b81c0d9275b81c0dc27138040000000000000000000000000000000000000000000000000001c8e0703789e6e07035c9f8e07034ca06e070340a14e070334a20e070328a2ce070318a38e070304a42e0702e4a4ce0703158aa9395b81c0c26128ce60e070301809f39ab81c0bf5fa74e72e0702f97c9c39eb81c09b2a0b81c09a2a2b81c09a2a4b81c09a2a6b81c09a2a8381c09a2aa381c09b2abb81c09b2ad381c09c2aeb81c09d2afb81c09e2b1381c09f2b2381c0a12b3381c0a32b4381c0a52b4b81c0a82b5b81c0aa2b6381c0ad2b6b81c0b02b7381c0b32b7b81c0b62b8381c0b92b8b81c0bc2b8b81c0bf2b8b81c0c22b9381c0c62b9381c0c92b9381c0cd2b9381c0d12b9381c0d52b8b81c0d92b8b81c0de2b838c6e0ea1b7bcc6dcfb1b6c086d7081b4c35d2e070340ecf1177381c0c83b2c55e4e070308ec7187b381c0bc3b046df2e0702e0ebb1e7eb81c0b33ad4f67b2080381c0b04abcf2792281b81c0ac4a9cee772483381c0a94a7cee772884b81c0a64a5d0e873b9dcb216e07028d6893187381c0a1387b81c09e288b81c09c289381c09a289b81c098289b81c096289b81c095289381c093289381c092288b81c090288b81c08e288381c08b287b81c087287381c082286381c0af579f8e14e0702bd5e7d384b81c0ae571f0e0ee0702b55a944a1e920ce0702ad2e79382381c0b14a1e0e06e0702d92676380b81c0ba491d4e00e0702f1247537f381c0bf491d0dfae070305267437db81c0c3499d0df2e07031926743) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨112,128,416,448,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 26317 :=
  Segment.checked (readColumns 256 0x2a91f7bb81c0cc3aac79eae070334eab1c79b81c0cf3aac6de2e070344ea91a77b81c0d23a9c65dae070350ea51975b81c0d63a8c61d2e07035d28834a8459cee07036540794a7c51cae07036d52734a7449c6e070375626f4a6c3d706b2a643980682a543d8c662a3c4196632a2c49a4612a1451b06029f45dba5e29d46dc05d299c85c8e070170dcce07016c9d0e0701689d4e0701689d8e0701689dce0701689e0e0701689e4e0701689e8e0701689ece07016c9f0e0701709f4e0701709f8e0701749fce070178a00e070180a04e070184a08e07018ca0ce070190a0ee07019ca12e0701a4a12e0701b0a14e0701bca16e0701c8a16e0701d8a16e0701e4a16e0701f0a16e070200a16e07020ca14e07021ca12e070228a10e070238a0ee070248a0ae070258a06e070268a02e0702789fee07028c9fae07029c9f4e0702b09eee0702c89e8e0702e0a792b78b81c0be3a1c8ddce070318e8f1c74b81c0cf3a5454699101a6c2869d031a7be869ef11a83a46a0e31a8b81c0de2a8b81c0db2a8b81c0d72a8b81c0d32a8b81c0d02a8381c0cd2a8381c0cb2a7b81c0c82a7381c0c52a6b81c0c32a6b81c0c12a6381c0bf2a5381c0bc2a4b81c0ba2a4381c0b92a3381c0b72a2b81c0b52a1b81c0b42a1381c0b22a0381c0b129eb81c0b029db81c0af29cb81c0ae29b381c0ae299b81c0ad298b81c0ad297381c0ac295b81c0ac294381c0ac292b81c0ac290b81c0ac28f381c0ac28db81c0ac28bb81c0ac289b81c0ad287b81c0ad285b81c0c763ab8e0ee07032190af381b81c0c964ac8dfce07032d96b537cb81c0cd66ae4de6e070361b0d46a341a0c0576381c0db27138040000000000000000000000000000000000000000000000000001c6e0703789dee0703609eee0703549fce07034ca08e070344a16e070338a20e070330a2ce070320a36e070314a40e070300a4ae0702eca54e0702d4a5ce0702b4a66e0702a0a6ee070294a78e07028ca80e070284a88e070280a8ee07027ca96e07027ca9ce07027caa4e07027caaae07027cab0e070280ab6e070284abce070288ac0e070290ac4e070298ac8e07029cacce0702a4ad0e0702acad2e0702b8ad6e0702c0ad8e0702c8adae0702d4adce0702dcadee0702e8ae0e0702f4ae2e070300ae2e070310ae2e07031cae2e07032cae4e070338ae2e070348ae2e07035cae2e07036cae2e01b83a06def31b7bec6dd021b641c6d70c74381c0d23b4c41d8e070324ecf1378381c0c33b2c55e8e0702f4ec53c9e45df0e0702e12c13c9e465f8e0702d12bb3b9dc69fee0702c12b53b9dc7606e0702b12af1f83381c0a93aa48a14e070298ea12686b81c0a33a64ae1ee070280e8b3289381c09d389b81c09a28ab81c09828b381c09528b381c09328ab81c09128ab81c08f28a381c08d28a381c08b289b81c089289381c086288b81c083287b81c07f286b81c07c286381c07b285381c079284381c0ac561dce0ce0702ad5676382381c0aa551d0e04e0702a55272380381c0a9549c4dfce0702b9527037e381c0b8519b8df4e0702f9426d37c381c0c2509b4dece070319426c3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨112,128,448,480,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 28631 :=
  Segment.checked (readColumns 256 0xa3381c0c42a3381c0c72a2c4a24e070328e891289381c0cd3a1c4622f87c381c0d04a144622f87c381c0d24a0c72390a8540602f876381c0d569fbe5d0e070360e7af972b81c0da39d3e9c6e070370e70fa71381c0de39abec664fa1973f065500191c1840016aa616126c592951672445c4e070379a88e371b81c08b272381c089273b81c087275381c086276b81c085278381c084279b81c08427b381c08327cb81c08327e381c08327fb81c083281381c084282b81c084284b81c086286b81c088287b81c08a289381c08c28a381c08e28bb81c09028db81c09328f381c095291b81c097293b81c099296381c09c298381c09e29a42a14e070284e710c86381c0a339dc361ae070298e7d0f87b81c0a93a044220e0702b0e871188b81c0b03a2c4a24e0702cce8f1389be5f2e0702dd291148a3e9f4e0702f1295158abe9f4e07030129922913e1e4e07031929b22913e1d6e07033129f24923e5cce0703512a0fa1a93e06a4f31a9b9c6a6e070374aa6e07035caa6e07034caa6e07033caa6e07032caa6e07031caa6e07030caa6e070300aa4e0702f4aa4e0702e4aa2e0702d8aa2e0702ccaa0e0702c0a9ee0702b4a9ce0702a8a9ae0702a0a98e070294a96e07028ca92e070284a90e07027ca8ce070274a88e07026ca84e070264a80e070260a7ce07025ca76e070254a72e070250a6ce07024ca66e07024ca60e070248a5ae070244a54e070244a4ee070240a48e070240a40e07023ca3ae07023ca32e07023ca2ce07023ca24e07023ca1ce07023ca14e07023ca0ce070240a02e0702409fae0702e5729137c381c0b95ca48de4e0702e97493376381c0ce672ed7695471381b89726c2645b09b172b81c09d275381c0a0276b81c0a2278381c0a5279381c0a8279b81c0ab27ab81c0ae27b381c0b127bb81c0b427bb81c0b727bb81c0bb27b381c0bf27ab81c0c4279b81c0ca277b81c0d1273b81c0dd20000000000000000000000000000000000713805d4e07036c9e0e0703609eae0703549f4e0703417eac37fb81c0d168b2994c66330984a4682381c0c060280e10e0702f97c9c386381c0bd5ea68e22e0702f1789838ab81c0bb5da58e32e0702ed769538eb81c095290b81c094292b81c094294b81c094296b81c093298b81c09329ab81c09329c381c09429e381c09429fb81c0942a1b81c0952a3381c0962a4b81c0962a6381c0982a7381c09a2a8381c09b2a9381c09d2aa381c09f2ab381c0a12ac381c0a32ad381c0a52adb81c0a72aeb81c0aa2af381c0ac2b0381c0ae2b0b81c0b12b1381c0b42b1b81c0b72b2381c0ba2b2b81c0bd2b3381c0c02b3b81c0c42b3b81c0c82b3b81c0cc2b3b81c0d12b3b81c0d62b3b81c0dd2b3bac6cef11b34ae56f02b2bbdcee07034cec9229140602f078381c0cb5b1c86430080381c0c54b1486430080381c0bf4b0c8240e0702e8ec12090381c0b53af47e3ee0702c4eb91e8f381c0ad3ad381c0aa2ac381c0a62ab381c0a32aa381c0a02a8b81c09d2a7b81c09a2a6381c0972a5381c0952a3b81c0922a2381c0902a0b81c08e29f381c08b29db81c08929c381c08729ab81c085299381c082297381c080295381c07e293381c07d291381c07c28f381c07c28d381c07b28b381c07a289b81c07a287b81c079286381c079284b81c079283381c079281381c07927fb81c0792) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)

def b35 : Box := ⟨112,128,448,480,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b35c0 : Segment b35 0 256 28036 :=
  Segment.checked (readColumns 256 0xa846230e070314ea1188c381c0c83a7c5e2ee070328e9f178bbedf6e07033529d24923edeee07034129b269344a24ff77b81c0d25a63fdd6e070354e96ff74381c0d73a53f9cce070364e90fe72381c0db3a3c8a44fe71381c0dd4a2bf4686fa1a0be467cfa19dbf466f00199c116a932974257c8c2934458c88265a1059c821689fc5c4e070375ae7e371b81c07c272b81c07b273b81c07a274b81c079276381c079277381c079278b81c078279b81c07927b381c07927c381c07927db81c07a27eb81c07b27fb81c07b281381c07d282381c080283381c082283b81c085284b81c087285381c08a285b81c08c286381c08f286b81c091286b81c094287381c097287381c09a287381c09c287381c09f296c8a451c8e466331786b81c0a269948a451a8d45a2d1285b81c0a669b44210e0702a4e730e81b81c0ad39e431fee0702c4e7f32994964b0b7db81c0b55a0c9a4d0b7bb81c0b94a249e4f0a79b81c0be4a34a2510a77b81c0c44a4c29d6e070328e970873b81c0d33a6c1469d001a7bec6a0f21a83986a2e01a8b81c0da2a8b81c0d52a9381c0d12a9381c0ce2a9381c0ca2a9381c0c72a8b81c0c32a8b81c0c02a8b81c0bd2a8381c0ba2a8381c0b72a7b81c0b42a7381c0b12a7381c0af2a6b81c0ac2a5b81c0aa2a5381c0a82a4381c0a62a3b81c0a42a2b81c0a22a1b81c0a02a0b81c09f29fb81c09e29e381c09d29d381c09c29bb81c09b29a381c09a299381c099297b81c098296381c098294b81c097292b81c097291381c09728fb81c09728db81c09628bb81c09628a381c096288381c096286381c097283b81c097281b81c0bc5e260dfce0702f57a9937cb81c0bd5ea68de6e07033d9ebe5f2711d8e070341a0bf5fa791c4e06ca809a8bc5e28c9a8a51702a05cee0702ac9d4e0702b89d8e0702c49dce0702d09dee0702dc9e0e0702ec9e2e0702f89e2e0703089e0e0703189dce07032c9d6e070348800000000000000000000000000000000000001c4e0703789d6e0703689e2e0703609eee0703589f8e07034ca04e070340a0ce07032ca16e070318a20e07031d8ebb5dab922ae07031188a738cb81c0c160a88e3ae07030180a0391381c0bf5fa78e4ce070270a54e070270a5ce07026ca64e070268a6ce070268a74e070268a7ae070268a82e070268a88e070268a90e070268a96e07026ca9ce070270aa2e070274aa6e07027caace070280ab0e070288ab4e070290ab6e070298abae0702a0abee0702a8ac0e0702b0ac4e0702b8ac6e0702c0acae0702ccacce0702d8acee0702e0ad0e0702ecad2e0702f8ad4e070304ad4e070314ad6e070320ad6e070330ad6e070340ad6e070354ad6e07036cad6e31b5bc06d4f71b4be46d130983e1cee07034d2cf2f97be1dae0703292cd2391c0602f87c3c1e0e07030dacb43a1c8a450180b81c0be5b1c86430080381c0b94b1486430080381c0b44b048240e0702c0ebf1f8fb81c0ac3aec7a3ce0702a0eb71d8eb81c0a43ac47238e070284eace070278aa6e07026caa0e070260a9ae070254a94e070248a8ee07023ca86e070234a7ee070228a78e070220a70e070218a6ae07020ca62e070204a5ce0701f8a54e0701eca4ae0701e4a42e0701e0a3ae0701dca32e0701d8a2ce0701d4a26e0701d0a20e0701cca18e0701c8a12e0701c8a0ee0701c4a08e0701c4a02e0701c09fce0702a150703) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b35_ok : Covered b35 := finish b35c0 (by decide)

def b36 : Box := ⟨112,128,480,512,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b36c0 : Segment b36 0 256 28692 :=
  Segment.checked (readColumns 256 0x2a4e0702e4aa4e0702f0aa4e070300aa4e07030caa2e070318aa3188c381c0c93a846230e070334e9f178bb81c0d03a745e2efb7db81c0d44a6c5a2cfb7dbb5dae07035d698eb71b81c0db3a53ac692ec1a3b9868ae01a1b81c0de2a0381c0dd29f381c0dd29db81c0de29c384668e81983c0654f9191c0dc4e070378dc6e0703749c8e0703709cae07036c9cce0703689cee0703649cee07036166a1374381c0d75d270dd2e07036db6d86c3558898575381c096275b81c094276381c093277381c093278381c092279381c09427ab81c09627bb81c09827cb81c09a27db81c09c27eb81c09d27fb81c09f280b81c0a0281381c0a2282381c0a4282b81c0a5283381c0a7283b81c0a9284381c0ab293c562b108843a1d0c8640e06e0702b5e59198cc3e1f0683381c0b0598c2210e0702c8e690a853d5eae0702d526f0b85c160b00803d5eae0702e1a751d8ec3e1f088441209017e381c0bb79e405eee0702fce7f2f97c7e3f0079381c0c35a0c8240ff77381c0c84a248642ff75381c0ce4a348a44ff73381c0d54a43f8694fb1a5bd8698ec1a638069ae070368a9ae070354a9ce070344a9ce070334a9ce070328a9ee070318a9ee07030ca9ee0702fca9ce0702f0a9ce0702e4a9ce0702d8a9ae0702cca9ae0702c0a98e0702b4a96e0702a8a96e07029ca94e070290a92e070288a8ee07027ca8ce070274a8ae070268a86e070260a84e070258a80e070250a7ae07024ca76e070248a70e070240a6ce07023ca66e070238a60e070234a5ae070230a54e070230a4ee07022ca46e070228a40e070228a38e070224a32e070224a2ae070220a22e070220a1ae070220a10e070220a08e0702209fee0702d56a8937d381c0b55aa24de8e0702d56a8a376b81c0cb65ad96c8b471381ba8c26cacd668d26d23c5cee0702449d8e07024c9e0e0702549e8e07025c9ece0702649f2e07026c9f6e0702749fae07027c9fee070288a02e070290a04e070298a06e0702a4a06e0702b0a08e0702bca08e0702c8a08e0702d4a06e0702e4a04e0702f4a02e0703049fee0703149f8e07032c9f2e0703449e4e0703688000000000000000000000000001c4e0173b81c0db276381c0da278381c0d827ab81c0d627cb81c0d427eb81c0d1281381c0cc283381c0c6285381c0c964af57ab1487381c0c562aa8e26e07030d86a638bb81c0c261290e36e070288a3ee070280a46e07027ca4ee070278a56e070278a5ee070274a66e070274a6ce070270a74e070270a7ae070270a82e070274a88e070274a8ee070278a94e070280a98e070284a9ce07028caa0e070290aa4e070298aa8e0702a0aace0702a4ab0e0702acab4e0702b4ab6e0702bcabae0702c8abce0702d0abee0702d8ac2e0702e4ac4e0702f0ac6e0702fcac8e070308acae070314acae070324acce070334acee070344acee070358acee070374ad0eb1b43c46d12b95bbcaceee74381c0d33b3d168b2391c0602f078381c0ca6b348e470180b81c0c34b2c8a450180b81c0be4b248a44e0702e0ec72190b81c0b33b0c8240e0702bcec12090381c0ab3af381c0a72ae381c0a32ad381c09f2ac381c09c2ab381c0992aa381c0962a9381c0932a7b81c0902a6b81c08d2a5381c08a2a4381c0882a2b81c0852a1b81c0832a0381c08029f381c07e29db81c07c29c381c07929a381c077298381c076296b81c075294b81c074293381c073291381c07228fb81c07128db81c07028c381c06f28a381c06f288b81c06e287381c06e285381c06e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b36_ok : Covered b36 := finish b36c0 (by decide)

def b37 : Box := ⟨112,128,480,512,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b37c0 : Segment b37 0 256 28066 :=
  Segment.checked (readColumns 256 0x2b6e0702e8ab6e0702f4ab6e070300ab6e070310ab71d8eb81c0c73ad4763ae070328eb51d8ebf9fce0703352b31c8e3f9fce0703412b31c8e3f9fcef77b81c0d45ac3c5cee07035ceaf2391bc1c6e07036d2aaf01aa3b86a6e91a8b8c69ee01a7380698e01a4b8068ee11a2398682ed19f3d0674fb71381c0de39ac09c8e070370e5f0a72b81c0db572612491773381c0da59a4d1cee0703616c8f374b81c0d75ca34dd4e0703557a8b375b81c0d461224dd8e070355aaca652d16888576b81c087277381c087277b81c087278381c087279381c087279b81c08927ab81c08c27b381c08e27c381c09127cb81c09327d381c09627db81c09827e381c09a27eb81c09c27f381c09e27f381c0a027f381c0a227f381c0a527f381c0a727eb81c0a927e381c0ac27db81c0af27cb81c0b227bb81c0b527ab81c0b9279b81c0bd298c79e0e070304e711976b81c0c639e451d4e070330e810f73b81c0d33a1c2868d051a3bfc690f71a4bb0694e31a5b81c0dd2a6381c0d92a6381c0d52a6b81c0d12a6b81c0cd2a6b81c0ca2a6b81c0c62a6b81c0c32a6b81c0c02a6b81c0bd2a6b81c0ba2a6b81c0b72a6381c0b42a6381c0b12a5b81c0ae2a5381c0ab2a4b81c0a92a4381c0a62a3b81c0a42a3381c0a12a2381c09f2a1b81c09d2a0b81c09b29f381c09a29e381c09929d381c09829bb81c09629a381c095298b81c094297b81c094295b81c093294381c092292b81c092291381c09128f381c09028d381c09028b381c090289381c08f287381c08f285381c090282b81c0b85c240e00e0702e1709037db81c0b95ca44deae0703359ab95ca491dce0703359aba5d24d1c4e06da549acb65b2589ae98172b81c09a275381c09c277381c09f278b81c0a127a381c0a327b381c0a527c381c0a827d381c0aa27db81c0ac27e381c0af27eb81c0b227f381c0b527f381c0b827f381c0bb27eb81c0bf27e381c0c327d381c0c827c381c0cd279b81c0d4275b804000000000000000000000000000001c4e0703789d2e0703689dce0703609e4e07035c9eee0703549f8e070350a00e070348a0ae070340a14e070334a1ce070328a26e070314a2ee0702fca38e0702e0a40e0702c0a48e0702b0a50e0702a4a58e07029ca60e070294a68e070290a70e07028ca78e07028ca80e070288a86e070288a8ee070288a94e070288a9ae070290a9ee070294aa4e070298aa8e0702a0aace0702a4ab0e0702acab4e0702b0ab6e0702b8abae0702c0abee0702c8ac0e0702d0ac4e0702d8ac6e0702e0ac8e0702ecacae0702f4acce070300acee07030cad0e070318ad2e070328ad4e070334ad4e070344ad6e070358ad6e07036cad6e31b5bc06d6f61b5be06d73198bddcee0703492d530983d9dce0703252d3249240a04f97cbc5e2e070309ad146a3492490281381c0bc5b3d168b2391c0602e0702dd6cb2291381c0b23b248a44e0702b4ec72190b81c0a93b0c8240e070294ebf1f8fb81c0a13aeb81c09d2ad381c09a2ac381c0962ab381c0932a9b81c0902a8381c08d2a7381c08a2a5b81c0872a4381c0842a2b81c0822a1381c07f29fb81c07c29e381c07a29cb81c07729ab81c075299381c073297381c071295381c06f293381c06e291b81c06d28fb81c06b28e381c06a28cb81c06928ab81c068289381c068287b81c067286381c066284b81c0662) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b37_ok : Covered b37 := finish b37c0 (by decide)

def b38 : Box := ⟨112,128,448,480,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b38c0 : Segment b38 0 256 27563 :=
  Segment.checked (readColumns 256 0xacc7238e070314eb31c8e3f9fce0703212b31c8e3f9fce0703292b3037cb81c0cd3accbe5f1a8d415e6e07033d6b10577b81c0d23abc11d6e070350eaf0374b81c0d63ab4b2590273b81c0d94aacae570172b81c0db4a9c01c6e070374ea4fe1a8be869ef81a6be1508d2a5be564852a4be972802a3bf1807c2a23f98c792a0c05967629ec199e7429c431a273298c55a871271b81c0dd6c9c0dc8e0701bc9cce0701b89cee0701b89d2e0701b89d6e0701b89dae0701b89e0e0701b89e4e0701b89e8e0701bc9ece0701c09f0e0701c49f4e0701c89f8e0701cc9fce0701d4a00e0701e0a02e0701e8a04e0701f4a06e070200a08e07020ca0ae070218a0ae070224a0ae070230a0ae07023ca0ae070248a0ae070254a08e070260a06e07026ca04e07027ca02e0702889fee0702989fae0702a89f4e0702b89f0e0702c89eae0702dca6b2979381c0bc39ec85dee070308e831b76381c0c93a2c55d0e070344e910f1a5428699041a63f069af31a73a469ee21a7b81c0dd2a7b81c0d92a8381c0d52a8381c0d12a8381c0ce2a8381c0ca2a8381c0c72a8381c0c42a8381c0c12a7b81c0be2a7b81c0bb2a7381c0b82a7381c0b62a6b81c0b32a5b81c0b12a5381c0af2a4b81c0ad2a3b81c0ab2a3381c0a92a2381c0a72a1381c0a62a0381c0a529eb81c0a429db81c0a329c381c0a229b381c0a1299b81c0a0298381c09f296b81c09f295381c09e293b81c09e292381c09e290381c09e28eb81c09d28cb81c09d28ab81c09d288b81c09d286b81c09e284b81c0bf5fa78e08e070301809f37fb81c0c060280df4e07030582a237a381c0d168b0984a4476b81c0d96cb49a4c46229d5c4e06ab0180b55aaa919cad167ac05aab4171381c0b8272b81c0bc273b81c0bf274b81c0c2274b81c0c6274b81c0ca274381c0ce272381c0d520000000000000000000000000000000000000000071b81c0de276381c0d9279b81c0d727cb81c0d527fb81c0d3282381c0d1284b81c0ce287381c0cb289b81c0c828c381c0c428eb81c0be291381c0b7293381c0af295381c0a9297b81c0a6299b81c0a429bb81c0a229db81c0a129fb81c0a02a1b81c0a02a3381c0a02a5381c0a02a6b81c0a02a8381c0a02a9b81c0a12ab381c0a22acb81c0a42adb81c0a52aeb81c0a72afb81c0a92b0b81c0aa2b1381c0ac2b2381c0ae2b2b81c0b02b3b81c0b32b4381c0b52b4b81c0b72b5381c0ba2b5b81c0bd2b6381c0c02b6b81c0c32b7381c0c62b7381c0c92b7b81c0cd2b7b81c0d12b7b81c0d52b7b81c0da2b7b806deea1b73d46dcfc1b6c006d90273b81c0d23b54da6d0376381c0c94b4cda6d0378b81c0c24b3cd66b037c381c0bc4b3512892391c4a250984c0602e0702ddec92291446230180b81c0b25b1486430080381c0ae4b0482410080381c0aa4af47e3ee070298eb91e8f381c0a23ad4763ae07027ceaf1b8db81c09c3aa46a34e070264ea1188c381c0953a6b81c0922a4b81c0902a2381c08d29fb81c08a29cb81c08829a381c085297b81c082296381c080294381c07d293381c07a291381c07728f381c07528db81c07328c381c07228ab81c070289381c06f287b81c06e286b81c06c285381c06b284381c06a282b81c0a5529a4e04e0702954a69380381c0a4521a0dfae07029148683) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b38_ok : Covered b38 := finish b38c0 (by decide)

def b39 : Box := ⟨112,128,480,512,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b39c0 : Segment b39 0 256 28046 :=
  Segment.checked (readColumns 256 0x2c6e0702ecac72190b81c0be3b1c8642e070304ec72190b81c0c43b248a450180b81c0c74b1c86430080381c0ca4b1c86430080381c0cd4b1c864300803e1f0f47a3c1e0e070341ec4f775b81c0d43b0bd9cce07035cec32b95bd5c6e07036d2c12a953d0abef11af3ac6bae61adb886b4e01ac3806ace01aa3886a4e551a5ca9eeb56a38a9af159224a94f771b81c0dd5aa1528cfd72b81c0dc5ba0d2850373381c0da5ca0527d0a74381c0d85d1fd2731274b81c0d75e1f52631c75381c0d55f1f11d8e07034d847c376b81c0d46a3399cc763ab95c7b677b81c0d46a31d8eae571ed5e0e0701e89e2e0701ec9e6e0701ec9e8e0701f09eae0701f49ece0701fc9eee0702089f0e0702149f2e0702209f4e07022c9f6e0702389f6e0702449f8e07024c9fae0702589fae0702649fae07026c9fae0702789fae0702809f8e07028c9f8e0702989f6e0702a09f4e0702ac9f2e0702bc9eee0702c89ece0702d89e8e0702e89e2e0702fc9dee0703109d8e070328a672374381c0d239dc6067f101a1424689021a2be468cf01a439c692e11a5381c0dd2a5381c0d92a5b81c0d52a6381c0d12a6381c0ce2a6381c0ca2a6381c0c72a6381c0c42a6381c0c12a6381c0be2a6381c0bb2a5b81c0b82a5b81c0b52a5381c0b22a4b81c0b02a4381c0ad2a3b81c0ab2a3381c0a82a2b81c0a62a1b81c0a42a1381c0a229fb81c0a129eb81c0a029db81c09e29c381c09d29b381c09c299b81c09b298381c09b296b81c09a295381c099293b81c098291b81c098290381c09728e381c09728c381c09728a381c096288381c096285b81c096283381c0bc5e25ce02e0702f1789737e381c0bd5ea64dece07033d9ebd5ea691dce070361b0cf67af97c9c571b81b09e2692e572a0269a885c0a4173b81c0a7275b81c0a9277381c0ac278381c0ae279381c0b127a381c0b327ab81c0b627b381c0b827bb81c0bb27bb81c0be27bb81c0c227b381c0c627a381c0cb278b81c0d1276381c0d92000000000000000000000000000000000071b81c0de275b81c0d9278381c0d727ab81c0d527d381c0d427fb81c0d3282381c0d2284b81c0d1287381c0cf289381c0cd28bb81c0ca28e381c0c7290381c0c4292b81c0bf294b81c0bb297381c0b6299381c0b229b381c0ae29d381c0ac29f381c0aa2a0b81c0a92a2b81c0a82a4b81c0a82a6381c0a72a7b81c0a72a9381c0a82aab81c0aa2abb81c0ab2acb81c0ac2adb81c0ae2aeb81c0af2afb81c0b12b0b81c0b32b1381c0b42b2381c0b62b2b81c0b82b3381c0ba2b4381c0bd2b4b81c0bf2b5381c0c22b5b81c0c52b6381c0c82b6381c0cb2b6b81c0ce2b7381c0d22b7381c0d62b7381c0da2b7b806deea1b7bd46defb1b73fc6dd0173b81c0d23b6cde6f0176b81c0c94b64da6d0179b81c0c14b54d269198cc32190582c0a04ff7db81c0bb8b4d1a8d249240a04e0702d56d146a3492490281381c0b05b348e470180b81c0ac4b248a44e07029cec72190b81c0a33b0c8240e07027cebf1f8fb81c09b3ae47a3ce070260eb31c8e381c0943abb81c0912aa381c08d2a8381c08a2a6b81c0872a4b81c0842a3381c0812a1381c07e29f381c07c29db81c07929bb81c07629a381c073298b81c070296b81c06e294b81c06c292b81c06a291381c06928fb81c06728e381c06528cb81c06428b381c063289b81c062288381c061286b81c060285381c05f284381c05e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b39_ok : Covered b39 := finish b39c0 (by decide)

def b40 : Box := ⟨112,128,448,480,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b40c0 : Segment b40 0 256 27479 :=
  Segment.checked (readColumns 256 0x2c3209040200e0703152c52190c0200e07031d2c50a7eb81c0ca3b14da6d0b7bb81c0cc4b142de4e07033cec50a77b81c0d13b1421d8e07034cec30775381c0d63b0419d0e070360ec13299411cae0703692bf0271b81c0dc3af3fd32892aebe94a7f2ae3e15a7a2adbdd68752acbdd74722abbdd7e6f2ab3e18a6c2aa3e5946a2a8bed9c682a7bf9a2672a640da6662a4421c4e070379ac654a2439c6e070371b66449fc55cae07018ce731e73381c063374381c063275381c063276381c063277381c064278381c064279381c06527a381c06627b381c06727bb81c06827cb81c06927db81c06b27eb81c06d27f381c070280381c073280b81c076280b81c079281381c07c281b81c080281b81c083281b81c086281b81c08a281b81c08d281b81c090281381c094280b81c097280b81c09b27fb81c09f27f381c0a227e381c0a627db81c0ab27cb81c0af27b381c0b427a381c0ba278b81c0c0277381c0c729cc9dd2e070340e811c1a245468d0e1a441c692ff1a53d4696ed1a639c69ae11a6b81c0dd2a7381c0d92a7381c0d52a7b81c0d22a7b81c0cf2a7b81c0cb2a7b81c0c82a7b81c0c52a7381c0c22a7381c0bf2a6b81c0bd2a6b81c0ba2a5b81c0b82a5381c0b62a4b81c0b42a4381c0b22a3381c0b02a2b81c0ae2a1b81c0ad2a0b81c0ab29f381c0aa29e381c0a929d381c0a829bb81c0a729a381c0a7299381c0a6297b81c0a5296381c0a5294381c0a5292b81c0a4291381c0a428f381c0a428db81c0a428bb81c0a3289b81c0a3287b81c0a4285381c0c361a94e0ce07030d86a6380381c0c4622a0df6e0703158aaa37ab81c0d46a31d8ead477381c0d86a2c8dc4e066b0984b73000006db5440000000000000000000000000000000000000000000001c6e0703789dce0703609eae0703549f6e07034ca02e070348a0ee070340a18e07033ca24e070334a2ee07032ca38e070320a42e070314a4ce070304a54e0702f4a5ee0702e4a66e0702d0a70e0702c0a78e0702b0a80e0702a8a88e0702a0a90e070298a96e070298a9ee070294aa4e070294aaae070294ab0e070294ab6e07029cabce0702a0ac0e0702a8ac4e0702acac8e0702b4acae0702bcacee0702c4ad2e0702c8ad4e0702d4ad8e0702dcadae0702e4adce0702f0adee0702f8ae0e070304ae2e070310ae4e07031cae4e070328ae6e070338ae6e070344ae6e070354ae6e070368ae6e01b9b986e4f11b93e86e3011b84146df0a74381c0d13b6c35dae070320ed90f78b81c0c13b54f67b107ab81c0bb4b44f279117d381c0b64b34f279127fb81c0b14b24ee771282381c0ad4b153a9d3a9d49a4d1c8e44a16e0702a1ebf1f8fc3e1eff7fb81c0a45aec7a3cff7fb81c0a14ad4763ae070274eaf399cc6e36e0702692a7369b46632e07025d29f3399c5e2ee07024d295158ab81c0903a1c4622e070234e66e07022ca54e070220a4ce070214a48e070208a44e070200a42e0701f4a3ee0701e4a3ce0701d8a38e0701cca32e0701c0a2ee0701b8a2ae0701b4a24e0701aca20e0701a4a1ce07019ca16e070198a12e070190a0ee0702894463382381c0a150988e04e0702854261380381c0a050180dfae070281405f3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b40_ok : Covered b40 := finish b40c0 (by decide)

def b41 : Box := ⟨112,128,480,512,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b41c0 : Segment b41 0 256 28141 :=
  Segment.checked (readColumns 256 0x2d52592b81c0bc3b5c964ae0702fced72592b81c0c23b649a4d0381b81c0c54b649a4d0381b81c0c84b649a4d0381b81c0cb4b64ce67178bbedeae0703396d8fd77381c0d13b5bedd4e070350ed6fa73381c0d73b53e1c6e07036ced4f71b4bcc6d0ed1b3ba06cce41b2b886c6e151220ac4e155a04ac0e2591f0abce55b9e4ab8e95d1dcab4ef71381c0de5d9d52aef471b81c0dd5e1cd2a8fa72b81c0db5e1c92a30073b81c0d95e9c529d0674b81c0d75f1c12950c75b81c0d55f9c128d1276381c0d3611bd2811977381c0d86c351a8d0641bda732277b81c0d26931188a8541bd9e2e070349a4c4622a1506f579b81c06f27a381c07027ab81c07127bb81c07227c381c07427d381c07627db81c07927e381c07c27e381c08027eb81c08327f381c08627f381c08a27f381c08d27fb81c09027fb81c09327fb81c09627fb81c09927fb81c09c27f381c09f27f381c0a227eb81c0a527e381c0a827db81c0ab27cb81c0af27c381c0b327b381c0b8279b81c0bc278b81c0c2276b81c0c8274b81c0d120994886731719e43c67f071a0bf8686f51a2bb468ce71a3b84690e070374a92e070364a94e070358a96e070348a96e07033ca96e07032ca98e070320a98e070314a96e070308a96e0702fca96e0702f0a94e0702e4a94e0702dca92e0702d0a90e0702c4a8ee0702bca8ce0702b4a88e0702aca84e0702a4a80e07029ca7ce070298a78e070294a72e070290a6ee07028ca68e070288a62e070284a5ce070280a56e070280a50e07027ca4ae070278a42e070278a3ae070274a34e070274a2ce070270a22e070274a1ae0702fd7e9d384381c0bf5fa74e06e070301809f37eb81c0c060280dece070345a2c160a891dee070349a4c361a951c6e069af57aa73662a859aac16b2c05c4e0702cc9cee0702d49d2e0702e09d8e0702e89dae0702f49dce0702fc9dee0703089dee0703189dce0703289d8e07033c9d2e070354800000000000000000000000000000000000001c6e0703789d8e0703609e4e0703589eee0703509f8e070348a04e070344a0ee070340a18e07033ca22e07033ca2ce070338a36e070330a40e070328a4ae070320a54e070314a5ce070308a66e0702fca6ee0702eca76e0702dca7ee0702d0a86e0702c4a8ee0702bca94e0702b8a9ce0702b4aa2e0702b0aaae0702b0ab0e0702b4ab4e0702b8ab8e0702bcabce0702c4ac0e0702c8ac4e0702d0ac8e0702d4acce0702dcacee0702e4ad2e0702e8ad4e0702f0ad6e0702fcad8e070304adae07030cadce070318adee070324ae0e070330ae2e07033cae2e07034cae4e070358ae4e07036cae4e01b939c6e4f11b93e86e5001b94106e30874381c0d13b842ddae070320edd0d78b81c0c03b6cf67b0d7b381c0ba4b5cf2790d7e381c0b44b54ee770d81b81c0af4b451a8d249244e270281381c0aa6b3512892391c4a250180b81c0a66b248a450180b81c0a14b148642e070274ec12090381c0993aec7a3ce070258eb51d8eb81c0923abc6e36e070238ea7198cb81c08b3a7c5e2ee070220e95158ab81c0853a2381c08129f381c07e29cb81c07b29ab81c078298b81c075297b81c072296381c06f294b81c06c293381c069291b81c067290381c06528f381c06328db81c06128c381c06028b381c05e289b81c05c288b81c05b287381c05a286381c059284b81c09c4e15ce0ce07027138573) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b41_ok : Covered b41 := finish b41c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨112,128,256,512,32768,81920⟩ := (cutB 384 (cutB 320 (cutF 57344 (cutB 288 (cutF 45056 b0_ok b1_ok) (cutF 45056 b2_ok b3_ok)) (cutF 69632 (cutB 288 (cutA 120 b4_ok b5_ok) b6_ok) (cutB 288 (cutA 120 (cutF 75776 b7_ok b8_ok) (cutF 75776 b9_ok b10_ok)) (cutA 120 b11_ok b12_ok)))) (cutF 57344 (cutB 352 (cutF 45056 b13_ok b14_ok) (cutF 45056 b15_ok b16_ok)) (cutF 69632 (cutB 352 b17_ok (cutA 120 b18_ok b19_ok)) (cutB 352 (cutA 120 b20_ok b21_ok) (cutA 120 b22_ok b23_ok))))) (cutB 448 (cutF 57344 (cutF 45056 (cutB 416 b24_ok b25_ok) (cutB 416 b26_ok b27_ok)) (cutF 69632 (cutB 416 (cutF 63488 b28_ok b29_ok) b30_ok) (cutB 416 (cutF 75776 b31_ok b32_ok) b33_ok))) (cutF 57344 (cutB 480 (cutF 45056 b34_ok b35_ok) (cutF 45056 b36_ok b37_ok)) (cutF 69632 (cutB 480 b38_ok b39_ok) (cutB 480 b40_ok b41_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
