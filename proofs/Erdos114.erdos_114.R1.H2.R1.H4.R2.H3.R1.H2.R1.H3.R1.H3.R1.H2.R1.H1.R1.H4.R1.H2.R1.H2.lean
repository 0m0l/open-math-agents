import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
def b0 : Box := ⟨208,224,192,224,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 27014 :=
  Segment.checked (readColumns 256 0x22ce070238a2ce070228a2ce070218a2ce070208a2ae0701f8a28e0701eca26e0701dca24e0701d0a22e0701c4a1ee0701b8a1ae0701b0a16e0701a4a12e07019ca0ce070194a06e0702854262380381c0a050180dfae070281405f37c381c0c06027d3e5d479b81c0bf5fa793c5c476b81c0d0682fd7e9d4e9695cae070375ac5936aa5d2e5826b15c5c8e07015c9d6e0701589e0e0701589eae0701589f2e0701589fae070158a02e070158a0ae070158a10e070158a18e07015ca1ee070160a24e070160a2ce070164a32e070168a38e07016ca3ee070170a44e070178a48e07017ca4ee070184a52e07018ca56e070194a5ae07019ca5ee0701a4a62e0701aca66e0701b8a68e0701c4a6ae0701d0a6ce0701dca70e0701e8a72e0701f4a74e070204a76e070214a78e070220a7ae070230a7ce070240a7ee070254a80e070264a831088381c09d3a144622e070288e851188b81c0a63a144622e0702ace831088381c0b03a044220e0702d4e7f0f87c0e06f77bb81c0ba59ebf9f0e0702fce770178381c0c539d47a3d0375b81c0ca49c47e3f0673b81c0d149bc21c6e070364e6b0719a41066301197bf0658f41953a464ee3192b80644e018fb81c0de28eb81c0dd28d381c0dd28bb81c0dd28a381c0dd288381c0de286b80610e1181b945f6eb100000000000000000000000072b81c0d4275381c0d2277b81c0d227a381c0d227cb81c0d327f381c0d52813c5e2e07035ce0af2793a5d2e07036d20ee2184b94616e070374a1ae070360a1ee070350a22e070340a26e070334a28e070324a2ce070318a2ee07030ca30e0702fca32e0702f0a34e0702e4a36e0702d8a38e0702cca3ae0702c0a3ae0702b4a3ce0702a8a3ce07029ca3ce070290a3ce070284a3ce07027ca3ce070270a3ce070264a3ce07025ca3ae070250a38e070248a36e070240a34e070238a32e070230a2ee07022ca2ce070224a28e07021ca24e070218a22e070210a1ee07020ca1ae070208a16e070204a10e0701fca0ce0701f8a06e0701f4a02e0701f09fce0701ec9f6e0701ec9eee0701e89e8e0701e49e0e0701e09d8e0701e09cee0701e09c0771679dc592771639dc5d0e07037192a1509e11e4e07035996a2511e11f2e070351a8c763ab55a79580381c0c763ab55a79482b81c0c763ab55a7a485b81c0ad569e8e1ee0702b95c7b38a381c0ae571f0e30e0702bd5e7d38e381c0b0581fce40e0702c16080391b81c0b158a08e4ee070210a54e070218a5ae070220a60e070228a66e070234a6ce07023ca70e070248a76e070250a7ae070258a80e070264a84e07026ca88e070278a8ce070280a90e070290a92e07029ca94e0702a8a94e0702b8a96e0702c4a98e0702d0a98e0702dca98e0702e8a98e0702f4a98e070300a96e07030ca96e070318a94e070324a92e070330a90e07033ca8ce07034ca88e070358a84e070368a80e070378a7ae319d3b466cf8198c046570b10071381c0de272381c0dc273381c0da273b81c0d9274381c0d8274b81c0d7275381c0d6275b81c0d5276381c0d4276381c0d3276b81c0d2277381c0d1277b81c0d1278381c0d0278b81c0cf279b81c0ce27ab81c0cd27bb81c0cb27d381c0c927eb81c0c6280b81c0c2282b81c0bf285381c0ba287b81c0b628a381c0b228db81c0b0291381c0ae293b81c0ac296b81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨208,224,224,256,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27226 :=
  Segment.checked (readColumns 256 0x202e0702e4a06e0702d0a08e0702b8a0ae070284a0ce070250a0ee070230a0ee070218a0ee070208a0ee0701f4a0ce0701e8a0ae0702ad5676382381c0aa551cce06e0702a15070380b81c0a7539b4dfee0702994c6b37e381c0a4521a0df2e07028d466637b381c0c160a894464478b81c0c160a894463476381c0d96cb45a2c160a854261672381c0de6a180da6994c9789aa5d171b81c05c274b81c05c277381c05b279381c05a27bb81c05a27d381c05a27f381c05a281381c05a282b81c05a284b81c05a286381c05b287b81c05b289b81c05c28b381c05d28cb81c05e28e381c05f28fb81c060291381c061292381c062293b81c064295381c065296381c067297b81c069298b81c06b299b81c06d29ab81c07029bb81c07229cb81c07529d381c07829e381c07b29eb81c07f29f381c0822a0381c0862a0b81c0892a1381c08d2a2381c0912a2b81c0962a344e26e070268e8f1389b81c09e3a445228e07028ce93148a381c0a83a4c5228e0702b0e91148a381c0b23a3c4e26f97cb81c0b74a3c4e26f97cb81c0bc4a34e6732c9644e2706833fdfefc7e3e5f2f57abc9e4ec76381c0c2ca2c8240fc76b81c0c94a248642fe74381c0d04a1c01c6e070364e85001a0bf867ef919f3c0678e319d381c0de29c381c0da29bb81c0d829ab81c0d6299b81c0d4298b81c0d2297b81c0d1296b81c0cf295b81c0ce294b81c0ce293b81c0cd292b81c0cd291b81c0cc290381c0cc28f381c0cd28db81c0cd28cb81c0ce28b381c0cf289b81c0d0288381c0d2286b81c0d4284381c0d6282381c0d927f381c0dd27bb8840000000000000000001c0dd1703784001d6e0703749e4e0703649eee0703589f4e07034c9fae070340a00e070334a06e070328a0ae07031ca0ee070310a12e070304a16e0702f8a1ae0702eca1ce0702e0a1ee0702d4a22e0702c8a24e0702bca26e0702b0a26e0702a4a28e07029ca28e070290a2ae070284a2ae070278a2ae070270a28e070264a28e07025ca26e070254a24e07024ca22e070244a20e07023ca1ee070234a1ae070230a18e070228a14e070224a12e07021ca0ee070218a0ae070210a06e07020ca00e0702089fce0702009f6e0701fc9f2e0701f89ece0701f49e4e0701f09dee0701ec9d6e0701e89cce0701e49c0791679e0592771641d85d0e07037194a0501d91e6e07035998a1509d91f4e0703198cab559d9202e0703198cab559d920ee0703198cab559d9218e0702b15877388b81c0ac561dce2ce0702b1587838d381c0ad569e4e3ce0702b55a7a391381c0ae571f0e4ce0701f4a54e0701fca5ae070204a62e07020ca68e070210a6ee07021ca74e070224a7ae07022ca7ee070234a84e07023ca88e070248a8ee070250a92e070258a96e070264a9ae070270a9ce07027ca9ee070288aa0e070294aa2e0702a0aa4e0702acaa6e0702b8aa6e0702c4aa8e0702d0aa8e0702dcaa8e0702ecaa8e0702f8aa8e070304aa6e070310aa6e07031caa4e070328aa2e070334aa0e070344a9ce070350a9ae070360a96e070370a92e11a3bb068af51a13f067d0319cc29c4e070374e671372381c0da373381c0d7273b81c0d6274b81c0d5275381c0d5275b81c0d4276381c0d4276381c0d4276b81c0d4277381c0d3277b81c0d2277b81c0d1278381c0d0278381c0d0278b81c0cf278b81c0ce279381c0ce279381c0cd279b81c0cd279b81c0cc27a381c0cc27ab81c0cb27b381c0cb27c381c0ca27db81c0c827eb81c0c6280381c0c4282381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨208,224,192,224,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27874 :=
  Segment.checked (readColumns 256 0x234e0701fca34e0701eca32e0701e0a32e0701d0a30e0701c4a2ee0701b8a2ce0701aca2ae0701a0a28e070194a24e07018ca20e070180a1ce070178a18e070170a12e0702753a5a383381c09c4e160e06e07026d365637fb81c0bd5ea69345447d381c0bd5ea69345347ab81c0cf67af57a994c9495dee07035daece672f178984c1419cce070375a6914893d1a490481389aa4e171381c04d274b81c04d277b81c04c279b81c04c27c381c04c27e381c04c280381c04c281b81c04d283b81c04d285b81c04d287381c04e288b81c04f28ab81c05028c381c05128db81c05228f381c053290b81c055291b81c056293381c058294381c05a295381c05c296381c05e297381c060298381c062298b81c065299b81c06829a381c06b29ab81c06e29b381c07129bb81c07529c381c07829cb81c07c29d381c08029db81c08429e381c08829ec3a1ce070230e7b0e87381c09139ec3a1ce070254e7b0e87381c09a39ec3a1ce07027ce790e87381c0a439dc361ae0702a4e730c863d9ece0702b92712b95c7a3d047eb81c0b359b482410a7b381c0b949ac41e4e0702fce691377381c0c5399c4dd4e070334e671072b81c0d6399c306650619840865cfd196bdc656f2194bb464ceb1923a4642e818f3a0636e818c3a062ae91883ac618ee182bd0400000000000000000000000001c0d4173b81c0d1275b81c0d1278381c0d127ab81c0d227d381c0d427f3bddee070358e00f0783a1d0e070369204e318239860ae070378a0ee070360a12e070350a16e070344a18e070334a1ce070328a1ee070318a22e07030ca24e070300a26e0702f4a28e0702e8a2ae0702dca2ce0702d0a2ce0702c0a2ee0702b4a30e0702aca30e0702a0a30e070294a30e070288a30e07027ca30e070270a30e070268a30e07025ca2ee070254a2ee070248a2ce070240a28e070238a26e070234a24e07022ca20e070224a1ee070220a1ae070218a16e070214a14e07020ca10e070208a0ce070204a06e070200a02e0701fc9fee0701f89f8e0701f49f2e0701f09ece0701ec9e6e0701ec9dee0701e89d8e0701e89cee0701e49c4e0701e49b2791671e458e7a1619e85d6e07036d827b37b381c0d561a81407c47f381c0cf63289447d482b81c0c8642bd5e974b9f9616e07032190b058261307f588381c0c8642c1608048ab81c0b158a04e34e0702c5628238fb81c0b25920ce46e0702c96484393b81c0b359a14e56e0702d16887397381c0b45a220e64e07022ca6ae070234a70e07023ca76e070244a7ce07024ca82e070258a86e070260a8ce070268a90e070270a96e070278a9ae070284a9ee07028caa2e07029caa4e0702a8aa6e0702b4aa8e0702c0aaae0702ccaace0702d8aace0702e4aace0702f0aace0702fcaace070308aace070314aace070320aaae07032caa8e070338aa6e070348aa4e070354aa2e070364a9ee070370a9ce11a6398692ed1a3bd0688fb1a04046790819a4545c6e0703709cee070375bad9374b81c0d7275b81c0d5276b81c0da6d35daed56ab4d5dce0703489e0e0703409e2e0703389e6e0703349e8e07032c9eae0703289ece0703209f0ec76381c0c737cb81c0c527db81c0c427eb81c0c227fb81c0c1280b81c0c0282381c0be283b81c0bc285381c0b9287381c0b5289b81c0b228cb81c0ae290381c0ab295381c0a9299381c0a829bb81c0a729e381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨208,224,192,224,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26745 :=
  Segment.checked (readColumns 256 0x8c381c07d28c381c07928c381c07528c381c07128bb81c06d28bb81c06a28b381c06728ab81c0a251190e26e0702854261389381c0a05017ce20e0702793c5c387381c09d4e968e18e0702713857384b81c09b4d954e0ce0702693453381b81c0bd5ea65325247fb81c0bc5e261305047db81c0bc5e261304f47b381c0ce672f178974b9355dee070355a08e471311cce070375a08e4712d19e4a1699245c048174381c048276b81c048279381c04727b381c04727d381c04727f381c048281381c048282b81c048284b81c049286381c049288381c04a289b81c04b28b381c04c28cb81c04d28e381c04f28fb81c050290b81c052292381c053293381c055294381c057295381c059295b81c05c296b81c05e297381c061298381c064298381c067298b81c06a299381c06d299b81c071299b81c07529a381c07829ab81c07c29ab81c08129b381c08529bc2e16e070224e6f0b85b81c08e39b42e16e070248e6d0b85b81c09739a42a14e070270e650984b81c0a139744608e070298e4f2190c6dfae0702b11f2e0702c49eae0702dc9e4e0702f49dce0703109d6e0703309cce070358a471e193c4c64d0f19242c6450619040463cfd18e3e8632f918abe0622f9186bec40000000000000000000000000000001bcd5172381c0d2274b81c0d1276b81c0d1278b81c0d227b381c0d427d3b5dae070358df8ee7739dcee0703691fce417f39c600f078380a02e070364a06e070354a0ae070344a0ce070338a10e07032ca12e07031ca14e070310a18e070304a1ae0702f8a1ce0702eca1ee0702e0a20e0702d4a20e0702c8a22e0702bca22e0702b0a24e0702a4a24e07029ca24e070290a24e070284a24e07027ca24e070270a24e070268a22e07025ca22e070254a20e07024ca1ee070244a1ae07023ca18e070238a16e070230a12e07022ca10e070224a0ce070220a08e07021ca04e070214a00e0702109fce07020c9f8e0702089f2e0702049eee0702049e8e0702009e2e0701fc9dce0701fc9d4e0701f89cee0701f89c4e0701f89b87e1691f85907e1609fc57a7f175b81c0da5ca00deee0703556e8237fb81c0d05c20ce0ce07032d78a05021121ae07032994bf5facd669d4ea19a24e07032994b45a2793c8758c381c0b45a2793c9349a21638e0702d56a89390b81c0b55aa28e4ae0702d96c8b395381c0b65b230e5ae0702dd6e8d398b81c0b85c23ce6ae0702e1709039c381c09329e381c09529fb81c0972a1381c0992a2b81c09b2a3b81c09d2a5381c09f2a6b81c0a12a7b81c0a32a8b81c0a52a9b81c0a72aab81c0aa2abb81c0ad2ac381c0b02acb81c0b32ad381c0b62ad381c0b82adb81c0bb2adb81c0be2adb81c0c12adb81c0c42adb81c0c72adb81c0ca2ad381c0cd2ad381c0d02acb81c0d42ac381c0d72abb81c0db2aab806a6e41a93a869ef01a6bdc694fd1a3c106870a19e4585c6e0703709cee070371b8d8375381c0db6db54dd8e0703509dce0703489e0e0703409e4e0703389e6e0703349eae07032c9ece0703249f0e07031c9f2e0703189f6ed76b81c0c437e381c0c227f381c0c1280381c0bf281381c0be282381c0bc283b81c0bb284b81c0b9286381c0b7288381c0b428a381c0b128c381c0af28f381c0ac293b81c0ab298381c0aa29c381c0a929f381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨208,224,224,256,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 28260 :=
  Segment.checked (readColumns 256 0x83b81c0ae284381c0a3284b81c0b65b22ce14e0702c96484385381c0af579f8e14e0702b55a7a385381c0ab559d8e14e0702a55272385381c0a8541bce12e0702994c6c384381c0a5529a4e0ee07028d4666382b81c0a251190e06e0702854261380b81c0a05017cdfce070301809f4f9751f6e0702fd7e9e4f16d1f0e0702fd7e9d4e9691e6e07033d9ebe5f2713858577381c0d66824d2656472b81c0dd68a4d26554681505a8531701485d0e0701449dae0701449e2e0701409eae0701409f2e0701409fae070140a02e070140a08e070140a10e070140a16e070144a1ce070148a24e070148a2ae07014ca30e070150a36e070154a3ce070158a42e070160a46e070164a4ce07016ca52e070170a56e070178a5ce070180a60e070188a64e070190a68e07019ca6ce0701a8a6ee0701b0a72e0701bca74e0701cca76e0701d8a7ae0701e8a7ce0701f4a7ee070204a80e070214a84e070228a871188b81c08e3a244a24e070248e891289381c0973a244a24e070270e891289381c0a13a244a24e070298e871188be1f0e0702ad2872a9544622f87c381c0b15a14a6531188c1208f87c381c0b66a148a45027a381c0bd4a0c92490777b81c0c44a0c25d4e07032ce810773381c0d63a04106810019f3e867af319e3ac674e519cb8466ee070378a6ce070370a68e070368a64e070360a60e07035ca5ce070358a5ae070354a54e070354a50e070350a4ce070350a48e070350a44e070350a3ee070354a38e070354a34e070358a2ee07035ca28e070364a20e07036ca1ae070374a10e0181b8c5f6ea100000000000000000000703705c0dd1000075381c0db277b81c0d8279b81c0d427b381c0d127cb81c0ce27e381c0cb27f381c0c8280381c0c5281381c0c2282381c0bf283381c0bc283b81c0b9284b81c0b6285381c0b3285b81c0b0286381c0ad286b81c0aa286b81c0a7287381c0a4287381c0a2287381c09f287381c09c287381c099287381c097286b81c095286381c093285b81c091285381c08f284b81c08e284381c08c283381c08a282b81c089281b81c087281381c086280381c08527f381c08327e381c08227cb81c08127bb81c08027a381c07f278b81c07e277381c07d275381c07d273381c07c2701ec5b27a1671e858e791619e45d6e07036d847937b381c0d562a7d3e7947fb81c0cc652894479483381c0c763ab55a944a1e9618e07031d8eae572552a7b589381c0c763ab95c954a9ed62ee0702b95c7c38e381c0af579f4e42e0702bd5e7e392b81c0af579f8e52e0702c16080396b81c0b158a04e62e0702c9648339ab81c08529c381c08629e381c08829fb81c08a2a1381c08c2a2b81c08e2a3b81c0912a5381c0932a6b81c0952a7b81c0972a8b81c0992aa381c09b2aab81c09e2abb81c0a12ac381c0a42ad381c0a72adb81c0aa2adb81c0ad2ae381c0b02aeb81c0b32aeb81c0b62af381c0b92af381c0bd2af381c0c02af381c0c32aeb81c0c62aeb81c0c92ae381c0cc2ae381c0cf2adb81c0d32ad381c0d72ac381c0db2abb806aae51aa3b06a4f41a7be8699021a4c25c6e070370e8b1073b81c0d73a0461d4e070350e712176381c0d1377381c0d0277b81c0cf278b81c0ce279b81c0cd27a381c0cd27ab81c0cc27b381c0cb27c381c0ca27cb81c0c827d381c0c727db81c0c627e381c0c427e381c0c327eb81c0c227f381c0c127fb81c0c0280381c0bf280b81c0be281381c0bd281b81c0bd282b81c0bd283b81c0bc284b81c0bc285b81c0bb287381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨208,224,224,256,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27410 :=
  Segment.checked (readColumns 256 0x84381c0b0284b81c0ad284b81c0a8285381c0b158a08e14e0702b95c7b385381c0ab559d8e14e0702a55272385381c0a7539b8e14e0702994c6b384b81c0a45219ce10e0702894464383b81c0a150988e0ae070281405f381b81c09f4f974e02e0702fd7e9e4f16d1fee0702fd7e9d4e9651f6e0702f97c9c4e15d1f0e07033d9ebe5f26d3655579b81c0d06632592c562af57aae572412053877381c0d76623d1e52472b81c0dd66a3d1e5046693c5a44e16f1345cce0701349d6e0701309e0e0701309e8e07012c9f0e07012c9f6e07012c9fee07012ca06e07012ca0ce070130a12e070130a1ae070134a20e070134a26e070138a2ce07013ca32e070144a38e070148a3ee07014ca42e070154a48e070158a4ce070160a52e070168a56e070170a5ae070178a5ee070180a62e07018ca66e070198a68e0701a0a6ae0701b0a6ce0701bca6ee0701cca70e0701d8a72e0701e8a76e0701f8a78e070208a7b0e87381c08639f43e1ee07022ce7d0f87b81c08f39f43e1ee070250e7d0f87b81c09939f4e271329949a4d0f87b81c09e69ecc6632592c3a1ce07028d6792592c3a1d02813ddeee0702a5a792391c29fce0702bd2772693445f0e0702d52751579b81c0bb39d455dee070308e751475b81c0ca39d445cce070354e750c19d41c6730219c3f066ef519abb8668ea199398662e4197b8865ae0196380654e070378a50e070374a4ce070374a48e070370a42e070370a3ee070370a3ae070374a34e070374a2ee070378a28e0188b8461ce318539860ce917fbb840000000000000000000001c0dc170374400001d2e0703689dae0703589e0e07034c9e6e0703409eae0703349eee0703289f4e07031c9f6e0703109fae0703049fee0702f8a00e0702eca04e0702e0a06e0702d4a08e0702cca0ae0702c0a0ce0702b4a0ce0702a8a0ee07029ca0ee070290a10e070288a10e07027ca10e070270a0ee070268a0ee070260a0ce070258a0ae070254a08e07024ca06e070244a04e07023ca02e0702389fee0702309fce07022c9f8e0702289f4e0702209f0e07021c9ece0702189e8e0702149e2e0702109dee07020c9d8e07020c9d2e0702089cae0702049c08116d2005a27f1641fc5827e15e9f85d8e070369767e37bb81c0d55d1f8e00e070341789e4f1fd210e07032582a150a0121ce07032190b058261308058a381c0c964ac562994ca05632e0702c5629a4d2391c8258f381c0b25920ce46e0702c96484394381c0b259210e58e0702cd6685398381c0b359a18e68e0702d1688839c381c0b55aa24e76e07022ca7ee070234a84e07023ca8ae070244a90e07024ca96e070254a9ce07025caa0e070264aa6e070268aaae070270ab0e07027cab4e070284ab6e070290abae07029cabce0702a8abee0702b4ac0e0702c0ac2e0702ccac2e0702d8ac4e0702e4ac4e0702f0ac4e0702fcac4e070308ac4e070314ac4e070320ac4e07032cac2e070338ac0e070348ac0e070354abee070364abae070374ab8e21ad3a46b2f01abbdc6a8fd1a941869d0d71b81c0db3a5455d0e070358e8b1c75381c0d239ec99dae070340ddee0703389e2e0703349e6e0703309eae07032c9ece0703289f0e070355aac937cb81c0d46a320df4e07031c9f6e0703149fae0703109fce0703089fee070304a00e070300a02e0702f8a04e0702f4a06e0702f0a08f279381c0bb382b81c0ba283381c0b9283b81c0b9284b81c0b9285381c0b9286381c0b9286b81c0b9287381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨208,216,192,224,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27664 :=
  Segment.checked (readColumns 256 0x23ce0701cca3ce0701bca3ae0701aca3ae0701a0a38e070190a36e070285426138d381c09f4f978e32e0702793c5b38c381c09d4e964e2ce07026d365638a381c09a4d150e24e0702653252387b81c0984c140e18e07025d2e4e384b81c0964b130e0ce0702ed76964b12d204e0702ed76954a9251fae0702e974944a1211f0e0703359aba5d24d2646578b81c0d46822d1645473b81c0dc67910da64316f90c5cee0701089d8e0701089e2e0701049eae0701049f2e0701049fae070104a02e070108a08e070108a10e070108a16e07010ca1ee070110a24e070114a2ae070118a30e07011ca36e070120a3ce070124a40e07012ca46e070134a4ae070138a4ee070140a52e07014ca54e070154a58e07015ca5ce070168a5ee070174a60e070180a62e07018ca64e070198a64e0701a4a66e0701b4a68e0701c4a68e0701d0a6ae0701e0a6b0a85381c07d39ac2a14e070204e690a85381c085399c2612e070228e630884381c08f396c1a0ce070250e4b1787381c099383381c09e280b81c0a327eb81c0a927cb81c0ae27b381c0b5279b81c0bb278381c0c2276381c0ca273b81c0d4208fc5863d1218ec346370918d41462f0318a40861f041000000000000000000000000000000006db485c6e0703349d0e0703309d8e07032c9e0e0703309e8e0703349eee07033c9f6ed76b81c0d137ebb9dce070354dfcef77b9dcee070365200f97cbc9e4e4380b80606e070364a08e070354a0ce070344a0ee070338a10e07032ca12e07031ca16e070310a18e070304a18e0702f8a1ae0702eca1ce0702e0a1ee0702d4a1ee0702c8a1ee0702c0a20e0702b4a20e0702a8a20e0702a0a20e070294a20e07028ca20e070280a1ee070278a1ee07026ca1ce070264a1ce07025ca1ae070254a18e07024ca16e070244a12e070240a10e070238a0ee070234a0ae07022ca06e070228a04e070224a00e0702209fce0702189f8e0702149f4e0702109f0e0702109eae07020c9e6e0702089e0e0702089dae0702049d4e0702049cee0702049c8e0702049c08116d2045a481164a0858282174b81c0db5da0cdece0703556c8437fb81c0d059a18e0ee0703316287387381c0c758a24e28e07030170a25122d232e0702d96ca150a3123ce0702dd6ea351a65328e591b81c0b85c291489a4d23d650e0702e170a45226934954aa3da58e0702e17090398381c0b85c240e68e0702e5729139c381c0b95ca48e78e0702e9749339fb81c0bb5da54e84e070258a8ce070264a92e07026ca96e070274a9ce070278aa2e070280aa6e070288aaae070290ab0e070298ab4e0702a4ab6e0702b0ab8e0702bcabce0702c8abee0702d0abee0702dcac0e0702e8ac2e0702f4ac2e070300ac2e07030cac2e070318ac2e070324ac2e070330ac0e07033cac0e070348abee070358abce070364ab8e070374ab6e11acb986b0eb1ab3c06a6f71a83f469b041a54286891571381c0dd39e489d0e070358dd6e070369b4d3377381c0d96cb44de0e070361b0cf379381c0d76bb34de8e0703309ece0703289f0e0703209f4ed76b81c0c637e3b9dce070310dfcef77b81c0c2380381c0c0280b81c0bf281b81c0bd282b81c0bb284381c0ba285381c0b8286381c0b7287b81c0b5289381c0b328ab81c0b128cb81c0ae28f381c0ac292381c0a9296b81c0a729bb81c0a529f381c0a42a2381c0a32a4b81c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨216,224,192,224,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 27791 :=
  Segment.checked (readColumns 256 0x238e0702b55a7a38e381c0ab559d4e38e0701c4a38e0701b4a38e0701a4a36e07028d466638d381c0a25118ce32e070281406038c381c09f4f974e2ee0702753a5a38ab81c09c4e160e26e07026d3655388b81c09a4d14ce1ce0702653251385b81c0984c13ce10e0702f178974b93520ae0702ed76964b131202e0702ed76954a9291f8e0703399cbb5da552a4957b381c0cd66ae974944a11d5dee07035d9c8a451191c6e0703799e4536a1105c044173b81c043276381c043278b81c04227ab81c04227cb81c04227eb81c042280b81c042282381c043284381c043285b81c044287381c045289381c04528ab81c04628c381c04728db81c04928eb81c04a290381c04c291b81c04d292b81c04f293b81c051294b81c053295b81c055296381c058297381c05a297b81c05d298381c060298b81c063299381c066299b81c06a299b81c06d29a381c07129ab81c07529ab81c07929b42e16e0701f4e6d0b85b81c08139ac2a14e070218e690a85381c08a39942612e07023ce5f0783b81c09439545e2f0582b81c099483381c09e280b81c0a427eb81c0a927cb81c0af27b381c0b5279b81c0bc277b81c0c3275b81c0cc272b81c0d7292c54649101914306430718fc0c63cff18e3f0632fb18b3ec624fc186bf840000000000000000000000000000001bad3172381c0cf274b81c0ce276b81c0ce278b81c0cf27a381c0d127c381c0d327dbb5dae070358df8ee7739dcee07036d1fcf178b909fee070374a02e070360a04e070350a08e070344a0ae070334a0ce070328a10e07031ca12e070310a14e070304a16e0702f8a18e0702eca18e0702e0a1ae0702d4a1ae0702c8a1ce0702bca1ce0702b4a1ce0702a8a1ee07029ca1ee070294a1ce070288a1ce070280a1ce070274a1ce07026ca1ae070264a18e070258a18e070250a16e07024ca12e070244a10e07023ca0ee070238a0ae070230a08e07022ca04e070224a02e0702209fee07021c9fae0702189f6e0702149f2e0702109eee07020c9e8e0702089e4e0702089dee0702049d8e0702049d2e0702009cce0702009c6e0702009bc8016ca005a080163a0458081176b81c0d95d208df0e0703516c83380b81c0d059a14e12e07032d6286387b81c0c65921ce2ae07032d96c0602ed76b55aa7d3e8978db81c0b55aa81408a490381c0b65b285428c492b81c0b75ba8944984c235652e0702dd6ea251261309349a35a5ce0702dd6e8e399381c0b75ba38e6ce0702e1708f39cb81c0b85c240e7ae0702e572923a0b81c0ba5d24ce88e070254a8ee07025ca94e070264a9ae07026ca9ee070274aa4e07027caa8e070284aaee07028cab2e070294ab6e0702a0abae0702acabce0702b8abee0702c0ac0e0702ccac2e0702d8ac4e0702e4ac4e0702f0ac6e0702fcac6e070304ac6e070310ac6e07031cac4e070328ac4e070334ac2e070344ac2e070350ac0e070360abee07036cabae01ae3906b4e91ac3b86acf41aa3ec6a3011a6c206931272381c0db3a1475d2e070354e6b2f76381c0d2377381c0d86c340de0e07035daece379b81c0d76bb34deaf2793bddeea75381c0d66b32d9ece0703289f0e0703209f4f379bb5dae0703191f8ee77381c0c437ebb9dce070308dfeef77b81c0c0380b81c0bf281b81c0bd282381c0bb283381c0ba284381c0b8285b81c0b7286b81c0b5288381c0b4289b81c0b128b381c0af28d381c0ad28fb81c0aa293381c0a8298381c0a729cb81c0a62a0381c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨208,224,224,256,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26129 :=
  Segment.checked (readColumns 256 0x214e0702bca14e0702b8a16e0702b4a16e0702a92c81385b81c0ac5627d3e92491e1616e0702a95473385b81c0a7539b8e14e0702954a6a385381c0a351998e12e0702894463384381c0c0602814060483b81c0c06027d3e5d482b81c0bf5fa793c5b482381c0be5f2713858480b81c0be5f26d365647fb81c0bd5ea69345447e381c0cf67af57a994c9495f0e0703318a8b459411e8e0703498c8b4593d1dce070361908b459351cae070375928b459311964a1689245b649172381c048274b81c047277381c047279381c04727b381c04627d381c04627f381c046280b81c047282b81c047284381c048285b81c048287381c049288b81c04a28a381c04b28bb81c04c28d381c04d28e381c04f28fb81c050290b81c052292381c054293381c056294381c058295381c05a296381c05c296b81c05f297b81c062298381c065298381c068298b81c06b299381c06f299b81c073299b81c07729a381c07b29ac2a14e0701fce6d0b85b81c08339b42e16e070220e6d0b85b81c08d39ac2a14e070244e670984b81c096398cb65b2994c86431186b81c09c696c92491b82381c0a147fb81c0a727d381c0ad27bb81c0b3279b81c0ba278381c0c1276381c0c9297c79cce070350e63171994406630b19841865f001973e865cf41963c4654ee194bb064eea192ba4648e819139c640e718eb9c636e718cb9c62ce8189ba4620eb1863b4610ef1813d040000000000000000000000001c0dc1703744000001cce0703649d4e0703589d8e0703489dee07033c9e2e0703309e6e0703289eae07031c9ece0703109f0e0703049f2e0702f89f6e0702ec9f8e0702e09fae0702d49fce0702cc9fee0702c09fee0702b4a00e0702a8a00e0702a0a02e070294a02e070288a02e070280a00e070278a00e0702709fee0702689fce0702609fae07025c9f8e0702549f6e07024c9f4e0702489f2e0702409eee07023c9ece0702389e8e0702349e4e07022c9e0e0702289dce0702249d8e0702249d2e0702209cce0702209c6e07021c9be8616ca185a486164a145828515da1056c84176381c0da59a14df0e0703556085380b81c0d057a18e12e0703315c87388381c0c6592753a8848b381c0bf5ca89448a48db81c0b65b28542964b22d642e0702d96ca150a5d2e8c593381c0b65b28542974ba49248c695381c0b65b230e5ee0702dd6e8d399b81c0b75ba38e6ee0702e1708f39db81c0b85c240e7ee070248a84e07024ca8ce070254a92e07025ca98e070260a9ee070268aa4e07026caa8e070274aaee070278ab2e070280ab8e070288abce070294abee07029cac2e0702a8ac4e0702b4ac6e0702bcac8e0702c8acae0702d4acce0702e0acce0702ecacee0702f8acee070304acee070310acee07031cacee070328acce070334acce070344acae070350ac8e070360ac6e070370ac4e01b0b986beec1af3cc6b8fa1acc006af091a9c45c8e07036ce9f1874381c0d53a5481d6e070344e852a77381c0cf378381c0cd279381c0cb27a381c0ca27b381c0c927c381c0c827d381c0d46a31cdf6e07034da6c537eb81c0d26932d96c447f381c0c327fb81c0c1280b81c0c0281381c0be281b81c0bc282381c0bb282b81c0ba283381c0b8283b81c0b7284b81c0b6285381c0b5285b81c0b5286381c0b6286b81c0b6287381c0b6287b81c0b6288381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨208,216,192,224,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26823 :=
  Segment.checked (readColumns 256 0x23ae0702a1507038eb81c0a6531b0e3ae0701a0a38e070289446438e381c0a150984e36e07027d3e5d38d381c09d4e968e32e070271385838c381c09b4d954e2ce070265325238a381c0984c140e24e07025d2e4e387b81c0964b130e1ae0702552a4a385381c0ba5d2512848483381c0ba5d24d2646481381c0ba5d24d264547eb81c0cd66ae572924910d5f0e0703359ab95ca452242578b81c0d56621d0e41473b81c0dc66900da43f16e8f85cae0700f89d4e0700f49dee0700f49e6e0700f49f0e0700f49f8e0700f49fee0700f4a06e0700f4a0ce0700f8a14e0700fca1ae0700fca20e070100a26e070104a2ce070108a32e070110a38e070114a3ce07011ca42e070120a46e070128a4ae070130a4ce070138a50e070144a52e07014ca54e070158a56e070164a58e070170a5ae07017ca5ae070188a5ae070198a5ae0701a4a58e0701b4a58e0701c4a56e0701d4a52e0701e4a4d0381b81c07e38f381c08228ab81c087287b81c08c285381c091283381c096281b81c09b27fb81c0a127eb81c0a727d381c0ac27bb81c0b327a381c0b9278b81c0c1276b81c0c9273b81c0d42000000000000000000000000000000000000000000703345cce0703309d4e07032c9dce07032c9e2e0703349eae0703389f0ec76381c0d137d3b5dae070350df6ed76b99cce0703651f8e517eb805fce070368a00e070358a02e070348a04e07033ca06e07032ca08e070320a0ae070314a0ce070308a0ee0702fca10e0702f4a10e0702e8a12e0702dca12e0702d0a14e0702c8a14e0702bca14e0702b0a14e0702a8a14e07029ca14e070294a12e07028ca12e070280a12e070278a10e070270a0ee070268a0ee070260a0ce070258a08e070254a06e07024ca04e070248a00e0702409fee07023c9fae0702389f8e0702309f4e07022c9f0e0702289ece0702249e8e0702249e4e0702209e0e07021c9dae07021c9d6e0702189d0e0702189cae0702189c4e0702189bc8616ca185a687165a1c5848815da245d4e07036d688a37bb81c0d457234e02e070341508f384381c0cc5124ce1ee070320a2ae070314a36e070300a42e0702f0a4ce0702d8a54e07030d86a5397b81c0c060280e66e0702fd7e9e39bb81c09d29db81c09d29fb81c09e2a1381c09e2a3381c0a02a4b81c0a12a6381c0a22a7b81c0a32a9381c0a42aab81c0a62abb81c0a72acb81c0a92ae381c0aa2af381c0ac2afb81c0af2b0b81c0b22b1381c0b42b1b81c0b72b2381c0b92b2b81c0bc2b2b81c0bf2b3381c0c22b3381c0c52b3381c0c82b3381c0cb2b3381c0ce2b2b81c0d12b2b81c0d42b2381c0d82b1b81c0db2b13806c0e31afba06baed1adbcc6b2f91ab3fc6a7061a84306971671381c0dd3a2489d2e673391c8e0703555d8e070365b2d2377b81c0d86c33cde4ed76ba5d2e07035daecd57a381c0d66b32cdece070355aac937c381c0c827d3b5dae070318df8ee77381c0c437f3bddee070308e00f078381c0c0381381c0be282381c0bc283381c0ba284381c0b8285381c0b7286b81c0b5287b81c0b4288b81c0b228a381c0b028bb81c0af28d381c0ac28f381c0ab291b81c0a9295381c0a729ab81c0a629f381c0a52a2c4a24e070290e97158ab81c0a43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨216,224,192,224,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26817 :=
  Segment.checked (readColumns 256 0x236e0702b55a7938db81c0aa551cce38e07029d4e6e38db81c0a5529a8e36e07028d466638db81c0a150988e34e070281405f38cb81c09e4f170e30e0702753a5938bb81c09b4d958e2ae0702693454389b81c0994c944e22e070261304f387381c0974b934e18e0702592c4b384b81c0bb5da552a49482b81c0ba5d251286e3711d602e0702e97493499191f8e0703359ab95ca49244457bb81c0cf65a1d0e43478381c0d7652190c42472381c0de66104da64016f0fc5cae0700fc9d6e0700f89dee0700f89e6e0700f89f0e0700f89f6e0700f89fee0700f8a06e0700f8a0ce0700fca14e0700fca1ae070100a20e070104a26e070108a2ce07010ca32e070110a38e070118a3ce07011ca42e070124a46e07012ca4ae070134a4ce07013ca50e070144a52e070150a56e070158a58e070164a58e070170a5ae07017ca5ae07018ca5ce070198a5ce0701a8a5ae0701b4a5ae0701c4a5ae0701d8a590683381c07a3954160ae0701f8e4b0281381c08338bb81c087288381c08c285b81c091283381c097281b81c09c27fb81c0a227e381c0a727cb81c0ad27bb81c0b4279b81c0ba278381c0c2276381c0cb272b81c0d72000000000000000000000000000000000000000000071381c0d0273b81c0ce275b81c0ce277381c0cf279381c0d027b381c0d327c3b1d8e070358df2ec76399cce07036d1f4e517db81c0dd27eb81c0d927f381c0d527fb81c0d1280b81c0ce281381c0cb281b81c0c8282381c0c5282b81c0c2282b81c0bf283381c0bc283b81c0b9283b81c0b6284381c0b4284381c0b1284381c0ae284381c0ac284381c0a9284381c0a7284381c0a4284381c0a2284381c0a0283b81c09e283b81c09b283381c099282b81c097282381c096281b81c094281381c092280b81c09127fb81c09027f381c08e27e381c08d27db81c08c27cb81c08b27bb81c08a27ab81c089279b81c088278b81c087277b81c087276381c086275381c086273b81c085272381c0852702145ba8516c2145a285164a185828715d21c5dae070365668937cb81c0d356a2ce04e07033d508d385381c0cb51a44e22e070321389738bb81c0c328eb81c0bf291381c0ba293b81c0b3296381c0c060280e60e0702fd7e9d39a381c0be5f26ce72e07026ca78e07026ca80e070270a88e070274a8ee070278a94e07027ca9ce070284aa0e070288aa6e07028caace070290ab0e070298ab6e07029cabae0702a4abee0702acac2e0702b8ac4e0702c4ac6e0702ccacae0702d8acae0702e0acce0702ecacee0702f8acee070304ad0e07030cad0e070318ad0e070324acee070330acee07033cacee07034cacce070358acae070368ac8e070374ac6e21b0b986c0eb1af3c46b8f71acbf46ad031a9c2869f1472381c0da3a4c79d2e070350e812b76ba5d2e673381c0d1577b81c0d86c33cde4e07035daecd37a381c0d66b32cdece070355aac937c381c0d46a3399cc747d381c0c627e381c0c427f3bddee070308e00f078381c0c03813c5e2e0702f8e08e0702f0a0ce0702e8a0ee0702e0a12e0702dca16e0702d4a1ce0702d0a20e0702cca24e0702c4a2ae0702bca30e0702b4a36e0702aca3ee0702a4a48e0702a0a56e07029ca6ce070298a811088381c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨208,216,224,256,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27138 :=
  Segment.checked (readColumns 256 0x88381c0a4288381c09f4a200e20e0702ad5676388b81c0a8541c0e22e0702994c6b388381c0a45219ce20e0702894463388381c0a050180e1ee07027d3e5d387381c09d4e968e1ae0702713857385b81c0bd5ea693454485381c0bd5ea653252483b81c0bc5e2613050482b81c0bc5e25d2e4e481381c0bb5da592c4c47fb81c0ce672ed76954a9295f6e0703399cc562aed76954a9259ece07034590884411d1e0e0703599288441191cee070371964436890c5b642171b81c042274b81c041276b81c041278b81c04027ab81c04027cb81c04027eb81c040280381c040282381c040283b81c041285381c041287381c042288b81c04328a381c04428b381c04528cb81c04628e381c04828f381c049290b81c04b291b81c04d292b81c04f293b81c051294b81c053295b81c055296b81c058297381c05b297b81c05e298381c061298b81c064298b81c067299381c06b299b81c06f299b81c07329a42a14e0701dce690a85381c07b399c2612e070200e650984b81c084397c1e0ee070224e53168b41208e07023921ae07024ca0ee070264a06e0702789fee0702909f6e0702a89f0e0702c49eae0702dc9e2e0702fc9dae070320a591e73b81c0d3397c5065f0e19742465d03196bf4658f9195bd8652f31943c464cf0192bbc646ee190bb463eed18ebb4636ed18c3b862cee189bbc620f11863cc60ef610000000000000000000000000703605c8e07035c9c8e0703649c4e07036c8001cee0703749d6e0703689dae07035c9dee0703509e2e0703449e4e0703389e8e07032c9eae0703249ece0703189eee07030c9f0e0703049f2e0702f89f4e0702ec9f6e0702e49f8e0702d89f8e0702cc9fae0702c49fae0702b89fae0702b09fae0702a49fce07029c9fce0702909fae0702889fae0702809fae0702789f8e0702709f6e0702689f4e0702649f2e07025c9f0e0702589eee0702509ece07024c9eae0702449e6e0702409e4e07023c9e0e0702389dce0702349d8e0702309d4e07022c9d0e07022c9cae0702289c6e0702249c08916e2245b0881692205948816122057887175381c0db5b220df0e0703516288380b81c0d056a24e12e070331548b388381c0c854230e2ee07030d4e8e38eb81c0bd55240e44e0702e572a552a4524ee0702e572a6532713892596381c0b95ca994c9c4e249662e0702e5729239ab81c0b95ca44e74e0702e5729139f381c0b95ca44e82e0702e572923a2b81c0ba5d24ce92e070250a98e070258a9ee070260aa4e070264aaae07026cab0e070270ab6e070278abae070280abee070284ac4e070290ac6e070298acae0702a4acce0702acad0e0702b8ad2e0702c4ad4e0702d0ad6e0702d8ad6e0702e4ad8e0702f0ad8e0702fcad8e070308adae070314ad8e070320ad8e070330ad8e07033cad6e070348ad6e070358ad4e070368ad2e070378acee21b339c6caec1b1bcc6c2fa1afc006b90971381c0dc3acc45d2e070350eab1976381c0cf3a8485dee070330e952a79381c0ca37ab81c0c827bb81c0c627cb81c0c527db81c0c327eb81c0c227f381c0d168b04e00e070341a0c0380b81c0d0682fce06e07033d9ec6632f5208e0702f0a0ae0702e8a0ee0702e4a10e0702dca12e0702d8a16f57ab81c0b4386381c0b3286b81c0b2287b81c0b1288381c0b1289381c0b1289b81c0b128ab81c0b128b381c0b128bb81c0b028cb81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨216,224,224,256,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 27181 :=
  Segment.checked (readColumns 256 0x87b81c0ab287b81c0aa287b81c0a8288381c0a6491f0e20e0702a9549d4ea3d1e73588381c0a7539b8e1ee0702954a69387b81c0a351994e1ee0702854262387381c09f4f978e1ae0702fd7e9e4f16d218e0702fd7e9d4e965214e0702f97c9b4d959212e0702f57a9a4d15120ee0702f57a994c949208e0702f178984c1d0e84f580b81c0bc5e25d2e4e47f381c0ce673158abb5da592c4c67d381c0cc62a21104a47ab81c0d26321d0e48477381c0d86391cdc6e07037996463691145b844171b81c043274b81c042276b81c042278b81c04127ab81c04127cb81c04127e381c041280381c041281b81c041283b81c042285381c042286b81c043288381c044289b81c04528b381c04628cb81c04728db81c04928f381c04a290381c04c291b81c04e292b81c050293b81c052294b81c054295b81c056296381c059297381c05b297b81c05e298381c061298b81c065299381c068299381c06c299b81c07029a381c07329ac2a14e0701e0e690a85381c07c39a42a14e070200e650984b81c08539842210e070228e592793c8a45198cc1a0ce07023da1ae070250a0ee070264a04e07027c9fce0702949f6e0702ac9eee0702c89e8e0702e49e0e0703009d8e070328a5d1972b81c0d63984446610c197c1865d001973ec65af61963cc654f1194bbc64eed1933b0648eb1913ac640ea18f3a8638ea18d3a8630eb18abac624ed187bb8616f0183bcc600f81000000000000000000000000703685c6e0703689c0dd100073381c0dd274b81c0d9275b81c0d6276b81c0d4277381c0d1278381c0ce278b81c0cb279b81c0c927a381c0c627ab81c0c327b381c0c027bb81c0be27c381c0bb27cb81c0b827d381c0b627d381c0b327db81c0b127db81c0ae27db81c0ac27e381c0a927e381c0a727e381c0a427e381c0a227db81c0a027db81c09e27d381c09c27d381c09a27cb81c09927c381c09727bb81c09527b381c09427ab81c093279b81c091279381c090278381c08f277b81c08e276b81c08d275b81c08c274b81c08b273b81c08a272381c08a2702245bc8916da205ac8816821c5908716021c57487176b81c0d95a21cdf4e07034d5e88381b81c0cf56220e16e07032d5489389381c0c75422ce30e0703094e8c38f381c0bb55a38e48e0702e170a45223d252e0702e170a4522693490597381c0b85c291489a4d241664e0702e170a45226934954aa41a6ee0702e1709039db81c0b85c240e7ee0702e170903a1b81c0b95ca44e8ce0702e572923a5381c0932a6b81c0952a8381c0972aa381c0982ab381c09a2acb81c09b2ae381c09d2af381c09f2b0b81c0a02b1b81c0a32b2b81c0a52b3381c0a82b4381c0ab2b4b81c0ad2b5381c0b02b5b81c0b32b6381c0b52b6b81c0b82b6b81c0bb2b7381c0be2b7381c0c12b7381c0c42b7381c0c72b7381c0cb2b7381c0ce2b6b81c0d12b6381c0d52b6381c0d92b5b81c0dc2b4b846d0e61b3bac6caf21b1be46c2ff1af421c8e070368eb71074b81c0d23ac45ddae070338ea91e78381c0cb3a7c99e6e070324e912f7ab81c0c737bb81c0c527cb81c0c427db81c0c327eb81c0c227fb81c0c1280381c0d068300e04e07033d9ebe381b81c0cf67af4e0ae0702f0a0ce0702e8a0ee0702e4a10e0702dca12e0702d8a14e0702d4a18f67b381c0b3386b81c0b2287381c0b2287b81c0b1288381c0b1289381c0b1289b81c0b1289b81c0b128a381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨208,216,192,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26341 :=
  Segment.checked (readColumns 256 0x23ae07029d4e6e38eb81c0a5529a4e38e07028d466538e381c0a150984e38e07027d3e5d38db81c09d4e968e34e070271385738cb81c09a4d150e2ee070265325138b381c0974b938e28e0702592c4c389381c0954a928e20e0702512847386b81c0ba5d24d2646485381c0b95ca492444483381c0b95ca452242481381c0b95ca45224147f381c0cc662e17090480fd5f0e0703399284420f91e4e0703599083418f51cee070371943b3680ec5b63a171b81c039274b81c039277381c039279381c03827b381c03827d381c03827f381c039281381c039282b81c039284381c03a286381c03b287b81c03c289381c03d28ab81c03e28bb81c03f28d381c04128e381c04228fb81c044290b81c046291381c048292381c04a292b81c04d293381c04f293b81c052293b81c055293b81c058293b81c05b293b81c05e293381c062292381c066291381c06928fb81c06d28e381c07228c381c07628a381c07a288b81c07f286b81c084285381c089283b81c08e282b81c093281381c099280381c09e27eb81c0a427db81c0aa27c381c0b127ab81c0b8279381c0bf276b81c0c8274381c0d320000000000000000000000000000000000000000006f3385c8e07032c9d0e07032c9d8e07032c9dee0703309e6e0703389eceb75b81c0d037c3b1d8e070350df0ec76399cce0703651f0e617cb8c5f4e0703689f8e0703589fae07034c9fce0703409fee070334a00e070328a02e07031ca02e070310a04e070304a04e0702f8a06e0702f0a06e0702e4a08e0702d8a08e0702d0a08e0702c4a08e0702bca08e0702b0a08e0702a8a06e0702a0a06e070298a06e07028ca04e070284a04e07027ca02e070274a00e07026c9fee0702689fce0702609fae07025c9f6e0702549f4e0702509f0e07024c9eee0702489eae0702449e6e0702409e4e07023c9e0e0702389dce0702349d8e0702349d2e0702309cee0702309c8e0702309c4e07022c9be8b16da305ae8c168a345948e16123c572901592485d4e070369529637c381c0d4281381c0cf285381c0cc288b81c0c828bb81c0c528eb81c0c2291b81c0bf294381c0bc296b81c0b9298b81c0b629b381c0b429d381c0b129f381c0af2a1381c0ad2a3381c0ac2a4b81c0ab2a6b81c0aa2a8381c0aa2a9b81c0aa2ab381c0ab2ac381c0ab2adb81c0ac2aeb81c0ad2b0381c0ae2b1381c0b02b2381c0b22b2b81c0b52b3381c0b72b3b81c0b92b4381c0bc2b4b81c0be2b5381c0c12b5381c0c42b5b81c0c62b5b81c0c92b5b81c0cc2b5381c0cf2b5381c0d32b4b81c0d62b4b81c0da2b4381c0dd2b3b846cae61b23a86c4f01b03d46bcfb1ae4046b3071ab4386a31871b81c0dc3a5c8dd4e572b81c0d449f4d1dae070361b0d0478bb1d8e874381c0d76bb395e6ee773a5d2e070359accb57b3add6e070355aac947c3b1d8e070351a8c847dbb5dae07034da6c647ebb9dce070310dfeef77b81c0c2380bc1e0e070300e06f178b81c0be382b81c0bb283b81c0b9284b81c0b7285b81c0b6286b81c0b4287b81c0b2289381c0b128a381c0af28b381c0ae28cb81c0ac28e381c0aa28fb81c0a9291b81c0a7294b81c0a6298381c0a529db81c0a52a344e26e070290e9b168b381c0a43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨216,224,192,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26289 :=
  Segment.checked (readColumns 256 0x236e0702b1587838e381c0a9549c4e38e0702994c6b38db81c0a45219ce36e070289446338db81c0a05017ce34e0702793c5b38cb81c09c4e160e30e07026d365538bb81c0994c948e2ae0702613050389b81c0974b934e22e0702592c4b387b81c0bb5da552a49486381c0ba5d2512847484b81c0ba5d24d2645482b81c0b95ca49246b3590d602e0703359ab95ca45224257eb81c0cc6630984b85c241204067bb81c0d16320d063f478381c0d7638f8dc8e070379943c3688f05b83b172381c03a274b81c03a277381c03a279381c03927b381c03927d381c03927f381c03a280b81c03a282b81c03a284381c03b285b81c03c287b81c03d289381c03e28a381c03f28bb81c04028d381c04128e381c04328f381c045290b81c047291381c049292381c04b292b81c04d293381c050293b81c052294381c055294381c058294381c05c293b81c05f293b81c062292b81c066291b81c06a290b81c06e28eb81c07228cb81c07628ab81c07b288b81c080287381c084285381c089283b81c08f282381c094281381c09a27fb81c09f27eb81c0a527d381c0ab27bb81c0b227a381c0b9278b81c0c1276381c0c9273381c0d620000000000000000000000000000000000000000000703405cae0703389d2e0703389dae07033c9e0e0703409e8e0703489eceb75b81c0d637bbadd6e572b81c0db47bbb9dce627c381c0de27cb81c0d927d381c0d527db81c0d227e381c0cf27eb81c0cc27f381c0c927fb81c0c6280381c0c3280381c0c0280b81c0be280b81c0bb281381c0b8281381c0b6281381c0b3281381c0b1281381c0ae281381c0ac281381c0a9281381c0a7281381c0a5280b81c0a3280b81c0a1280381c09e280381c09c27fb81c09b27f381c09927eb81c09827db81c09627d381c09527cb81c09327bb81c09227b381c09127a381c090279381c08f278b81c08e277b81c08d276b81c08d275b81c08c274381c08b273381c08b271b81c08b27022c5ba8b16d22c5aa8b16822c5928c1602345708f158a405dce070365509437d381c0d3282381c0ce286381c0cb289b81c0c828cb81c0c528fb81c0c1292381c0be294b81c0bb297381c0b8299b81c0b529bb81c0b229db81c0b02a0381c0ad2a1b81c0ac2a3b81c0aa2a5b81c0a92a7381c0a92a8b81c0a92aa381c0a92abb81c0a92ad381c0aa2ae381c0ab2afb81c0ac2b0b81c0ad2b1b81c0af2b2b81c0b12b3381c0b32b4381c0b62b4b81c0b82b5381c0ba2b5b81c0bd2b5b81c0c02b6381c0c22b6381c0c52b6381c0c82b6381c0cb2b6381c0ce2b6381c0d12b5b81c0d42b5b81c0d82b5381c0dc2b4b806d0e41b33a06caed1b1bcc6c2f91afbfc6b9051acc306ab1672b8dc4e0703692a12075381c0d33a44addcea7539dcee0703415e2ec763a1d0e07035daecd579b81c0d66b32cdecf0783add6e070355aac957c381c0d46a31cdf4e07034da6c537ebb9dce070310dfeef77b81c0c2380bc1e0e070300e06f178b81c0be382bc9e4e0702f0e0ee0702e4a10e0702e0a14e0702d8a18e0702d0a1ce0702c8a20e0702c4a24e0702c0a2ae0702b8a2ee0702b4a34e0702aca3ae0702a4a40e0702a0a48e07029ca50e070298a5ee070294a7d0f87b81c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨208,216,224,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 27988 :=
  Segment.checked (readColumns 256 0x22ce0702a9547338b381c0a7539b8e2ce0702954a6a38ab81c0a351998e2ae070285426238a381c0a05017ce28e0702793c5c389b81c09d4e964e24e07026d3656388b81c09a4d14ce20e0702653251387381c0bc5e261304f486381c0bb5da592c4c485381c0bb5da552a703812960ee0702ed76954a925208e0702e974944a11d202e0703359aba5d24d264557eb81c0cd66ae572924910d5f0e07033d9085429091e2e0703558e41373b81c0dc650fcda23e16d0f85c4e0700f49d0e0700f09d8e0700f09e2e0700f09eae0700ec9f0e0700ec9f8e0700eca00e0700f0a06e0700f0a0ee0700f0a14e0700f4a1ae0700f8a20e0700fca26e070100a2ce070104a32e070108a36e070110a3ce070114a40e07011ca46e070124a4ae07012ca4ee070134a52e07013ca56e070144a58e070150a5ce070158a5ee070164a60e070170a60e070180a62e07018ca62e07019ca64e0701aca650984b81c06f39942612e0701cce630884381c07739842210e0701f0e590683381c08039340e06e070214e30e070228a1ee07023ca14e070250a0ce070268a04e0702809fce0702989f6e0702b49eee0702d09e6e0702f0a592377381c0c5398465d0e070344e651019942c6630619840865efe1973ec65af8195bd8654f51943d064cf31923c8644f21903c863cf218dbc8630f318abd0624f51873e0612fb1000000000000000000000000007035c5c8e07035c9c8e0703609c4e07036c8001c8e0174381c0db275b81c0d8276381c0d5277381c0d2277b81c0cf278b81c0cc279381c0ca279b81c0c727a381c0c427ab81c0c227b381c0bf27bb81c0bc27bb81c0ba27c381c0b727cb81c0b427cb81c0b227cb81c0af27d381c0ad27d381c0aa27d381c0a827d381c0a527d381c0a327cb81c0a127cb81c09f27c381c09d27bb81c09b27bb81c09a27b381c09827ab81c09627a381c095279381c093278b81c092278381c091277381c08f276b81c08e275b81c08d274b81c08c273b81c08b272b81c08b271381c08a26fa245b88916ca205aa8816822059488161a1c57a87175b81c0da5ba20df4e07034d6488382381c0ce57224e18e070329548b38a381c0c553a30e34e0703054a8f390381c0bb52244e4ce0702c94c94395b81c0bb5daa552a050259660e0702f178aa55285429759ab81c0bc5e2a954a150a71389769cb81c0bb5daa552a05026d36994ca59e7ae070258a82e070254a8ae070258a92e070258a98e07025caa0e070264aa6e070268aace07026cab2e070274ab8e070278abce07027cac2e070284ac6e07028cacce070294acee07029cad2e0702a8ad6e0702b0ad8e0702bcadae0702c8adce0702d0adee0702dcae0e0702e8ae0e0702f4ae2e070300ae2e07030cae2e070318ae2e070324ae2e070334ae2e070340ae0e07034cae0e07035cadee07036cadce01b6b8c6d6e81b53b46d2f21b3be06cafe1b141dc6e070370ebf0f75381c0d23ae459dce070334eb31d78b81c0c93aa491e8e070318e9f2c7bb81c0c43a34ddf4e070308df8e0703049fce0702fca02e0702f8a06e0703399cbc382381c0ce672ece0ce0703359aba384381c0cc662e0e14ff7fbd5eae07032d96c160ad9a16e0702d4a1b0180bd9ece0702cd21ce0702c4a20f87c381c0af3893e5f2e0702b4e26e0702aca2ae0702a8a2ee0702a0a32e0702a0a36e0702a0a3ce0702a0a42e0702a4a46e0702a4a54e0702a4a8d1389b81c0aa3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨208,216,224,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27285 :=
  Segment.checked (readColumns 256 0x8bb81c0a9549c4e2ee0702994c6c38b381c0a4521a0e2ce070289446438ab81c0a050180e2ae07027d3e5d38a381c09d4e968e26e0702713857389381c09a4d150e22e0702653251388381c0bc5e261304f487381c0bb5da592c4c486381c0bb5da552a4a485381c0ba5d2512848483b81c0ba5d24d266d36919608e0702e9749349915202e0703359ab95ca49244357eb81c0cd66b2190c361ae5729148905df0e0703418a83419011e2e0703558c3e374381c0dc648f4da03c16c8ec5c4e0700ec9cee0700e89d8e0700e89e0e0700e49e8e0700e49f0e0700e49f6e0700e49fee0700e4a04e0700e8a0ce0700e8a12e0700eca18e0700eca1ee0700f0a24e0700f4a2ae0700fca30e070100a34e070104a3ae07010ca3ee070114a42e070118a48e070120a4ce07012ca4ee070134a52e07013ca56e070148a58e070154a58e07015ca5ae07016ca5ae070178a5ae070184a5ae070194a5ae0701a4a58e0701b4a570582b81c071394b81c075292381c07a28e381c07f28ab81c084288381c089286381c08e284381c093282b81c099281381c09f27f381c0a527db81c0ac27bb81c0b3279b81c0bb277b81c0c4274381c0d129645c6591119643465708195410655011943f864efd192bec646fa190be863ef918ebe4636f918c3e862afb188bf061aff1000000000000000000000000000007035c5c8e0703589c8e0703609c4e07036c80001cae0703749d0e0703649d4e0703589d6e07034c9dae0703449dce0703389dee07032c9e0e0703249e2e0703189e4e07030c9e6e0703049e6e0702f89e8e0702ec9eae0702e49eae0702d89eae0702d09ece0702c49ece0702bc9ece0702b09ece0702a89ece0702a09ece0702949ece07028c9eae0702849e8e07027c9e8e0702789e6e0702709e4e0702689e2e0702649e0e07025c9dee0702589dae0702549d8e07024c9d4e0702489d2e0702449cee0702409cae07023c9c6e0702389c08d16fa345b88c16ca305aa8c168a2c5988b16322c57e8b15ca2c5d8e070369668b37db81c0d357230e0ae070339528e386b81c0c952240e2ae0703193c9438db81c0c2290b81c0be293b81c0b9296381c0b4298b81c0ac29b381c0a429d381c09f29fb81c09d2a1b81c09c2a3b81c09b2a5381c09b2a7381c09c2a8b81c09d2aab81c09e2ac381c09e2adb81c09f2af381c0a12b0381c0a22b1b81c0a32b2b81c0a42b3b81c0a62b4b81c0a92b5b81c0ab2b6b81c0ae2b7381c0b02b7b81c0b32b8381c0b62b8b81c0b82b9381c0bb2b9381c0be2b9b81c0c12b9b81c0c42b9b81c0c72b9b81c0ca2b9b81c0ce2b9b81c0d12b9381c0d42b9381c0d82b8b81c0dc2b83806dee41b73a46d8ee1b5bd06d2f91b3bfc6cb0871b81c0dc3b1441d4e070344ebf1777381c0cc3adc79e4e070320eaf257ab81c0c63a8cb5f0e07030ce93387d381c0c137eb81c0c027fb81c0be280b81c0bc282381c0ce672ece0d0180bf1f8f379b81c0cd66ae9a0ee07033198b8384b81c0cc662dce16e07032d96c0602d521b0180bd9ece0702cd21ce0702c4a20f87c381c0af3893e5f2e0702b4e26f97cb81c0ab38ab81c0aa28bb81c0a828cb81c0a728db81c0a628eb81c0a628fb81c0a6291381c0a7292381c0a8294381c0a82a44ba5d148a381c0a94) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨216,224,224,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 28038 :=
  Segment.checked (readColumns 256 0x8b381c09c28ab81c0ac56249247748ab81c0a9549c4e2ae0702994c6c38ab81c0a4521a0e28e070289446438a381c0a150984e26e07027d3e5d389381c09d4e968e22e0702713857388381c0be5f26d3655487b81c0bd5ea653252486b81c0bc5e2613050485b81c0bc5e25d2e4e484b81c0bb5da592c4c483381c0bb5da552a4a481b81c0ba5d2512848480381c0cd66ae97493499195f8e0703298c86431151ece0703458a844210d1e0e07035d8c42372381c0de65104da44016d8fc5c4e0700f89d0e0700f49d8e0700f49e0e0700f49e8e0700f09f0e0700f09f8e0700f09fee0700f4a06e0700f4a0ce0700f4a12e0700f8a1ae0700fca20e070100a26e070104a2ae070108a30e07010ca36e070110a3ae070118a40e070120a44e070124a48e07012ca4ee070134a52e070140a56e070148a58e070154a5ae07015ca5ee070168a60e070174a60e070180a62e070190a64e0701a0a64e0701aca66e0701bca66e0701cca64e0701e0a610884381c07c396c1a0ce070204e510482381c08638d381c08b287b81c090284b81c095282b81c09b280b81c0a127f381c0a727d381c0ae27b381c0b5279381c0bd297c79dae07031ce631673381c0d5399c3866509198c1066100197bf065cf8196bd8658f41953cc652f1193bc064af0191bbc642ef18fbbc638ef18d3c062ef018a3c4622f3186bd4612f8100000000000000000000000000703645c6e0703689c0dd1000713805cce07036c9d0e07035c9d4e0703549d8e0703489dae07033c9dee0703309e0e0703289e2e07031c9e4e0703109e6e0703049e8e0702fc9eae0702f09ece0702e49ece0702dc9eee0702d09eee0702c89f0e0702bc9f0e0702b09f0e0702a89f0e07029c9f0e0702949f0e07028c9f0e0702809eee07027c9eee0702749ece07026c9eae0702649e8e0702609e6e0702589e4e0702509e2e07024c9e0e0702489dce0702409dae07023c9d6e0702389d2e0702349d0e0702309cce07022c9c6e0702289c08916f2245b68816c2205a68816721c59087160a1c57687177b81c0d85aa1cdf8e0703496088383381c0cd56a20e1ce070325548938ab81c0c453a2ce38e0703014a8d391381c0ba52a3ce4ee0702b55092396381c0ba5d29d4e93498b81c0bb5daa1509f4fa5566ce0702ed76a85427d3e9a4d255a74e070254a7ee070250a86e070250a8ee070250a94e070254a9ce070258aa2e070260aa8e070264aaee070268ab4e070270abae070274ac0e07027cac4e070280acae070288acee070290ad2e070298ad4e0702a4ad8e0702b0adae0702b8adce0702c4ae0e0702ccae0e0702d8ae2e0702e4ae4e0702f0ae4e0702fcae6e070308ae6e070314ae6e070320ae6e070330ae4e07033cae4e070348ae2e070358ae2e070368ae0e070378adee21b73986d8ec1b5bc46d2f71b3bf86cb0672b81c0d93b1439d6e070340ebf1577b81c0cc3ae46de4e070320eb1217ab81c0c63a9ca1f0e070310e9b307d381c0c237eb81c0c027fb81c0bf280b81c0bd281b81c0bc282b81c0ce672ece0ee0703359ab9384381c0cc662e0e14e07032d96c160ad9218e0702d4a1ae0702cca1f0381bddeee0702c5220e0702bca22e0702b4a26f97cb81c0ab38ab81c0aa28b381c0a928c381c0a828d381c0a828e381c0a828eb81c0a928f381c0aa290381c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨216,224,224,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27327 :=
  Segment.checked (readColumns 256 0x22ee070274a2ee0702ad5691489d922ce0702a1508c461bd22ce0702954a6a38ab81c0a351998e2ae070285426238a381c0a05017ce26e0702793c5b389b81c09c4e160e24e07026d3655388381c0bd5ea693453487b81c0bc5e2613050486b81c0bc5e25d2e4e485b81c0bb5da592c4c484b81c0bb5da552a4a483b81c0ba5d2512848482381c0cd66ae9749349919600e0703359ac361ae57292491119f8e07032d86834190d1eee0703458682411051e0e0703598a40372381c0de648f8da23d16d0f45c4e0700f09cee0700ec9d6e0700ec9e0e0700e89e8e0700e89eee0700e89f6e0700e89fee0700e8a04e0700eca0ae0700eca12e0700f0a18e0700f0a1ee0700f4a24e0700f8a2ae070100a2ee070104a34e070108a38e070110a3ee070118a42e07011ca46e070124a4ae07012ca4ee070138a52e070140a54e07014ca56e070154a58e070160a5ae07016ca5ae07017ca5ae070188a5ae070198a5ae0701a8a5b0683381c06e39641a0ce0701c8e54e0701d8a4ce0701eca3ce0701fca2ce070210a20e070224a18e07023ca10e070250a08e070268a02e0702809fce0702989f4e0702b49eee0702d09e6e0702f49dce070318a531f73381c0d4396c5065b0f19642865906195c08654fe194bf0650fa1933e4648f71913dc640f618f3d8638f618d3d862ef718a3e0622f91863ec60b0010000000000000000000000000000703645c6e0703689c0dd1000071b81c0dc273381c0d9274381c0d6274b81c0d3275b81c0d0276381c0ce276b81c0cb277381c0c8277b81c0c6278381c0c3278b81c0c0278b81c0be279381c0bb279b81c0b9279b81c0b627a381c0b327a381c0b127a381c0ae27a381c0ac27a381c0aa27a381c0a727a381c0a527a381c0a3279b81c0a1279b81c09f279381c09d278b81c09c278381c09a277b81c098277381c097276b81c096276381c094275b81c093274b81c092274381c091273381c08f272381c08e271381c08e2702345ba8c16d2305ae8b16a22c5a08b1652285888a15f2285708a178381c0d85922cdfae070349588c383b81c0cd54234e1ee070325488e38b381c0c54fa48e3ae070304a46e0702f4a50e0702e0a5ce0702c8a66e0702a4a6ee070288a78e070278a80e07026ca88e070268a90e070268a98e070268a9ee07026caa6e070270aace070274ab2e070274ab8e070278abee070280ac4e070284ac8e070288acee07028cad2e070298ad6e0702a0ad8e0702a8adce0702b4adee0702bcae2e0702c8ae4e0702d4ae6e0702dcae6e0702e8ae8e0702f4ae8e070300aeae07030caeae070318aeae070324aeae070330aeae070340ae8e07034cae8e07035cae6e07036cae4e01b8b8c6e0e81b73b46daf31b5be46d2ff1b3c21cae070360ec90f75b81c0d03b0c59dee07032cebd1d79381c0c83ad48deae070314ead2a7c381c0c33a84c5f6e070304dfae0702fca00e0702f8a04e0702f0a08e0702eca0ce0703359ab9384381c0cc662e0e14e07032d96b6385b81c0cb65ad4e1ae0702cca1f0381bddeee0702c5220e0702bca24f97cb81c0ad389be5f2e0702ace2afa7d381c0aa38b381c0a828c381c0a728d381c0a628db81c0a628eb81c0a728fb81c0a7290381c0a8290b81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨208,216,192,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27311 :=
  Segment.checked (readColumns 256 0x244e0702894463391381c0a050180e42e0702793c5c390b81c09d4e964e40e07026d365638fb81c09a4d14ce3ce070261305038e381c0974b938e36e0702592c4b38cb81c0954a924e2ee07024d264638ab81c09249110e24e0702452242387b81c0b85c241206834101618e0702e17090480fd210e0702e1708f478f5208e0702dd6e8e470f1200e07033198b75ba351a3a57d381c0cd64a050239479b81c0d5638e0dd0e07036d94373680d85b435171b81c035274381c034276b81c034278b81c03427b381c03427d381c03427eb81c034280b81c035282381c035284381c036285b81c036287381c037289381c03828a381c03a28bb81c03b28d381c03c28e381c03e28f381c040290381c042291381c044291b81c046292381c048292b81c04b293381c04e293b81c050293b81c054293381c057293381c05a292b81c05e291b81c061290b81c06528f381c06928db81c06d28c381c07228ab81c076289381c07b287b81c080286b81c084285381c08a284381c08f282b81c094281b81c09a280381c0a027f381c0a627d381c0ad27bb81c0b427a3c5e2ef77ba9d4e0702f15dee0703149d2e673391c8e0703450000000000000000000000000000000000000000001bacd171b81c0cb274381c0ca275b81c0ca277381c0cc279381c0cd27aba9d4e070340deeeb75b81c0d437bbadd6e572b81c0d947b39c5f0e417cb81c0db27d381c0d727db81c0d327e381c0d027eb81c0cd27eb81c0ca27f381c0c727fb81c0c427fb81c0c2280381c0bf280381c0bc280381c0ba280b81c0b7280b81c0b5280b81c0b2280b81c0b0280b81c0ad280381c0ab280381c0a9280381c0a627fb81c0a427fb81c0a227f381c0a027eb81c09e27eb81c09c27e381c09a27d381c09927cb81c09827c381c09627b381c09527ab81c094279b81c092279381c091278381c090277381c08f276381c08f275381c08e274381c08d273381c08c271b81c08c2702305bc8c16da2c5b08b16a23059e8c164a345848e15da3c56891176381c0da56250df6e07034ca0ae070338a1ae070328a28e070318a36e07030ca42e070300a4ce0702f4a58e0702eca62e0702e0a6ae0702d8a74e0702d0a7ce0702c8a84e0702c0a8ce0702bca94e0702b8a9ae0702b4aa0e0702b4aa8e0702b0aaee0702b0ab4e0702b4ab8e0702b4abee0702b8ac2e0702bcac8e0702c0acce0702c4ad0e0702ccad2e0702d8ad4e0702e0ad8e0702e8adae0702f0adce0702fcadce070308adee070310adee07031cadee070328adee070334adee070340adee07034cadce07035cadce07036cadae070378ad8e21b5b986d4eb1b43bc6cef41b2be46c4ff1b04106bb0a1ad44dc6e070370eab1d75b95cae0703492a127783a1d0e07035daece5a34d1e6e974b81c0d66b32d5eceb75b81c0d46a3211f2ec76381c0d369b191f8ee77381c0d2693111fcef77b81c0d168b09202f078381c0d068301206f178b81c0be3833cde6e0703399cc562aed610f47a381c0b9385381c0b7286b81c0b4287b81c0b2288b81c0af28a381c0ad28b381c0ab28cb81c0a928e381c0a728fb81c0a5291381c0a3293381c0a1296381c09f29a381c09e2a1381c09d2a54562ae070274ea1188c381c09d3aa46a34e070274eb31c8e381c09d3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨208,216,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27160 :=
  Segment.checked (readColumns 256 0x246e0702854262391381c09f4f978e42e0702793c5b390b81c09c4e15ce40e070269345438fb81c0994c944e3ce07025d2e4e38e381c0964b130e36e0702552a4938cb81c0944a11ce2ee070249244438ab81c09148908e24e0702e170904810121ee0702e1708f4799cce3e586381c0b85c23d1e3d484b81c0b75ba391c3b482381c0cc662dd6e8d468e5600e07032d96b65b231183857d381c0ce631fcfe37479b81c0d5630d8dd0e07036d92353680d05b433171381c033274381c032276381c032278b81c03227ab81c03227cb81c03227eb81c032280381c032282381c033283b81c034285381c034287381c035288b81c03628a381c03828b381c03928cb81c03a28db81c03c28eb81c03e28fb81c040290b81c042291381c044291b81c046292381c049292381c04c292381c04f292381c052291b81c055291381c058290b81c05c28fb81c06028eb81c06328d381c06728c381c06c28ab81c070289b81c074288381c079287381c07e286381c083285381c088284381c08e283381c093281b81c099280b81c09f27f381c0a527db81c0ac27c381c0b327a381c0bb2783b1d8e874381c0c4474b81c0d020000000000000000000000000000000000000000006e3385c4e07032c9cee0703289d4e0703289dce07032c9e2e0703349e8ea75381c0d037b3add6e07034cdeceb75b95cae0703651e8e817b3945eee07036c9f0e07035c9f2e0703509f4e0703449f4e0703389f6e07032c9f8e0703209f8e0703149fae07030c9fae0703009fae0702f49fce0702ec9fce0702e09fce0702d89fce0702cc9fce0702c49fae0702bc9fae0702b09fae0702a89f8e0702a09f8e0702989f6e0702909f6e0702889f4e0702809f2e0702789f0e0702749eee07026c9eae0702689e8e0702609e6e07025c9e2e0702589e0e0702549dce0702509d8e07024c9d4e0702489d0e0702449cee0702449c8e0702409c4e07023c9c08f16ea3c5b48f16ba3c5a68f167a3c5949016224457a9315aa5455c97176381c0da27db81c0d2282b81c0cd287381c0c928ab81c0c628e381c0c3291381c0c0293b81c0be296b81c0bb299381c0b929bb81c0b729db81c0b629fb81c0b42a1b81c0b32a3b81c0b12a5b81c0b12a7b81c0b02a9381c0af2aab81c0af2ac381c0af2adb81c0af2af381c0b02b0b81c0b02b1b81c0b12b3381c0b22b4381c0b32b5381c0b52b5b81c0b72b6b81c0b92b7381c0bb2b7b81c0bd2b8381c0c02b8381c0c22b8b81c0c52b8b81c0c82b9381c0cb2b9381c0ce2b8b81c0d12b8b81c0d42b8b81c0d82b8381c0db2b7b806dee31b6b9c6d8ec1b5bc06d2f51b3be86cb001b1c146c10b1aec51c6e07036ceb11d76399cce0703492a727783a1d0e07035daecd5a54cde8ea75381c0d56ab295eeeb75b81c0d46a31d1f4ed76b81c0d369b151faee77381c0d26930d1feef77b81c0d168b05204f178b81c0d0682fd20af279381c0bd383bcde6e0703359ac4622e9612f47a381c0b8386381c0b6287381c0b3288381c0b1289b81c0ae28ab81c0ac28c381c0a928d381c0a728eb81c0a5290381c0a4291b81c0a2293b81c0a0296381c09f29a381c09d2a1381c09c2a5c562ae070270ea3188c381c09d3ab46e36e070274eb51d8eb81c09d3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨216,224,192,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 27286 :=
  Segment.checked (readColumns 256 0x244e0702954a69391381c0a351994e42e0702854262390b81c09f4f978e40e0702793c5b38fb81c09c4e15ce3ce070269345438eb81c0994c948e36e070261304f38d381c0964b130e30e0702552a4a38b381c0944a120e28e07024d2645388b81c0b95ca492444487381c0b95ca452242485b81c0b85c2412040484381c0b85c23d1e3e481b81c0cc662e1708f478f55fce07033198b75ba391c3b57cb81c0d063201003a478b81c0d6630e4dc8e07037994383688dc5b636171b81c036274381c035276b81c035278b81c03527ab81c03527cb81c03527eb81c035280b81c036282381c036284381c037285b81c037287381c038288b81c03928a381c03a28bb81c03c28cb81c03d28e381c03f28f381c041290381c042291381c044291b81c047292b81c049293381c04c293b81c04e293b81c051293b81c054293b81c057293381c05b292b81c05e292381c062291381c06628fb81c06a28e381c06e28cb81c07228ab81c077289381c07b287b81c080286381c085285381c08a284381c090282b81c095281381c09b280381c0a127eb81c0a727d381c0ae27bbd1e8f178badd6e0702d55e6f0783b9dce974b81c0bd577381c0c7273381c0d4200000000000000000000000000000000000000000006fb405c8e0703389d0e0703349d8e0703389dee0703409e6e0703489eaea75381c0d537aba9d4e572b81c0da47ab9c5ece017bb81c0d927c381c0d627cb81c0d227d381c0cf27db81c0cc27e381c0c927eb81c0c627eb81c0c427f381c0c127f381c0be27fb81c0bb27fb81c0b927fb81c0b627fb81c0b427fb81c0b127fb81c0af27fb81c0ac27fb81c0aa27fb81c0a827f381c0a627f381c0a327f381c0a127eb81c09f27e381c09d27db81c09b27d381c09a27cb81c09827c381c09727bb81c09527ab81c09427a381c093279381c092278b81c091277b81c090276b81c08f275b81c08e274b81c08d273b81c08c272b81c08c271381c08b27022c5ba8b16d2285ac8a16922859c8b1642305828d15d2385668f178381c0d855a48dfae0703454099383b81c0cd287b81c0c928b381c0c528e381c0c2291381c0bf294381c0bc296b81c0ba299381c0b729bb81c0b529db81c0b229fb81c0b02a1b81c0af2a3b81c0ad2a5b81c0ac2a7381c0ac2a9381c0ab2aab81c0ab2ac381c0ab2adb81c0ab2af381c0ac2b0381c0ad2b1b81c0ad2b2b81c0ae2b3b81c0b02b4b81c0b22b5b81c0b42b6381c0b72b6b81c0b92b7381c0bb2b7b81c0be2b8381c0c02b8381c0c32b8b81c0c62b8b81c0c92b8b81c0cc2b8b81c0cf2b8b81c0d22b8381c0d52b8381c0d92b7b81c0dd2b73806dae51b63a46d6ee1b4bc86cef71b2bf46c7021b04206bb1272b81c0d83acc6dd8e673381c0d14aa48de0e874381c0cd4a74b5e6e974b81c0d56ab295eceb75b81c0d46a3211f2ec76381c0d369b191f8ee77381c0d2693111fcef77b81c0d168b09202f078381c0d068301206f178b81c0cf67b198cbd582bc9e4e0703399cc562aed610f47a381c0b93853d5eae0702dce18e0702d0a1ce0702c8a20e0702bca26e0702b4a2ae0702aca2ee0702a4a34e07029ca3ae070294a40e07028ca46e070284a50e070280a5ce070278a76e070274a8d1389b81c09e3a6c5a2ce070278ea5198cb81c09e3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨216,224,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27135 :=
  Segment.checked (readColumns 256 0x91381c0a4521a0e44e0702894464390b81c0a050180e42e0702793c5c390381c09d4e964e3ee07026d365638f381c09a4d14ce3ae070261305038e381c0974b934e34e0702552a4a38c381c0944a120e2ce07024d264638a381c0b95ca492444488b81c0b95ca452242487b81c0b85c2412040485b81c0b85c23d1e3e484381c0b75ba391c3c482381c0cc662dd6e8e470ed5fee07033198c763b158ac2612dd6e8d468e61f2e070341867e3f0e11e2e0703598a37372381c0dd648d8da23516d8d05c4e0700d09d0e0700cc9d8e0700cc9e2e0700cc9eae0700cc9f2e0700cc9f8e0700cca00e0700cca06e0700d0a0ee0700d0a14e0700d4a1ae0700d8a20e0700dca26e0700e0a2ce0700e8a30e0700eca36e0700f4a3ae0700fca3ee070100a42e070108a44e070114a46e07011ca48e070128a4ae070130a4ae07013ca48e070148a48e070158a46e070164a42e070170a40e070180a3ae070190a36e0701a0a30e0701b0a2ce0701c4a26e0701d4a20e0701e8a1ce0701fca18e070210a14e070224a0ee070238a0ae070250a06e070268a00e0702809fae0702989f4e0702b49eee0702d09e6e0702f09deeb75b9dcee0703191cee07035080000000000000000000000000000000000000000001bad0171b81c0ce274381c0cd275b81c0ce277381c0cf279381c0d227a3a9d4e070354de8ea75395cae0703691e6e717a3805eae0703689ece0703589eee07034c9f0e0703409f2e0703349f4e0703289f4e07031c9f6e0703109f6e0703089f8e0702fc9f8e0702f09f8e0702e89f8e0702dc9f8e0702d49f8e0702cc9f8e0702c09f8e0702b89f8e0702b09f8e0702a49f6e07029c9f6e0702949f4e07028c9f2e0702849f2e07027c9f0e0702749eee0702709ece0702689e8e0702649e6e0702609e4e0702589e0e0702549dee0702509dae07024c9d6e0702489d2e0702449cee0702409cae0702409c6e07023c9c08e16fa385b88e16ca385ac8e16923859c8e164a3c5869015e24456a93156a545e0e0703609fce070344a0ee070330a20e070324a2ee070314a3ae070308a46e0702fca52e0702f4a5ce0702e8a66e0702e0a70e0702d8a78e0702d0a82e0702cca8ae0702c4a92e0702c0a9ae0702bcaa0e0702bcaa8e0702b8aaee0702b8ab4e0702b8abae0702b8ac0e0702b8ac4e0702bcacae0702bcacee0702c0ad2e0702c8ad6e0702d0adae0702d8adce0702e0adee0702e8ae0e0702f0ae2e0702fcae4e070304ae6e070310ae6e07031cae6e070324ae6e070330ae6e070340ae6e07034cae6e070358ae4e070368ae4e070378ae2e11b83986dcea1b6bbc6d6f31b53e06d0fe1b340c6c7091b0449cae070360eb91b76399cce0703452af24783a1d0e0703312a32e7a3a9d4e070355aac95a24f9eeeb75b81c0d46a31d5f4ed76b81c0d369b151faee77381c0d26930d1feef77b81c0d168b05204f178b81c0cf67af9208f279381c0ce673158abc583bcde6e0703359ac4622e9612f47a381c0b8385bd5eae0702d8e1ae0702cca20e0702c4a24e0702b8a28e0702b0a2ce0702a8a32e07029ca36e070298a3ce070290a42e070288a48e070280a52e07027ca5ce070274a74e070274a8f1389b81c09d3a745e2ee070274ea7198cb81c09d3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨208,216,224,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 26625 :=
  Segment.checked (readColumns 256 0x8c381c0a8541c0e30e0702954a6a38bb81c0a351998e2ee070285426238b381c09f4f978e2ae0702793c5b38ab81c09c4e15ce28e0702693454389b81c0994c948e22e0702f178984c13d220e0702f178974b93521ce0702ed76954a929218e0702e974944a121214e0702e9749349919210e0702e57292491acd644582b81c0b95ca452242480b81c0cd66b0d86b95ca45224167eb81c0c961a05023f47c381c0d061a05023e479381c0d5620f0dd0e070371903b3678e85b2391700e05cce0700e09d6e0700dc9dee0700dc9e6e0700dc9eee0700dc9f6e0700dc9fce0700dca04e0700dca0ae0700e0a10e0700e4a18e0700e4a1ee0700e8a22e0700eca28e0700f0a2ee0700f8a32e0700fca38e070104a3ce07010ca40e070110a44e070118a48e070124a4ce07012ca4ee070134a50e070140a52e07014ca54e070158a54e070164a54e070170a52e070180a50e07018ca4ee07019ca48e0701aca42e0701c0a3ae0701d0a32e0701e0a2ae0701f4a22e070208a1ce07021ca16e070234a10e070248a0ae070260a04e0702789fee0702909f6e0702ac9f0e0702c89e8e0702e89dee0703109d2e773391c8e0703410024717191c446470d191c246450719041463d0418e40c6350318bc0c629041884184000000000000000000000000000000001c0d6171b81c0d6272381c0d8271381c0db20000072b81c0db273b81c0d8274381c0d5275381c0d2275b81c0cf276381c0cd276b81c0ca277381c0c8277381c0c5277b81c0c2278381c0c0278381c0bd278b81c0bb278b81c0b8279381c0b6279381c0b3279381c0b1279381c0af279381c0ac279381c0aa279381c0a8279381c0a5278b81c0a4278381c0a2278381c0a0277b81c09f277381c09d276b81c09c276381c09a275b81c099274b81c097274381c096273b81c095272b81c094271b81c093271381c09226fa445ba9116da405b09016aa3c5a28f166a3c5908f16123c5768f15aa3c5d8e0703695e9037db81c0d96cb59acd454a4960ae0703394495387381c0c928ab81c0c628e381c0c2291381c0bf294381c0bb296b81c0b7299381c0b429bb81c0b029e381c0ab2a0381c0a82a2381c0a52a4381c0a32a6381c0a22a8381c0a12a9b81c0a12ab381c0a12ad381c0a22aeb81c0a22afb81c0a32b1381c0a42b2b81c0a52b3b81c0a62b4b81c0a82b5b81c0aa2b6b81c0ad2b7b81c0af2b8381c0b12b8b81c0b42b9381c0b72b9b81c0b92ba381c0bc2bab81c0bf2bab81c0c22bab81c0c52bab81c0c82bab81c0cb2bab81c0cf2bab81c0d22bab81c0d52ba381c0d92b9b81c0dd2b93846e2e51b83a86deef1b6bd46d6fb1b4c006cf0971b81c0db3b2445d4e070344ec31977b81c0cc3aec81e4e070320eb3277b3cde6f0783add6e070315aa92f7c381c0c23a5ce5f6e070300dfce0702fca00e0702f4a04e0702eca0b00803edf6f279381c0cd66ae9a0ee07033198b8384bf9fcf47a381c0cc662dd61700803d5eae07032d96b5586381c0b4287381c0b22883e1f0e0702c0e24f97cb81c0ae389be5f2e0702b0e2afa7d381c0aa38bb81c0a828cb81c0a728db81c0a528e381c0a528f381c0a5290b81c0a5291b81c0a6292b81c0a6294381c0a72a4cba5d148a381c0a74) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨208,216,224,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 26103 :=
  Segment.checked (readColumns 256 0x232e07029d4e8b459b9232e0702954a6938c381c0a251190e2ee070281406038bb81c09e4f170e2ce0702753a5938ab81c09b4d954e28e0702653252389b81c0984c140e24e0702f178974b935220e0702ed76964b12d21ee0702e974944a12121ae0702e9749349919214e0702e5729249111210e0702e57291489a8d442582b81c0cc662e1709048101602e07033198c2612e1708f478f99fae070329807f3f8f51f0e070341823b379381c0d5618e8dd0e07036d8e393678e05b0371700d85cae0700d89d4e0700d49dee0700d49e6e0700d49ece0700d49f4e0700d49fce0700d4a02e0700d4a08e0700d8a10e0700d8a16e0700dca1ce0700e0a22e0700e4a26e0700e8a2ce0700f0a30e0700f4a36e0700fca3ae070104a3ee070108a42e070110a44e07011ca48e070124a4ae07012ca4ce070138a4ee070144a4ee070150a4ce07015ca4ce070168a4ae070178a46e070188a42e070198a3ce0701a8a36e0701b8a30e0701c8a2ae0701dca24e0701f0a1ee070204a1ae070218a14e07022ca0ee070244a0ae07025ca04e0702749fee07028c9f8e0702a89f0e0702c49e8e0702e89e0ec763a1d0e07030d1d2e070340800000000000000000000000000000000000000000000001c0d6171b81c0d6271b81c0d8271381c0db200000071b81c0da272b81c0d7273381c0d4273b81c0d2274381c0cf274b81c0cc275381c0ca275b81c0c7275b81c0c5276381c0c2276381c0c0276b81c0bd276b81c0bb276b81c0b8277381c0b6277381c0b3277381c0b1277381c0af277381c0ad277381c0aa276b81c0a8276b81c0a6276381c0a5275b81c0a3275b81c0a2275381c0a0274b81c09f274381c09d273381c09c272b81c09b272381c099271381c09827025c5be9616ea545b69516ca505ac94169a4c5a09316624c59093161a4c5789315b25056095176381c0da5425cdf8e070348a0ce070334a1ee070324a2ce070318a3ae070308a46e0702fca52e0702f0a5ce0702e4a68e0702d8a70e0702cca7ae0702c0a82e0702b8a8ce0702aca94e0702a4a9ce0702a0aa2e070298aaae070298ab0e070294ab6e070294abce070294ac2e070298ac8e070298acce07029cad2e0702a0ad6e0702a8adae0702b0adee0702b8ae2e0702c0ae4e0702ccae6e0702d4ae8e0702e0aeae0702e8aece0702f4aeee070300aeee07030caeee070318af0e070324af0e070330aeee07033caeee07034caeee070358aece070368aeae070378aeae21b9b9c6e4eb1b8bc06def61b73f06d9021b4c29c6e07036cecd1375ba1d0e572b81c0d15b1c69dee07032cec12179b81c0c73adca1ece070310ead307cb81c0c23a74e9f8e070300dfefb7dbddeeef77b81c0be580b81c0bc281b81c0ba28340602fc7e3cde6e0703359ab9684381c0cc662dce14e07032d96b538640602f67b381c0ca652d161d02813ddeee07032592b258841208f87c381c0c8642f178b0688b81c0c763aed76b55aab9626f97cb81c0ac38abe9f4e0702a8e2efb7db81c0a838cb81c0a728d381c0a528e381c0a428f381c0a3290381c0a3291381c0a3292381c0a4293381c0a5294381c0a62a54be5f158ab81c0a64) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨216,224,224,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26649 :=
  Segment.checked (readColumns 256 0x8c381c09d28c381c099481d0e2ee07029d4e8b459b922ee070291486838b381c0a251190e2ae070281406038ab81c09f4f974e28e0702753a59389b81c09b4d958e24e0702693453388b81c0bd5ea653251487b81c0bc5e25d2e4e487381c0bb5da592c4c486381c0bb5da552a4a484b81c0ba5d2512848483b81c0ba5d24d2646482381c0cd66ae5729249111600e0703158081409091f8e0703318080401011eee070345823f378381c0d6618f4dc8e070379923c3680ec5b23a1700e85cce0700e49d6e0700e49dee0700e09e6e0700e09eee0700e09f4e0700e09fce0700e0a02e0700e4a0ae0700e4a10e0700e8a16e0700e8a1ce0700eca22e0700f0a28e0700f4a2ce0700fca32e070100a36e070108a3ce07010ca40e070114a44e07011ca48e070124a4ae070130a4ee070138a50e070144a52e070150a54e070158a54e070168a54e070174a52e070180a50e070190a4ee0701a0a4ae0701b0a44e0701c0a3ce0701d4a32e0701e4a2ae0701f8a22e07020ca1ce070220a14e070234a0ee07024ca08e070264a02e07027c9fce0702949f6e0702b09eee0702d09e6e0702f09dce0703189cce070350824919192c4c64b0e192c2864906191c0c6450119040063cff18e3fc634ff18bbfc628ff188c0461904100000000000000000000000000000000703645c4e0703689c0dd10000071b81c0db272b81c0d8273381c0d5274381c0d2274b81c0cf275381c0cd275b81c0ca276381c0c7276381c0c5276b81c0c2277381c0c0277381c0bd277b81c0ba277b81c0b8278381c0b5278381c0b3278381c0b1278381c0ae278381c0ac278381c0a9278381c0a7278381c0a5277b81c0a3277b81c0a2277381c0a0276b81c09e276381c09d275b81c09b275381c09a274b81c098274381c097273b81c096272b81c095272381c093271381c0922702445bc9116e2405b29016b23c5a68f1682385968e1632385808e15ca385668e178381c0d856a40dfae0703454e91383b81c0cd50250e20e070320a2ee070314a3ce070304a48e0702f8a52e0702e8a5ee0702d8a68e0702c8a72e0702b8a7ae0702a8a82e070298a8ce07028ca94e070288a9ae070284aa2e070280aa8e070280ab0e070280ab6e070284abce070284ac2e070288ac6e07028cacce070290ad0e070294ad6e07029cadae0702a4adce0702b0ae0e0702b8ae2e0702c4ae6e0702ccae8e0702d8aeae0702e0aeae0702ecaece0702f8aeee070304aeee070310aeee07031caeee070328aeee070334aeee070344aece070350aece070360aeae070370ae8e01b9b906e4e91b8bb86def41b73e86d9001b4c25cae070360ecf1175b81c0d03b245ddee07032cec31e79b81c0c73aec91ece070310eb12b7cb81c0c23a94cdf8e070300e8d407f381c0be380b81c0bc281b81c0bb282b81c0b9283b81c0cc662e0e12e07033198b7385b81c0cb65ad4e1ae07032994b3387381c0b2288381c0b02894160af97cb81c0ae489b81c0ac28abe9f4e0702a8e2cfb7db81c0a838c381c0a728d381c0a528db81c0a428eb81c0a428fb81c0a5290381c0a6290b81c0a7291381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨216,224,224,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 26011 :=
  Segment.checked (readColumns 256 0x232e070270a32e070269147338c381c0a6532613089449b1630e07029148864319d22ee070285426238b381c09f4f978e2ae0702793c5b38ab81c09c4e15ce28e0702693454389381c0bd5ea653251488b81c0bc5e261304f488381c0bb5da592c4c487381c0bb5da552a4a486381c0ba5d2512848485381c0ba5d24d2646483b81c0b95ca492444482381c0cd66b0d86be5f2e5729148909e02e0703197a7f3f9011f8e0703317c7e3f0f91eee0703457e3d378381c0d6610ecdc8e070375903a3678e45b0381700dc5cae0700dc9d4e0700d89dce0700d89e4e0700d89ece0700d89f4e0700d89fae0700d8a02e0700d8a08e0700dca0ee0700dca14e0700e0a1ae0700e4a20e0700e8a26e0700eca2ae0700f4a30e0700f8a34e070100a38e070104a3ce07010ca40e070114a44e07011ca48e070128a4ae070130a4ce07013ca4ce070148a4ee070154a4ee070160a4ce07016ca4ae07017ca46e070188a42e070198a3ee0701a8a38e0701bca30e0701cca2ae0701e0a24e0701f4a1ee070204a18e07021ca14e070230a0ee070248a08e070260a02e0702789fce0702909f6e0702ac9eee0702cc9e6e0702ec9deeb75b9dcee0703151cee07035080000022b13100000000000000000000000000000000000000000703645c4e0703649c0dc10000007036c5c6e07035c9c8e0703509cae0703449cce07033c9cee0703309d0e0703249d2e07031c9d2e0703109d4e0703089d6e0702fc9d6e0702f49d6e0702e89d8e0702e09d8e0702d49d8e0702cc9d8e0702c49d8e0702b89d8e0702b09d8e0702a89d8e0702a09d6e0702989d4e0702909d4e07028c9d2e0702849d0e0702809cee0702789cce0702749cae07026c9c8e0702689c4e0702649c09816fa5c5bc9616e2545b49416ba505aa9316924c59e93165a4858c92160a4c5769315a24c55c94178381c0d85325cdfce070344a10e070330a22e070320a30e070314a3ee070304a4ae0702f8a56e0702eca60e0702e0a6ae0702d4a74e0702c8a7ce0702bca86e0702b4a8ee0702a8a96e0702a0a9ee07029caa6e070294aace070294ab2e070290abae070290ac0e070290ac4e070294acae070294ad0e070298ad4e07029cadae0702a4adee0702acae0e0702b4ae4e0702bcae6e0702c8aeae0702d0aece0702dcaeee0702e4af0e0702f0af0e0702fcaf2e070308af2e070314af2e070320af2e07032caf2e070338af2e070348af2e070354af0e070364aeee070374aece11bab946e8ea1b9bbc6e4f51b83ec6dd011b6429cae070360ed31275b81c0cf3b3465e0e070328ec71f79b81c0c73afc99eef47a3c5e2eb75b81c0c46adcb5f4f87c3d9ecf379bb5dae070305eab347e381c0bf3a5505fee0702f4e02e0702eca08e0702e8a0ce0702e0a10e07033198b7385381c0cb65ad4e18e07032994b4387381c0c964ac8e2104823e1f0e07032190bc5e2c1a22e07031d8ebb5dab9226e0702b0a2afa7d381c0aa38b3edf6e0702a0e30fc7e381c0a738d381c0a528e381c0a428eb81c0a328fb81c0a3290381c0a3290b81c0a4291381c0a5291b81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨208,224,192,256,32768,98304⟩ := (cutF 65536 (cutF 49152 (cutB 224 b0_ok b1_ok) (cutB 224 (cutF 57344 b2_ok b3_ok) (cutF 57344 b4_ok b5_ok))) (cutF 81920 (cutF 73728 (cutB 224 (cutA 216 b6_ok b7_ok) b8_ok) (cutB 224 (cutA 216 b9_ok b10_ok) (cutA 216 b11_ok b12_ok))) (cutF 90112 (cutB 224 (cutA 216 b13_ok b14_ok) (cutA 216 (cutF 86016 b15_ok b16_ok) (cutF 86016 b17_ok b18_ok))) (cutB 224 (cutA 216 (cutF 94208 b19_ok b20_ok) (cutF 94208 b21_ok b22_ok)) (cutA 216 (cutF 94208 b23_ok b24_ok) (cutF 94208 b25_ok b26_ok))))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
