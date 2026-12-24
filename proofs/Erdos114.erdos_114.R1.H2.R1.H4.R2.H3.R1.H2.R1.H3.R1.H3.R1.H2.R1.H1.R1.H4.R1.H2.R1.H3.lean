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
def b0 : Box := ⟨208,224,256,288,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 28423 :=
  Segment.checked (readColumns 256 0x1e8e07032c9e8e07032c9e8e0703289eae0703249ece0703209f0e0703189f2e0703109f4e0703089f6e0702f5628e37e381c0b45a220df8e0702c9648337e381c0b0581fcdf6e0702b95c7b37d381c0ac561e0df2e0702ad567537bb81c0c562aa5527247ab81c0c4622a15070479b81c0c46229d4e6e477b81c0d26932d96c361a994c6c675b81c0d8691a8dc8e070379a668369a753a6626a9945c064174381c063276381c062278381c06127a381c06027c381c06027db81c05f27fb81c05f281381c05f283381c05f284b81c05f286381c060288381c060289b81c06028b381c06128cb81c06228e381c06328fb81c064291381c065292b81c066294381c068295b81c069297381c06b298381c06d299b81c06f29ab81c07129bb81c07429cb81c07629db81c07929eb81c07b29fb81c07e2a0b81c0812a1b81c0842a2b81c0882a3b81c08b2a4381c08f2a5381c0932a5b81c0972a6381c09b2a6c5a2ce070280e9d178bb81c0a43a7c5e2ee0702a4e9f178bb81c0ae3a7c5e2ee0702d0e9f41a0cce67178bbedf6e0702e5a9d178bbedf6e0702fd29d329945e2efb7dbd1e8ed76b81c0c67a6c8240f475381c0ce4a6c8642f672381c0d74a6be4698f61a5bbc694e21a4381c0db2a3b81c0d72a3381c0d32a2b81c0d02a1b81c0ce2a1381c0cb2a0381c0c929fb81c0c729eb81c0c529db81c0c329cb81c0c229c381c0c029b381c0bf29a381c0be299381c0bd298381c0bc297381c0bc296381c0bb295381c0bb293b81c0bb292b81c0bb291b81c0bb290381c0bb28eb81c0bc28cb81c0bd28b381c0be289b81c0c0287b81c0c1286381c0c3284381c0c6282b81c0c8280b81c0cb27f381c0ce27d381c0d127b381c0d5279381c0d9276b81c0de20000000000000000000073381c0d7276381c0d2278381c0ce27a381c0cb27c381c0c727db81c0c427f381c0c0280381c0bd281381c0ba282381c0b7283381c0b3284381c0b0284b81c0ad285381c0aa285b81c0a7286381c0a4286381c0a0286381c09e286381c09b285b81c099285b81c097285381c095285381c093284b81c091284381c08f283b81c08d282b81c08b282381c08a281381c088280b81c08627fb81c08527eb81c08327d381c08227c381c08127ab81c07f279381c07e277b81c07d275b81c07c273b81c07b2701e45a6781659dc59477174b81c0dc66a894476479b81c0d46828d467647db81c0c6632ad5690481d5602e0703198cab559d520ee0703198cab559d521ae0702ad5675389381c0ab559d4e2ee0702ad567538e381c0ab559d4e42e0702ad5676392b81c077294b81c079296b81c07a298381c07c29a381c07d29bb81c07f29d381c08129eb81c0832a0381c0852a1b81c0872a2b81c0892a4381c08b2a5381c08d2a6381c08f2a7b81c0912a8b81c0942a9381c0972aa381c09a2aab81c09d2ab381c0a02abb81c0a32ac381c0a62acb81c0a92ad381c0ac2ad381c0af2ad381c0b32adb81c0b62adb81c0b92adb81c0bc2adb81c0c02adb81c0c32ad381c0c62ad381c0ca2acb81c0cd2ac381c0d12abb81c0d52ab381c0d92aab81c0de2a9ba46a4f11a83d869b22913e1c4e07037129722913e9cce070359290fd74b81c0d23a2c01d6e07033ce850377381c0cd39fc1ddee07032ce750c78b81c0ca39ac45e4e070324e5d1a79381c0c9379b81c0c9279b81c0c9279b81c0ca279b81c0cb279b81c0cc279b81c0cc27a381c0cd27a381c0cd27a381c0cd27ab81c0cc27ab81c0cb27b381c0cb27b381c0ca27b381c0ca27b381c0ca27b381c0ca27b381c0ca27b381c0ca27b381c0cb27ab81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨208,224,256,288,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27325 :=
  Segment.checked (readColumns 256 0x7d381c0c527cb81c0c527cb81c0c527cb81c0c527d381c0c527d381c0c527db81c0c427db81c0c427e381c0c34ea24df8e07030d4c944a2051f8e07030d5a954a9f11f8e07030d66954a9dd1f6e07030d70a753a592c7457d381c0c35eaa954974b9c15f2e07031582ac5625d2e6d57c381c0c861ae170ad56a5d2e6b67ab81c0cc62b0180ba5d2b95c974b9a1de6e0703458c66377b81c0d564190dd6e0703659662372381c0de662592c604669785a45d16e9705cae07016c9d4e0701689dce0701649e4e0701609ece0701609f2e0701609fae07015ca00e07015ca06e07015ca0ee070160a14e070160a1ae070160a20e070164a26e070168a2ce07016ca32e070170a38e070174a3ee070178a44e07017ca48e070184a4ee07018ca54e070190a58e070198a5ee0701a0a62e0701aca66e0701b4a68e0701c0a6ce0701cca70e0701d8a74e0701e4a78e0701f0a7ce0701fca80e07020ca84e070218a88e070228a8b1289381c08e3a344e26e070248e8f1389b81c0973a445228e070270e93148a381c0a13a4c5228e070298e933b9dcba5d148a381c0ab5a445228fa7d381c0b14a44ba5d148a3e9f4e0702dd6912391bf9eae0702f528f2492405dee07031128f0474b81c0cc3a3c15cae07035ce8f031a33fc68af91a23bc686e51a1380682e07036ca7ee070360a7ce070354a7ae07034ca76e070344a74e07033ca70e070334a6ee070330a6ae070328a68e070324a64e070320a60e07031ca5ce070318a58e070318a56e070314a52e070314a4ce070314a48e070310a44e070314a40e070314a3ae070314a34e070318a2ee07031ca28e070324a20e070328a1ae070330a14e070338a0ce070340a06e0703489fee0703549f8e07035c9f0e0703689e8e0703789dee21000000000000000000000007035c5cce0703449d4e0703349dce0703249e2e0703149e8e0703089ece0702fc9f0e0702ec9f4e0702e09f8e0702d49fae0702c89fee0702bca00e0702aca02e0702a0a02e070294a04e07028ca04e070284a04e070278a02e070270a02e070268a00e070260a00e0702589fee0702549fce07024c9fae0702449f6e0702409f4e0702389f2e0702309eee07022c9eae0702289e6e0702209e0e07021c9dce0702189d6e0702149d0e0702109c8e07020c9bc8216a204592801619fc5807e175381c0db5f9f8de8e070359829f4f9f51f8e0703418aa1509f5206e07032190af57a592c7d585381c0c763ab95c954a9f1620e07031d8eae571f122ae0702b95c7c38db81c0ae571f0e40e0702b95c7c392b81c0ae571f0e52e0702bd5e7d396b81c0af579f8e62e070200a6ae070204a70e07020ca78e070214a7ee070218a84e070220a8ae070228a90e070230a96e070238a9ce070240aa0e070248aa4e070250aaae070258aaee070264ab0e07026cab4e070278ab6e070284abae070290abce07029cabee0702a8ac0e0702b4ac0e0702c0ac2e0702ccac2e0702d8ac4e0702e4ac4e0702f0ac4e070300ac4e07030cac2e070318ac2e070324ac0e070334ac0e070344abee070350abce070360abae070374ab6e41ad3bc6b0f61ab3f46a90171b81c0dc3a8c15cce070354e9d2b95c25d2e0703452972b95c31d6e07033928f2b95c41dae070331287379bcb2591577b81c0ca59ec6de2e070324e6d2479381c0c8379b81c0c727a381c0c727ab81c0c727b381c0c727bb81c0c727c381c0c827c381c0c827cb81c0c827d381c0c727d381c0c727db81c0c627db81c0c527e381c0c527e381c0c427eb81c0c327eb81c0c327eb81c0c327eb81c0c327eb81c0c427e381c0c427e381c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨208,224,288,320,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28407 :=
  Segment.checked (readColumns 256 0x7ab81c0cc27a381c0cc279b81c0cd279b81c0cd279381c0ce278b81c0ce278381c0cf277b81c0cf277381c0d0277381c0d1277b81c0d1277b81c0d2277b81c0d251a60de0e0703495e8e378381c0d35aa20ddee07034d7683377b81c0d4601fcddae070359887c375b81c0d8639e4dd0e07036d94a0501d91c6e0703799a743671c45a66f16e1b85c8e0701b09d2e0701ac9dae0701a89e0e0701a49e6e0701a09eee07019c9f4e0701989fae070198a00e070198a08e070198a0ee070198a14e070198a1ae070198a20e070198a26e07019ca2ce0701a0a32e0701a0a38e0701a4a40e0701a8a46e0701b0a4ce0701b4a52e0701b8a58e0701c0a5ee0701c8a62e0701d0a66e0701d8a6ae0701e4a70e0701eca74e0701f8a78e070204a7ce070210a80e07021ca84e070228a88e070234a8ce070240a90e070250a94e07025ca99168b381c09b3a745e2ee07027ce9f178bb81c0a43a846230e0702a0ea3188c381c0ad3a8c6230e0702c8ea543a1cd66b198cbf1f8e0702e1aa5359ac6632fc7e381c0be5a94d66b198cbf1f8ee77381c0c56a8c8642f275b81c0cd4a8c8a44f472381c0d74a8bdc6a0f51a83b469ee01a7381c0d92a6b81c0d52a6381c0d12a5b81c0cd2a5381c0ca2a4381c0c72a3b81c0c52a3381c0c22a2381c0c02a1b81c0be2a1381c0bc2a0381c0ba29f381c0b829eb81c0b729db81c0b529cb81c0b429bb81c0b329b381c0b229a381c0b1299381c0b0298381c0af296b81c0ae295b81c0ae294381c0ad292b81c0ae291381c0ae28fb81c0ae28e381c0af28cb81c0b028b381c0b1289b81c0b2287b81c0b3286381c0b5284b81c0b6283381c0b8281b81c0ba280381c0bc27e381c0bf27cb81c0c227b381c0c4279b81c0c7278381c0cb276b81c0ce275381c0d2273b81c0d5272381c0dd6eb6db6d947138040000000000000000001bad5173381c0cb275b81c0c6277b81c0c1279b81c0bc27b381c0b827c381c0b427d381c0b027db81c0ad27e381c0aa27eb81c0a727f381c0a527f381c0a227f381c0a027f381c09d27f381c09b27eb81c09927eb81c09727e381c09427db81c09227d381c09127cb81c08f27bb81c08d27ab81c08b279b81c08a278b81c088277381c086275b81c085274381c083272381c08226ea005a07f1651f85907d174381c0dc65a91487c479381c0d666a91487b47cb81c0c763ab55a944a1e9600e07031d8ead569e920ce07031d8ead569e5216e0702b15878388b81c0ac561e0e2ce0702b1587838d381c0ac561e0e3ee0702b55a79391b81c079294381c07a296381c07b298381c07c29a381c07d29c381c07e29db81c07f29fb81c0812a1381c0832a2b81c0842a3b81c0862a5381c0882a6381c08a2a7b81c08c2a8b81c08e2a9b81c0912aab81c0932abb81c0962ac381c0992acb81c09b2adb81c09e2ae381c0a12aeb81c0a42af381c0a72afb81c0ab2afb81c0ae2b0381c0b12b0381c0b42b0b81c0b82b0b81c0bb2b0b81c0be2b0b81c0c22b0381c0c52b0381c0c92b0381c0cd2afb81c0d12af381c0d52af381c0da2aeb8c6b8ee1ad3c86b32592bc9c4e0703712af2592bcdcee0703512aaf476b81c0cf3a9c6632fc7e3b9dce07032d6a3188c3f1f8e07032129d178bbedf6e070315299168b3edf6e070309293148a381c0c03a344e26e0702fce871188b81c0be39fc3e1ee0702f4e750d86b81c0bc39a42a14e0702f0e571784b81c0bc382b81c0bc281381c0bd280381c0be27f381c0bf27eb81c0c127db81c0c327cb81c0c427c381c0c627bb81c0c827bb81c0c927bb81c0ca27b381c0ca27b381c0ca27ab81c0ca27ab81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨208,224,288,320,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27195 :=
  Segment.checked (readColumns 256 0x7db81c0c627d381c0c627cb81c0c727c381c0c827bb81c0c827b381c0c927ab81c0ca27a381c0cb279b81c0cc279381c0cd279381c0ce279381c0cf279381c0d04ba44de2e0703454885378b81c0d2559fcde0e07034d627b377b81c0d45b1dcddce07035974974b9cd1d8e0703617c974b9c11d2e07036d84984c1b91c6e0703798a6b3641a459e6716b9945c064173381c062275381c061277381c060278b81c05f27a381c05f27c381c05e27db81c05e27f381c05e280b81c05d282381c05e283b81c05e285381c05e286b81c05f288381c05f289b81c06028b381c06128cb81c06228e381c06328fb81c064290b81c066292381c067293b81c069295381c06b296381c06e297381c070298381c073299381c07529a381c07829b381c07b29c381c07e29db81c08129eb81c08529fb81c0882a0b81c08c2a1c4622e07023ce8b1289381c0933a3c4e26e07025ce91148a381c09c3a54562ae070280e9744a24f67b30984562ae070295a97158ab81c0aa3a64c663168b3edf6e0702bd6993198c5a2cfb7db81c0b55a64c663168b3edf6ed76b81c0bc6a64964afe78381c0c34a649a4d0175381c0cb4a6409cae070358e99001a5bf4694f61a53ac692e11a4381c0dc2a3b81c0d82a3381c0d42a2b81c0d12a2381c0cf2a1b81c0cc2a1381c0ca2a0b81c0c729fb81c0c529f381c0c429eb81c0c229db81c0c029d381c0bf29c381c0bd29b381c0bc29ab81c0bb299b81c0ba298b81c0b9297b81c0b8296b81c0b8295b81c0b7294b81c0b7293381c0b7291b81c0b7290b81c0b728f381c0b828db81c0b928c381c0b928ab81c0ba289381c0bb287b81c0bd286381c0be284b81c0c0283381c0c1281b81c0c3280381c0c527e381c0c727cb81c0c927b381c0cc279b81c0ce278381c0d1276b81c0d4275381c0d7274381c0d9272b81c0dd271380400000000000000000000001c0c9172b81c0c3274381c0be275b81c0b9276b81c0b5277b81c0b2278381c0af278b81c0ac279381c0aa279b81c0a7279b81c0a5279b81c0a2279b81c0a0279b81c09e279381c09c278b81c09a278b81c098277b81c096277381c095276381c093275b81c092274381c090273381c08f271b81c08d26fa305b28b16722458a8816021857a85174b81c0db5da14de6e07035d7aa150a111f6e07034980a25120d204e07032988a45220d210e07032592b158a69348e47209a1ce07032592b158a05228e0702c1608038cb81c0b058200e3ce0702c1607f391b81c0b0581fce4ee0702c1607f396381c0b058200e60e070204a6ae070208a72e07020ca7ae070210a80e070214a88e070218a8ee070220a94e070224a9ae07022caa0e070234aa4e07023caaae070244aaee07024cab2e070254ab6e07025cabae070268abce070274ac0e07027cac2e070288ac4e070294ac6e0702a0ac8e0702acacae0702b8acce0702c4acce0702d0acee0702e0acee0702ecacee0702f8acee070308acee070314acee070324acee070330acce070340acae070350acae070364ac8e01b1ba86c4f31b03e06bd2c963e9c6e07036d2b92c963f1cee07034d2b4fe75b81c0ce3ac401dee070328ead0279381c0c73a9c15ece070310ea3087cb81c0c23a742df8e070300e950f7f381c0be3a34b2591f8fc6633137fb81c0bd6a146600e0702f0e792080381c0bb380381c0bb280381c0bb280381c0bb280381c0bc27fb81c0bc27fb81c0bd27fb81c0be27f381c0bf27f381c0c027f381c0c127f381c0c227eb81c0c327eb81c0c327eb81c0c327e381c0c327e381c0c427db81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨208,216,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27890 :=
  Segment.checked (readColumns 256 0x80b81c0be280381c0be280381c0be280381c0be280b81c0be280b81c0bd280b81c0bd280b81c0bd4d9f0e02e0702f5468d469d9202e0702f5528d469c5202e0702f55e8e471b5200e0702f56aa351a41206a580381c0bc5da994c91489995fee07030582b259289446457eb81c0c160ac562a1509855f6e07031984b65b2a954914897d9f2e07032d865d37b381c0d062a41205a479381c0d463a412058476b81c0d864a412057472b81c0dd65954da25416d9485c6e0701449d0e0701409d8e0701409e0e07013c9e8e07013c9f0e0701389f6e0701389fee070138a04e070138a0ae070138a10e070138a18e07013ca1ee07013ca24e070140a2ae070144a2ee070148a34e07014ca3ae070154a40e070158a44e070160a4ae070164a4ee07016ca54e070174a58e07017ca5ce070188a60e070190a64e07019ca66e0701a8a6ae0701b0a6ee0701c0a72e0701cca76e0701d8a78e0701e4a7ce0701f4a811088381c0813a0c4220e070214e851188b81c0893a1c4622e070238e871188b81c0933a1c4622e070260e87369b4aa551188b81c09d5a1caa551188b81c0a24a1caa551188c1208f87c381c0a86a149a4d0a7f381c0ae4a143df0e0702d0e851179b81c0bb3a1445dee070308e850e75b81c0ca3a1429cce070354e85051a0bfc680f71a03b467ee719f38867ae019e381c0dd29db81c0da29d381c0d829c381c0d729bb81c0d529b381c0d329a381c0d2299b81c0d1298b81c0d0298381c0cf297381c0ce296381c0ce295b81c0cd294b81c0cd293b81c0cc292b81c0cc291b81c0cc290381c0cc28f381c0cd28e381c0cd28cb81c0ce28b381c0cf289b81c0d0288381c0d1286b81c0d2285381c0d4283b81c0d6282381c0d7280381c0d927eb81c0db27cb81c0dd27b3805e2e310000000000000000000000071b81c0d3273b81c0ce275381c0cb276381c0c7277381c0c4278381c0c1279381c0be27a381c0bb27ab81c0b827bb81c0b527c381c0b227cb81c0af27cb81c0ac27d381c0a927d381c0a727db81c0a527db81c0a227d381c0a027d381c09e27d381c09c27cb81c09b27cb81c09927c381c09727bb81c09527b381c09427ab81c092279b81c091279381c090278381c08e277381c08d276381c08c275381c08b274381c08a272b81c089271381c08826fa205b287168a1858e851602145d0e070371768437a381c0d65ba10dfae0703496a84382b81c0cd5ba10e16e0703197aa150a11224e07032592b25926d368358c381c0b25926d368348eb81c0b158a69348e47209646e0702c5629a4d2391c82594381c0b158a08e58e0702c56282398b81c0b158a08e6ae0702c9648339cb81c0b259210e7ae0702cd66853a0381c0872a2381c0882a3b81c08a2a5381c08c2a6b81c08e2a8381c08f2a9b81c0912ab381c0932ac381c0952ad381c0972aeb81c09a2afb81c09c2b0381c09f2b1381c0a22b1b81c0a42b2381c0a72b3381c0aa2b3b81c0ad2b3b81c0b02b4381c0b32b4b81c0b62b4b81c0b92b4b81c0bc2b4b81c0bf2b4b81c0c22b4b81c0c62b4b81c0c92b4b81c0cc2b4381c0d02b3b81c0d32b3381c0d72b2b81c0db2b23806c6e71b0bc06bef81aec01c4e070374eb70673b81c0d43ac431d4e070340eab1176b81c0cc3a8c59dee070324e9b1b79381c0c73a4485e6e070314e83287ab81c0c437bb81c0c327c381c0c227cb81c0c227db81c0c127e381c0c127eb81c0c127f381c0c127fb81c0c127fb81c0c1280381c0c1280b81c0c0280b81c0d06832190bf481381c0bf281381c0be281b81c0bd281b81c0bd281b81c0bd281b81c0bd281b81c0bd281b81c0be281b81c0be281381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨216,224,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27831 :=
  Segment.checked (readColumns 256 0x80b81c0be280381c0be280381c0bf280381c0bf280381c0bf280381c0bf280381c0c0280381c0c0280381c0c04a241208b45a09600e0703013a79380381c0c1521d0e00e070305549c4e2351a7057fb81c0c2571b0dfce07031166aa55285428e471a59fae0703156eb2592b55aa351a3d1e6677e381c0c85d18cdf4e07032d7a6137c381c0ce6023d1e5e47ab81c0d261a41205c478b81c0d562a41205a476381c0d963960dc6e07037996573689545b854171b81c053274381c052276381c051278381c05027a381c05027bb81c04f27db81c04f27f381c04f281381c04f282b81c04f284381c04f285b81c050287381c050288b81c05128a381c05228bb81c05328d381c05428e381c05628fb81c057291381c058292381c05a293b81c05c294b81c05e296381c060297381c062298381c065298b81c068299b81c06a29ab81c06d29bb81c07029c381c07429d381c07729e381c07a29f381c07e2a044220e070208e831088381c0863a144622e070228e871188b81c08f3a1c4622e07024ce871188b81c0983a1cda6d2a9544622e0702796872a9544622e07028d2872a954462304823e1f0e0702a5a852693429fae0702bd2850f7bb81c0b53a1445e4e0702f0e851077381c0c33a1435d4e070330e850972381c0d83a140c682fd1a03d067eeb19fb9467ce119eb81c0de29e381c0db29db81c0d929d381c0d729c381c0d529bb81c0d429b381c0d229ab81c0d1299b81c0cf299381c0ce298381c0cd297381c0cd296b81c0cc295b81c0cb294b81c0cb293b81c0cb292b81c0ca291b81c0ca290b81c0ca28fb81c0cb28e381c0cb28cb81c0cc28b381c0cd28a381c0ce288b81c0cf287381c0d0285b81c0d1284381c0d3282b81c0d4280b81c0d627f381c0d827db81c0da27c381c0dc27a381c0de2783845d4e610000000000000000000006db645c4e0703449cce0703349d2e0703249d6e0703149dae0703089dee0702fc9e2e0702f09e4e0702e09e8e0702d49eae0702c89ece0702c09eee0702b49f0e0702a89f0e07029c9f0e0702949f2e07028c9f0e0702849f0e07027c9f0e0702749eee07026c9eee0702649ece07025c9eae0702589e8e0702509e6e07024c9e4e0702449e0e0702409dee0702389dae0702349d6e0702309d2e07022c9cee0702289c8e0702249c08916ea205ae87166a185888515f2145d6e070369728437b381c0d65aa10dfce0703456884383381c0cc5b210e1ae07031578a05020d226e07032592b25926d368358cb81c0b25926d368348f381c0b158a69348e47209648e0702c56282394b81c0b158a08e5ae0702c56281399381c0b158a08e6ce0702c5628239d381c0b25920ce7ce070214a84e070218a8ae070220a90e070228a96e07022ca9ce070234aa2e07023caa8e070244aaee07024cab2e070254ab6e07025cabce070264ac0e070270ac2e070278ac6e070284ac8e070290acce070298acee0702a4ad0e0702b0ad2e0702bcad2e0702c8ad4e0702d4ad4e0702e0ad6e0702ecad6e0702f8ad6e070308ad6e070314ad4e070320ad4e070330ad2e07033cad2e07034cad0e07035cacee07036cacce01b239c6c6f01b0be06beff72381c0db3aec15d0e07034ceb50a75b81c0ce3abc3ddce07032cea91378381c0c83a8c5de4e070318e99349a471e8e07031128f349a489ece07030d281359aca9eee0703091f2e0703049f4e0703049f6e0703009f8e0703009fae0703009fce0703009fee070300a00e070300a00e070300a02e070300a04e070341a0bf381381c0bf281b81c0be281b81c0bd281b81c0bd281b81c0bc282381c0bc281b81c0bd281b81c0be281b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨208,216,288,320,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27700 :=
  Segment.checked (readColumns 256 0x80b81c0bf280381c0c027fb81c0c127f381c0c127eb81c0c227db81c0c327d381c0c427cb81c0c527cb81c0c627c381c0c727c381c0c84821cdf0e070329387c37bb81c0cb519dcdeee070331527237b381c0ce572391c6e47ab81c0d0599acde6e0703496e90481a11e2e0703517690481951dee0703597c63375b81c0d961180dcae0703758e5e3671705ac5b16f9645c8e0701609d0e07015c9d8e0701589e0e0701549e6e0701509eee0701509f4e0701509fae07014ca00e07014ca06e07014ca0ce070150a12e070150a18e070154a1ee070154a24e070158a28e07015ca2ee070160a34e070164a3ae07016ca3ee070170a44e070178a4ae070180a4ee070188a54e070190a56e070198a5ae0701a4a5ee0701b0a62e0701bca66e0701c8a6ae0701d4a6ee0701e0a72e0701eca78e0701fca7d0f87b81c0823a044220e070218e831088381c08a3a144622e070238e871188b81c0933a244a24e07025ce8b389c4ae571289381c09c5a34b2591389b81c0a14a3cb65b1389be5f2e07029968f2d96c4e2706833fdfef97cb81c0ac7a3ca2510a7cb81c0b34a3c35e8e0702e8e8f0d77b81c0c13a3c2dd6e070328e8f0773381c0d53a3c0868efb1a3bc868ce91a338c68ae070378a88e07036ca86e070360a86e070358a84e07034ca82e070344a80e07033ca7ee070334a7ce07032ca78e070324a76e070320a74e070318a70e070314a6ee070310a6ae070308a68e070304a64e070304a60e070300a5ce0702fca58e0702fca54e0702f8a50e0702f8a4ce0702f8a46e0702f8a40e0702f8a3ce0702f8a36e0702fca30e0702fca2ce070300a26e070304a20e070308a1ae07030ca14e070310a0ee070314a08e07031ca02e0703209fce0703289f6e0703309f0e0703389eae0703409e4e0703489dee0703509d8e0703589d2e070371b8d7373381c0dd2713804000000000000000000000001b6c81703085c6e0702f49cae0702e49cee0702d89d0e0702cc9d2e0702c09d4e0702b49d4e0702a89d6e0702a09d6e0702989d6e0702909d6e0702849d6e07027c9d4e0702789d2e0702709d0e0702689cee0702649cce07025c9c8e0702589c4e0702549c09316ea485b291169a405948f1612385788d174381c0dc5b230de6e07035d648c37e381c0d358230e06e070339608b385381c0c95aa81408a488381c0c05eaed76b85c2c562a452225e2ce07032994b45a2793c8858e381c0b45a2793c9349a1d642e0702cd6686393381c0b359a14e56e0702c96484398381c0b259210e68e0702c9648439cb81c0b259210e7ae0702cd66853a0b81c0862a2b81c0872a4b81c0882a6381c0892a7b81c08b2a9381c08d2aab81c08e2abb81c0902ad381c0922ae381c0942afb81c0962b0b81c0982b1b81c09b2b2381c09d2b3381c0a02b3b81c0a22b4b81c0a52b5381c0a82b5b81c0ab2b6381c0ae2b6b81c0b12b6b81c0b42b7381c0b72b7381c0ba2b7381c0be2b7b81c0c12b7b81c0c42b7381c0c82b7381c0cb2b7381c0cf2b6b81c0d32b6381c0d72b5b81c0dc2b53846d2eb1b43d06ccfb71381c0dd3b2c01cee07034cec70475b81c0cd3b04ce670777b81c0c84af4ce670979381c0c54adcce670c7ab81c0c14accd2690f7c381c0bf4aac49f4e0702f4ea5167e381c0bb3a7469fce0702e4e951f80381c0b83a249a02e0702dce753181381c0b7381381c0b6281b81c0b6281b81c0b7281b81c0b7282381c0b7282381c0b8282381c0b9282381c0ba282381c0ba282381c0bb282381c0bc282381c0bc281b81c0bc281b81c0bd281381c0bd281381c0be280b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨216,224,288,320,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 27654 :=
  Segment.checked (readColumns 256 0x81381c0bf280b81c0bf280381c0c027fb81c0c127f381c0c227eb81c0c327db81c0c327d381c0c427cb81c0c527c381c0c627c381c0c827bb81c0c927bb81c0ca4a210dece0703313c7b37b381c0cd529d8deae07033d548e471c51e8e0703415e6e379381c0d25a23d1e6a478381c0d45c19cddce07035d7865375381c0da60188dc4e0703798c603671785ac5c16f96c5c8e0701689d0e0701609d8e07015c9dee07015c9e6e0701589ece0701549f2e0701549f8e0701549fee070154a04e070154a0ae070154a10e070154a16e070158a1ce070158a22e07015ca28e070160a2ce070164a32e070168a38e070170a3ee070174a42e07017ca48e070184a4ee07018ca52e070194a56e07019ca5ae0701a8a5ee0701b4a60e0701c0a64e0701cca68e0701d8a6ee0701e4a72e0701f0a76e070200a7b0e87381c08339fc3e1ee07021ce811088381c08b3a144622e07023ce873f9fcf279369b4aa551188b81c0947a24de6f2b95c4a24e070261689379bcae571289381c09d5a2cae571289381c0a24a34b2591389be5f2e0702a168d2592c1204e0702b528d2894429f0e0702d128f0d79b81c0bb3a3c31dce07030ce8f0a75381c0cc3a3c19c8e070360e8f001a3be468cef1a339c68ae11a2b81c0dd2a2381c0da2a1b81c0d72a1381c0d52a0b81c0d22a0b81c0d02a0381c0ce29f381c0cc29eb81c0ca29e381c0c829db81c0c629cb81c0c529c381c0c429bb81c0c229ab81c0c1299b81c0c0299381c0bf298381c0be297381c0be296381c0bd295381c0bc294381c0bc292b81c0bc291b81c0bc290381c0bc28f381c0bd28db81c0bd28c381c0be28b381c0be289b81c0bf288381c0c0286b81c0c1285381c0c2283b81c0c3282381c0c5280b81c0c627f381c0c827e381c0c927cb81c0cb27ab81c0cd279381c0cf277b81c0d1276381c0d3274b81c0d5273381c0dc6e360dc4e0100000000000000000000000006cb1c5bcc11702f05c6e0702e09cae0702d49cce0702c89cee0702bc9d0e0702b09d0e0702a49d2e07029c9d2e0702949d2e07028c9d0e0702849d0e07027c9cee0702749cee07026c9cae0702649c8e0702609c4e07025c9c09516f2505b69316b2485a091163a3c57e8e15ca345d4e070369688d37ab81c0d658234dfae0703495c8d382b81c0ce57230e16e070321669f4fa2d222e07030176a351a2922ee0702d56a9f4fa2523ae0702d1689e4f24d2687591381c0b359a753a92492311886693b81c0b359a14e58e0702cd6685398b81c0b259210e6ae0702c9648439cb81c0b259210e7ce0702cd66853a1381c0862a3381c0872a4b81c0882a6b81c0892a8381c08b2a9b81c08c2ab381c08e2ac381c0902adb81c0922aeb81c0942b0381c0962b1381c0982b2381c09a2b2b81c09d2b3b81c09f2b4381c0a22b5381c0a52b5b81c0a82b6381c0ab2b6b81c0ae2b7381c0b12b7381c0b42b7b81c0b72b7b81c0ba2b8381c0bd2b8381c0c12b8381c0c42b8381c0c82b7b81c0cb2b7b81c0cf2b7381c0d32b7381c0d72b6b81c0dc2b63846d6ec1b53d46d0fb72381c0da3b3401d0e070344ec93399c09d8e0703312c53399c11e0e07031d2c13399c19e6e07030d2bb097bb81c0c03adcce670c7d381c0be4ac43dfae0702eceab137fb81c0ba3a8c5e02e0702e0e9d1b81381c0b73a4c8606e0702d8e872882381c0b5382b81c0b5282b81c0b5282b81c0b5282b81c0b5282b81c0b6282b81c0b7282b81c0b7282b81c0b8282b81c0b9282381c0ba282381c0bb282381c0bb281b81c0bc281b81c0bd281381c0bd281381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨208,216,256,288,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 29098 :=
  Segment.checked (readColumns 256 0x85381c0b3284b81c0b3284381c0b3284381c0b3284381c0b3491f0e0ee0702cd3475383b81c0b350a251270483b81c0b353a29146c483381c0c2612cd66ac562914868683381c0c2612cd66a35199560ae07030582a150989208e07030180a05017d206e0702fd7eaf57a793c5c581381c0bf5fa753a5a480381c0be5f271385847f381c0cf67af97c9b4d9595f6e07032188c160af57ab65b2a1508c461521f0e070339888b459491e8e0703498c8b459411dee07035d8e4e373381c0dc65134da24b16d1285c4e0701249cee0701249d6e0701209dee07011c9e6e07011c9eee07011c9f4e0701189fce070118a02e07011ca08e07011ca10e07011ca16e070120a1ce070120a22e070124a28e070128a2ee07012ca32e070130a38e070138a3ee07013ca42e070144a48e07014ca4ee070150a52e070158a56e070164a5ce07016ca5ee070178a62e070180a66e07018ca68e070198a6ce0701a4a70e0701b0a74e0701c0a76e0701cca7b0e87381c07739f43e1ee0701ece7f0f87b81c07f39fc3e1ee07020ce81349a4a2511088381c0885a04d269289444220e070235681289444220e070249283289444220e07025d283289444220e070275283289444220f87c381c0a25a0c5200e0702a0e83157db81c0af3a0c51ece0702d8e851279381c0be3a143ddae07031ce850a73b81c0d33a1410684fd1a0bdc682f01a03ac67ee719f39067ae119e380676e070374a74e07036ca70e070368a6ee070360a6ce07035ca68e070358a66e070354a62e070350a5ee07034ca5ae07034ca58e070348a54e070348a50e070348a4ce070344a48e070344a42e070348a3ee070348a3ae070348a34e07034ca2ee070350a28e070354a22e070358a1ce07035ca16e070360a10e070368a08e07036ca02e0703749fce017d3845ece31793984000000000000000000000001b8d6171381c0cf272b81c0cb273b81c0c7275381c0c4276381c0c0276b81c0bd277b81c0ba278381c0b7278b81c0b4279381c0b1279b81c0ae27a381c0ab27a381c0a827ab81c0a627ab81c0a427ab81c0a227a381c0a027a381c09e27a381c09c279b81c09a279381c098279381c096278b81c095278381c093277381c091276b81c090275b81c08f275381c08e274381c08c273381c08b271b81c08a2702285bc8916d2205aa87167a1858e861602145d4e07036d748537bb81c0d45b214e02e07033d6685384b81c0cb59218e20e070315668638bb81c0ca652cd669d4ea1963ae0702cd669c4e215244e0702cd669c4e215250e0702cd669c4e21525ae0702cd669c4e2452285599381c0b359a18e6ce070218a74e07021ca7ce07021ca84e070220a8ce070228a92e07022ca9ae070234aa0e070238aa6e070240aace070248ab2e07024cab6e070254abce07025cac0e070264ac6e07026cac8e070278acce070280ad0e07028cad2e070298ad6e0702a0ad8e0702acadae0702b8adce0702c4adee0702d0adee0702dcae0e0702e8ae0e0702f4ae0e070304ae0e070310ae0e07031cae0e070328ae0e070338adee070344adce070354adce070364adae070374ad8e21b53a06d2f01b3bdc6ccff71381c0dc3b1c19d2e070348ec30b76b81c0cc3af441e0e070320eb71579b81c0c53ac465ece070308eab1e7cb81c0c03a848df6e0702fce97297eb81c0bd3a24c5fee0702f0e02e0702eca04e0702eca08e0702e8a0ae0702e4a0ee0702e4a10e0702e0a12e0702e0a14e0702dca16e07033198b7386381c0b6286381c0b5286b81c0b3287381c0b2287381c0b2287b81c0b1287b81c0b1287b81c0b2287381c0b3287381c0b4287381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨208,216,256,288,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 28245 :=
  Segment.checked (readColumns 256 0x86381c0b0285b81c0b1285b81c0b1285381c0b2284b81c0b2469e4e12e0702c92a71384381c0b34e211086c484381c0b350a150a68483b81c0b453a5d2e864319160ee0702d1589a4d21d0e61583381c0b4592753a884417960ae0702fd7eb75babd5e9e4f16da08e0702fd7eb75bab95c9d4e965a04e0702f97cb65b2b55a9b4d9e4f256780381c0c05e2d96caf57a89448844151dfce0703157a88441491f8e0703297e88441411f0e0703398288441391e8e0703498487439311dee07035d884b373b81c0dc64924d9e4816c11c5c046173381c045275381c044277381c044279381c04327b381c04327cb81c04327eb81c043280381c043281b81c043283b81c044285381c044286b81c045288381c046289381c04728ab81c04828c381c04928db81c04a28eb81c04c290381c04e291381c04f292381c051293b81c053294b81c056295b81c058296381c05b297381c05d297b81c060298b81c063299381c06629a381c06a29ab81c06d29bb81c07129cc3218e0701d0e730c86381c07839d4361ae0701f4e75349a4ba5d2391c361ae070205a752e9748e470d86b81c08659d4ba5d2391c361ae07022d6752391c361ae0702412752391c361ae0702552751c84b81c09b39d47e06e070284e77207f381c0a739dc7df4e0702b8e791c7b381c0b539ec65e4e0702f4e7b1577381c0c639f43dd0e070348e7d0819f40867cfc19ebd8678f119e3b4676ea19d39c672e519c38866ee119ab80668e070378a66e070370a62e07036ca60e070368a5ce070364a5ae070364a56e070360a52e070360a4ee07035ca4ae07035ca46e07035ca42e07035ca3ee07035ca3ae07035ca34e070360a30e070360a2ae070364a24e070368a1ee07036ca18e070370a12e070374a0ce070378a06e017fb845f8e317c3945e8e8100000000000000000000000000006f3385c0ca172381c0c6273381c0c2273b81c0bf274b81c0bb275381c0b8275b81c0b5276381c0b2276b81c0af277381c0ad277381c0aa277381c0a8277381c0a6277381c0a4277381c0a2277381c0a0276b81c09e276381c09c276381c09a275b81c099275381c097274b81c096274381c094273381c093272381c092271b81c0912702405bc8f16e2385b08d16a23459e8c164a2c5848b15e2285d4e0703696a8b37c381c0d45822ce04e07033d588c385381c0cb55230e22e07031d528c38c381c0c154a30e3ce0702d96ca150a31248e0702d96ca150a31254e0702d96ca150a2d25ee0702d96ca150a592c8b59a381c0b65b28542964b22d670e0702d96ca150a592c9148a2da78e0702d96c8c3a0b81c0b65b230e88e070234a90e070234a98e07023ca9ee070240aa4e070248aace07024cab2e070254ab6e070258abce070260ac2e070268ac6e07026cacae070274acee070280ad2e070288ad6e070294ad8e0702a0adce0702a8adee0702b4ae0e0702c0ae2e0702ccae4e0702d8ae4e0702e4ae6e0702f0ae6e0702fcae6e070308ae6e070314ae6e070324ae6e070330ae6e070340ae4e07034cae4e07035cae2e07036cae0e01b7b906dcea1b63c86d6f91b4c05c6e070370ecd0874b81c0d13b2439dae070330ec31378b81c0c73af461e8e070310eb71d7bb81c0c23ac489f4e0702fcea7277e381c0be3a74b9fce0702f0e8b3780381c0bb381381c0ba282381c0b9283381c0b8283b81c0b7284381c0b7285381c0b6285b81c0b6286381c0b5286b81c0ca652d0e1ce07032994b3387b81c0b2288381c0b1288b81c0b0288b81c0af288b81c0ae289381c0ae289381c0af288b81c0b0288b81c0b1288381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨216,224,256,288,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 28999 :=
  Segment.checked (readColumns 256 0x216e0702cca14e0702cca12e0702d0a10e0702d4a0ee0702d4a0ee0702d8a0ee0702d9288e4721d0e79583381c0b74d9cce0ce0702dd42954aa21106e582b81c0b8532613089449ad60ae0702e556a351a6934894499da08e0702e55e64381b81c0bb5a2a954a05022d1661681381c0bd5bac964ac56285428b459d4ea5e880b81c0bf5d2d56aaf57a8d468b45971dfee07030d785a37eb81c0c75f22d165747d381c0cb6022d165547bb81c0cf6122d1653479b81c0d461a291451476b81c0d862940dc6e070379944e3689345b64c171381c04b273b81c04a275b81c049277b81c049279b81c04827b381c04827d381c04827eb81c048280b81c048282381c048283b81c048285381c049286b81c049288381c04a289b81c04b28b381c04c28cb81c04d28e381c04f28f381c050290b81c052291b81c054293381c055294381c057295b81c05a296b81c05c297b81c05f298381c061299381c06429a381c06729b381c06a29bb81c06d29cb81c07129db81c07429ec3a1ce0701e0e7d0f87b81c07c39fc3e1ee070200e7f0f87b81c0843a04d269289444220e070225681349a4a2511088381c08e5a04a2511088381c0934a0ca2511088381c0984a0ca2511088381c09d4a0ca25110883e1f0e07028d683137fb81c0a93a0c51f4e0702c0e83137ab81c0b73a1445e2e0702fce850d76381c0c93a1421cce070358e85021a13f0682f51a03b8680ea19fb9867ce319eb80678e070378a76e070370a74e070368a70e070360a6ee07035ca6ce070358a68e070350a66e07034ca62e070348a5ee070348a5ce070344a58e070340a54e070340a50e070340a4ce070340a48e07033ca44e070340a3ee070340a3ae070340a34e070344a2ee070348a28e070348a22e07034ca1ce070354a16e070358a10e07035ca0ae070364a04e0703689fee0703709f6e0703789f0e017a3885e0e510000000000000000000000006db505c0cd172381c0c9273381c0c5274381c0c1275381c0be276381c0bb276b81c0b8277b81c0b4278381c0b1278b81c0af279381c0ac279381c0a9279381c0a7279381c0a4279b81c0a2279381c0a0279381c09e279381c09c278b81c09a278b81c098278381c096277b81c095277381c093276b81c092275b81c090275381c08f274381c08e273381c08c272381c08b271381c08a26fa245b88916c2205a68716621858a8615fa145dae070365728537cb81c0d35a214e04e07033d6485385381c0ca58a18e22e070311648638c381c0ca652cd669d4ea1963ce0702cd669c4e215246e0702cd669c4e215252e0702cd669c4e21525ce0702cd669c4e2452285599b81c0b359a71389148a1566ee0702cd669c4e245228b45a15a78e070218a80e07021ca86e070220a8ee070224a96e070228a9ce070230aa2e070238aa8e07023caaee070244ab4e07024cab8e070254abee070258ac2e070260ac8e07026cacce070274acee070280ad2e070288ad4e070294ad8e0702a0adae0702acadce0702b4adee0702c0ae0e0702ccae0e0702d8ae2e0702e8ae2e0702f4ae4e070300ae4e07030cae4e070318ae2e070328ae2e070334ae2e070344ae0e070354adee070364adce070374adae21b63a06d6f01b4bdc6ceff72381c0d93b2c15d4e070344ec70a77381c0cb3b0c3de2e07031cebd137a381c0c43adc5deee070308eb11b7cb81c0bf3aa47df8e0702f8ea1247f381c0bc3a5ca600e0702ece873280b81c0ba381b81c0ba282b81c0b9283381c0b9283b81c0b8284381c0b8284b81c0b7285381c0b7285b81c0b6286381c0b6286b81c0b5286b81c0b4287381c0b2287b81c0b1287b81c0b1287b81c0b1287b81c0b2287381c0b3287381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨216,224,256,288,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 28151 :=
  Segment.checked (readColumns 256 0x21ae0702c0a18e0702c4a16e0702c8a14e0702c8a12e0702cca12e0702d0a10e0702d51e76384381c0b54b9c0e0ee0702d9386b383381c0b85099ce0ce0702e54c64382b81c0ba55184e08e0702f15c5e381b81c0bf5896ce02e0703056a8743961200e0703156e87439591fae0703217487439511f6e0703317887439491eee07033d7c87439411e6e07034d804e377381c0d861930dc6e070379924b3681245b24817011c5cae0701189d4e0701189dce0701149e4e0701149eae0701109f2e0701109f8e070110a00e070110a06e070110a0ce070114a12e070114a18e070118a1ee07011ca24e070120a2ae070124a2ee070128a34e07012ca38e070134a3ee07013ca42e070140a48e070148a4ce070150a50e070158a54e070164a58e070170a5ae070178a5ee070184a60e070190a64e07019ca66e0701aca6ae0701b8a6f0b85b81c07239c43218e0701d4e730c86381c07939d4de6f349a4ba5d2391c361ae0701f5e75349a4ba5d2391c361ae070209a752e9748e470d86b81c08759d4ba5d2391c361ae0702316752391c361ae0702452752391c361ae0702592751b84b81c09c39dc7a04e070288e771e7f381c0a839dc75f4e0702bce791b7b381c0b639ec5de2e0702f8e7b1376b81c0c839f435cce070358e7d0719f40467afa19ebd0678ef19e3ac676e819d394672e319c38466ee019ab81c0de29a381c0dc299b81c0db298b81c0da298381c0d9297381c0d8296b81c0d7295b81c0d6294b81c0d6293b81c0d5292b81c0d5292381c0d5290b81c0d528fb81c0d528eb81c0d528db81c0d528c381c0d628ab81c0d7289381c0d7287b81c0d8286b81c0d9285381c0da283b81c0dc282381c0dd280381c0de27eb805f4e217b3905e4e6100000000000000000000000000006e3305c0c7171381c0c3272381c0c0273381c0bc273b81c0b9274b81c0b6275381c0b3275b81c0b0275b81c0ad276381c0ab276381c0a8276381c0a6276381c0a4276381c0a2276381c0a0275b81c09e275b81c09c275381c09b274b81c099274381c097273b81c096273381c094272b81c093271b81c0922702445be9016ea3c5b48e16ba345a48d166a3058c8b16022c5728a177381c0d959a2cdf4e07034d5c8b381b81c0ce55230e16e070329508c389b81c0c653a34e32e070305508d38fb81c0b658a7d3e8c492b81c0b65b285428c495b81c0b65b285428c498381c0b65b28542964b22d66ae0702d96ca150a592c8b59cb81c0b65b22ce7ce0702d96c8b3a1381c0b65b22ce8ce0702d96c8c3a4b81c0b75ba34e9ae070238aa0e070240aa8e070244aaee07024cab4e070250abae070258abee07025cac4e070264ac8e07026cacee070274ad2e07027cad4e070288ad8e070290adce07029cadee0702a8ae0e0702b0ae2e0702bcae4e0702c8ae6e0702d4ae8e0702e0ae8e0702ecae8e0702f8aeae070304aeae070314aeae070320aeae07032cae8e07033cae8e070348ae6e070358ae4e070368ae4e01b8b906deea1b73c46daf91b5c05cae070364ed30875381c0d03b3435dce07032cec91279381c0c73b0c59eae07030cebd1b7c381c0c13adc7df4e0702f8eaf247eb81c0bd3a94a5fee0702ece9b2f80b81c0ba3a14ea06e0702e4e0ae0702e0a0ce0702dca10e0702dca12e0702d8a14e0702d8a18e0702d4a1ae0702d0a1ce0702d0a1ee07032994b3387b81c0b2288381c0b1288b81c0b0288b81c0af289381c0ae289381c0ae288b81c0af288b81c0b0288381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨208,216,288,320,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 28878 :=
  Segment.checked (readColumns 256 0x216e0702d4a14e0702d8a10e0702dca0ce0702e0a0ae0702e4a06e0702e8a04e0702f0a00e0702f49fee0702f91e7d37f381c0c04c1d8dfae0703053c7137eb81c0c3519b4df8e070315506937db81c0c756198df2e070325606337c381c0cc59a29146047b381c0ce5ba29145d47a381c0d15d16cde2e0703517a59376b81c0d86095cdcce0703718e5536714c5ac5216f1445c6e07013c9cee0701389d6e0701389dee0701349e4e0701309ece0701309f2e0701309f8e0701309fee070130a04e070130a0ae070130a10e070134a16e070134a1ce070138a22e07013ca28e070140a2ce070144a32e070148a38e070150a3ce070154a42e07015ca48e070164a4ce07016ca52e070174a56e070180a58e070188a5ce070194a60e0701a0a64e0701aca68e0701b8a6ce0701c4a70e0701d4a750d86b81c07839e43a1ce0701f0e7b0e87381c08039f43e1ee070210e7f0f87b81c0883a0cd269289444220e0702356852994c4622e0702452872a9544622e07025928b2b95c4a24e07026d28b2b95c4a24e07028528d289442e08e07029d28d107e381c0ae3a3c41eee0702d4e8f0f79381c0bd3a3c31dae070318e910773b81c0d23a4404690fb1a3bcc68eec1a339c68ce31a2b8068ae070370a88e070368a86e07035ca84e070354a82e07034ca80e070344a7ee07033ca7ae070338a78e070330a76e07032ca72e070324a70e070320a6ce07031ca6ae070318a66e070314a62e070310a5ee070310a5ae07030ca56e07030ca52e070308a4ee070308a48e070308a42e070308a3ee07030ca38e07030ca32e070310a2ee070310a28e070314a22e070318a1ce07031ca16e070320a10e070324a0ae070328a04e07032c9fee0703349f8e0703389f2e0703409ece0703449e6e07034c9e0e0703549dae07035c9d4e0703609cce0703749c6e01000000000000000000000000006a31c5b2c016e2ec5bcb71702cc5c4e0702c09c6e0702b49c6e0702ac9c8e0702a09c8e0702949c8e07028c9c8e0702849c8e07027c9c6e0702749c4e07026c9c0991702605bc9616ea545b49416c2485a891167a405928f161a3857a8d175381c0db5b234deee070351628d380381c0d056a34e10e070331568d387b81c0c756234e2ae070305608d38db81c0b65b285428c490b81c0b65b285428b493381c0b55aa8140954aa29656e0702d56aa0502552a8a598381c0b55aa24e6ae0702d1688839d381c08829f381c0882a1381c0882a3381c0892a5381c08a2a7381c08b2a8b81c08c2aa381c08d2abb81c08f2ad381c0902aeb81c0922b0381c0942b1381c0962b2381c0972b3b81c09a2b4381c09c2b5381c09f2b6381c0a12b6b81c0a42b7b81c0a72b8381c0a92b8b81c0ac2b9381c0af2b9b81c0b22ba381c0b52ba381c0b92bab81c0bc2bab81c0bf2bab81c0c22bab81c0c62bab81c0c92bab81c0cd2ba381c0d12ba381c0d52b9b81c0d92b9381c0de2b938c6e0eb1b7bcc6dcfb71381c0dc3b6405d2e070344ed50577381c0ca3b4421e4e070314ecd389c429eae0703052c9389c431f2e0702f52c3379bc39f8e0702ed2bf389c445fee0702e12b9389c45204e0702d92b3389c45e0ae0702d12ab1a83b81c0b33a947e10e0702c4e9d2485381c0b03a4caa16e0702c0e813286381c0af386381c0af286b81c0af286b81c0af287381c0af287381c0af287b81c0af287b81c0b0287b81c0b0287b81c0b0287b81c0b0287b81c0b1287381c0b1286b81c0b2286b81c0b3286381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨208,216,288,320,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 28009 :=
  Segment.checked (readColumns 256 0x87381c0b3286381c0b4285381c0b5284b81c0b6283b81c0b7282b81c0b8282381c0ba281381c0bb280b81c0bd469e0e00e0702f92a7137fb81c0c04d9b4dfce0703094084421a11fae070311486537e381c0c654188df4e070321585f37cb81c0cb582190c5c47bb81c0cd59964deae0703416e57378b81c0d45d954ddae07035d7e53373381c0dc62944d9a4f16a1385b84d171381c04c273381c04b275381c04a277381c049278b81c04927ab81c04827c381c04827db81c04827f381c048280b81c048282381c048283b81c049285381c04a286b81c04a287b81c04b289381c04c28ab81c04e28bb81c04f28d381c05028e381c05228fb81c054290b81c056292381c058293381c05a293b81c05d294b81c05f295381c062296381c065296b81c068297b81c06b298b81c06f299c2612e0701c8e6b0a85381c07639b42e16e0701e8e6f0b85b81c07e39c43218e070208e732d96c8a450c86381c08659dcbe5f24924361ae07022d6792592c3a1ce07023d27d269343e1ee070251281289444220e0702692831882b81c09f3a0c6600e070298e85197db81c0ac3a1c5deee0702d0e871479b81c0bc3a2441dce070314e890b74381c0d23a2c14688ff1a23e0688f11a23b0686e71a1b90684e11a0b81c0de2a0381c0dc2a0381c0da29fb81c0d829f381c0d629eb81c0d429db81c0d229d381c0d129cb81c0cf29bb81c0ce29b381c0cd29ab81c0cc299b81c0cb298b81c0ca298381c0c9297381c0c8296381c0c8295381c0c7294381c0c7293381c0c7291b81c0c7290b81c0c728f381c0c728db81c0c728cb81c0c828b381c0c8289b81c0c9288b81c0c9287381c0ca285b81c0cb284381c0cc282b81c0cd281381c0ce27fb81c0cf27eb81c0d027d381c0d227bb81c0d327a381c0d5278b81c0d6276b81c0d8275381c0d9273b81c0dd271b804000000000000000000000000000001a4bf16aae85b0b616cacc5b4af16dab45b8aa16e29c5b8a516e28c5b6a116d27c5b29e16ba705ac9b169a685a098166a5c590961612545789415b2505d4e07036d5e9537bb81c0d453a5ce02e07033d409a384b81c0cc288381c0c828bb81c0c328eb81c0be291381c0bc5e2a95497494381c0ba5d29d4e9e4f25165ae0702e572a6532713892599381c0b85c291489a4d2552a9069bb81c0b75ba8d46994ca51288e69e381c0b75ba34e80e0702d96c8c3a2b81c08c2a4b81c08c2a6b81c08d2a8381c08e2aa381c08f2abb81c0902ad381c0922aeb81c0932b0381c0952b1381c0962b2b81c0982b3b81c09a2b4b81c09c2b5b81c09e2b6b81c0a12b7b81c0a32b8381c0a62b9381c0a82b9b81c0ab2ba381c0ae2bab81c0b12bb381c0b42bbb81c0b72bbb81c0ba2bc381c0bd2bc381c0c12bc381c0c42bc381c0c72bc381c0cb2bc381c0cf2bbb81c0d22bbb81c0d62bb381c0db2bab806eae51b9bb46e4f51b8bf5c6e070370edf0375381c0d03b6c21dce070324ed70c79381c0c43b4c3dece070300ecf127cb81c0bd3b24f279147e381c0ba4b0cf279177fb81c0b74af4f2791a81381c0b54adcf2791d82381c0b34abc860ee0702c8ea72584381c0b03a7caa14e0702bce933185b81c0af386b81c0ae287381c0ae287381c0ad287b81c0ad288381c0ad288381c0ad288b81c0ad289381c0ad289381c0ad289381c0ad289381c0ae289381c0ae288b81c0ae288381c0af287b81c0b0287381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨216,224,288,320,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 28820 :=
  Segment.checked (readColumns 256 0x86381c0b5285b81c0b6285381c0b7284381c0b8283381c0b9282b81c0ba281b81c0bb280b81c0bc280381c0be27fb81c0bf27f381c0c1481f0dfae070309307537e381c0c44f21d0e7047db81c0c651a21106c47d381c0c854221106847cb81c0ca56225126547bb81c0cc58188deae07033d6860379b81c0d25b974de0e070355785b376381c0d860164dc6e0703798c573679545ac5316e9485c4e0701449cee0701409d6e07013c9dce0701389e4e0701389eae0701349f0e0701349f6e0701349fce070134a04e070134a0ae070134a10e070138a14e070138a1ae07013ca20e070140a26e070144a2ce070148a30e07014ca36e070154a3ce070158a40e070160a46e070168a4ce070170a50e070178a54e070184a58e07018ca5ae070198a5ee0701a4a62e0701b0a66e0701bca6ae0701cca6ee0701d8a730c86381c07a39dc361ae0701f4e790e87381c08139ec3a1ce070214e7d0f87b81c0893a04d269289444220e070239683289444220e0702492852994c4622e07025d2872a9544622e07027528b2b95c4a24f97cb81c0a25a2c3204e0702a0e8d107db81c0af3a3441ece0702d8e8d0e78b81c0be3a3c29d8e070320e8f0673381c0d63a3c0068ef91a3bc468ceb1a339468ae11a2b81c0de2a2381c0db2a1b81c0d92a1381c0d62a1381c0d42a0b81c0d229fb81c0d029f381c0ce29eb81c0cd29e381c0cb29db81c0c929cb81c0c829c381c0c729b381c0c629a381c0c5299b81c0c4298b81c0c3297b81c0c2296b81c0c2295b81c0c1294b81c0c1293381c0c1292381c0c1290b81c0c128fb81c0c128e381c0c128cb81c0c228b381c0c228a381c0c3288b81c0c4287381c0c5285b81c0c6284381c0c7282b81c0c8281381c0c927fb81c0cb27e381c0cc27cb81c0ce27b381c0cf279b81c0d1278381c0d3276b81c0d5275381c0d6273381c0dd6eb64dc6e01000000000000000000000000000683185acbf16d2e85b8b616f2c85beaf1702b05c0a917029c5c4e0702909c4e0702889c0a01702785c09c16fa685bc9816e25c5b69516c2505aa9316924859a9016323c5808e15d2385dae070365688e37cb81c0d357a38e02e07033d568e384b81c0cb54a38e20e070319528e38b381c0c056a38e38e0702dd6ea251235244e0702d96ca150a3124ee0702d96ca150a592c8b596381c0b55aa8140954aa29662e0702d56a9f4fa51288f47a25a6ce0702d1688839db81c0b45a220e7ee070220a86e070220a8ee070224a96e070228a9ee07022caa4e070230aace070234ab2e07023cab6e070240abce070248ac2e07024cac6e070254acae07025cad0e070264ad2e070270ad6e070278adae070284adee07028cae0e070298ae2e0702a4ae4e0702b0ae6e0702bcae8e0702c8aeae0702d4aeae0702e0aece0702ecaece0702fcaece070308aece070314aece070324aece070334aece070340aeae070350aeae070364ae8e070374ae6e31b93b06e2f41b7bedc8e070364edd0175381c0cf3b6411dce070324ed50679b81c0c43b44e271087bb81c0c04b34de6f097db81c0bc4b1cde6f0b7f381c0ba4b0cde6f0d81381c0b74af43e0ae0702d4eb71284381c0b33ac45a14e0702c8eab1a86381c0b03a8c7e1ae0702bce9b2486b81c0af3a44aa1ce0702b8e7d3587381c0ae387b81c0ae287b81c0ae287b81c0ae287b81c0ae287b81c0ae288381c0af288381c0af288381c0af287b81c0b0287b81c0b0287381c0b1286b81c0b2286381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨216,224,288,320,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 27908 :=
  Segment.checked (readColumns 256 0x21ee0702c8a1ce0702cca18e0702d0a16e0702d4a12e0702d8a0ee0702e0a0ae0702e4a06e0702e8a04e0702f0a02e0702f4a00e0702fd1a7837f381c0c14a9c4dfae07030d3684421b11f8e0703154084421a11f6e07031d4a85429911f4e070325526137c381c0cb56978dece070339625b37a381c0d15a964de0e0703517257376381c0d85f154dc6e0703798a533669445a84f16d9385c04d172b81c04c274b81c04b276b81c04b278b81c04a27a381c04a27bb81c04927d381c04927eb81c049280381c049281b81c04a283381c04a284b81c04b286381c04c287b81c04c288b81c04e28a381c04f28b381c05028cb81c05128db81c05328f381c055290381c057291b81c059292b81c05b293381c05e294381c060294b81c063295b81c066296381c069297381c06d298381c07029942612e0701cce690a85381c07739ac2a14e0701ece6d0b85b81c07f39bcc6632c96486430b85b81c08369c4b65b229143218e07021d6732d96c8a450c86381c08c59dc92490d86b81c09149ec964b0e87381c09649f49a4d0f87b81c09b4a046208e070284e83187fb81c0a73a0c61f4e0702b8e85167b381c0b53a1c4de4e0702f4e870f76b81c0c73a2429cce070354e89041a23f4688f61a1bc0686ea1a1b98684e31a0b80682e070374a80e07036ca7ee070364a7ce07035ca7ae070354a78e07034ca76e070344a74e070340a70e070338a6ee070334a6ce07032ca68e070328a66e070324a62e070320a5ee07031ca5ce07031ca58e070318a54e070318a50e070314a4ae070314a46e070314a40e070314a3ce070314a36e070314a30e070318a2ce070318a26e07031ca20e07031ca1ce070320a16e070324a10e070328a0ae07032ca04e0703309fee0703349f8e0703389f2e0703409ece0703449e6e07034c9e0e0703509dae0703589d4e07035c9cee07036c9c6e010000000000000000000000000000000672fc5a4b916aad45acb216c2b85b0ab16caa45b2a616ca905b0a216c2805ac9f16aa745a69c168a6859c9916526058a9715fa5857295159a545dae070365569637cb81c0d351a68e04e07033ca14e07032ca22e07031ca30e07030ca3ce0702f8a46e0702d0a52e0702ed76a954a814096597381c0b95ca994c9c4e249666e0702e170a45226934954aa41a70e0702e1708f39eb81c0b75ba34e82e0702dd6e8d3a2b81c0b65b230e94e0702d96c8c3a7381c08d2a8b81c08e2aab81c08f2ac381c0902adb81c0912af381c0932b0b81c0942b1b81c0962b3381c0972b4381c0992b5381c09b2b6381c09e2b7381c0a02b8381c0a32b8b81c0a52b9b81c0a82ba381c0ab2bab81c0ad2bb381c0b02bbb81c0b32bc381c0b62bc381c0ba2bcb81c0bd2bcb81c0c02bcb81c0c42bcb81c0c72bcb81c0cb2bcb81c0ce2bcb81c0d22bc381c0d62bc381c0da2bbb806ece51babb86e8f61b93f5cae070360ee30375381c0cf3b7c1ddee070320edb0a79b81c0c33b5c35eee0702fced33c9e43df4e0702f12cd3b9dc45fce0702e52c93b9dc4e02e0702d92c33b9dc5a08e0702d12bd3b9dc660ee0702c92b51c84b81c0b13abc8216e0702bcea72586381c0ae3a74ae1ae0702b8e913287381c0ad387b81c0ad288381c0ac288b81c0ac288b81c0ac288b81c0ac289381c0ac289381c0ac289381c0ac289381c0ad289381c0ad289381c0ad288b81c0ae288381c0af287b81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨208,224,320,352,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 28200 :=
  Segment.checked (readColumns 256 0x1f2e0703249ece07032c9e8e0703349e8e0703389e6e07033c9e4e07033c9e2e0703409e0e0703449dee0703449dce0703489dae07034c9d8e07034c9d6e0703509d4e0703549d2e0703589d0e07035c9d0e0703609cee0703649cce07036d5c94372b81c0dc5ba30dc4e0703797c8736220c5987f1691f05b87a171b81c078273b81c076275381c074276b81c073278381c071279b81c07027b381c06f27cb81c06f27e381c06e27fb81c06e281381c06d282b81c06d284381c06d285b81c06e287381c06e288b81c06e28ab81c06f28c381c07028db81c07128f381c072290b81c073292b81c074294381c076295b81c078296b81c07b297b81c07d299381c07f29a381c08229b381c08529cb81c08729db81c08a29eb81c08d2a0381c0902a1381c0932a2381c0972a3381c09a2a4c5228e070278e95158ab81c0a23a645a2ce070298e9b168b381c0aa3a745e2ee0702b8e9f178bb81c0b33a846230fc7e381c0b94a8cd269188c3f1f8e0702f96a3188c3f1f8ee77381c0c55a948a44f275b81c0cd4a948e46f472381c0d74a9bd86a6f41a93b06a4e070378aa2e070360aa0e07034caa0e07033ca9ee07032ca9ce070320a9ae070314a98e070308a96e0702fca92e0702f4a90e0702e8a8ee0702e0a8ce0702d8a88e0702cca86e0702c4a82e0702c0a80e0702b8a7ce0702b0a78e0702aca74e0702a4a72e0702a0a6ee07029ca6ae070298a64e070290a60e070290a5ae07028ca54e07028ca4ee07028ca48e07028ca42e07028ca3ce07028ca36e070290a30e070290a2ae070294a24e070298a1ee07029ca18e0702a0a10e0702a4a0ae0702a8a04e0702ac9fee0702b49f6e0702bc9f0e0702c09e8e0702c89e2e0702d09dae0702d89d2e0703359ab9372b81c0d76bb399cbc46eb005b4c616cb305c4e0703609c0de10000000000000000000000006eb245c6e0703049cee0702ec9d4e0702dc9d8e0702cc9dae0702bc9dce0702b09dee0702a49e0e0702989e0e07028c9e0e0702809dee0702789dce07026c9dae0702649d8e07025c9d4e0702549d2e07024c9cce0702449c6e07023c9be8d16aa2c5968916321c58886174381c0dc632994c85478b81c0d764a9d4e8447c381c0cf6629d4e954aa095fce07032592b158a05208e07032190b058201212e0702c1607f387381c0af579f8e26e0702bd5e7e38c381c0af579f4e38e0702bd5e7d390b81c0af579f8e4ae0701f8a52e0701fca5ce0701fca64e070200a6ae070204a72e070208a7ae07020ca80e070210a88e070218a8ee07021ca94e070220a9ae070228a9ee07022caa4e070234aa8e07023caace070244ab0e07024cab4e070258ab8e070260abae07026cabce070278ac0e070284ac2e070290ac4e07029cac6e0702a8ac6e0702b4ac8e0702c4acae0702d0acae0702dcacae0702ecacae0702fcacce070308acae070318acae070328acae070338acae07034cac8e070360ac6e01b1bb46c528943bcac0ee71381c0db3afbb9d4e070348ebd1f8fbfdfeef77b81c0cc5ae47a3cff7fb81c0c84ad4763afe7f381c0c44acc7238e070300eaf1b8db81c0bd3aa46a34e0702e8ea5198cb81c0b73a7b81c0b52a6381c0b32a4b81c0b22a3381c0b02a1b81c0af29fb81c0ae29db81c0ad29b381c0ac298b81c0ac295b81c0ac292381c0ac28e381c0ac28b381c0ad288b81c0ae286381c0b0284381c0b2281b81c0b5280381c0ba27e381c0bf27cb81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨208,224,320,352,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 26998 :=
  Segment.checked (readColumns 256 0x7eb81c0c527e381c0c627d381c0c727cb81c0c827c381c0c927bb81c0ca27b381c0cb27ab81c0cc27a381c0cd279381c0ce278b81c0cf278381c0d0277b81c0d1276b81c0d2276381c0d3275b81c0d5275381c0d6274b81c0d74e248dd0e0703655286373381c0db58a00dc6e070379727b3601e0590741671c85ac7016f1b85c6e0701b09cee0701a89d6e0701a49dce0701a09e2e07019c9e8e0701989eee0701989f4e0701949fae070194a00e070194a06e070194a0ae070194a10e070194a16e070198a1ce070198a22e07019ca28e0701a0a2ce0701a4a32e0701a8a38e0701b0a40e0701b4a46e0701bca4ae0701c8a4ee0701d0a52e0701dca56e0701e4a5ce0701f0a60e0701fca64e070208a6ae070214a6ee070220a74e07022ca78e07023ca7f0f87b81c0923a0c4220e070258e871188b81c09a3a2c4a24e070278e8d1389b81c0a23a3c4e26e07029ce91148a381c0ab3a4cee772e9745228fa7d381c0b16a54be5f158abe9f4e0702d96972391c3e1f0582c0200fd7ebedf0e0702f229724923f9e0e07030d2992693401d4e07032d29b0172b81c0d63a6bfc69cfc1a6bd469ae91a6380698e070368a96e070358a96e070348a94e07033ca92e070330a90e070324a8ee070318a8ce070310a8ae070304a88e0702fca86e0702f4a82e0702eca80e0702e4a7ee0702dca7ae0702d8a78e0702d0a74e0702cca70e0702c4a6ee0702c0a6ae0702bca66e0702b8a62e0702b4a5ce0702b0a58e0702b0a52e0702b0a4ce0702b0a48e0702b0a42e0702b0a3ce0702b0a36e0702b4a30e0702b4a2ae0702b8a24e0702bca1ee0702bca18e0702c0a12e0702c8a0ae0702cca04e0702d09fee0702d89f8e0702dc9f0e0702e49eae0702e89e2e0702f09dce0702f49d4e070341a0c0372b81c0d96cb49a4c346e3205aad01000000000000000000000000000000006c3085b8bc16fadc5c0b3171381c0b0271381c0ac271b81c0aa271381c0a7271381c0a527028c5bea116ea7c5b29d16a26c59899161a5c57c9515d24c56c92174b81c0dc59a44de4e070361669037cb81c0d35ba8d468f480381c0ce5e2954a8d483381c0c760a994c994ca2d618e07032d96c0602d56a8a588b81c0b45a220e2ce0702cd668638db81c0b359a14e40e0702cd6685392b81c0b259210e52e0702c96484397381c0b359a14e64e070214a6ce070218a74e07021ca7ce070220a84e070224a8ce070228a92e07022ca98e070230a9ee070234aa4e070238aaae070240ab0e070244ab4e07024cab8e070254abce07025cac0e070268ac4e070270ac6e07027cacae070288acce070294acee07029cad0e0702acad2e0702b8ad4e0702c4ad4e0702d0ad6e0702dcad6e0702ecad6e0702f8ad8e070308ad8e070314ad8e070324ad6e070334ad6e070344ad6e070358ad4e070370ad2e61b43c46cef51b34ba5cf671b81c0db4b2cba5cf774381c0d24b1cb65af877381c0cc4b0c824100803e1f0f078381c0c76afc7e3eff7fb81c0c34aec7a3cff7fb81c0bf4adc763afe7f381c0bc4acc7238e0702e4eaf1b8db81c0b73aa46a34e0702d4ea3188c381c0b33a6c5a2ce0702c4e95158ab81c0b03a2c4a24e0702bce811088381c0ae39d4361ae0702b4e630884381c0ad38f381c0ac28b381c0ad289b81c0ad288381c0ae286b81c0ae285b81c0b0284b81c0b2283b81c0b4282381c0b7280b81c0ba27fb81c0bd27eb81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨208,224,352,384,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27998 :=
  Segment.checked (readColumns 256 0x94b81c0b4292b81c0b828fb81c0bc287b81c0bf282381c0c327eb81c0c627c381c0c927ab81c0cc279381c0ce278381c0d1277381c0d3276b81c0d4276381c0d5275b81c0d6275381c0d7274b81c0d8274381c0d9273381c0da272b81c0db272381c0dc271381c0de2005ca64588911662305aa8816ea145c4e0702089cce0702009d4e0701f89dae0701f09dee0701ec9e4e0701e49eae0701e09f0e0701dc9f6e0701dc9fce0701dca02e0701d8a08e0701d8a0ee0701d8a14e0701dca1ae0701dca20e0701e0a26e0701e0a2ee0701e4a36e0701e8a3ce0701f0a42e0701f8a48e070200a4ce070208a52e070214a56e07021ca5ce070228a62e070230a66e07023ca6ce070244a72e070250a76e07025ca7ce070268a831088381c09e3a1c4622e070284e8b1289381c0a53a3c4e26e0702a0e91148a381c0ac3a54562ae0702c4e97158abe9f4e0702d52993e9f4c663168b3edf6e0702e9a99168b3edf6e07030129b168b3edf6f47a3b5dae070319a9d2190bd1d4e07033529f22913d5c8e07035d2a0f71a83d46a0ed1a83806a0e070360aa0e07034caa0e07033caa0e07032ca9ee07031ca9ee070310a9ce070300a9ae0702f4a98e0702e8a96e0702e0a94e0702d4a92e0702cca90e0702c0a8ee0702b8a8ae0702b0a88e0702a8a84e0702a0a82e070298a7ee070290a7ae07028ca78e070284a74e070280a70e070278a6ae070274a66e070270a60e070270a5ae07026ca54e07026ca50e070268a4ae070268a44e070268a3ee070268a38e070268a30e070268a2ae07026ca24e07026ca1ee07026ca16e070270a10e070274a08e070274a02e0702789fae07027c9f2e0702809eae0702889e2e07028c9d8e07030984a4373b81c0d26930d86a646f2a45b8ac172381c0af274381c0b2275b81c0b6276b81c0ba277381c0be277b81c0c3277b81c0c8277b81c0cd276b81c0d3274b81c0dc200000000000000000000000000006c3045b8bb16ead85bcb216f2b85b8ab16d29c5aca416728458c9e16126857e9715e2585cee0703717894377b81c0d95faa5529247b381c0d461aa9549d4ea415f6e0703358eaa5527138954aa35a02e07032d96b65b22d20ce07032d96b55aa25216e0702d16887388381c0b359a18e28e0702cd668538cb81c0b359a14e3ae0702c96484391381c0b259210e4ce070214a54e070214a5ce070214a64e070218a6ce07021ca74e07021ca7ae070220a82e070224a88e070228a8ee07022ca96e070230a9ce070238aa0e07023caa6e070244aaae07024caaee070254ab2e07025cab6e070264abae07026cabee070274ac2e070280ac4e070288ac6e070294ac8e0702a0acae0702acacce0702b8acee0702c8ad0e0702d4ad0e0702e4ad2e0702f0ad2e070300ad2e070310ad2e070320ad2e070330ad2e070344ad2e070358ad0e070378ad0ec1b3caa54ee2b33b1c6e07036cecb229140602f078381c0d15b248a450180b81c0cb4b1c86430080381c0c54b0c8240e070304ec12090381c0bc3af47e3ee0702e4eb91e8f381c0b53ad381c0b22ac381c0af2aab81c0ad2a9b81c0aa2a8381c0a82a6b81c0a62a5b81c0a42a4381c0a22a2b81c0a02a0b81c09f29f381c09d29db81c09c29bb81c09a29a381c099298381c098296381c096293b81c095290b81c09328db81c09328b381c094288b81c0952) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨208,224,352,384,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 26631 :=
  Segment.checked (readColumns 256 0x23ae0702d8a26e0702e4a18e0702f0a0ce0702fca02e0703089fae0703109f4e07031c9eee0703249eae07032c9e8e0703349e4e07033c9e2e0703409dee0703489dce07034c9dae0703509d6e0703549d4e0703589d0e0703609cee0703649cae07036c9c4e07037881648d15da1c586821659f85a47b16c9e45be76172381c074273b81c073275381c071276b81c070278381c06f279b81c06e27b381c06e27c381c06d27db81c06d27f381c06d280381c06d281b81c06e283381c06e284381c06f285b81c06f287381c070288b81c07128a381c07328bb81c07528d381c07728e381c07928f381c07c290381c07e291381c081292b81c083294381c086295381c089297381c08c298b81c08f29a42a14e070248e6f0b85b81c09639cc3218e070264e790e87381c09d39f43e1ee070284e7f0f87b81c0a53a0c4220e0702a4e851188be1f0e0702b9287369b4aa551188c1208f87c381c0b37a24ae5712894160aff7fbe5f2e0702e1e8b2291401e8e0702f928f2492409dce0703112910475381c0cc3a4c0dcae070358e95011a5bf4696f61a5ba8696e01a6381c0da2a6381c0d62a6381c0d22a5b81c0ce2a5b81c0ca2a5b81c0c72a5381c0c42a4b81c0c12a4381c0bf2a3b81c0bc2a3381c0ba2a2b81c0b82a2381c0b52a1b81c0b32a1381c0b12a0381c0af29fb81c0ae29eb81c0ac29e381c0aa29d381c0a929c381c0a729b381c0a629a381c0a5298b81c0a5297b81c0a4296381c0a3295381c0a3293b81c0a3292381c0a3290b81c0a228f381c0a228db81c0a328c381c0a328ab81c0a3289381c0a3287b81c0a4285b81c0a5284381c0a5282b81c0a6280b81c0a727eb81c0a827cb81c0a927b381c0aa278b81c0ab276b81c0c6632b0dcee070351a8c763ab91bcb116dad05c6e0702e09cee0702f09d4e0703009d8e0703109dae0703249dae0703389d8e07034c9d4e07036480000000000000000000000000000000000000000001d0e0703709e0e0703609eee0703549fae070344a06e070334a12e0703216a9b387381c0ce673158abb5da59626e0702e9749338c381c0b85c240e3ae0702dd6e8e390b81c0b75ba34e4ce0702d96c8c395b81c0b65b230e5ee070230a66e070230a6ee070230a76e070234a7ee070234a86e070238a8ce07023ca94e070240a9ae070240aa0e070244aa6e070248aace070250ab2e070254ab6e07025cabae070264ac0e07026cac4e070274ac6e07027cacae070284acee07028cad0e070298ad4e0702a0ad6e0702acad8e0702b8ad8e0702c8adae0702d4adce0702e0adce0702f0adee0702fcadee07030cadee07031cadee07032cadee070340adee070350adce070368adce31b6bbc6daf41b64be5ef371b81c0da4b53cdd2e070344ed3249240a04f97cbc5e2e070329ad146a3492490281381c0c45b348e470180b81c0c04b2c8a450180b81c0bc4b1c8642e0702e0ec32090381c0b43afc7e3ee0702c4eb91e8f381c0ae3ad4763ae0702b0eaf1b8db81c0a93aa381c0a72a8b81c0a52a7381c0a32a5381c0a22a3b81c0a02a1b81c09f29fb81c09d29d381c09c29ab81c09b298b81c099296381c098293381c097290b81c09628db81c09528b381c095289381c098287381c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨208,216,320,352,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27248 :=
  Segment.checked (readColumns 256 0x206e0702fca02e070300a00e0703049fee07030c9fce0703109fae0703149f6e0703189f4e07031c9f0e0703209eee0703249eae0703289e8e07032c9e4e0703349e2e0703389e0e0703409dee0703453881377381c0d3521e8ddae0703555675375b81c0d7591c4dd0e070369706d372381c0dd5f9a8d90681679945ac6316e9885c4e0701809cce07017c9d4e0701789dae0701749e0e0701709e6e07016c9ece07016c9f2e0701689f8e0701689fee070168a04e070168a0ae070168a0ee07016ca14e07016ca1ae070170a1ee070174a24e070178a2ae07017ca2ee070180a34e070188a3ae07018ca40e070194a44e07019ca48e0701a8a4ce0701b0a50e0701bca54e0701c8a58e0701d0a5ce0701dca60e0701eca66e0701f8a6d0b85b81c08139c43218e070214e750d86b81c08939e43a1ce070230e7b0e87381c09039fc3e1ee070254e811088381c0993a0cd269289444220e0702796852994c4622e0702892872a954462304823e1f0e0702a1a8b269341e00e0702b528d289442df2e0702cd28f0d7a381c0ba3a4435dee070304e930a75b81c0ca3a4c19cce070354e95011a53e8694f01a5398692e01a4b81c0dc2a4b81c0d92a4381c0d62a3b81c0d32a3b81c0d02a3381c0cd2a2b81c0cb2a2381c0c92a1b81c0c62a1381c0c42a0b81c0c22a0381c0c029fb81c0bf29f381c0bd29e381c0bb29db81c0ba29cb81c0b929c381c0b729b381c0b629a381c0b5299381c0b4298381c0b3297381c0b3295b81c0b2294b81c0b2293381c0b2292381c0b2290b81c0b228f381c0b228e381c0b228cb81c0b328b381c0b3289b81c0b4288381c0b4286b81c0b5285381c0b6283b81c0b7282381c0b8280381c0ba27eb81c0bb27d381c0bd27b381c0be279b81c0c0277b81c0d168b04dd6e070349a4c4373381c0da6d351a8c846d3384000000000000000000000000000000000001a2be16aae05aeb416c2c45b0ae16c2b05aeaa16aaa05a6a6168294596a3161a88576a115aa7c5629d173b81c0dc53a80de4e07035c9f6e07034ca04e070340a10e070330a1ce07031d529938a381c0c05ba994c9d4ea51634e0702e572a552a6d369158fb81c0b75ba8d46994ca51288e692381c0b65b230e52e0702d96c8b397381c0b55aa24e64e0702d56a8939bb81c0b45a220e76e0702d1688839fb81c0892a1b81c0892a3b81c08a2a5b81c08b2a7381c08c2a8b81c08d2aab81c08f2ac381c0902ad381c0912aeb81c0932b0381c0942b1381c0962b2381c0982b3381c09b2b4381c09d2b4b81c0a02b5b81c0a22b6381c0a52b6b81c0a82b7381c0ab2b7b81c0ae2b8381c0b12b8b81c0b42b9381c0b72b9381c0ba2b9381c0be2b9b81c0c12b9b81c0c52b9b81c0c82b9381c0cc2b9381c0d02b9381c0d42b8b81c0d92b8381c0de2b7b9c6dcf21b6be1c4e070374ed8fc74381c0d23b54d268fe76381c0cb4b44ce66ff78b81c0c54b3cce67007bb81c0c14b2d0e87229140602f078381c0bd6b148643108840200e0702e96c12090442210080381c0b75af47e3eff7fb81c0b44adc763afe7f381c0b24ac47238fe7f381c0b04aac6a34e0702b8ea5198cb81c0ac3a6cc663168b381c0ab4a445228e0702a8e832894472391088381c0a958b381c0a928a381c0a9289381c0a9288b81c0a9288381c0a9287b81c0aa286b81c0ab286381c0ad285b81c0af284b81c0b1283b81c0b3283381c0b6282381c0b9281b81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨216,224,320,352,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 27181 :=
  Segment.checked (readColumns 256 0x83381c0bc282381c0be281381c0c0280381c0c127fb81c0c227f381c0c427eb81c0c527db81c0c627d381c0c727cb81c0c827bb81c0c927b381c0ca27a381c0cc279381c0cd278b81c0ce2783a1d0e070340ddee0703489dae07034d3e7f376381c0d5541e4dd4e07035d5e74374381c0da5b1c0dc4e0703797c6d3639a859a6816a9985b8641701885cae0701849d2e07017c9d8e0701789dee0701749e4e0701749eae0701709f0e0701709f6e07016c9fce07016ca02e07016ca08e070170a0ce070170a12e070174a18e070174a1ce070178a22e07017ca28e070180a2ce070184a32e07018ca38e070190a3ee070198a42e0701a0a46e0701aca4ae0701b4a4ee0701c0a52e0701cca56e0701d8a5ae0701e4a5ee0701f0a64e0701fca6b0a85381c08239bc2e16e070218e730c86381c08a39dc361ae070238e790e87381c09239ec3a1ce070258e7f399ccce672793c3e1ee070269a81349a4a2511088381c09f5a0ca2511088381c0a44a14a6531188c1208f87c381c0a96a1c9a4d097f381c0af4a24a2510c7c381c0b54a2c39e6e0702ece8d0d77381c0c33a3c29d4e070330e910572381c0d83a4c00692f81a4bb4692e51a4b80690e07036ca90e070360a8ee070354a8ee070348a8ce07033ca8ae070330a8ae070328a88e070320a86e070314a84e07030ca82e070304a80e0702fca7ee0702f8a7ae0702f0a78e0702e8a74e0702e4a72e0702e0a6ee0702d8a6ce0702d4a68e0702d0a64e0702cca60e0702c8a5ae0702c8a56e0702c4a52e0702c4a4ce0702c4a46e0702c0a42e0702c0a3ce0702c4a36e0702c4a32e0702c4a2ce0702c8a26e0702c8a20e0702cca1ae0702d0a14e0702d0a0ee0702d8a06e0702dca00e0702e09fae0702e49f2e0702ec9ece0702f09e4e0702f89dce0702fc9d4e070345a2c1372b81c0da6d34da6c546db245c0ce172381c0d3272381c0d820000000000000000000000000000000000663045a0ba1692d45a6b2169ac05a6ad168aac59eaa165aa0588a715e29856aa515828c552a4175381c0da27a381c0d627e381c0d3281b81c0cf284b81c0cb287b81c0c628ab81c0c059a954a9e4f25d634e0702e9749338fb81c0b85c291489a4d2552a924923de4ae0702dd6e8d394b81c0b65b22ce5ce0702d56a8a399b81c0b55aa24e6ee0702d56a8939e381c0b55aa24e80e070224a88e070228a90e07022ca96e070230a9ee070234aa4e070238aaae07023cab0e070240ab6e070244abce07024cac0e070250ac6e070258acae070260acee070268ad0e070274ad4e07027cad8e070288adae070294adce07029cadee0702a8ae0e0702b4ae2e0702c0ae4e0702d0ae6e0702dcae6e0702e8ae6e0702f4ae8e070304ae8e070310ae8e070320ae8e070330ae6e070340ae6e070350ae4e070364ae4e070378ae2e81b83c86def872381c0da3b6bedd2e070340ed9349a3f1dce0703252d53399bf5e8e0703112d1249240a04f97cbc5e2e070301acd2391c0602e0702f12c9229140602e0702e52c52190c0200e0702d92c1209040200e0702cd2bb1e8f3fdfee0702c52b51d8eb81c0af3abc6e36e0702b4ea91a8d381c0ab3a846230e0702a8e97158ab81c0a93a344e26e0702a0e7d0f87b81c0a738eb81c0a728c381c0a728b381c0a728a381c0a8289381c0a8288b81c0a9287b81c0ab286b81c0ad285b81c0af284b81c0b2283b81c0b5282b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨208,216,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27318 :=
  Segment.checked (readColumns 256 0x8c381c0b4289381c0b7286381c0b9284381c0bc282381c0be280b81c0c027f381c0c227e381c0c527d381c0c627cb81c0c827bb81c0ca27ab81c0cc279b81c0d76bb34de4e07033c9e0e0703449dce0703489d8e0703509d4e0703589d0e07035c9cce0703694885371b81c0dd579f8d74781609d4590721671bc5aa6d16d9ac5c069172381c067273b81c066275381c065276b81c064278381c063279b81c06227b381c06227c381c06227db81c06227eb81c062280381c062281381c062282b81c063283b81c064285381c065286381c066287b81c067289381c06828a381c06a28bb81c06c28c381c06e28d381c07128e381c07328eb81c07628fb81c079290b81c07b291b81c07e292b81c082294b81c08529641a0ce070220e5f0783b81c08c39942612e07023ce690a85381c09339ac2a14e07025ce6f0b85b81c09c39c43218e070280e752e9748e470d86c0602f67b381c0a579e492490d80b81c0aa49f49e4f107e381c0af49fc4deee0702d4e831279b81c0bb3a1c41dee070308e890d75b81c0ca3a3421cce070354e8f021a43ec690f11a4b9c692e11a4b81c0dc2a5381c0d82a5381c0d52a5381c0d12a4b81c0ce2a4b81c0cb2a4381c0c92a4381c0c62a3b81c0c42a3381c0c12a2b81c0bf2a2381c0bd2a1b81c0bb2a1381c0b92a0b81c0b72a0381c0b529f381c0b329eb81c0b229db81c0b029cb81c0af29c381c0ad29b381c0ac29a381c0ab298b81c0ab297b81c0aa296381c0a9295381c0a9293b81c0a8292b81c0a8291381c0a828fb81c0a828e381c0a828cb81c0a828b381c0a8289b81c0a9288381c0a9286b81c0aa284b81c0aa283381c0ab281381c0ac27fb81c0ad27db81c0ae27bb81c0af279381c0b0276b81c0b2273b81c0d56ab2994b446eadc5c4e0702e89cee0702f89d4e0703049d8e0703149dae0703249dae0703349dae0703489d6e07036080000000000000000000000000000000000000000001cee0703709e2e07035c9f2e0703509fee070344a0ce070338a18e07032ca22e07031ca2ee070308a38e0702ed56a8390b81c0be5f26ce4ce0702ed7696395b81c0ba5d24ce5ee0702e5729139a381c0b85c240e70e0702e1708f39e381c08f2a0b81c08f2a2381c08f2a4381c0902a6381c0902a7b81c0912a9b81c0922ab381c0932acb81c0942ae381c0952af381c0962b0b81c0982b1b81c09a2b2b81c09b2b3b81c09d2b4b81c09f2b5b81c0a12b6b81c0a42b7381c0a62b8381c0a92b8b81c0ab2b9381c0ae2b9b81c0b12ba381c0b52ba381c0b82bab81c0bb2bab81c0bf2bab81c0c22bb381c0c62bb381c0ca2bb381c0ce2bab81c0d22bab81c0d72ba381c0dc2ba3906e6f01b93d9c4e070374ee2f974381c0d13b84d268f977381c0c94b749e4f0381be9f4f178b81c0c36b6c9a4d0381b81c0be4b5c964b0281381c0ba4b4c92490281381c0b64b455eaf46a349248e0702c96cd2391b81c0af3b1c8642e0702b0ec32090381c0a93af47e3ee07029ceb71d8eb81c0a43ac47238e070288eab1a8d381c0a03a8c6230e07027ce9b168b381c09d3a4c5228e070270e891289381c09a39f381c09929bb81c098297b81c097294b81c096291b81c09528fb81c09428e381c09328c381c09328a381c096288b81c09a287381c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨216,224,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 27350 :=
  Segment.checked (readColumns 256 0x248e0702bca38e0702c8a28e0702d4a1ce0702e0a12e0702e8a0ae0702f4a04e0702fc9fee0703049f8e07030c9f4e0703189f2e0703209eee0703249eae07032c9e6e0703349e4e07033c9e0e0703449dce0703489d8e0703509d4e0703589d0e0703609cce0703693490371381c0de55a0cd6c7c15e9e0588751659c85a46f16c1b45ba6b171381c069272b81c068274b81c067276381c066277b81c065279381c06427a381c06427bb81c06327cb81c06327e381c06327f381c063280b81c064281b81c064283381c065284381c066285b81c067286b81c068288381c069289b81c06b28ab81c06d28bb81c06f28c381c07228d381c07428db81c07728eb81c07a28f381c07d290381c080291b81c083293381c0862954160ae070228e5b0683381c08d39842210e070244e650984b81c095399c2612e070264e6b32994be5f2a9547e3f0a85381c09d79b4ae57209042e16e0702856712d96c8a450c82b81c0a659cc92490f7fb81c0ab49dc9a4d127d381c0b049ec51ece0702d8e7f1379381c0bc3a0c41dce070310e870d75381c0cc3a241dc8e070360e8b011a33e868eef1a3b98690e01a4381c0dc2a4381c0d82a4381c0d42a4381c0d12a4381c0ce2a4381c0cb2a4381c0c82a3b81c0c52a3381c0c32a2b81c0c12a2b81c0be2a2381c0bc2a1b81c0ba2a0b81c0b82a0381c0b629fb81c0b429eb81c0b329e381c0b129d381c0af29cb81c0ae29bb81c0ad29ab81c0ab299b81c0aa298b81c0aa297381c0a9296381c0a8294b81c0a8293b81c0a7292381c0a7290b81c0a728fb81c0a728e381c0a728cb81c0a728b381c0a7289b81c0a7287b81c0a8286381c0a8284b81c0a9282b81c0aa281381c0aa27f381c0ab27d381c0ac27b381c0ad278b81c0af276381c0c8642c0dcce0702c89bab5172381c0b8274b81c0bb276381c0be277381c0c1277b81c0c5278381c0c9278381c0cd277b81c0d3276b81c0d9200000000000000000000000000000000000000000074b81c0db279b81c0d627d381c0d3280381c0d1283b81c0ce286381c0ca289381c0c728bb81c0c228e381c0bc290b81c0bf5fabd5e9e493381c0bc5e260e56e0702ed7695398381c0b95ca48e68e0702e5729139cb81c0b85c240e7ae0702e1708f3a0b81c0902a2b81c0902a4b81c0902a6381c0912a8381c0922a9b81c0922ab381c0932acb81c0942ae381c0952afb81c0972b0b81c0982b2381c09a2b3381c09c2b4381c09e2b5381c0a02b6381c0a22b7381c0a42b7b81c0a62b8b81c0a92b9381c0ab2b9b81c0ae2ba381c0b12bab81c0b52bab81c0b82bb381c0bb2bb381c0bf2bb381c0c22bbb81c0c62bbb81c0ca2bbb81c0ce2bb381c0d22bb381c0d72bb381c0dd2bab986e8f11b9bd9c8e070364ee5359abe1d2e07033d2e3349a3dde0e0703212df2793c0e06fa7d3c5e2e070309add4aa549e4f0381b81c0bd5b649a4d0381b81c0b94b5c964b0281381c0b54b4c9248e0702c4ecf2391b81c0ae3b2c8a44e0702acec52190b81c0a83b048240e070298ebb1e8f381c0a33ad4763ae070284eaf1b8db81c09f3a9b81c09d2a7b81c09c2a5b81c09a2a3b81c0992a1381c09729e381c09629b381c095297b81c094295381c092292b81c091290381c09028db81c09028bb81c09228a381c0952) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨208,224,320,352,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 26269 :=
  Segment.checked (readColumns 256 0x86b81c0b7285b81c0b9284b81c0ba283b81c0bc283381c0bd282381c0be281381c0c0280381c0c127f381c0c327e381c0c427d381c0c627c381c0c827b381c0c927a381c0cb279381c0cd278ba1d0e07033d267c477b81c0d14e9d0ddce07034d466f376381c0d6551acdd2e0703656068372381c0dd5b994d7c621639805985e1699705b25a16f1645c6e0701609cee07015c9d6e0701589dce0701549e2e0701549e8e0701509eee0701509f4e0701509f8e0701509fee070150a04e070154a08e070154a0ee070158a12e07015ca16e070160a1ce070164a20e070168a26e070170a2ae070174a2ee07017ca34e070184a38e070190a3ae07019ca3ce0701a4a3ee0701b0a40e0701bca42e0701c8a44e0701d4a46e0701e4a48e0701f0a4ee070200a570582b81c084396c1a0ce07021ce5f0783b81c08b39842210e070240e652c9649e4f1d8ec2612e070251a692994c7e3f0a85381c09959b492491284b81c09e49cca2511781b81c0a349e469fce0702a4e7d1a7d381c0af3a0461eae0702d8e851678b81c0bd3a2449dae070318e8b0e73b81c0d33a3c2868f041a43f8690f61a3bb868ee81a3b8868ee070378a8ce07036ca8ae070360a8ae070354a88e070348a86e070340a84e070334a82e07032ca80e070324a7ee07031ca7ce070314a7ae070310a76e070308a74e070304a72e0702fca6ee0702f8a6ae0702f4a68e0702f0a64e0702eca60e0702e8a5ce0702e4a56e0702e4a52e0702e4a4ce0702e0a46e0702e0a42e0702e4a3ce0702e4a36e0702e4a30e0702e4a2ae0702e8a26e0702eca20e0702eca1ae0702f0a12e0702f4a0ce0702f8a06e0702fca00e0703009fae0703089f2e07030c9ece0703109e4e0703149dee0703189d6e070351a8c7373381c0db6db59accb46bb4c40000000000000000000000000000000000000000000000000001d8e0703689eee0703509fee070344a0ee070334a1ae070328a26e07031ca32e07030ca3ee0702f8a48e0702dca52e0702fd7e9d397381c0bc5e260e66e0702ed769539c381c0ba5d250e78e0702e974933a0b81c0b95ca48e8ae070248a92e07024ca9ae07024caa2e07024caa8e070250aaee070250ab6e070254abce070258ac2e070258ac6e07025cacce070264ad0e07026cad4e070274ad8e07027cadce070284adee070290ae2e070298ae4e0702a4ae6e0702b0ae8e0702bcaeae0702c8aece0702d4aeee0702e4aeee0702f0af0e0702fcaf0e07030caf0e070318af0e070328af0e070338af0e070348aeee07035caeee070370aece21bb3b06eaf51ba3ec6e4ff72381c0d93b8c09d4e07033cedf399cc11dce0703252dd399cc15e6e07030d2d9399cc19f0e0702fd2d5389c41dfae0702ed2cf2391c4a250984c160b0180b81c0b87b2c8a451188c0602e0702d56c72190c42210080381c0b25b0482410080381c0b04af47e3eff7fb81c0ae4adc763afe7f381c0ac4ac47238e0702a8ea9379bc6a34e0702a52a1349a46230e0702a129730984562ae07029d28b268f381c0a638d381c0a528cb81c0a528c381c0a528bb81c0a428bb81c0a428b381c0a528a381c0a6289381c0a7288381c0a9287381c0ac286381c0af285b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨208,216,320,352,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 27691 :=
  Segment.checked (readColumns 256 0x222e0702cca1ee0702d4a1ae0702d8a16e0702e0a12e0702e4a0ee0702eca0ae0702f0a06e0702f8a02e0702fc9fee0703049fae07030c9f6f47a3b5dae0703111f2ec76381c0c6441fd1eeeb75b81c0c84a1d11ece070329366e37a381c0cd511a8de4e07033d4e66378b81c0d25698cddce0703516460375b81c0d85c174dcae0703717e5b36416459e5716a9545b65417014c5c8e0701449cee0701409d6e0701409dce07013c9e2e07013c9eae0701389eee0701389f4e0701389fae070138a00e070138a04e07013ca0ae07013ca10e070140a14e070144a18e070148a1ee07014ca22e070150a28e070158a2ce07015ca32e070164a36e07016ca3ae070174a3ee070180a40e070188a42e070194a44e0701a0a48e0701aca4ae0701b8a4ce0701c4a50e0701d4a550582b81c07839641a0ce0701f0e5d0783b81c080397c1e0ee070210e5f0783b81c0883984ae572693472390884381c08c699ca2511e8f42612e07024566d20904562b0b85b81c09659cc7a12e07026ce791e81b81c0a139f475fee070298e811a7db81c0ad3a145deee0702d0e891479b81c0bc3a2c3ddce070314e8d0a74381c0d23a3c10690fd1a43d8690ef1a43a468ee51a3b8468ee070378a8ce07036ca8ce070360a8ae070358a88e07034ca88e070344a86e07033ca84e070334a82e07032ca80e070324a7ee07031ca7ae070314a78e070310a76e070308a72e070304a70e070300a6ce0702fca68e0702f8a64e0702f4a60e0702f0a5ce0702eca58e0702eca52e0702e8a4ee0702e8a48e0702e8a44e0702e8a3ee0702e8a3ae0702e8a34e0702e8a2ee0702e8a28e0702eca22e0702eca1ce0702f0a16e0702f4a10e0702f8a0ae0702fca04e0703009fce0703049f6e0703089eee07030c9e8e0703109e0e07034da6c6375b81c0d46a320dcce07036db6d66b33100000000000000000000000000000000000000000000000000001d4e07036c9eee070350a00e070340a0ee070330a1ce070324a2ae070318a36e070308a40e0702f4a4ce0702e0a56e070298a60e070270a6ae07025ca74e070250a7ce070248a86e070244a8ee0702e170903a5b81c0902a7b81c0912a9b81c0912ab381c0922ad381c0932aeb81c0932b0381c0942b1b81c0952b3381c0972b4381c0982b5381c09a2b6b81c09c2b7b81c09e2b8381c0a02b9381c0a32ba381c0a52bab81c0a82bb381c0ab2bbb81c0ae2bc381c0b12bcb81c0b42bd381c0b72bdb81c0ba2bdb81c0bd2be381c0c12be381c0c42be381c0c82be381c0cb2be381c0cf2bdb81c0d32bdb81c0d82bd381c0dc2bd3886f2ea1bc3cc6eefb71b81c0dc3bac01d4e07033cee90477b81c0c83b9415e6e070308ee33b9dc19f0e0702f52df3a9d419fce0702e52db269340e06e0702d52d547a3c964b0281381c0b25b451a8d249240a04e0702bd6cd44a248e470180b81c0ac5b1c86430080381c0aa4b0482410080381c0a84aec7a3ce070298eb51d8eb81c0a53abc6e36e07028cea7369b46632e07028929d329945e2ee07028528f2a90381c0a038eb81c0a028e381c09f28db81c09f28d381c09f28cb81c09f28c381c0a028bb81c0a128ab81c0a2289b81c0a4288b81c0a8288381c0ab287381c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨216,224,320,352,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 27719 :=
  Segment.checked (readColumns 256 0x228e0702c4a22e0702cca1ee0702d0a1ae0702d8a16e0702e0a12e0702e4a0ee0702eca0ae0703399cc562af1206e0702f8a02e0703009fee0703049fae07030c9f6e0703149f2ec76381c0c737bbadd6e0703251a7b47aba9d4e07032d2e7347a381c0cd4f1b8de4e07033d4a69378381c0d255998ddce0703556262375381c0d85b980dc6e0703797e5d36416c59c5916a15c5b25616f1505c4e07014c9cce0701489d4e0701449dae0701449e0e0701409e6e0701409ece07013c9f2e07013c9f8e07013c9fee070140a02e070140a08e070144a0ce070144a12e070148a16e07014ca1ce070150a20e070154a26e07015ca2ae070160a2ee070168a34e070170a38e070178a3ae070184a3ce07018ca40e070198a42e0701a4a44e0701b0a46e0701bca48e0701c8a4ce0701d8a510482381c0793954160ae0701f4e570582b81c08139641a0ce070214e590683381c08939649e4f2291466330683381c08e697c964b1b8dc1e0ee0702496671f86b81c09739b4820ee070270e731f81381c0a239e475fce0702a0e7d1b7d381c0ae3a045dece0702d4e851479381c0bd3a243ddae07031ce8b0973381c0d53a340c68cfc1a3bd068eed1a3ba068ce41a338068ce070374a8ae070368a8ae07035ca88e070354a88e070348a86e070340a84e070338a82e070330a80e070328a7ee070320a7ce070318a7ae070310a76e07030ca74e070304a70e070300a6ee0702fca6ae0702f8a68e0702f0a64e0702eca60e0702eca5ae0702e8a56e0702e4a52e0702e4a4ce0702e4a48e0702e0a42e0702e0a3ee0702e0a38e0702e0a32e0702e4a2ce0702e4a26e0702e4a22e0702e8a1ce0702e8a16e0702eca0ee0702f0a08e0702f4a02e0702f89fce0702fc9f4e0703009eee0703049e6e0703089dee0703109d6e07034da6c6372b81c0db6db55aac946cb3c41c0da1000000000000000000000000000000000000000000000000076b81c0d927c381c0d3280b81c0cf284b81c0cc287b81c0c828b381c0c528e381c0c2290b81c0bd293b81c0b8296381c0ad298b81c0bf5fa78e6ce070260a76e070254a7ee07024ca88e0702e572913a4381c0b95ca44e98e070244aa0e070244aa6e070248aaee070248ab4e07024cabce070250ac2e070250ac8e070254acce07025cad2e070260ad6e070268adae07026cadee070278ae2e070280ae6e070288aeae070294aece07029caeee0702a8af0e0702b4af2e0702c0af4e0702ccaf6e0702d8af8e0702e8af8e0702f4afae070300afae070310afae07031cafae07032cafae07033cafae07034caf8e070360af8e070370af6e21bd3ac6f2f41bc3edcae070360eef0075b81c0cd3bac09e0e070318ee93b9dc0deae0703052e53a9d40df6e0702f12e1289441208f279381c0b85b752a952793c0e06e0702d16d949a4c9a4d0381b81c0b15b551e8f2592c0a04e0702b96cf2391c0602e0702ad2cb229140602e0702a52c52190b81c0a73b048240e070294ebb1e8f381c0a43acc7238e070288eab1a8d381c0a13a8c6230e070280e99168b381c09f3a24ae571289381c09e491381c09e28fb81c09d28eb81c09d28e381c09d28d381c09e28cb81c09f28bb81c0a028ab81c0a3289b81c0a6288b81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨208,224,352,384,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 26520 :=
  Segment.checked (readColumns 256 0x273229143218e0702bd238e0702c8a2ae0702d0a1ee0702dca16e0702e4a10e0702f0a0ae0702f8a04e070300a00e0703089fce0703109f8e0703189f2e0703209eee070355aaca37ab81c0cc279b81c0ce278b81c0d0277381c0d2276381c0d4275381c0d6273b81c0d94e9f8dc6e07037550773591c85746e1601ac58e681661985a26416b9885b6611701805c8e0701789cee0701749d6e0701749dce0701709e0e0701709e6e07016c9eae07016c9eee07016c9f4e0701709f8e0701709fce070174a00e070178a06e07017ca0ae070180a0ee070184a12e070188a16e070190a1ae070198a1ee0701a0a20e0701aca22e0701b4a24e0701c0a24e0701cca26e0701d8a26e0701e4a26e0701f0a26e070200a24e07020ca22e07021ca20e07022ca1ce07023ca16e07024ca12e07025ca0ce07026ca04e0702809fee0702949f8e0702aca61287c381c0b039bc85eae0702dce771c78b81c0be39f45ddae07031ce831273b81c0d33a1c30689061a2c0068cf81a33bc68ee81a3b88690e070378a90e070368a90e070358a90e07034ca8ee070340a8ce070334a8ce07032ca8ae070320a88e070318a86e07030ca84e070304a82e0702fca80e0702f4a7ee0702eca7ce0702e8a78e0702e0a76e0702d8a72e0702d4a70e0702d0a6ce0702c8a66e0702c4a62e0702c4a5ee0702c0a58e0702c0a54e0702bca4ee0702bca48e0702bca44e0702b8a3ee0702b8a38e0702b8a32e0702bca2ce0702bca26e0702bca20e0702c0a18e0702c0a12e0702c4a0ce0702c4a04e0702c89fce0702cc9f6e0702cc9eee0702d09e4e0702d49dae07032d96b6373b81c0d66b33198b846e2ec5b0bf16cb105cae0703289cee07033c9d2e07034c9d0e07035c9cce0703788000000000000000000000000000000000000000000001d6e0703689ece0703549fce070344a08e070338a16e070330a22e070324a2ce07031ca38e07030ca42e070300a4ce0702f0a56e0702dca60e0702c0a6ae07029ca74e070284a7ce070274a84e07026ca8ce070268a94e070264a9ce070264aa4e070260aaae070260ab2e070260ab8e070264abee070264ac4e070268acae07026cacee070274ad2e070278ad8e070280adce070288adee07028cae2e070298ae6e0702a0ae8e0702a8aece0702b4aeee0702c0af0e0702ccaf2e0702d8af2e0702e8af4e0702f4af4e070304af6e070310af6e070320af6e070330af6e070340af6e070354af6e070368af4e01bd3a86f2f31bc3e86eefd72381c0d93bb4ea74fe75381c0ce4bacea74ff77b81c0c74b9ce270fe7b381c0c14b94a65304823c9e4e0702f16e14ca64a2510482381c0b85b749e4f0381b81c0b44b649a4d0381b81c0b04b54964b0281381c0ad4b449248e0702a8ecd2391b81c0a73b248a44e070290ec32090381c0a23af47e3ee070280eb71d8eb81c09e3abc6e36e070270ea91a8d381c09a3a846230e070260e99168b381c0963a3c4e26e070254e851188b81c09339e381c09029a381c08e296381c08c292b81c08928fb81c08628db81c08428bb81c0b359a14e28e0702cd66853) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨208,224,352,384,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 26239 :=
  Segment.checked (readColumns 256 0x244e0702b8a34e0702c4a2ae0702cca20e0702d4a18e0702e0a12e0702e8a0ce0702f0a08e0702f8a04e0703009fee0703089fae0703109f6e0703189f0e0703249ece07032c9e8e0703349e4e07033c9dee0703449dae07034c9d4e0703592280373b81c0d94f1d8e752c71b81c0dd541c127529589b0a672e5d1a09806616318c5966116897c5ac5e16d1705be5b171b81c05a273381c059275381c058276b81c058277b81c057279381c05727a381c05727b381c05727cb81c05827db81c05827eb81c05927fb81c05a280b81c05b281b81c05c282b81c05d283b81c05f284381c060285381c062286381c065286381c068286b81c06a287381c06d287381c070287381c073287381c076287381c07a287381c07d286b81c081286381c085285b81c088284b81c08c283b81c091282b81c095281b81c09a280b81c09e27f381c0a427db81c0a927c381c0af27ab81c0b6279381c0bd29bc81dae070318e771873b81c0d239f4486810b1a0c14684fd1a1bd4688ed1a2b9c68ae21a2b81c0de2a2b81c0da2a2b81c0d72a2b81c0d42a2381c0d12a2381c0cf2a1b81c0cc2a1381c0ca2a1381c0c82a0b81c0c52a0381c0c329fb81c0c129eb81c0c029e381c0be29db81c0bc29d381c0bb29c381c0b929bb81c0b829ab81c0b6299b81c0b5298381c0b5297381c0b4296381c0b3294b81c0b3293b81c0b3292381c0b2290b81c0b228fb81c0b228e381c0b228cb81c0b228b381c0b2289b81c0b3288381c0b3286381c0b4284b81c0b4283381c0b5281381c0b527fb81c0b627db81c0b627bb81c0b7279381c0b7277381c0cc662e0dd0e07035daece672ed1b8be16bb0c5aac9172381c0d1273381c0d4273b81c0d7272b81c0dd2000000000000000000000000000000000000000000000076381c0d927bb81c0d427fb81c0d1283381c0ce286381c0cb289381c0c928c381c0c728f381c0c4291b81c0c2294381c0bf296b81c0bb299381c0b729bb81c0b329e381c0ae2a0381c0a92a2b81c0a52a4b81c0a12a6b81c09f2a8b81c09e2aab81c09d2ac381c09c2adb81c09c2afb81c09c2b1381c09c2b2b81c09d2b4381c09e2b5381c09f2b6381c0a02b7381c0a22b8381c0a32b9381c0a52ba381c0a72bb381c0aa2bbb81c0ac2bcb81c0af2bd381c0b22bdb81c0b52bdb81c0b82be381c0bb2beb81c0bf2beb81c0c22bf381c0c62bf381c0ca2bf381c0ce2bf381c0d22bf381c0d62bf381c0dc2beb886faec1be3d46f6fb1bd401c8e070364ef30275381c0ce3bbcf67b0377b81c0c74bb4f67b047ab81c0c14ba4f279047db81c0bc4b95369b2994c1208e0702dd6e34ca64a2510482381c0b35b7d2e972793c0e06e0702c16d9269340e06e0702b12d52592c0a04e0702a52d12492381c0a73b348e46e070290ec72190b81c0a23b048240e070280ebb1e8f381c09d3acc7238e070270eab1a8d381c09a3a8c6230e070260e99168b381c0963a3c4e26e070250e811088381c09339bb81c090297381c08e294381c08c291b81c08a28f381c08628db81c08528bb81c0b45a21ce2ae0702d96c8b3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨208,224,384,416,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 28083 :=
  Segment.checked (readColumns 256 0x27ae070280a7ae070294a7ae0702a4a7ae0702b4a7ae0702c4a7ae0702d4a78e0702e4a790e87381c0bc39e43a1ce0702fce770d86b81c0c339d4361af67b381c0c649d48a450a7cb81c0c949c431e6e070330e6f0d77b81c0cf39a439d8e070344e651075381c0d4397449d0e070358e531673b81c0d8372b81c0da272381c0dc271381c0de2000000005e27c590971692445b68d171381c08b273381c088274b81c086276381c085277381c083278b81c08227a381c08227bb81c08127d381c08127eb81c081280381c081282381c081283b81c081285b81c082287b81c084289381c08628ab81c08828c381c08a28db81c08c28eb81c08e290b81c090292381c093293b81c095295b81c097297381c09a298b81c09d29ac2a14e07027ce6f0b85b81c0a239d4361ae070294e790e87381c0a939fc3e1ee0702b0e811088381c0b03a144622e0702d0e871188be1f0e0702e128912893e5f2e0702f528d2c9644e26f97cb81c0c25a3c7a3cf678381c0c84a447e3ef774b81c0cf4a4c8240f872381c0d84a53e4696f61a5bbc698e11a6381c0da2a6381c0d52a6b81c0d12a6b81c0cd2a6381c0c92a6381c0c52a6381c0c22a6381c0be2a6381c0bb2a5b81c0b82a5b81c0b52a5381c0b22a4b81c0af2a4381c0ac2a3b81c0aa2a3381c0a72a2b81c0a52a1b81c0a32a1381c0a12a0381c09f29fb81c09d29eb81c09c29db81c09a29cb81c09929b381c09829a381c097298b81c096297b81c095296381c094294b81c094293381c093291b81c093290381c09328eb81c09228d381c09228bb81c092289b81c092288381c092286381c092284381c093282b81c093280b81c09327e381c09427c381c095279b81c095277381c0bb5da58dd0e0703399cbc5e2611bc9916ea6c5cce0702749d6e0702809dee0702889e4e0702949e8e0702a09eee0702ac9f0e0702b89f4e0702c49f6e0702d49f6e0702e09f8e0702f09f8e0703009f6e0703109f4e0703249f0e07033c9e8e0703589dae01000000000000000000000000000000000073381c0dd276b81c0da279b81c0d727c381c0d327eb81c0cf5ca84e04e070325809b383b81c0bc5e25ce16e0702e97494388381c0b95ca48e28e0702e1709038cb81c0b85c23ce3ae0702dd6e8e390b81c08e292b81c08d295381c08d297381c08d299381c08d29b381c08e29cb81c08e29eb81c08f2a0b81c0902a2381c0902a3b81c0912a5381c0922a6b81c0932a8381c0952a9b81c0962aab81c0982abb81c09a2acb81c09c2adb81c09e2aeb81c0a02afb81c0a22b0381c0a42b1381c0a72b1b81c0a92b2b81c0ac2b3381c0af2b3b81c0b12b4381c0b42b4b81c0b82b5381c0bb2b5b81c0bf2b5b81c0c32b5b81c0c72b6381c0cb2b6381c0d02b6381c0d52b6381c0dd2b5bac6d72c963b4ad4eb71b81c0da3b4c924902813c5e2e0703416d1249240a04e0703252cf2391c0602e07030d2cd2391b81c0be3b2c8a44e0702e8ec72190b81c0b63b0b81c0b22b0381c0ae2af381c0ab2ae381c0a82acb81c0a52abb81c0a22aab81c09f2a9381c09d2a8381c09b2a6b81c0982a5b81c0962a4381c0942a2b81c0922a1381c0902a0381c08e29eb81c08c29d381c08a29b381c088299381c086296b81c085294b81c084292381c0842) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨208,224,384,416,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 27295 :=
  Segment.checked (readColumns 256 0x27ee07028ca80e0702a0a80e0702aca80e0702bca82e0702cca831088381c0b63a0c4220e0702e4e831088381c0bd3a143618e070300e851580381c0c33a14b2592190c5df6e070315683177b381c0c83a045de6e07032ce7f1878381c0ce39ec61dce070340e771976381c0d239cc69d4e070354e6f1c74b81c0d739a471cee070364e651b72b81c0db398465c4e070378e5f17195c5840001609815e23c58a89166a145a88216d9fc5c07d172381c07b273b81c07a275381c079276b81c078277b81c077279381c07727a381c07727bb81c07727cb81c07727e381c07827f381c078280b81c079282381c07a283b81c07c284b81c07e285b81c080286381c082287381c085288381c087288b81c08a289b81c08c28a381c08f28b381c09228cb81c09528fb81c098293452290381b81c09b495c62310582b81c09e49746a35108841e0ee0702856630884381c0a5399c2612e0702a4e6b0a853d5eae0702b526f1d8ec42210a8541e0f0481b81c0b179c419f6e0702d4e75209041dece0702e92792291421e2e07030127d2391c25dae0703192810974b81c0cd3a141dcae07035ce89041a2bfc68cf81a33b868ee21a4381c0dc2a4381c0d82a4381c0d32a4381c0d02a4381c0cc2a4381c0c92a4381c0c52a4381c0c22a4381c0bf2a4381c0bc2a3b81c0b92a3b81c0b62a3381c0b32a2b81c0b12a2381c0af2a1b81c0ad2a1381c0ab2a0381c0a929fb81c0a729eb81c0a529e381c0a329d381c0a229c381c0a129ab81c0a0299b81c09f298b81c09e297381c09d295b81c09c294b81c09c293381c09b291b81c09b290381c09b28eb81c09a28d381c09a28bb81c09a289b81c09a288381c09a286381c09b284b81c09b282b81c09b280b81c09c27eb81c09c27c381c09d27a381c09d277b81c0bf5fa78dd0e070341a0c0602811bca116e2905cae0702989d4e0702a49dce0702ac9e2e0702b89e6e0702c49eae0702d49eee0702e09f0e0702ec9f2e0702fc9f2e07030c9f2e07031c9f0e07032c9ece0703449e6e07035c9dae1100000000000000000000000000000000000073b81c0dc277381c0d827ab81c0d627d381c0d427fb81c0d1282b81c0ce285381c0cb287b81c0c6289b81c0c128c381c0c2612cd66a448eb81c0bf5fabd5e9e490b81c0bd5ea68e4ce0702f17898395381c0bb5da58e5ee070258a66e070254a6ee070254a76e070254a7ee070254a86e070254a8ce070254a94e070258a9ae070258aa2e07025caa8e070260aace070264ab2e07026cab6e070270abae070278abee070280ac2e070288ac6e070290acae070298acee0702a0ad0e0702a8ad4e0702b4ad6e0702bcad8e0702c8adae0702d4adce0702e0adee0702ecae0e0702f8ae2e070308ae2e070318ae2e070328ae2e070338ae2e07034cae2e070364ae2e11b8bbc6e0f31b7cc260f171b81c0da4b73c5d6e070340edb269340e06f178b81c0c95b649a4d0381b81c0c34b5c964b0281381c0bd4b4c9248e0702e4ed12492381c0b53b348e46e0702c4ec92291381c0ad3b1381c0aa2b0381c0a72af381c0a42adb81c0a12acb81c09e2ab381c09c2a9b81c09a2a8381c0972a6b81c0952a5381c0932a3b81c0912a2381c08f2a0381c08c29eb81c08a29cb81c08829ab81c086298381c084295b81c082293381c082290b81c0812) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨208,224,416,448,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 28576 :=
  Segment.checked (readColumns 256 0xa3b81c0942a3b81c0992a4381c09d2a4b81c0a12a4b81c0a42a5381c0a82a5381c0ac2a5381c0b02a5381c0b32a5b81c0b72a5b81c0ba2a5c562ae0702f8e95158ab81c0c13a54562ae070314e93148a3e9f4e070321293148a3e9f4e07032d28efa78381c0cf3a33edd6e070348e8afb73b81c0d53a1bedc8e070364e851e8f3edc4e070375280fa19f3d4678f319d3c466ef019a3c0662f1196bd4652fa19140462f0c1000060a885929c167a5c5c4e070379ac94371b81c092272381c090274381c08f275b81c08e277381c08e278b81c08d27a381c08d27bb81c08f27d381c09127eb81c09327fb81c094280b81c096282381c098283381c09a284381c09c285381c09e286b81c0a0288b81c0a228d381c0a4291446230180b81c0a6493c562b0381b81c0a9495c160ae0702ace5d0783b81c0ae398c2210e0702c4e670984b81c0b439ac2a14ff7fbd5eae0702e166f0b85c0200f57ab81c0bc59cc66330984c0602fd7ebe9f2e070301e772b95c6e36fc79381c0c459e47238fd76b81c0ca49f4763afd74381c0d04a03f9c8e070360e84fd1a1be4688f21a2b9468ce070370a8ce07035ca8ee07034ca8ee07033ca90e07032ca90e070320a90e070310a90e070304a90e0702f8a90e0702e8a8ee0702dca8ee0702d0a8ee0702c4a8ce0702b8a8ce0702aca8ae0702a4a88e070298a86e07028ca84e070284a82e070278a80e070270a7ee070268a7ae070260a76e070258a72e070254a6ee070250a68e07024ca64e070244a5ee070240a58e070240a54e07023ca4ee070238a48e070234a40e070234a3ae070230a34e070230a2ee070230a26e07022ca1ee07022ca16e07022ca0ee07022ca06e07022c9fee07022c9f4e0702309eae0702309e0e0702309d2e0702dd6e8d36fa385ba90173b81c091276b81c093278b81c09527ab81c09727cb81c09927db81c09b27f381c09e280381c0a0281381c0a3282381c0a5282b81c0a8283381c0ab283b81c0ae284381c0b1284381c0b4284381c0b7284381c0bb283b81c0bf283381c0c3282b81c0c7281b81c0cc280381c0d227db81c0d9278b944000000000000000000000000001cae0703749d4e0703689dee0703609e6e07035c9f0e0703549f8e070348a02e07033ca0ae07032ca12e070318a1ce0702ed72b65b2c964aa589381c0c2612cd66a348bb81c0c06027ce36e0702f97c9c38fb81c0bd5ea68e48e070264a50e070260a58e070260a60e070260a68e07025ca70e07025ca78e07025ca7ee070260a86e070260a8ce070260a92e070264a98e07026ca9ee070270aa2e070278aa6e07027caace070284ab0e070288ab4e070290ab8e070298abae0702a0abee0702a8ac2e0702b0ac4e0702bcac8e0702c4acae0702d0acce0702d8acee0702e4ad0e0702f4ad2e070300ad4e07030cad6e07031cad6e07032cad8e070340ad8e070354adae070370adaeb1b6cb258ec2b63a9c6e070368ed949a4c9a4d0381bc5e2e070341ad72592c0a04e0703212d52592c0a04e0703092d32492381c0bd3b449248e0702e0ecf2391b81c0b33b2b81c0af2b1b81c0ab2b1381c0a82b0381c0a42af381c0a12ae381c09e2ad381c09b2ac381c0982aab81c0952a9b81c0932a8b81c0902a7381c08d2a6381c08b2a4b81c0892a3b81c0862a2381c0842a1381c08229fb81c08029db81c07e29bb81c07c299b81c07b298381c07a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨208,224,416,448,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 27701 :=
  Segment.checked (readColumns 256 0xa5381c0962a5b81c09a2a6381c09e2a6b81c0a22a7381c0a62a7b81c0a92a7b81c0ad2a8381c0b12a8c6230e0702d0ea3188c381c0b73a8c6230e0702ecea5198cb81c0be3a946632fc7e381c0c14a8c6230fc7e381c0c54a8caa55168b43219037bb81c0c86a8411e4e07032ce9f0477381c0ce3a7ca6530475381c0d14a74a6530474381c0d54a6ca2510372b81c0d84a6409c4e070374e96ff1a53e4690f71a33d0688f21a13c4680f119ebcc674f619bbe4668fc197c006550657a7ca470d5e25498a90165a3059e89169a1c5c6e070375b285372381c084272b81c083273b81c083275381c083276381c083277b81c083278b81c08327a381c08527b381c08727c381c08a27cb81c08c27db81c08e27e381c09027eb81c09327f381c09527fb81c097280381c09a280381c09c280381c09f280381c0a127fb81c0a427f381c0a727eb81c0aa27e381c0ae27d381c0b127bb81c0b527ab81c0b9279381c0bd277b81c0c2296c65d8e070320e651474b81c0ce39b43dcae07035ce730919e40c67afd19fbcc680e81a0b80684e07036ca84e07035ca86e07034ca86e07033ca88e070330a88e070320a88e070314a88e070308a88e0702fca88e0702f0a88e0702e4a88e0702d8a86e0702cca86e0702c0a84e0702b4a82e0702aca82e0702a0a80e070298a7ee070290a7ae070284a78e07027ca74e070278a70e070274a6ce07026ca66e070268a62e070264a5ee070260a58e07025ca52e07025ca4ce070258a46e070254a40e070254a3ae070250a34e070250a2ee070250a26e07024ca20e07024ca18e07024ca10e07024ca08e07024c9fee07024c9f6e07024c9ece0702509e0e0702e97494374b81c0ce672ed769546f2585b898173381c09a276381c09c278b81c09e27ab81c0a027c381c0a227d381c0a527eb81c0a727fb81c0aa280b81c0ac281381c0af281b81c0b2282381c0b5282b81c0b8282b81c0bb282b81c0bf282b81c0c3282381c0c7281381c0cb280381c0d027eb81c0d627bb81c0de200000000000000000000000000000073381c0dc276381c0d8278b81c0d627b381c0d527d381c0d327fb81c0d2282381c0d0284381c0ce286b81c0cb289381c0c828bb81c0c528db81c0c0290381c0bb292b81c0b4294b81c0ac297381c0a6299381c0a329b381c0a129d381c0a029f381c09f2a1381c09e2a3381c09e2a4b81c09e2a6381c09e2a8381c09e2a9b81c09f2aab81c0a12ac381c0a22ad381c0a32ae381c0a52af381c0a62b0381c0a82b1381c0aa2b2381c0ab2b2b81c0ae2b3b81c0b02b4b81c0b22b5381c0b42b5b81c0b72b6381c0ba2b6b81c0bd2b7381c0c02b7b81c0c32b8381c0c72b8b81c0ca2b8b81c0ce2b9381c0d32b9381c0d92b93846e4ee1b93c86e330983c1c6e0703692e330983c1d8e07033d2e1289441208f279381c0c75b7c9e4f0381b81c0c14b749e4f0381b81c0bc4b6c9a4ce0702dced72592b81c0b23b54964ae0702b8ed12492381c0aa3b3381c0a62b2381c0a32b1381c0a02b0381c09c2af381c0992adb81c0962acb81c0942ab381c0912aa381c08e2a8b81c08c2a7381c0892a5b81c0872a4b81c0842a3381c0822a1b81c07f2a0381c07d29db81c07b29bb81c079299b81c078297b81c0772) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨208,224,384,416,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 26374 :=
  Segment.checked (readColumns 256 0xa0b81c0a62a0b81c0aa2a144622e0702b4e871188b81c0b13a244a24e0702d0e8b1289381c0b73a347620e0702e4e8f2184381c0bc3a448a04e0702fce91227f381c0c23a4c89f4e070310e91217bb81c0c73a4485e8e070324e8f2079381c0cc3a3481e0e070338e8b3399c85dce0703412892076381c0d33a1c7dd4e070354e871d74381c0d73a146dcce070368e831771b81c0dd3a044c67f1019ec446751219b451469229945d608729647172822609f45907a1679dc5aa7516d9cc5be71171b81c070273381c06f274b81c06e275b81c06e276b81c06d277b81c06d279381c06d27a381c06e27b381c06e27c381c06f27d381c07027e381c07027fb81c072280b81c074281381c076281b81c079282381c07b282b81c07e283381c080283b81c083283b81c086283b81c089283b81c08c283b81c08f283381c093282b81c096282381c09a281381c09d280381c0a127f381c0a527e381c0a927cb81c0ae27b381c0b327a381c0b8278b81c0be277381c0c429947dd4e070330e6f1773381c0d639d44067b0a19f40c67efb1a0bc0684e61a1380686e07036ca86e070360a88e070350a88e070340a88e070334a88e070328a88e07031ca88e070310a88e070304a88e0702f8a86e0702eca86e0702e4a84e0702d8a82e0702d0a80e0702c8a7ce0702c0a7ae0702bca78e0702b4a74e0702aca70e0702a8a6ce0702a0a68e07029ca64e070298a60e070298a5ae070294a56e070290a50e070290a4ae07028ca46e07028ca40e070288a3ae070288a34e070288a2ee070288a26e070288a20e070288a18e070288a12e07028ca0ae07028ca02e07028c9fae0702909f2e0702909e8e0702909dee07030d86a5374381c0d26931188a746eaa45b6ab172381c0ae274b81c0b1276b81c0b4278381c0b7279381c0bb27a381c0be27ab81c0c127b381c0c527b381c0c927b381c0cd27ab81c0d2279381c0d8276384400000000000000000000000000000000000001d0e07036c9e0e07035c9eee0703509f8e070348a04e070340a0ee070338a1ae070330a24e070328a2ee07031ca38e070310a42e070300a4ce0702eca56e0702d8a5ee0702c0a68e0702a4a70e070290a7ae070284a82e07027ca8ae070278a92e070274a98e070270aa0e070270aa6e070270aace070270ab4e070274ab8e070278abee07027cac2e070284ac8e070288acce070290ad0e070294ad4e07029cad6e0702a4adae0702acadce0702b8ae0e0702c0ae2e0702c8ae4e0702d4ae6e0702e0ae8e0702ecaeae0702f8aece070304aece070314aeee070324aeee070334aeee070348aeee07035caeee070374aece71bb3c86eaf71ba4da6cf871b81c0da4b9cda6cf974b81c0cf4b94d66af978381c0c84b8d3299289441208f279381c0c26b853299289441208e0702f56dd2793c0e06e0702e12d92693381c0b43b5c964ae0702c0ed32492381c0ac3b3c8e46e0702a4ec92291381c0a63b148642e07028cebf1f8fb81c0a03ae381c09e2acb81c09b2ab381c0992a9381c0972a7b81c0952a5b81c0922a3b81c0902a1b81c08e29fb81c08c29db81c08a29bb81c087299381c085296381c083293381c081291381c08128f381c0802) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨208,224,416,448,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 27575 :=
  Segment.checked (readColumns 256 0xa7381c0982a7b81c09c2a8381c0a02a8b81c0a42a9381c0a72a9b81c0ab2aa46a34e0702b8eab1a8d381c0b13ab46e36e0702d4eaf1b8db81c0b83ac47238fe7f381c0bb4ac472390d86bf9fce0702f96b33399c82410d7fb81c0c15ac439f2e070310eb10e7ab81c0c73ac435e2e070328eaf0c77381c0ce3abcc6630c75b81c0d14ab42dd2e070350ead0a73381c0d83aac1dc6e070370eab021aa3f46a6f91a8bd86a0f41a73cc69af21a5bcc692f41a33d4688f756a44a82fa5ba28a7cfc5fa14a76ff62a08a7102659fca6707679f4a5b0f691ec9c4e070379ac7a371b81c0dd6e369b4d46a31d8ead569e5dcae0701e09cee0701e09d0e0701e09d4e0701e09d8e0701e49dce0701e49e0e0701e89e4e0701f09e8e0701f89eae0702049eee07020c9f0e0702189f2e0702249f4e07022c9f6e0702389f8e0702449f8e0702509f8e07025c9f8e0702649f8e0702749f8e0702809f6e07028c9f4e0702989f2e0702a89eee0702b89ece0702c89e8e0702d89e4e0702ec9e0e0703009dae0703189d4e0703349cce070358825f13199c2c66b0219c3dc672ed19db94678e019eb81c0db29f381c0d729fb81c0d42a0381c0d02a0381c0cd2a0b81c0ca2a0b81c0c72a0b81c0c32a0b81c0c02a0b81c0be2a0b81c0bb2a0381c0b82a0381c0b529fb81c0b329fb81c0b029f381c0ae29eb81c0ab29e381c0a929d381c0a729cb81c0a629bb81c0a429ab81c0a3299381c0a2298381c0a1297381c0a0295b81c09f294b81c09e293381c09e291b81c09d290381c09c28eb81c09c28d381c09c28bb81c09b289b81c09b288381c09b286381c09b284381c09b282381c09a280381c09a27db81c09b27b381c09b278381c0be5f26cdd2e07033d9ebe5f2711bc9d16da7c5cce0702849d8e0702909e0e0702989e8e0702a09eee0702ac9f2e0702b49f8e0702c09fae0702cc9fee0702d4a00e0702e0a02e0702eca04e0702fca04e070308a02e070318a02e0703289fee0703389fae0703509f4e0703689e4e410000000000000000000000000000000074381c0db277381c0d7279b81c0d527c381c0d327eb81c0d1281381c0d0283b81c0ce286381c0cd288b81c0cc28b381c0ca28db81c0c8290381c0c6292b81c0c3295381c0c0297b81c0bc299b81c0b829c381c0b429e381c0b02a0381c0ac2a2381c0a92a4381c0a72a6381c0a52a7b81c0a42a9b81c0a42ab381c0a42acb81c0a42ae381c0a52af381c0a62b0381c0a72b1b81c0a82b2b81c0aa2b3b81c0ab2b4381c0ad2b5381c0af2b6381c0b12b6b81c0b32b7b81c0b52b8381c0b82b8b81c0ba2b9381c0bd2b9b81c0c02ba381c0c32bab81c0c62bb381c0ca2bb381c0ce2bbb81c0d22bbb81c0d62bbb81c0dc2bbb9c6eef21bbbdc6ef379bbddc6e0703692ed369b3ddd4e07033d2eb359ac562b0582bf5faf97cbd9e6e07031e2e94fa7caa550582bc9e4e070301ae52994c1208e0702ed2e3289441208e0702d92e12894381c0b13b749e4ee0702b4edb2693381c0a93b5c964ae070294ed12492381c0a23b3381c09f2b2381c09b2b0b81c0982afb81c0962ae381c0932acb81c0902ab381c08d2a9b81c08b2a8381c0882a6b81c0852a5381c0832a3381c0802a1b81c07e29fb81c07b29d381c07829b381c077298b81c075296381c0742) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)

def b35 : Box := ⟨208,224,384,416,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b35c0 : Segment b35 0 256 26216 :=
  Segment.checked (readColumns 256 0x9fb81c0a82a044220e0702ace831088381c0ae3a1caa551188b81c0b14a2cb62ee0702cce8f2f88381c0b63a54be14e0702e4e992e83381c0bb3a74b604e0702f8e9f2c7fb81c0c03a7ca9f8e07030ce9f297cb81c0c53a7ca5ece070320e9f287a381c0ca3a7c9de4e070330e9f2678381c0cf3a7c95dce070344e9f2276381c0d33a7c7dd2e070358e9d1c73b81c0d83a745dc6e070374e9d131a6c3c6990e1a54394a812a44355c7b2a34396c762a243d7a732a1441887029fc45946d29e44da06b29c459aa6929a469b467296485be66271381c065272b81c064274381c064275381c064276381c064277381c064278381c064279381c06527a381c06627ab81c06627bb81c06727cb81c06927db81c06a27eb81c06c27f381c06f27fb81c071280381c074280b81c077280b81c07a281381c07d281381c080281381c083281381c087281381c08a281381c08e280b81c091280381c09527fb81c09927f381c09d27e381c0a227d381c0a627c381c0ab27b381c0b027a381c0b5279381c0bb277b81c0c2275b81c0ca273381c0d520964746651319ac28670ff19d3d4676ec19e39867ae119f381c0dd29fb81c0d929fb81c0d62a0381c0d22a0381c0cf2a0381c0cc2a0381c0c92a0381c0c62a0381c0c32a0381c0c129fb81c0bf29f381c0bc29eb81c0ba29e381c0b829db81c0b729d381c0b529c381c0b329bb81c0b129ab81c0b0299b81c0af298b81c0ae297b81c0ad296381c0ac295381c0ac293b81c0ab292b81c0ab291381c0aa28fb81c0aa28e381c0aa28d381c0aa28b381c0a9289b81c0a9288381c0a9286b81c0aa284b81c0aa282b81c0aa281381c0aa27f381c0aa27cb81c0aa27ab81c0ab277b81c0c6632acdd0e070351a8c763ab51baaf16cac85c6e07032d96b5374381c0b9276381c0bc277b81c0c0278b81c0c3279381c0c7279b81c0ca279b81c0ce279381c0d2278381c0d8275b8040000000000000000000000000000000000000001d2e0703689e4e0703589f2e07034c9fee070344a0ae07033ca14e070334a20e07032ca2ae070328a36e070320a40e070318a4ae070310a54e070304a5ee0702f8a68e0702eca72e0702e0a7ce0702d0a84e0702c0a8ce0702b0a94e0702a4a9ce070298aa4e070294aace07028cab2e070288ab8e070288abee070288ac4e07028cacae070290acee070294ad4e070298ad8e07029cadce0702a4ae0e0702a8ae2e0702b0ae6e0702bcae8e0702c4aece0702ccaeee0702d8af0e0702e0af2e0702ecaf4e0702f8af6e070304af8e070314af8e070320af8e070330af8e070340af8e070354af8e070368af8e11be3b06f6f61bdbf06f4ff72381c0d93bc4f2790174b81c0cf4bbcf2790277381c0c74bb4f279027a381c0c14ba4ee771e8f442210984c09f8e0702f1ee52994c1208e0702dd2e34ca64a2510482381c0b35b7c9e4f0381b81c0af4b6c9a4d0381b81c0ac4b5c964ae0702a0ed12492381c0a53b2c8a44e07028cec52190b81c0a03afc7e3ee070274eb91e8f381c09b3ac47238e070264ea91a8d381c0973a7c5e2ee070254e97158ab81c0933a2b81c0912a0381c08f29d381c08c29ab81c08a298381c088295b81c086293381c083291381c08228f381c08228db81c0812) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b35_ok : Covered b35 := finish b35c0 (by decide)

def b36 : Box := ⟨208,224,416,448,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b36c0 : Segment b36 0 256 27635 :=
  Segment.checked (readColumns 256 0xa8381c09b2a9381c09e2a9b81c0a22aab81c0a52ab46e36e0702a4eb11c8e381c0ac3acc7238e0702bceb71d8eb81c0b23ae47a3ce0702d4ebb1e8f43a1cff7fb81c0b85af4ea751783b81c0bb4afcee772994c6202e0702f96bf187e381c0c13afc5df0e070310ebf167ab81c0c73afc55e2e070328ebf399cc51dee0703352bf1376381c0d03afc45d4e07034cebf0e73b81c0d73af429c6e070370ebd051af3fc6bafc1ae3e46b6f61acbd06b0f21abbc86aaf354a18aa6f459200aa2f55c9eca9ef65f9e0a9af8629d4a96f9651cca90fb679c4a8aff691c0a85046a9bca7d0971381c0de6c1b92730f72381c0dd6eb65b2d26931188a7539ba2671773381c06e374381c06e275381c06e276381c06f276b81c06f277b81c070278b81c071279b81c07427a381c07627ab81c07927bb81c07b27c381c07e27cb81c08127d381c08427db81c08727db81c08a27e381c08e27e381c09127e381c09427e381c09827db81c09b27db81c09f27d381c0a227cb81c0a627c381c0aa27bb81c0af27ab81c0b3279b81c0b8278b81c0be277b81c0c4275b81c0cb273381c0d52000094c3065cff1993d0668ec19b398670e119cb81c0dd29d381c0d929db81c0d629e381c0d329e381c0cf29eb81c0cc29eb81c0c929eb81c0c629eb81c0c329eb81c0c029eb81c0bd29eb81c0bb29e381c0b829e381c0b629db81c0b329d381c0b129cb81c0af29bb81c0ad29ab81c0ac299b81c0ab298b81c0a9297b81c0a8296b81c0a7295b81c0a6294381c0a6292b81c0a5291b81c0a4290381c0a428eb81c0a328d381c0a328bb81c0a2289b81c0a2288381c0a2286381c0a2284381c0a2282381c0a1280381c0a127db81c0a127b381c0a1278b81c0c160a88dd2e070345a2c26128d1baa416d2985cae0702a49d6e0702ac9dee0702b89e6e0702c09ece0702cc9f0e0702d89f4e0702e49f8e0702ec9fae0702f89fce0703049fce0703149fce0703209fae0703309f8e0703449f4e0703589ece070374800000000000000000000000000000000001d2e0703689e0e0703589ece07034c9f6e070344a00e07033ca0ae070338a16e070330a20e07032ca2ae070328a34e070328a40e070324a4ae07031ca54e070318a5ee070310a68e070304a72e0702fca7ae0702f0a84e0702e4a8ce0702d8a94e0702cca9ce0702c0aa4e0702b4aaae0702acab2e0702a8ab8e0702a4abee0702a4ac4e0702a8ac8e0702a8acee0702acad2e0702b0ad6e0702b4adae0702bcadee0702c0ae0e0702c8ae4e0702d0ae6e0702d8aeae0702e0aece0702ecaeee0702f4af0e070300af2e07030caf4e070318af6e070324af6e070334af8e070344af8e070354afae070368afae01bebb06faf51be3ec6f8fe72381c0d93bdcf67aff74b81c0ce4bd4f67b0077b81c0c64bc4f279007b381c0c04bbd46a32b95c160af279381c0ba6bb542a12b95c160ae0702d56e92a954160ae0702c52e52994c1208e0702b12e32894381c0a83b7c9e4ee070294ed92693381c0a13b54964ae070278ecf2391b81c09b3b2c8a44e070260ec52190b81c0953af381c0922adb81c0902ac381c08d2aa381c08a2a8381c0882a6b81c0852a4b81c0822a2b81c07f2a0b81c07c29eb81c07a29bb81c077299381c075296b81c073294b81c0712) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b36_ok : Covered b36 := finish b36c0 (by decide)

def b37 : Box := ⟨208,224,448,480,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b37c0 : Segment b37 0 256 28400 :=
  Segment.checked (readColumns 256 0xa6b81c08d2a7b81c0902a8381c0942a8381c0982a8b81c09c2a9381c0a02a9b81c0a32a9b81c0a72aa381c0ab2aa381c0ae2aab81c0b22aab81c0b62aab81c0ba2aab81c0bd2aac6a34e070304eab1a8d381c0c53aac6a34fd7eb81c0c94aa46a34fd7eb81c0cd4a9c6632fc7e3d5eaee77381c0d16a93c5cee070358ea2f071381c0dd3a848240f12a7bb869ce71a6380694e070370a90e070368a8ee070364a88e070360a84e070360a80e070360a7ce070364a76e070368a70e07036ca6ae070374a64e119739c652f01923e46370471381c0de371b81c0dd272b81c0db273381c0da273b81c0d9274381c0d8274b81c0d7592b4dd4e07035980a5375b81c0d96cb49a4c46229d5d6e0702a09d8e0702a49dae0702a89dae0702a89dee0702ac9e0e0702ac9e4e0702b09e6e0702b09eae0702b49ece0702b89eee0702bc9eee0702c49eee0702c89eee0702d09eee0702d89ece0702e09eae0702ec9e8e0702f49e4e070300a3b1477b81c0c4391c3ddae070320e531b8dc35d4e07033125b0b73b81c0d2398c21c8e070364e6b0319bbf8672f819d3b4678e119eb81c0db29f381c0d729fb81c0d32a0381c0cf2a0b81c0cc2a0b81c0c82a1381c0c52a1381c0c22a1381c0be2a1381c0bb2a1381c0b82a1381c0b52a1381c0b22a1381c0af2a0b81c0ac2a0b81c0a92a0381c0a72a0381c0a429fb81c0a129f381c09f29eb81c09c29db81c09a29d381c09829c381c09629b381c09429a381c092299381c091298381c08f297381c08e296381c08c294b81c08b293381c08a291b81c08a290381c08928e381c08828cb81c08728ab81c087289381c086287381c086285381c086282b81c085280b81c08527e381c08527bb81c085278b81c085274b81c0b359a18dbe8616ea205d0e0702249dce0702289e6e0702309f0e0702349f6e07023c9fee070244a04e07024ca0ae070250a0ee070258a12e070264a16e07026ca1ae070274a1ee07027ca20e070288a22e070290a26e07029ca26e0702a4a28e0702b0a28e0702bca2ae0702c8a2ae0702d4a2ae0702e0a28e0702f0a26e0702fca24e07030ca22e070320a1ce070330a14e070348a0ae07035c9fce0100000000000000000000072381c0dd273b81c0da275381c0d9276381c0d7278381c0d6279b81c0d527bb81c0d527db81c0d4280381c0d2282381c0d0284b81c0cd286b81c0ca289381c0c528b381c0c028db81c0b8290381c0b0292381c0ab294381c0a8296b81c0a6298b81c0a429ab81c0a329cb81c0a229eb81c0a22a0381c0a22a2381c0a22a3b81c0a32a5381c0a42a6381c0a52a7381c0a62a8b81c0a72a9b81c0a92aab81c0aa2abb81c0ab2acb81c0ad2adb81c0af2ae381c0b12af381c0b32b0381c0b52b0b81c0b72b1381c0b92b2381c0bc2b2b81c0bf2b3381c0c22b3b81c0c52b4381c0c92b4b81c0cd2b4b81c0d12b5381c0d62b5b81c0dd2b5bac6d72c963b4ad6eb71b81c0da3b5c964b02813c5e2e0703416d72592c0a04e0703212d52592c0a04e0703092d52592b81c0bc3b4c9248e0702dced12492381c0b23b3b81c0ad2b3381c0a92b2381c0a52b1381c0a12b0b81c09e2afb81c09b2aeb81c0972adb81c0942acb81c0912abb81c08e2aab81c08c2a9b81c0892a8381c0862a7381c0842a6381c0812a4b81c07f2a3b81c07d2a2381c07a2a0b81c07829f381c07729d381c07529bb81c0742) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b37_ok : Covered b37 := finish b37c0 (by decide)

def b38 : Box := ⟨208,224,448,480,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b38c0 : Segment b38 0 256 28137 :=
  Segment.checked (readColumns 256 0xa8b81c08d2a9b81c0912aa381c0942aab81c0982ab381c09c2abb81c0a02ac381c0a42acb81c0a72ad381c0ab2ad381c0af2adb81c0b22ae47a3ce0702d8eb91e8f381c0ba3ae47a3ce0702f4eb91e8f381c0c13ae47a3cff7fb81c0c54ae47a3cff7fb81c0c94adca653108841208fe7f3e1e2e070335eb72a953e5d4e0703452b52994be1cce0703592b328943e1c4e0703712b2f71ac3c86aeec1aab946a8e01a9381c0de2a8b81c0dc2a7b81c0db2a6b81c0db2a5b81c0db2a4b81c0db2a3b81c0dc2a2b81c0dd2a1b81c0de2a038467ae619d3b066cf21993e5c6e070374e590172b81c0dc392c29cce070368dcee070365649d374b81c0d75c264dd4e0703597a96375b81c0d461a50dd8e07035daed56ab49a4d0683359aba5d24e1dce07035daece672ed7695577b81c098277b81c09a278381c09c278b81c09e278b81c0a0279381c0a2279b81c0a3279b81c0a527a381c0a627ab81c0a827ab81c0aa27ab81c0ab27ab81c0ad27ab81c0b027ab81c0b227a381c0b4279b81c0b7279381c0ba278b81c0bd277b81c0c1276b81c0c5275b81c0ca274381c0d0272b81c0d82095c3865d06198bf4668f219b39c670e019cb81c0db29d381c0d729e381c0d429e381c0d029eb81c0cd29f381c0c929fb81c0c629fb81c0c329fb81c0c029fb81c0bd29fb81c0ba29fb81c0b729fb81c0b429fb81c0b129f381c0ae29f381c0ab29eb81c0a929e381c0a629db81c0a429d381c0a129cb81c09f29bb81c09d29ab81c09c29a381c09a299381c098298381c097297381c095295b81c094294381c093293381c092291b81c091290381c09128e381c09028cb81c08f28ab81c08f289381c08e287381c08e285381c08d283381c08d280b81c08d27e381c08d27bb81c08d278b81c0b75ba34dd2e07033198b75ba351bc8e16ea3c5cee0702449dce0702489e6e0702509eee0702589f6e07025c9fce070264a02e07026ca08e070274a0ce070280a10e070288a14e070290a18e070298a1ae0702a4a1ce0702aca1ee0702b8a20e0702c0a22e0702cca22e0702d8a22e0702e4a22e0702f4a20e070300a1ee070310a1ce070320a1ae070330a14e070344a0ee07035ca02e0703789eaeb10000000000000000000000073381c0dc275381c0d9276b81c0d7278381c0d5279b81c0d427bb81c0d327db81c0d227fb81c0d1282381c0d0284b81c0d0287381c0ce289381c0cd28bb81c0ca28e381c0c8290b81c0c4293381c0c1295b81c0bc297b81c0b8299b81c0b329c381c0af29e381c0ad2a0381c0aa2a1b81c0a92a3b81c0a82a5b81c0a82a7381c0a82a8b81c0a92a9b81c0aa2aab81c0aa2ac381c0ab2ad381c0ac2ae381c0ae2af381c0af2b0381c0b12b0b81c0b22b1b81c0b42b2b81c0b62b3381c0b82b4381c0ba2b4b81c0bd2b5381c0bf2b5b81c0c22b6381c0c52b6b81c0c82b7381c0cc2b7b81c0d02b7b81c0d42b8381c0d92b83886e0ef1b83c86e130983c5c6e0703692e130983c1d8e07033d2e14ca64a25104823c9e4e070321adf2793c0e06e0703052df2793c0e06e0702ed2dd2793b81c0b63b6c9a4ce0702c4ed92693381c0ac3b5381c0a82b4b81c0a42b3b81c0a02b2b81c09c2b1b81c0992b0b81c0962afb81c0932ae381c0902ad381c08d2ac381c08a2aab81c0872a9b81c0842a8381c0822a7381c07f2a5b81c07c2a4b81c07a2a3381c0772a1381c07529fb81c07329db81c07229bb81c0702) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b38_ok : Covered b38 := finish b38c0 (by decide)

def b39 : Box := ⟨208,224,480,512,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b39c0 : Segment b39 0 256 28601 :=
  Segment.checked (readColumns 256 0x2a4e07021caa6e07022caaae070238aace070248aaee070258ab0e070264ab2e070274ab4e070284ab6e070294ab6e0702a0ab8e0702b0abae0702c0abae0702d0abae0702e0abce0702f0abd1f8fb81c0c03af47e3ee070314ebb1e8f3fdfee0703252bb1e8f3fdfee0703392b91e8f3fdfeef77b9dcee070351ab924923b1c4e0703712b724923b4ab4eb1acb806b0e070368aace07035caaae070350aa8e070348aa4e070340aa0e07033ca9ce070338a98e070334a94e070330a90e070330a8ce070334a88e070334a82e070338a7ee07033ca78e070344a72e07034ca6ce070358a64e070364a5ce07036ca54e070368a4aec74b9dcce472381c0d858f3f5d2e07035cdd4e0703589d6e0703549d6e0703549d8e0703509d8e0703509dae0703509dae07034c9dae07034c9dce07034c9dce070365b2d1377381c0cd277b81c0c9277b81c0c6277b81c0c4277b81c0c3277b81c0c2277381c0c2277381c0c3277381c0c4276b81c0c5276381c0c7275b81c0c9275381c0cc274b81c0d0273b81c0d4272381c0da208f43864b04194bec658ef197b8c662e070374a66e070364a68e070354a6ce070348a6ee070338a70e07032ca72e07031ca74e070310a76e070304a76e0702f8a78e0702eca78e0702dca78e0702d0a78e0702c4a78e0702b8a78e0702aca76e0702a4a76e070298a74e07028ca72e070280a70e070278a6ee07026ca6ae070264a68e07025ca64e070254a60e07024ca5ce070248a58e070240a54e070238a50e070234a4ae07022ca46e070228a40e070220a3ae07021ca34e070218a2ee070214a26e070210a1ee07020ca16e07020ca0ee070208a04e0702089fae0702049f0e0702049e4e0702049d4e0702c5628136fa045bc82174381c083277b81c08427ab81c08527d381c08727f381c088280b81c089282b81c08b284381c08c285b81c08e287381c090288381c092289381c09328a381c09528b381c09728c381c09928d381c09b28db81c09e28e381c0a028eb81c0a228f381c0a528fb81c0a7290381c0aa290381c0ac290b81c0af290b81c0b2290b81c0b6290381c0b928fb81c0bd28f381c0c028e381c0c428d381c0c828bb81c0cc28a381c0d0288b81c0d4286381c0d9282b805f2eb10000000000000071b81c0dd273381c0da273b81c0d9274381c0d8274b81c0d72753a1cee572b81c0d6475381c0d5276399cce070354ddce0703509e4e0703509eee0703509f8e07034ca04e07034ca0ee070348a1ae070340a24e070334a30e070328a3ae070318a44e070304a4ee0702f4a56e0702e0a60e0702d0a68e0702c8a70e0702c0a78e0702bca80e0702bca86e0702bca8ae0702c0a90e0702c0a94e0702c0a9ae0702c4a9ee0702c8aa2e0702ccaa6e0702d0aaae0702d4aaee0702dcab0e0702e0ab4e0702e8ab8e0702f0abae0702f8abee070300ac0e070308ac2e070314ac4e070320ac6e07032cac8e07033cacae07034cacce07035cacee070378aceec1b44ae56ee2b44aa54ec71b81c0db4b44924902813c5e2e0703456d1249240a04e0703252d1249240a04e07030d2cf2391b81c0be3b3c8e46e0702e0ecd2391b81c0b33b2b81c0af2b2381c0aa2b1b81c0a62b1381c0a22b0b81c09e2b0381c09a2af381c0962aeb81c0922adb81c08f2acb81c08c2abb81c0892aab81c0862a9b81c0832a8b81c0812a7b81c07e2a6b81c07b2a5381c0792a4381c0772a2b81c0752a1381c07329fb81c07129e381c06f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b39_ok : Covered b39 := finish b39c0 (by decide)

def b40 : Box := ⟨208,224,480,512,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b40c0 : Segment b40 0 256 28261 :=
  Segment.checked (readColumns 256 0xab381c0872ac381c08a2acb81c08e2ad381c0922ae381c0952aeb81c0992af381c09d2afb81c0a12b0381c0a42b0b81c0a82b1381c0ac2b1b81c0b02b1b81c0b42b248a44e0702e0ec92291381c0bc3b2c8a44e070300ec9229140602e0703112c9229140602e0703252c9229140602f87c3c1e0e070339ac92b95bc9d0e0703512c72a953c9c4e0703712c6f21b13b86c2e51b0381c0dd2afb81c0da2af381c0d72ae381c0d42adb81c0d32acb81c0d12ac381c0d02ab381c0cf2aa381c0cf2a9381c0ce2a8381c0cf2a7381c0cf2a6381c0d02a5381c0d12a3b81c0d32a2381c0d52a0b81c0d729f381c0da29db81c0d929c381c0d829a42a14f57aba9d4e07035965ef276381c0d5394bfddae070350e351377381c0d2377381c0d2277b81c0d1278381c0d1278381c0d0278b81c0d0278b81c0d86c351a8d26933d5e4e07035daecd379381c0d46a320de4e0703109e4e0703009e6e0702f89e6e0702f49e4e0702f49e4e0702f49e4e0702f89e4e0702fc9e2e0703009e0e0703089dee0703109dce07031c9d8e0703289d6e0703349d0e0703489cae070364800022d0e190bec64ced19539465ae0197b81c0db298b81c0d7299b81c0d429a381c0d029b381c0cd29bb81c0c929bb81c0c629c381c0c329cb81c0c029cb81c0bc29cb81c0b929cb81c0b629cb81c0b329cb81c0b129cb81c0ae29c381c0ab29c381c0a829bb81c0a629b381c0a329a381c0a1299b81c09f298b81c09d297b81c09b297381c09a296381c098294b81c096293b81c095292b81c093291381c092290381c09028eb81c08f28d381c08e28bb81c08c289b81c08c288381c08b286381c08a283b81c08a281b81c08927f381c08927c381c088279381c088275381c0ca652d1688846f2245ba8a174381c08b277b81c08c27a381c08d27cb81c08f27eb81c090280b81c092282381c093283b81c095285381c097286381c098287b81c09a288b81c09c289b81c09e28a381c0a028b381c0a228bb81c0a428cb81c0a728d381c0a928db81c0ac28db81c0ae28e381c0b128e381c0b428e381c0b628e381c0b928e381c0bd28e381c0c028d381c0c428c381c0c828b381c0cc28a381c0d1288381c0d5286381c0db2833845f6ed10000000000000000072381c0dc273b81c0d9274b81c0d7275ba1d0e572b81c0d64763a5d2e673381c0d4476b99cce07034cddee773b81c0d3378ba1d0e070348de8e0703449f0e0703449fae070340a04e070340a10e070340a1ce070340a28e070340a34e07033ca40e070334a4ae07032ca54e070320a5ee070314a66e070304a70e0702f8a78e0702e8a80e0702dca88e0702d8a8ee0702d4a94e0702d4a9ae0702d0a9ee0702d0aa4e0702d4aa8e0702d4aace0702d8ab0e0702dcab4e0702dcab8e0702e4abce0702e8abee0702ecac2e0702f4ac4e0702fcac8e070304acae07030cacce070318ad0e070320ad2e07032cad4e070338ad4e070348ad6e070358ad8e07036cad8e41b6bc06daf31b6cbe5ef271b81c0da4b6cbe5ef275381c0d04b6d2693269340e06f178b81c0c96b6d2693269340e06e0703096d9269340e06e0702f52d92693381c0b73b5c964ae0702c8ed52592b81c0ae3b4b81c0a92b4381c0a52b3b81c0a02b2b81c09c2b2381c0982b1381c0942b0381c0902af381c08d2ae381c08a2ad381c0872ac381c0842ab381c0812aa381c07e2a8b81c07b2a7b81c0792a6381c0762a5381c0742a3b81c0712a2381c06f2a0381c06d29eb81c06c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b40_ok : Covered b40 := finish b40c0 (by decide)

def b41 : Box := ⟨208,224,448,480,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b41c0 : Segment b41 0 256 28162 :=
  Segment.checked (readColumns 256 0x2aae070238aace070248ab0e070258ab2e070268ab6e070274ab8e070284abae070294abce0702a0abf1f8fb81c0ac3b048240e0702bcec32090381c0b33b148642e0702d8ec72190b81c0ba3b1c86430080381c0bd4b1c8643108840200e0703056c72190c422100803f9fcfc7e3e1f0f078381c0c59b1c05e6e070320ec73299405dce0703312c50075381c0d13b14c6630073381c0d54b13f9c6e070370ec2fb1b03d46bef01af3a86bae51ae3846b6e01acb81c0de2ac381c0dd2ab381c0dd2aa381c0dd2a9b81c0dd2a8b81c0de2a7b80698e11a539468ee95227ca88ef71381c0de57a51282f572381c0dd5a24127afb72b81c0db5ba312730173b81c0d95d2292690874b81c0d75ea2525d1075381c0d56021d1d8e0703518a87376b81c0d96cb55aad369b459a86677b81c0d56ab2994b359a195e0e070355aaca652d16888578b81c08b279381c08d279b81c09027a381c09327ab81c09627ab81c09827b381c09a27b381c09d27bb81c09f27bb81c0a127bb81c0a427bb81c0a627bb81c0a827bb81c0ab27b381c0ae27b381c0b127ab81c0b427a381c0b7279381c0bb278b81c0bf277b81c0c3276b81c0c8275381c0ce273381c0d72000093420656fa197bbc662e7199b8866ae070374a6ee070364a70e070358a72e070348a74e07033ca76e07032ca76e070320a78e070314a78e070308a78e0702fca78e0702f0a78e0702e4a78e0702d8a78e0702cca76e0702c4a76e0702b8a74e0702b0a72e0702a4a6ee07029ca6ce070294a68e07028ca66e070288a62e070280a5ee070278a5ae070274a56e070270a50e07026ca4ae070268a44e070264a3ee070260a38e07025ca32e07025ca2ce070258a24e070258a1ce070254a14e070254a0ce070254a04e0702509fae0702509eee0702509e2e0702e97494375381c0ce672ed769546f2545b897173b81c098276b81c09a279381c09c27b381c09e27d381c0a027eb81c0a2280381c0a4281381c0a6282b81c0a8283381c0ab284381c0ad285381c0af285b81c0b2286381c0b5286381c0b7286b81c0ba286b81c0bd286b81c0c1286381c0c4285b81c0c8285381c0cc284381c0d1283381c0d6281381c0dc27db94400000000000000000000000001cee07036c9d8e07035c9e0e0703549e6e07034c9eee0703489f6e0703409fee07033ca08e070338a10e070338a1ae070334a26e070334a30e070330a3ae07032ca44e070328a4ee070320a58e070318a62e07030ca6ce070300a74e0702f4a7ce0702e8a84e0702d8a8ce0702cca94e0702c4a9ce0702bcaa2e0702b8aaae0702b8aaee0702b8ab4e0702b8ab8e0702bcabce0702bcac2e0702c0ac6e0702c4acae0702ccacce0702d0ad0e0702d8ad4e0702dcad6e0702e4adae0702ecadce0702f4adee070300ae0e070308ae2e070314ae4e070320ae6e070330ae8e07033cae8e07034caeae070360aeae070374aeae81bb3c86ecf71bacda6cf871b81c0da4bacda6cf875381c0cf4bacda6cf779381c0c74ba53e9f2a954160af279381c0c06b9ca6530482381c0ba4b94a6530482381c0b54b8ca250e0702c0ee12894381c0ab3b7c9e4ee07029cedb2693381c0a33b5b81c09f2b4b81c09b2b3b81c0982b2381c0952b1381c0912b0381c08e2aeb81c08b2ad381c0882ac381c0852aab81c0832a9381c0802a7b81c07d2a6b81c07a2a5381c0772a3381c0752a1b81c07229fb81c07029db81c06e29bb81c06d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b41_ok : Covered b41 := finish b41c0 (by decide)

def b42 : Box := ⟨208,224,448,480,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b42c0 : Segment b42 0 256 28308 :=
  Segment.checked (readColumns 256 0xac381c0902ad381c0942ae381c0982aeb81c09b2afb81c09f2b0b81c0a22b148642e070298ec92291381c0a93b2c8a44e0702b0ecd2391b81c0b03b3c8e46e0702cced1249240a04e0702d92d3249240a04e0702e92d3249244e270281381c0bd5b4ce6732190c562b0a7e381c0c16b554aa53a9d429ece0703116d5399cc25e4e0703212d5399cc21dce0703312d5389c41dd4e0703412d50673b81c0d53b4c0dc6e070370ed2ff1b4be06d0f31b3bb46cce81b2b946c8e21b1b846c2e01b03806bce070378abae01adb806b2e052a40ab0e157a20aaae45aa10aa6e75c204aa0ec71381c0de5d9fd29af172381c0dc5e9f5294f673381c0da5f1f128efc74381c0d8601ed2870275381c0d6619ed27f0876381c0d4631ed2750e77381c0d2661e92691677b81c0d46a31d8eae571ed9e2e070351a8c763ab95c7b579b81c0d46a32190af579f55e8e0702009eae07020c9ece0702189eee0702249eee0702309f0e07023c9f2e0702489f2e0702549f4e0702609f4e07026c9f4e0702789f4e0702809f4e07028c9f2e0702989f2e0702a49f0e0702b49eee0702c09ece0702d09eae0702e09e6e0702f09e2e0703049dce0703189d6e0703349cce0703588000002370b1923ec652f21963ac65ee5198b80666e070370a68e070360a6ce070354a6ee070344a70e070338a70e07032ca72e07031ca72e070310a72e070304a72e0702f8a72e0702f0a72e0702e4a70e0702d8a70e0702cca6ee0702c4a6ce0702bca6ae0702b4a66e0702aca64e0702a4a60e07029ca5ce070298a58e070290a54e07028ca50e070288a4ae070284a44e070280a3ee07027ca38e07027ca32e070278a2ce070274a24e070274a1ce070270a14e070270a0ce07026ca04e07026c9fae07026c9f0e0702689e4e0702f57a9a375381c0cf67af97c9b46ea705b69e173381c0a0276381c0a1278b81c0a327ab81c0a627cb81c0a827e381c0aa27fb81c0ac280b81c0ae281b81c0b1282b81c0b3283381c0b6283b81c0b8284381c0bb284b81c0be284b81c0c1284b81c0c4284381c0c8283b81c0cc283381c0d1282381c0d6280381c0db27db8c400000000000000000000000000001d0e0703689dce0703589e4e07034c9ece0703449f4e0703409fee070338a06e070334a10e070330a1ae07032ca24e07032ca30e070328a3ae070328a46e070328a50e070328a5ae070324a64e070320a6ee070318a78e070310a80e070308a8ae070300a92e0702f4a9ae0702e8aa2e0702e0aa8e0702d4ab0e0702d0ab6e0702ccabce0702c8ac0e0702c8ac6e0702c8acae0702ccacee0702ccad2e0702d4ad6e0702d8adae0702dcadce0702e4ae0e0702e8ae2e0702f0ae6e0702f8ae8e070304aeae07030caece070318aeee070320af0e07032caf2e07033caf2e070348af4e07035caf4e07036caf6e21bdbb46f6f61bdbec6f4fe72381c0d93bd4f67b0074b81c0ce4bccf2790077b81c0c64bccf279007b381c0c04bc4b25906833cde6e0702e96ef51a8cae570582b81c0b45bb542a12b95c160ae0702bd6e92a95381c0aa3b9ca652e070298ee32894381c0a23b7c9e4ee070278edb2693381c09b3b54964ae07025ced12492381c0943b2b81c0912b1381c08e2b0381c08b2aeb81c0882ad381c0842ab381c0812a9b81c07e2a8381c07b2a6b81c0782a5381c0752a3381c0732a0b81c07029eb81c06e29cb81c06c29a381c06a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b42_ok : Covered b42 := finish b42c0 (by decide)

def b43 : Box := ⟨208,224,480,512,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b43c0 : Segment b43 0 256 28014 :=
  Segment.checked (readColumns 256 0x2b4e07021cab6e07022cabae070238abee070248ac0e070258ac4e070268ac6e070274ac8e070284acce070294acee0702a4ad12492381c0ac3b4c9248e0702c0ed52592b81c0b43b54964ae0702e0ed72592b81c0bc3b5c964b0281381c0c04b5c964b0281381c0c44b5c964b02813e5f2f178b81c0c96b5cca64f976b81c0ce4b5cca64f973b81c0d44b5cc662f871b81c0db4b53dc6d4f21b4ba86d0e11b3b81c0dd2b3381c0d92b2b81c0d72b2381c0d52b1381c0d32b0b81c0d22afb81c0d12af381c0d12ae381c0d02ad381c0d02ac381c0d12ab381c0d22aa381c0d32a8b81c0d52a7b81c0d72a6381c0d92a4b81c0d92a3b81c0d82a1b81c0d62a044220f87c3b1d8e0703516790e873ddeeeb75b81c0d359c43218f67b3c1e0ed76badd6e070345e630178381c0d0392449e2e07033cde4e0703389e6e0703349e6e0703349e8e070359acd168b2d1e8e070351a8c737ab81c0d168b08deae0703399cbc37b381c0b927b381c0b727b381c0b727b381c0b627b381c0b727ab81c0b827ab81c0b927a381c0ba27a381c0bc279b81c0be279381c0c1278381c0c4277b81c0c7276381c0cb275381c0d0272b81c0d8200000008cbf4642f1192ba4652e3196381c0de297381c0da298381c0d6298b81c0d3299b81c0cf29a381c0cc29ab81c0c829b381c0c529b381c0c229bb81c0bf29bb81c0bc29bb81c0b929bb81c0b629b381c0b329b381c0b029ab81c0ae29a381c0ab299b81c0a9299381c0a7298381c0a5297b81c0a3296b81c0a1295b81c09f294b81c09e293b81c09c292b81c09b291381c099290381c09828eb81c09628d381c09528bb81c09428a381c093288381c092286381c092283b81c091281b81c09027f381c09027c381c090279381c0b85c23cdd4e07033198b85c2411bc9016e2445cee0702489dce0702509e8e0702549f0e0702589f8e070260a00e070268a06e07026ca0ce070274a10e07027ca16e070284a1ae07028ca1ee070294a22e07029ca24e0702a4a28e0702aca2ae0702b8a2ce0702c0a2ee0702cca2ee0702d4a30e0702e0a30e0702eca30e0702f8a2ee070304a2ee070314a2ce070320a2ae070330a24e070344a1ee070358a16e07036ca0ce217d3bc400000000000000000001cae07036c9d2e673391c8e070371b8d7576399cce070354ddce773b81c0da6d35daed35783a1d0e070348de2e874381c0d137a3a9d4e070340deeeb75b81c0cf37d381c0cf27f381c0ce282381c0ce284b81c0cd288381c0cd28b381c0cd28e381c0cd291381c0ce293b81c0ce296b81c0cd299381c0cb29b381c0c929db81c0c729fb81c0c42a1b81c0c12a3b81c0be2a5b81c0bc2a7b81c0ba2a8b81c0b92aa381c0b92ab381c0b92acb81c0b82adb81c0b92aeb81c0b92afb81c0ba2b0b81c0bb2b1b81c0bc2b2b81c0bd2b3381c0bf2b4381c0c02b4b81c0c22b5381c0c42b6381c0c62b6b81c0c92b7381c0cb2b7b81c0ce2b8381c0d22b8381c0d52b8b81c0da2b93806e4ea1b93cc6e4f81b93e9c6e070368ee5369b3e9d2e0703412e5359abe5e0e0703212e3289441208f279381c0c25b8ca2510482381c0bc4b84a2510482381c0b74b7c9e4ee0702c4edf2793b81c0ad3b749e4ee0702a0ed92693381c0a43b5b81c09f2b4b81c09b2b3b81c0972b3381c0932b2381c08f2b1381c08b2afb81c0882aeb81c0852ad381c0822ac381c07f2ab381c07c2a9b81c0792a8381c0762a7381c0732a5b81c0712a4381c06e2a2381c06c2a0b81c06a29eb81c0682) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b43_ok : Covered b43 := finish b43c0 (by decide)

def b44 : Box := ⟨208,224,480,512,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b44c0 : Segment b44 0 256 27910 :=
  Segment.checked (readColumns 256 0x2bae070220abee070230ac2e070240ac6e07024cacae07025cacce07026cad0e070278ad4e070288ad72592b81c0a63b649a4ce0702a4edd2793b81c0ad3b7c9e4ee0702c0ee12894381c0b43b84a2510482381c0b84b8ca2510482381c0bc4b8ca2510482381c0c04b9556ab399cc05f0e0703116e5399cc05e2e0703212e5399cc01d8e0703352e5389c3fdcee07034d2e4fe71b81c0db3b93ec6e2f51b8bb86e0e51b7b806dce070370adae070368ad8e07035cad6e070358ad2e070350ad0e07034cacee070348acae070348ac6e070348ac2e070348ac0e07034cabae070350ab6e070358ab2e070360aace070364aa8e070360aa2e070358a9ce070350a97158abe9f4ed76b81c0d250251a8f1389be5f2ec76381c0d151a45a871188be1f0ec76381c0cf53241a7d0f87bddeef178badd6e070335508f79b405eaf2793bddeea75381c0cc52a55e57127abcde4ef77ba9d4e07032d9eae070355aad0683359aca57b381c0d46a3399cc747bb81c0d0682fcdeee07032994b437c381c0d46a32190b047c381c0d46a31d8eae47cb81c0ad27cb81c0ae27cb81c0ae27cb81c0af27cb81c0b027c381c0b227c381c0b327bb81c0b527b381c0b827ab81c0ba27a381c0bd279381c0c0278381c0c4277381c0c9275b81c0ce273381c0d6200000000008d3dc640ee192ba0650e2195b81c0de296b81c0da297b81c0d6298381c0d2298b81c0cf299381c0cb299b81c0c829a381c0c429a381c0c129a381c0be29a381c0bb29a381c0b8299b81c0b6299381c0b3298b81c0b1298381c0af297b81c0ad297381c0ab296381c0a9295381c0a7294381c0a5293381c0a4292381c0a2291381c0a028fb81c09f28eb81c09e28d381c09c28bb81c09b28a381c09a288381c099286381c098284381c098281b81c09727f381c09727cb81c096279b81c0bb5da58dd4e0703399cbb5da591bc9716da605cee0702649dce07026c9e6e0702709eee0702789f6e0702809fee070288a04e07028ca08e070294a0ee07029ca12e0702a4a16e0702aca1ae0702b4a1ee0702bca20e0702c8a22e0702d0a24e0702dca26e0702e4a26e0702f0a26e0702fca26e070308a26e070318a24e070324a22e070334a20e070344a1ce070358a14e07036ca0ae217d3bc400000000000000000000001cce070375bad9375b95cae07036db6d547739dcee070365b2d2478ba1d0e070365b2d56ab455e6e974b81c0d86c351a8cf57b3add6e07035daed369b395f2ec76381c0ce37e3b9dce070334e00e070330a0ae070330a14e07032ca20e07032ca2ee07032ca3ae07032ca46e07032ca52e07032ca5ee070330a68e070330a72e070330a7ce07032ca84e070328a8ee070320a96e070318a9ee07030caa4e070304aace0702fcab0e0702f8ab6e0702f4abce0702f0ac0e0702f0ac4e0702f0ac8e0702f0acce0702f4ad0e0702f8ad4e0702fcad6e070300adae070308adce07030cae0e070314ae2e07031cae4e070324ae6e070330ae8e07033caeae070348aece070354aece070364aeee070374aeee41bc3b86f0f71bc3f46f10072381c0da3bbc09d2e07033ceef3c9e409dce07031d2ed3c9e409eae0703052eb2a954160afb7dbc9e4e0702edaeb4fa7caa550582b81c0b65ba4aa550582b81c0b14b9ca652e0702b0ee52994b81c0a73b84a250e07028cedf2793b81c09f3b6c9a4ce070268ed72592b81c0963b4b81c0922b3b81c08e2b2b81c08a2b1381c0872afb81c0842aeb81c0812ad381c07e2abb81c07a2aa381c0772a8b81c0742a7381c0712a5b81c06e2a3b81c06c2a2381c0692a0381c06729e381c0652) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b44_ok : Covered b44 := finish b44c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨208,224,256,512,32768,81920⟩ := (cutB 384 (cutB 320 (cutF 57344 (cutB 288 (cutF 45056 b0_ok b1_ok) (cutF 45056 b2_ok b3_ok)) (cutF 69632 (cutB 288 (cutA 216 b4_ok b5_ok) (cutA 216 b6_ok b7_ok)) (cutB 288 (cutA 216 (cutF 75776 b8_ok b9_ok) (cutF 75776 b10_ok b11_ok)) (cutA 216 (cutF 75776 b12_ok b13_ok) (cutF 75776 b14_ok b15_ok))))) (cutF 57344 (cutB 352 (cutF 45056 b16_ok b17_ok) (cutF 45056 b18_ok b19_ok)) (cutF 69632 (cutB 352 (cutA 216 b20_ok b21_ok) (cutA 216 b22_ok b23_ok)) (cutB 352 (cutF 75776 b24_ok (cutA 216 b25_ok b26_ok)) (cutF 75776 b27_ok b28_ok))))) (cutB 448 (cutF 57344 (cutB 416 (cutF 45056 b29_ok b30_ok) (cutF 45056 b31_ok b32_ok)) (cutF 69632 (cutB 416 b33_ok b34_ok) (cutB 416 b35_ok b36_ok))) (cutF 57344 (cutB 480 (cutF 45056 b37_ok b38_ok) (cutF 45056 b39_ok b40_ok)) (cutB 480 (cutF 69632 b41_ok b42_ok) (cutF 69632 b43_ok b44_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
