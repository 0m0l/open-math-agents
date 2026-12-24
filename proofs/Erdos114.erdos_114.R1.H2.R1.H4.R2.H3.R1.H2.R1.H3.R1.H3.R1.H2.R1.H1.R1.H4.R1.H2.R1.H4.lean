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
def b0 : Box := ⟨208,216,256,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 28412 :=
  Segment.checked (readColumns 256 0x88b81c0ab287b81c0ab287381c0ac286b81c0ac469d4e1ae0702b5286f386381c0ad4d1a8e16e0702b5408341999214e0702b54c964b2150a63585381c0c0602c160a05017d612e0702fd7eaf57a793c5c584381c0bf5fab95c9d4e96960ee0702f97cad56a713857582b81c0bd5eab1589a4d1dcee54682381c0bd5eaad56994c949604e0703399cc562af178984c141a00e0703117a86431391fae0703257c85429311f2e0703357e85429291eae0703498248378381c0d66191cdcee07037190453679105b04316f9085cae0701049d2e0701049dce0701009e2e0701009eae0700fc9f2e0700fc9f8e0700fc9fee0700fca06e070100a0ce070100a12e070104a18e070104a1ee070108a24e07010ca28e070110a2ee070118a34e07011ca38e070124a3ee070128a42e070130a46e070138a4ce070140a50e070148a54e070154a56e070160a58e070168a5ce070174a5ee070180a60e07018ca64e07019ca66e0701a8a6ae0701b8a6ce0701c4a6ce0701d4a6f3198cb2592190c2e16e0701e9a6d30984ae57209042e16e0701f9a6d2b95c82410b85b81c08359b4ae57209042e16e07022166d209042e16e07023526d2288b81c09339bc9212e070260e6f2582381c09e39c49200e070290e73217e381c0ab39d479f0e0702c8e771b7a381c0bb39e459dee070310e7b1074381c0d139f42467b0319ebf8678f919e3d0676f019d3b4672ea19c3a066ee619b39066ae3199b84664e0198b8065ee070378a5ce070374a58e070374a54e070370a50e07036ca4ee07036ca4ae07036ca46e07036ca42e07036ca3ee07036ca3ae07036ca34e07036ca2ee070370a28e070370a22e070374a1ee070378a18e0184b8060ae118138c5fee417db985eee81793ac400000000000000000000000000001aad316e32c5bec61703085c6e0702fc9cae0702ec9cce0702e09cee0702d49d0e0702c89d2e0702bc9d2e0702b49d2e0702a89d4e0702a09d4e0702989d2e0702909d2e0702889d2e0702809d0e0702789d0e0702709cee07026c9cce0702649cae0702609c8e0702589c4e0702549c09316fa485ba9116d2405b09016aa3c5a28e16623858c8d1602305748c175b81c0da5a230df4e07034d5c8d382381c0ce55238e18e0703294e8f389b81c0c652a3ce34e0703054890390381c0bb52a40e4ce0702e170ae572a552a452241a58e0702e170a45223d262e0702e170a452269348f59b381c0b85c291489a4d23d676e0702e170a452269348f59fb81c0b85c291489a4d2552a8f6a1b81c0902a3b81c0902a5b81c0902a7381c0912a9381c0932aab81c0942ac381c0952adb81c0972af381c0982b0b81c09a2b1b81c09b2b3381c09d2b4381c09f2b5381c0a12b6381c0a42b7381c0a62b7b81c0a92b8b81c0ab2b9381c0ae2b9b81c0b12ba381c0b42bab81c0b72bab81c0ba2bb381c0bd2bb381c0c02bbb81c0c32bbb81c0c62bbb81c0ca2bb381c0cd2bb381c0d12bb381c0d42bab81c0d82ba381c0dc2b9b846e4e61b8bac6e0f21b73e46d90171b81c0dc3b5421d4e070340ed10e77381c0ca3b3451e4e070318ec7187b381c0c23b0475f2e0702fceb9227e381c0bd3acc9dfce0702ecea92c80b81c0b93a74ce06e0702e0e0ae0702dca0ee0702d8a12e0702d4a16e0702d0a18e0702cca1ce0702c8a1ee0702c4a20e0702c4a24e07032190b0389b81c0af28a381c0c763ae974ad48ab81c0ac28b381c0aa28b381c0a928bb81c0a928bb81c0a828bb81c0aa28bb81c0ab28b381c0ac28b381c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨208,216,256,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27495 :=
  Segment.checked (readColumns 256 0x89381c0a9288b81c0aa288381c0aa287b81c0ab459cce1ce0702b12480401b521ae0702b13080401a1218e0702b53a8f47a050264585b81c0ae51249248140981614e0702b94e954aa09045d584b81c0ae56a8d46994ca11085a684381c0be5f2d96cad56a713857683b81c0be5f2d96cad56a6d3655683381c0bd5ead168ab55a653252682381c0bb5b940e04e070301704e380381c0c55d130dfae0703257683419291f4e0703357a83419211eae0703457e46378381c0d661110dcee0703718e433671085ae4116f9005c8e0700fc9d2e0700f89dae0700f89e2e0700f49e8e0700f49f0e0700f49f6e0700f49fee0700f4a04e0700f4a0ae0700f8a10e0700f8a16e0700fca1ce070100a22e070104a28e070108a2ce070110a32e070114a36e07011ca3ae070120a40e070128a44e070130a48e070138a4ce070140a50e07014ca52e070158a54e070160a56e07016ca58e070178a5ae070188a5ce070194a5ee0701a0a610884381c06c398c2210e0701c0e630884381c074397c1e0ee0701e0e5b289448e47198cc1a0ce0701f5a4f249248a451e8f4562b0381b81c08278cb81c087288b81c08c286381c091283b81c097281b81c09d280381c0a327e381c0aa29a499f0e0702c8e6d207a381c0ba39c46ddee07030ce751474381c0d039dc346750719d408674fd19cbe0672f419c3c466eef19b3b066aea19a3a4664e7198b98660e419738c65ae2195b84654e119438064ce0192b80646e0190b81c0de28fb81c0de28eb81c0de28db81c0de28c38062ae0189b80620e1186b88614e2183b90608e5180b985fae717cba45eaec10000000000000000000000000000000006cb245b8c416f3005c0bd1702e45c6e0702d89c6e0702cc9c8e0702c49c8e0702b89c8e0702b09c8e0702a89c8e0702a09c8e0702989c8e0702909c6e0702889c6e0702809c4e0702789c09d17026c5be9916f2605b89716da585b09516b2505a69316824c598921642445849115e24456c90175b81c0da57a44df4e07034d5293382381c0ce51a54e1ae070328a28e070318a36e070308a42e0702f4a4ee0702e0a5ae0702b8a64e0702f178aa55285429859bb81c0bb5daa552a050259678e0702ed76a954a81409b4da59a80e070254a8ae070250a92e070250a98e070250aa0e070254aa6e070258aaee07025cab4e070260abae070264ac0e070268ac6e07026cacae070274ad0e070278ad4e070280ad8e07028cadce070294ae0e07029cae2e0702a8ae6e0702b0ae8e0702bcaeae0702c8aece0702d4aeee0702e0aeee0702ecaf0e0702f8af0e070304af2e070310af2e07031caf2e07032caf0e070338af0e070348af0e070354aeee070364aece070374aeae21ba39c6e6ed1b93cc6e0fa1b7c09c6e07036ced90a75381c0d03b5441dee070328ed11579b81c0c53b2c69ece070308ec51f7cb81c0bf3af491f8e0702f0eb5297fb81c0ba3ab4be02e0702e4ea13682381c0b7383381c0b6284381c0b5285381c0b4286381c0b3286b81c0b2287b81c0b1288381c0b0289381c0af289b81c0c763ab8e28e07031d8ead38ab81c0ac28b381c0aa28bb81c0a928c381c0a828cb81c0a728cb81c0a728cb81c0a828c381c0a928c381c0ab28bb81c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨216,224,256,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28316 :=
  Segment.checked (readColumns 256 0x224e0702aca22e0702b0a1ee0702b0a1ce0702b4a1ae0702b9067e386381c0af471cce16e0702c12a6d385b81c0b14d1a4e14e0702c93e65384b81c0b352188e10e0702d5505f383b81c0b756170e0ce0702e55e59382381c0bc592110856481b81c0bf5aa150a54480b81c0c35b948dfee0703197285429411f8e0703297685429391f0e0703397a85429311e8e07034d7e4a377381c0d761920dc8e07037990473681145b04416f90c5cae07010c9d2e0701089dae0701049e2e0701049eae0701049f0e0701049f8e0701049fee070104a04e070104a0ae070104a10e070108a16e07010ca1ce07010ca22e070110a28e070114a2ce07011ca32e070120a38e070128a3ce07012ca40e070134a46e07013ca4ae070144a4ee07014ca52e070158a54e070164a58e07016ca5ae070178a5ce070184a60e070190a62e0701a0a66e0701aca68e0701bca6ae0701cca6ce0701d8a6ce0701eca6d2b95c82410b85b81c07f59b4ae57209042e16e07021166d2b95c82410b85b81c08959b482410b85b81c08e49bc8220e070250e6f2384381c09939c48e06e07027ce73227fb81c0a639d481f6e0702b0e771d7bb81c0b439dc65e6e0702f0e791476b81c0c639ec39cce070354e7b0719ec0867afc19e3dc678f219dbbc674eb19cba4670e719bb9466ce319ab84666e0199380662e070374a5ee070370a5ce070370a58e07036ca54e070368a50e070368a4ee070364a4ae070364a46e070364a42e070364a3ee070364a3ae070364a34e070364a2ee070368a28e070368a24e07036ca1ee070370a18e070374a12e070378a0ce0181b80600e117eb8c5f2e417ab985e0e91000000000000000000000000000006ab405b6c916f3105c0c0171381c0bc271b81c0b9272b81c0b6273381c0b3273381c0b0273b81c0ad273b81c0ab273b81c0a9273b81c0a6273b81c0a4273b81c0a2273b81c0a0273381c09e273381c09d272b81c09b272381c099271b81c098271381c0962702545be9316ea485b69116ca405ac90169a3c59e8e1652345888d15f2305708c177b81c0d859230df8e070349588d382b81c0cd54238e1ae0703254a8f38ab81c0c551a40e36e0703014490391381c0ba51a40e4ee0702e170ae572a552a452241a5ae0702e170a452241264e0702e170a452269348f59bb81c0b75ba8d46994ca39678e0702dd6ea351a65328e5a0381c0b75ba8d46994ca51288e6a2381c08f2a4381c08f2a6381c0902a8381c0912a9b81c0922ab381c0932acb81c0952ae381c0962afb81c0972b1381c0992b2b81c09a2b3b81c09c2b4b81c09e2b5b81c0a02b6b81c0a32b7b81c0a52b8b81c0a82b9381c0ab2b9b81c0ad2ba381c0b02bab81c0b32bb381c0b62bbb81c0b92bbb81c0bc2bc381c0bf2bc381c0c22bc381c0c62bc381c0c92bc381c0cc2bc381c0d02bbb81c0d42bbb81c0d72bb381c0db2bab806e8e51b9bac6e4f21b83e46dd0172b81c0d83b6421d6e07033ced50d77b81c0c93b4449e6e070314ecb177b381c0c13b146df2e0702fcebf1f7e381c0bc3ae491fee0702e8eb12881381c0b93a9cb608e0702dce9b3483381c0b6384381c0b5285381c0b4286381c0b3286b81c0b2287381c0b2288381c0b1288b81c0b0289381c0af289b81c0c763ab8e28e07031d8ead38ab81c0ac28b381c0aa28bb81c0a928bb81c0a928c381c0a828bb81c0a928bb81c0ab28b381c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨216,224,256,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27406 :=
  Segment.checked (readColumns 256 0x228e0702a4a24e0702a8a22e0702aca20e0702b0a1ce0702b5007c386b81c0ae461c4e1ae0702bd246b386381c0b04c19ce16e0702c53a63385381c0b350980e12e0702d54a5c384381c0b754a05026d3696560ce0702e55857382b81c0bc57a090454481b81c0bf59148e02e07030d68824113d1fee07031d6c82411351f8e07032970824112d1f2e070339744937a381c0d25e920ddee07035d8246372381c0de63910d9e4316b9085bc41172381c040274381c040276381c03f278381c03f27a381c03e27bb81c03e27db81c03e27f381c03e280b81c03f282b81c03f284381c040285b81c040286b81c041288381c042289b81c04328ab81c04528c381c04628d381c04828eb81c04928fb81c04b290b81c04d291b81c04f292b81c051293b81c054294381c057294b81c059295381c05c295b81c05f296381c063296b81c066297381c06a297c1e0ee0701b4e610884381c07139842210e0701d4e5f0783b81c079396ca2512391c66330683381c07e694c92491f8fc5a2d0482381c08368d381c088288381c08d285b81c092283b81c098281b81c09e27fb81c0a5298ca9f6e0702b0e6b247bb81c0b339bc79e6e0702f0e711977381c0c639d449cce070350e750b19d4186750019cbec672f619c3cc670f019bbb466ceb19aba4666e7199394662e419838c65ce1196b80656e0195380650e070378a4ce070378a4ae070374a46e070374a42e070374a3ee070370a3ae070370a36e070370a30e070374a2ce070374a26e070378a20e070378a1ae018538060ee1182388602e317f3905f6e617bba05e6ea10000000000000000000000000000000006bb1c5b4c216eaf85bcba1702dc5c0b41702c45c4e0702bc9c4e0702b09c4e0702a89c4e0702a09c4e0702989c4e0702909c0a21702805c09e16fa745be9b16ea685b89816da5c5b29616ba545a89416924c59c9316524858a911602445749015a2405dee0703615a9137e381c0d25324ce0ce0703353e97387381c0c928b381c0c528e381c0c1291b81c0bd294b81c0b8297381c0af299b81c0be5f2b55aa45226d672e0702ed76a954a81409659eb81c0bb5daa1509f4fa6934956a1381c0942a3381c0932a5381c0932a7381c0932a8b81c0942aab81c0952ac381c0962adb81c0972af381c0982b0b81c09a2b2381c09b2b3381c09c2b4b81c09e2b5b81c0a02b6b81c0a22b7b81c0a42b8b81c0a72b9b81c0a92ba381c0ac2bab81c0ae2bb381c0b12bbb81c0b42bc381c0b72bcb81c0ba2bcb81c0bd2bd381c0c02bd381c0c32bd381c0c72bd381c0ca2bd381c0cd2bd381c0d12bcb81c0d52bcb81c0d92bc381c0dd2bbb846ece61babb06e8f31b93e86e10272b81c0d83b7425d6e07033ced90f77b81c0c93b5451e6e070310ecf197bb81c0c13b2475f4e0702f8ec3227eb81c0bc3af49a00e0702e8eb52b81381c0b83aacc20ae0702d8e9f3783b81c0b5384b81c0b4285b81c0b3286b81c0b2287381c0b1288381c0b0288b81c0af289b81c0af28a381c0ae28ab81c0c763ab4e2ce0703198cab38bb81c0aa28c381c0a928cb81c0a828cb81c0a728cb81c0a728cb81c0a828c381c0a928c381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨208,216,288,320,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 28217 :=
  Segment.checked (readColumns 256 0x89381c0ae288b81c0af287b81c0b0286b81c0b2285c160b00803d5eae0702cd612f47a381c0b4383b81c0b6282b81c0b7459d4e08e0702e5246f381b81c0bb4b9a8e02e0702f53866380381c0bf5098cdfee0703054a824117d1fae0703115082411711f8e0703195883419691f4e0703255e5737c381c0cc59954dece07033d6c52379381c0d35d140ddce07035d7e4e373381c0dc62934d9a4b16a1285b6491701205cae07011c9d2e0701189dae0701149e2e0701149e8e0701109eee0701109f4e0701109fce070110a02e070114a08e070114a0ce070114a12e070118a18e07011ca1ee070120a22e070124a28e070128a2ce070130a32e070134a36e07013ca3ce070140a40e070148a44e070150a48e07015ca4ce070168a4ee070170a50e07017ca54e070188a56e070194a58e0701a0a5ce0701b0a610884381c06f398c2210e0701cce650984b81c077399c2612e0701ece692e974a6531f8fc2a14e0701fda6b2a9547e3f0a85381c08359bcb2592190c2e16e070221673229143218e0702352792592c3a1ce07024927d1c86381c09739fc760ce070274e811c80b81c0a33a0c6dfae0702a8e83197c381c0b13a1455e8e0702e8e871177b81c0c33a1c31d0e070344e89061a2400688fa1a1bd0686ef1a1bac684e71a1390682e11a038067ee070374a7ce07036ca7ae070364a78e07035ca76e070358a74e070350a72e07034ca6ee070344a6ce070340a68e07033ca66e070338a62e070334a5ee070330a5ce07032ca58e07032ca54e070328a50e070328a4ae070328a46e070324a42e070328a3ce070328a36e070328a32e070328a2ce07032ca26e07032ca22e070330a1ce070330a16e070334a10e070338a0ce07033ca06e070340a00e0703449fae0703489f4e07034c9eee0703509e8e0703589e2e07035c9dce0703609d6e0703689cee0703749c6e010000000000000000000000000000000065b0059eb91692d45a6b116aab85aaab16b2a45aca616aa905aaa216a2805a49f168a7459c9c16626c5909a16226457e9815d25c56a96175b81c0da56a5cdf2e07034d469c381b81c0ce285b81c0ca289381c0c628cb81c0c328fb81c0be292b81c0b8295381c0aa298381c0bd5eaad56a25126566ae0702ed76a85427d3e9a4d255a74e0702e974a753a753a984c24da7ce070244a86e070240a8ee07023ca96e07023ca9ee07023caa6e070240aaee070244ab4e070248abae07024cac0e070254ac4e070258acae070260ad0e070264ad4e07026cad8e070274adce07027cae0e070288ae4e070290ae6e07029caeae0702a4aece0702b0aeee0702bcaf0e0702c8af2e0702d4af4e0702e0af4e0702ecaf6e0702f8af6e070308af6e070314af6e070320af6e070330af6e070340af6e070350af4e070360af2e070370af2e11bc3986eeee1bb3d46e8fd71b81c0db3b9411d4e07033cee30977b81c0c83b7c35e6e07030cedb107bb81c0bf3b544df6e0702eced1167f381c0b83b2cfa7d1881381c0b54b14fa7d1a82b81c0b34afcfa7d1d83b81c0b14ae4fa7d2185381c0af4ac49218e0702b8ea92987381c0ac3a84ba20e0702ace953488b81c0ab389381c0aa289b81c0a928a381c0a928ab81c0a928b381c0a828b381c0a828bb81c0a828c381c0a828c381c0a828c381c0a828bb81c0a828b381c0a928ab81c0a928a381c0ab289b81c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨208,216,288,320,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27517 :=
  Segment.checked (readColumns 256 0x8a381c0ac289381c0ae288381c0af287381c0b0286381c0b2285381c0b3284381c0b5283b81c0b6449c8e0ae0702e1206c382381c0ba4a9a0e04e0702f13464380b81c0be4f180e00e070305445d37f381c0c353201005a47eb81c0c65515cdf6e0703255a5437cb81c0cc58948dece07033d6a50379b81c0d25c938ddce0703597c4c373b81c0dc62128d984816991c5b4461701145c8e0701109d0e07010c9d8e07010c9e0e0701089e6e0701089eee0701089f4e0701089fae070108a00e070108a06e070108a0ce07010ca10e070110a16e070114a1ce070118a20e07011ca26e070120a2ae070124a2ee07012ca34e070134a38e070138a3ce070140a40e070148a44e070154a46e070160a48e070168a4ae070174a4ce070180a4ee07018ca4ee07019ca50e0701a8a52e0701b8a550582b81c0713954160ae0701d4e550582b81c079394381c07d292381c08228db81c087289b81c08b299caa1ae070240e712684b81c09639d49208e070270e792380381c0a239ec81f8e0702a4e7d1d7c381c0b139fc65e8e0702e4e811577b81c0c33a0c3dd0e070340e83091a0c0c682fd1a0bdc682f21a0bb8680eb1a03a067ee519f38867ae019e381c0de29db81c0dc29d381c0da29cb81c0d929c381c0d729bb81c0d629b381c0d429a381c0d3299b81c0d2298b81c0d1298381c0d0297381c0cf296b81c0ce295b81c0ce294b81c0cd293b81c0cd292b81c0cd291381c0cc290381c0cc28eb81c0cc28db81c0cd28c381c0cd28b381c0cd289b81c0cd288381c0ce287381c0ce285b81c0cf284381c0d0282b81c0d0281b81c0d1280381c0d227eb81c0d327d381c0d427bb81c0d527a381c0d6278b81c0d8277381c0d9275b81c0da273b81c0de271b80400000000000000000000000000000000000192b81662d059ab01672b459caa166aa059aa6165a94594a316428858aa1160a8057a9f15c2785649e156a785d6e0703689f2e07034ca06e070338a18e070328a26e070318a34e07030ca40e0702fca4ce0702eca58e0702d8a62e0702b8a6ce070288a76e07026ca80e07025ca88e070254a92e07024ca9ae07024caa2e07024caaae07024cab0e070250ab6e070254abce070258ac2e07025cac8e070260acee070264ad2e07026cad8e070270adce070278ae0e070284ae4e07028cae8e070294aeae0702a0aeee0702a8af0e0702b4af2e0702c0af4e0702ccaf6e0702d8af8e0702e4af8e0702f0afae0702fcafae07030cafae070318afae070324afae070334afae070344afae070354af8e070364af6e070374af6e21bd3a06f2ef1bc3d86ecff71b81c0db3ba415d4e07033cee70a77b81c0c83b8c3de8e070308edd137bb81c0be3b6459f6e0702e8ed5197fb81c0b73b3c7204e0702d4ec941a0c7a0ae0702c92c341a0c8610e0702c12bb41a0c9614e0702b92b541a0ca218e0702b52ab2d87381c0ac3a84ca20e0702ace933a89381c0aa389b81c0a928a381c0a828ab81c0a828b381c0a728bb81c0a728c381c0a728cb81c0a628cb81c0a628d381c0a628d381c0a628cb81c0a628c381c0a728bb81c0a828b381c0a928ab81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨216,224,288,320,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 28156 :=
  Segment.checked (readColumns 256 0x8a381c0ad289b81c0ae288b81c0b0287b81c0b1286b81c0b2285b81c0b4284bf9fcf47a381c0b5483bcde6e0702dce0ae0702e0a08e0702e91475381381c0bc491bce02e0702f92e6a380381c0c04e205026647f381c0c250988dfae0703154a5f37db81c0c754970df4e070329585937c381c0cd5815cdeae0703416854379381c0d35c948ddae07035d7c50372381c0de62938d9a4d16a12c5b64a1701245c8e0701209d0e07011c9d8e07011c9e0e0701189e6e0701189ece0701189f4e0701189fae070118a00e070118a06e070118a0ce07011ca10e07011ca16e070120a1ce070124a20e070128a26e07012ca2ae070134a30e070138a34e070140a3ae070148a3ee07014ca42e070158a46e070160a4ae07016ca4ce070174a4ee070180a52e07018ca54e070198a56e0701a8a5ae0701b4a5f0783b81c07039842210e0701d0e630884381c078398c2210e0701f0e652c9649e4f1d8ec2612e070201a67289447a3d0984b81c08559acaa551f8fc2a14e070225671229143218e070239275188bb81c09339e47614e070260e7d1c82b81c09e39fc6e00e070290e811a7e381c0ab3a0c61eee0702cce851479b81c0bb3a1441dce070318e870b73381c0d43a1c14686fe1a1be0686f21a13b4684e91a1398682e31a038067ee070378a7ee070370a7ce070368a7ae070360a78e070358a74e070350a72e07034ca70e070344a6ee070340a6ae07033ca68e070338a64e070330a62e070330a5ee07032ca5ae070328a56e070324a54e070324a4ee070320a4ae070320a46e070320a40e070320a3ce070320a36e070320a30e070320a2ce070324a26e070324a20e070328a1ce070328a16e07032ca10e070330a0ae070334a04e070338a00e07033c9fae0703409f4e0703449eee0703489e8e0703509e2e0703549dce0703589d4e0703609cee07036c9c6e0100000000000000000000000000000000063304598b9167ad05a2b01692b45a4aa169a9c5a4a516928c5a2a116828059c9e1662745929c1632685829915e26056e97158a5c5dee070361509a37db81c0d2282381c0ce286381c0ca289b81c0c628d381c0c2290381c0be293381c0b8295b81c0ad298b81c0be5f2b55aa552a85429c69b381c0bb5daa552a05026d369669db81c0ba5d29d4e9d4ea61309369fb81c0922a2381c0902a4381c08f2a6381c08f2a8381c0902aa381c0902abb81c0912adb81c0922af381c0932b0b81c0942b2381c0962b3381c0972b4b81c0992b5b81c09a2b6b81c09d2b7b81c09f2b8b81c0a12b9b81c0a42ba381c0a62bb381c0a92bbb81c0ac2bc381c0ae2bcb81c0b12bd381c0b42bdb81c0b72be381c0bb2be381c0be2be381c0c12beb81c0c42beb81c0c82beb81c0cc2be381c0cf2be381c0d32be381c0d72bdb81c0dc2bd3806f2e61bc3b86eef61bb3f9cae070360ee90475b81c0cd3b9421e0e07031cee10c7a381c0c23b7439f0e0702f8ed93e9f441f8e0702e92d53e9f44a00e0702dd2cf3d9ec5206e0702d12cb3d9ec5a0ee0702c92c53d9ec6614e0702c12bf3d9ec7218e0702b92b94ca64f67b1f87b81c0ad5ac48e20e0702b0ea92889381c0ab3a84b626e0702a8e95348a381c0a938ab81c0a928b381c0a828b381c0a828bb81c0a828bb81c0a728c381c0a728c381c0a728c381c0a728c381c0a728bb81c0a728b381c0a828ab81c0a928a381c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨216,224,288,320,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 27436 :=
  Segment.checked (readColumns 256 0x8b381c0ac28a381c0ad289381c0ae288381c0af287381c0b1286381c0b2285381c0b4284381c0b5283381c0b7282b81c0b9449c8e06e0702ed206c381381c0bd4a99ce02e0702fd346337fb81c0c14f980dfce070311465c37e381c0c753964df4e070325565737c381c0cc57950deae0703416652379381c0d35c140ddae07035d7a4e372381c0de62130d984a1699245b44816f91c5c8e0701189d0e0701149d6e0701109dee0701109e4e07010c9ece07010c9f2e07010c9f8e07010c9fee07010ca04e070110a0ae070110a10e070114a14e070118a1ae07011ca1ee070120a24e070124a28e070128a2ce070130a32e070138a36e07013ca3ae070144a3ee070150a42e070158a44e070164a46e07016ca48e070178a4ae070184a4ae070190a4ce0701a0a4ee0701aca4ee0701bca50e0701cca50e0701d8a50e0701e8a4ae0701fca42e07020ca30e070220a22e070234a18e070248a6b2884381c09739cc9208e070274e772280381c0a339e47df8e0702a8e7b1c7c381c0b239f461e6e0702ece7f1477381c0c53a0439cce070350e83081a0c08682fc1a03d8680f11a03b4680e919fb9867ce419f38467ae019e381c0dd29db81c0db29d381c0d929cb81c0d829c381c0d629b381c0d529ab81c0d329a381c0d2299381c0d1298b81c0d0297b81c0cf297381c0ce296381c0cd295381c0cc294b81c0cc293381c0cb292381c0cb291381c0cb28fb81c0cb28eb81c0cb28d381c0cb28c381c0cb28ab81c0cb289b81c0cc288381c0cc286b81c0cd285b81c0cd284381c0ce282b81c0cf281381c0cf27fb81c0d027eb81c0d127d381c0d227bb81c0d327a381c0d5278b81c0d6277381c0d7275b81c0d8273b81c0dc271b80400000000000000000000000000000000000018ab81642cc592af1652b0594aa164aa0590a6163a94588a316128857ca115ca80568a0157a8041dee0703609f8e070348a0ae070334a1ae070324a28e070318a36e070308a42e0702fca4ee0702eca5ae0702d8a64e0702bca6ee070290a78e070270a82e070260a8ae070254a94e070250a9ce07024caa4e07024caace07024cab2e070250ab8e070250ac0e070254ac6e070258acae070260ad0e070264ad6e070268adae070270adee070278ae2e070280ae6e070288aeae070294aece07029caf0e0702a8af2e0702b4af4e0702bcaf6e0702c8af8e0702d4afae0702e0afce0702f0afce0702fcafce070308afee070314afee070324afee070334afce070340afce070350afce070360afae070374af8e21bdba06f4ef1bcbdc6f0ff72b81c0d83bb415d6e070334ee90a78381c0c73b9439e8e070304ee1117c381c0bd3b744df8e0702e4ed91680381c0b63b4d02811881b81c0b44b3502811a83b81c0b14b2502811d84b81c0af4b048218e0702b8ebb2387381c0ac3acc9e20e0702aceab2c89381c0aa3a84c626e0702a4e93398ab81c0a838b381c0a728bb81c0a728bb81c0a728c381c0a628cb81c0a628cb81c0a628d381c0a528d381c0a528d381c0a628cb81c0a628c381c0a628bb81c0a828b381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨208,216,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26744 :=
  Segment.checked (readColumns 256 0x228e0702a0a24e0702a0a22e0702a4a20e0702a91071387b81c0ab479a8e1ce0702b12a66386b81c0ad4d188e18e0702b93e5e385b81c0af5196ce14e0702c5509e4f251288040161a12e0702cd5655384381c0b65720100693494960ce0702e56250382381c0bd59938e04e0703056a804012d200e0703156e80401251fae07032572804011d1f4e070335764537b381c0d15e910de0e0703598242373b81c0dc63104d9c3f16b0f85bc3d171b81c03d274381c03c276381c03b278381c03b27a381c03b27bb81c03b27db81c03b27f381c03b280b81c03b282381c03c284381c03c285b81c03d286b81c03e288381c03f289b81c04028ab81c04128bb81c04328d381c04428e381c04628f381c048290381c04a291381c04c292381c04e292b81c051293381c054293b81c057294381c05a294381c05d294381c060294b81c063294b81c067294381c06a294381c06e293381c072291381c07728e381c07b28b381c080289381c085287381c08b285381c090283381c096281b81c09c280381c0a227e381c0a927c381c0b127a381c0b9299485dee07030ce6b1974b9dcce472381c0d059bc4466f0c19bc1866d0119b3f466cf919abd8668f3199bc4664ef198bb4660eb197ba865ae91963a0656e7194b9864ee5193390648e419138c642e318fb8c63ae318db88632e318b38c628e3188b9061ce5185b94610e6182b9c604e817fba85f6eb17b3b84000000000000000000000000000000000001a6ca16bb105b4bf16e2ec5bab816f2d45bcb316f2c05beae16fab05beaa16f2a05bca616f2905baa216e2845b69f16d2745b29c16ba6c5ac9a16a2645a29816726059697163a585849615e25856e96158a585d8e070369529837db81c0d3282b81c0ce286b81c0ca28ab81c0c628e381c0c2291381c0be294381c0ba297381c0b629a381c0b029cb81c0a729eb81c0a12a1381c09d2a3381c09b2a5381c0992a7381c0992a9381c0992aab81c09a2ac381c09a2ae381c09b2afb81c09c2b1381c09d2b2381c09e2b3b81c09f2b5381c0a02b6381c0a22b7381c0a42b8381c0a62b9381c0a92b9b81c0ab2bab81c0ad2bb381c0b02bbb81c0b32bc381c0b62bcb81c0b92bcb81c0bc2bd381c0bf2bd381c0c22bdb81c0c52bdb81c0c82bdb81c0cc2bdb81c0cf2bd381c0d32bd381c0d62bcb81c0da2bc3806f0e31bb3a06eaee1ba3d06e4fb1b8c0dc6e07036cedd0b75381c0d03b6445dee070324ed51779b81c0c53b3c71ece070304ec9217d381c0be3b0499fae0702f0eb92b7fb81c0ba3ac4c604e0702e0ea33982b81c0b6383b81c0b5284b81c0b3285b81c0b2286b81c0b1287b81c0b0288381c0af289381c0ae289b81c0ad28ab81c0c6632b0e2ce0703198cab38bb81c0aa28c381c0a928cb81c0a728d381c0a628d381c0a528db81c0a528db81c0a628d381c0a728d381c0a928cb81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨208,216,256,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26035 :=
  Segment.checked (readColumns 256 0x8ab81c0a628a381c0a7289b81c0a8288b81c0a9431b8e20e0702a91a68387b81c0ab4998ce1ce0702b1305f386b81c0ae4e170e18e0702bd429d4ea61308f479f4fa59785b81c0b152158e14e0702d15053384381c0b755940e0ee0702e95c4e382b81c0bd581f8fc4b481b81c0c1591f8fc49480381c0c55a9f8fc4747f381c0c95b9f8fc4547d381c0cd5c90cdece0703457841378381c0d660100dcee0703718a3e3668f45aa3c16e8ec5c4e0700e89cee0700e89d6e0700e49dee0700e49e6e0700e09eee0700e09f4e0700e09fae0700e4a02e0700e4a08e0700e4a0ee0700e8a14e0700eca18e0700f0a1ee0700f4a24e0700f8a28e0700fca2ce070104a32e070108a36e070110a3ae070118a3ce070120a40e070128a44e070130a46e07013ca48e070148a48e070154a48e070160a48e07016ca48e070178a48e070188a46e070194a42e0701a4a3ee0701b4a3ae0701c4a32e0701d4a2ce0701e8a24e0701fca1ee070210a18e070224a12e07023ca0ce070254a06e07026ca00e0702889f8e0702a09f2e0702c09eaf2793bddeea75381c0b85783b9dcec763a1d0e07030965b2174b81c0d039945c66511199c3066507199408664fe198bec662f81983d865ef41973c865af01963bc654ee194bb0650eb1933a864aea191ba4644e81903a063ce818e39c634e718c39c62ce718a39c622e8187ba0618e9184ba860cea181bac5feed17dbb85eaf210000000000000000000000000000000000000000683185a6c016aaf05acb916badc5aeb416c2c45b0af16c2b45b0ab16baa45aea716b2945aaa416a2885a6a11692805a09f1672785969d16427458a9c160a705769c15aa7455c9e152a885d8e0703689f6e070348a0ae070334a1ce070324a2ce070318a3ae070308a46e0702fca54e0702f0a5ee0702e0a6ae0702d0a74e0702c0a7ee0702b0a86e07029ca8ee07028ca96e070284a9ee07027caa6e070278aaee070278ab4e070278abae070278ac0e070278ac6e07027cacce070280ad2e070284ad6e070288adce07028cae0e070294ae4e0702a0ae8e0702a8aeae0702b0aeee0702bcaf0e0702c4af2e0702d0af4e0702dcaf6e0702e8af8e0702f4af8e070300af8e07030cafae070318afae070324afae070334afae070340af8e070350af8e070360af6e070370af4e01bd3906f2e91bbbbc6ecf61babf06e70471b81c0db3b8431d6e07033cedd1377b81c0c93b6461e6e070310ed31e7bb81c0c13b348df4e0702f8ec5287eb81c0bb3af4ba00e0702e4eb33481b81c0b73a9cee0ae0702d4e10e0702d0a14e0702c8a18e0702c4a1ce0702c0a20e0702bca22e0702b8a26e0702b4a2ae0702b0a2ce0703198cab38bb81c0c562aa8e30e07031188a838d381c0a728db81c0a528db81c0a428e381c0a428eb81c0a328e381c0a428e381c0a628db81c0a728db81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨216,224,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26680 :=
  Segment.checked (readColumns 256 0x8ab81c0a828a381c0a8289381c0a9288b81c0aa288381c0ab3f1e8e1ee0702b5146f387381c0ae481a4e1ae0702bd2a65386381c0b14d184e16e0702cd3c5d384b81c0b551168e10e0702dd4c57383b81c0b9549fcfe54482b81c0bc56148e08e0702fd5e7f3f93d204e07030d627f3f9351fee07031968804012d1fae0703296c4937cb81c0ce5c11cdeae0703497845377b81c0d760110dc8e0703798c423671045ac4016e8fc5c6e0700f89cee0700f49d8e0700f49dee0700f09e6e0700f09eee0700f09f4e0700f09fae0700f0a02e0700f0a08e0700f4a0ee0700f4a14e0700f8a1ae0700fca1ee070100a24e070104a28e070108a2ee070110a32e070114a36e07011ca3ae070124a40e07012ca42e070134a46e07013ca4ae070148a4ce070154a4ce070160a4ee07016ca4ee070178a50e070184a50e070190a50e0701a0a50e0701b0a4ee0701bca4ce0701cca44e0701e0a38e0701f0a2ce070204a22e070218a1ae070230a12e070244a0ce07025ca04e0702749fee0702909f6e0702ac9eee0702c89e6e0702eca671f77381c0c539ac5dcce070350e6f0f19bc2866d0519b40066cfb19abdc66af419a3c4666ef1993b4662eb1983a865ce8196b9c658e6195394652e4193b8c64ce2192388644e1190b8463ee118eb80636e018cb8062ce118a384622e2187388616e3184b9060ce5181b985fee717e3a05f2ea17a3b04000000000000000000000000000000000001a4c716b3045b0bd16d2e45b6b616dad05b8b116e2bc5b8ac16e2a85b8a816e2985b6a416da885b4a116ca7c5b09e16ba705ac9b16a2685a499167a6059898164a5c58a971602585749615a25855c96178381c0d852a68dfae070344a0ee070334a1ee070324a2ce070314a3ae070304a48e0702f8a54e0702e8a5ee0702d4a6ae0702c0a74e07029ca7ee070280a86e070270a8ee070268a96e070264a9ee070260aa6e070260aace070264ab4e070268abae070268ac0e07026cac6e070270acce070274ad0e070278ad6e07027cadae070284adee07028cae2e070298ae6e0702a0ae8e0702a8aece0702b4aeee0702bcaf0e0702c8af2e0702d4af4e0702e0af6e0702ecaf6e0702f8af8e070304af8e070310af8e07031caf8e07032caf8e070338af8e070348af6e070358af6e070368af4e070378af2e21bc3a06eeee1bb3d06e8fb1b9c0dcae070360ee30b75b81c0ce3b7441e0e070320ed9167a381c0c43b4c6deee070300ecd1f7d381c0bd3b1c91fae0702ecec12880381c0b93ae4b606e0702dceaf3382b81c0b53a84ee10e0702d0e14e0702cca18e0702c8a1ce0702c4a1ee0702c0a22e0702bca26e0702b8a28e0702b4a2ae0702b0a2ce0703198cab38c381c0aa28cb81c0a928d381c0a728d381c0a628db81c0a528db81c0a528db81c0a628d381c0a728cb81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨216,224,256,272,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27652 :=
  Segment.checked (readColumns 256 0x230e07028ca2ee070290a2ee070290a2ce070291106f38ab81c0a5479a0e28e0702952c7d3e991226e070295387e3f181226e0702fd7eaf57a9d4e9e4f171a24e0702fd7eae572753a59588b81c0be5f2b55a9b4d95961ee0702f57aac562693453587381c0bc5e2a954984c14161ae0702f178aa5525d2e7239135a16e0702ed76b2592a552964b1c4e24b784b81c0ba5a924e0ce0702fd6c7f3f91d206e0703116e7e3f115200e070325727e3f10d1f8e070335764137bb81c0d15f0fcde0e070359843e372381c0dd638f0d9e3b16b8e85bc3a172381c039274b81c038276b81c038278b81c03827ab81c03727c381c03727e381c03827fb81c038281b81c038283381c039284b81c039286381c03a287b81c03b289381c03c28a381c03e28bb81c03f28cb81c04028db81c04228eb81c04428fb81c046290b81c048291381c04a292381c04d292b81c04f292b81c052293381c055293381c058293381c05b293381c05e292b81c062292381c065291b81c069290381c06d28eb81c07228d381c07628b381c07b289381c080287b81c085286381c08a284b81c090283381c095281381c09c27fb81c0a227e381c0a927c381c0b127a3c5e2ef77ba9d4e0702e95deeb75b9dcee0703112611c73b81c0d43994506670f199c2466704199c00664fc1993e0662f61983cc65ef11973c065aee1963b4656eb194ba8650e9193ba064ae719239c644e619039463ee518eb90636e418cb9062ee418ab90624e418839461ae5185398610e7182ba0604e817fba45f8eb17c3b04000000000000000000000000000001b0ce16db285bac616f30c5bec01702f45c0ba171381c0b7271381c0b5271b81c0b2271b81c0b0271b81c0ae271381c0ac271381c0aa271381c0a82702985c0a417028c5bea116f2805ba9e16e2745b69c16d2685b09916b2605a89816925c59e971662585909616225857c9615c2585649615625c5e0e0703609fce070344a10e070330a20e070320a30e070314a3ee070304a4ae0702f8a56e0702e8a62e0702dca6ce0702cca76e0702bca80e0702a8a8ae070298a92e070288a9ae07027caa2e070278aaae070274ab0e070274ab8e070274abee070274ac4e070274acae070278ad0e07027cad4e070280adae070284adee070288ae2e070290ae6e070298aeae0702a0aeee0702acaf0e0702b4af2e0702c0af6e0702c8af8e0702d4af8e0702e0afae0702ecafce0702f8afce070304afce070314afee070320afee07032cafce07033cafce07034cafce07035cafae07036caf8e01be38c6f6e91bcbbc6f0f51bbbf06eb0472b81c0d73b9c29d8e070334ee31078381c0c73b7c55e8e070308ed91a7c381c0be3b4c7df6e0702ececd237f381c0b93b1ca202e0702d8ebf2d82381c0b43adcca0ce0702cceab3984b81c0b13a5d1216e0702c0e1ae0702bca1ee0702b8a22e0702b4a24e0702b0a28e0702aca2ae0702a8a2ee0702a4a30e07031188a838cb81c0c46229ce34e070298a390d86bf9fce070291238e07028ca3afe7f381c0a338eb81c0a328eb81c0a428eb81c0a628eb81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨216,224,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 27660 :=
  Segment.checked (readColumns 256 0x230e070298a2ce07029ca2ae0702a0a28e0702a4a26e0702a8fc75388b81c0ab441b0e20e0702b51c66387b81c0ae4a188e1ce0702c1305e386b81c0b24e16ce18e0702d14058385b81c0b652154e12e0702e54e52384381c0bc551f4fa4f483381c0bf569f4fa4d482381c0c3579f4fa4a480b81c0c659120dfce0703296a4637db81c0ce5c110dece0703497643378381c0d760104dc8e0703758c3f3670f85aa3d16e8f05c4e0700ec9cee0700ec9d6e0700e89dee0700e89e6e0700e89ece0700e49f4e0700e89fae0700e8a02e0700e8a08e0700e8a0ee0700eca14e0700f0a1ae0700f4a1ee0700f8a24e0700fca28e070100a2ee070108a32e07010ca36e070114a3ae07011ca3ce070124a40e07012ca44e070134a46e070140a46e07014ca48e070154a48e070160a48e070170a48e07017ca46e070188a44e070198a42e0701a8a3ee0701b8a3ae0701c8a34e0701d8a2ee0701e8a26e0701fca20e070210a18e070224a12e07023ca0ce070254a06e07026c9fee0702889f8e0702a49f0e0702c4a5f287a381c0ba39a47ddeed76badd6e773b81c0c469b461cee070350e6f1119c42c6710619c400670fb19bbdc66ef419bbc466cee19abb0668ea199ba0664e6198b94660e3197b8865ce1196b80656e070378a54e070374a50e070374a4ee070370a4ae07036ca48e070368a44e070368a40e070364a3ce070364a38e070364a34e070364a2ee070364a2ae070364a26e070364a20e070364a1ce070368a18e070368a12e070368a0ee07036ca08e07036ca04e0703709fee0703709fae0703749f4e0703749eee0703789eae0703789e4e01783805dae01753805cee110000000000000000000000000000683045a4bd16a2e85aab716aad05acb116b2bc5acad16b2ac5aca916aa9c5aaa516a28c5a6a21692805a09f1672785989d16527458e9c161a7057e9c15ca705669c15627441e0e0703609fce070344a10e070330a20e070320a30e070314a3ce070304a4ae0702f8a56e0702eca62e0702dca6ce0702cca76e0702bca80e0702a8a8ae070290a92e07027ca9ae070274aa2e070270aaae07026cab2e07026cab8e07026cabee07026cac6e07026cacce070270ad0e070274ad6e070278adce07027cae0e070280ae4e070288ae8e070290aece070298af0e0702a0af2e0702acaf6e0702b4af8e0702c0afae0702ccafce0702d8afee0702e4afee0702f0b00e0702fcb00e070308b02e070318b02e070324b02e070334b02e070340b00e070350b00e070360afee070370afce11bf3986faec1bdbcc6f4fa1bcc09cae07035ceef0876381c0cd3bac39e0e070318ee7137ab81c0c13b8c5df0e0702f4edd1b7e381c0b93b5c7dfee0702d8ed32381381c0b33b2c9e0ae0702c4ec52b84381c0af3af4be14e0702b8eb53486b81c0ac3aa4ea1ee0702ace22e0702a8a26e0702a4a28e0702a0a2ce07029ca2ee07029ca30e070298a32e070298a34e070294a36e070290a38e070290a3ae07030984a338eb81c0a328eb81c0a328e381c0a428e381c0a528db81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨208,216,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26839 :=
  Segment.checked (readColumns 256 0x8b381c0ab28a381c0ac289381c0ad287b81c0af286b81c0b0285b81c0b2284b81c0b3284381c0b5439c0e0ce0702dd1c6a382b81c0b949994e06e0702ed3061381381c0be4e1f4fa5d480381c0c0501f4fa5a47fb81c0c35215cdfae070315505437db81c0c856148df2e07032d5e5037b381c0cf59934de6e070349704b377381c0d65e924dcee07037186483659185a44516c9105be43172381c042274381c041276381c040277b81c040279b81c04027b381c03f27cb81c03f27e381c04027fb81c040281381c040282b81c041284381c041285381c042286b81c043287b81c044288b81c04628a381c04728b381c04928c381c04a28d381c04c28e381c04e28f381c05028fb81c053290381c056290b81c058291381c05b291381c05e291381c062291381c065291381c068290b81c06c290381c07028f381c07428e381c07828cb81c07c28b381c081289381c085287381c08a285b81c08f283b81c095282381c09b299cb600e070284e6f287eb81c0a839cc8df2e0702c0e771e7a381c0b839e465dee070308e7d1373391c8e07034127d0d19fc1c67f0119fbec67ef619f3c867cee19ebac67ae919e398676e419db88674e019cb81c0de29c381c0dc29bb81c0db29ab81c0d929a381c0d8299b81c0d7298b81c0d5298381c0d4297b81c0d3296b81c0d2295b81c0d2295381c0d1294381c0d0293381c0d0292381c0cf290b81c0cf28fb81c0cf28eb81c0cf28d381c0cf28c381c0cf28ab81c0cf289b81c0d0288381c0d0286b81c0d0285b81c0d1284381c0d1282b81c0d2281b81c0d3280381c0d327eb81c0d427d381c0d527bb81c0d627a381c0d7278b81c0d8277381c0d9275b81c0db273b81c0de271b804000000000000000000000000000000000000000182b71612cc584b0160ab857ead15eab0574ab15aab040001d8e0703689f4e07034ca08e070338a18e070328a28e070318a36e07030ca42e070300a4ee0702f0a5ae0702e4a64e0702d0a6ee0702bca78e07029ca82e070280a8ce07026ca94e070264a9ce07025caa4e070258aace070258ab4e07025cabae07025cac0e070260ac6e070264acce070268ad2e07026cad6e070270adce070278ae0e070280ae4e070288ae8e070290aece070298aeee0702a4af2e0702acaf4e0702b8af6e0702c4af8e0702d0afae0702dcafce0702e8afce0702f4afee070300afee070310afee07031cafee070328afee070338afee070348afee070358afce070368afae070378afae31be3a46f6f01bcbe06f10071b81c0db3bb41dd6e070338ee90c78381c0c73b9445e8e070308ee1157c381c0be3b7461f6e0702e8ed71c7fb81c0b73b4c7e04e0702d0ecd2282b81c0b23b149610e0702c0ebf43a1ca216e0702b92b743a1cb21ae0702b12ad3187b81c0ab3a8d12893788b81c0aa489b81c0a928a381c0a828b381c0a728bb81c0a728c381c0a628cb81c0a628d381c0a528d381c0a528db81c0a428db81c0a428db81c0a428db81c0a428d381c0a528cb81c0a628c381c0a728b381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨208,216,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26542 :=
  Segment.checked (readColumns 256 0x22ee0702a4a2ae0702a8a26e0702b0a22e0702b4a1ee0702bca1af67b381c0b0385b81c0b2284b81c0b4431b4e0ee0702d91867383381c0b8491e8f462482381c0ba4b1e8f45e481b81c0bd4d9ecf65b480b81c0bf4f160dfee070309445537f381c0c553148df8e070321544f37d381c0cb57134deee070339644b379b81c0d25b124ddee0703597847373b81c0dc61114d94431689085b04116f1005c6e0700fc9cee0700f89d6e0700f89dce0700f49e4e0700f49eae0700f49f0e0700f49f8e0700f49fee0700f4a02e0700f8a08e0700f8a0ee0700fca12e070100a18e070104a1ce070108a20e070110a24e070114a28e07011ca2ce070120a30e070128a34e070130a38e070138a3ae070144a3ce070150a3ce070158a3ce070164a3ce070174a3ce070180a3ce07018ca3ae07019ca38e0701a8a36e0701b8a32e0701c8a2ee0701d8a2ae0701eca24e0701fca1ee070210a1ae070224a14e070238a0ee070250a08e070268a00e0702809fae07029c9f2e0702bca6b257ab81c0b839c479e0e070308e751774b81c0d039dc406790b19e414678ff19e3e8678f619dbc8676ef19d3b0674ea19cba0670e519c38c66ee219b38066ae070378a68e070374a64e07036ca62e070368a60e070364a5ee070360a5ae07035ca58e070358a54e070354a50e070350a4ee07034ca4ae07034ca46e070348a40e070348a3ce070348a38e070348a32e070348a2ee070348a2ae070348a24e070348a20e070348a1ae070348a14e07034ca10e07034ca0ae070350a04e070350a00e0703549fae0703549f4e0703589eee07035c9eae0703609e4e0703649dee0703689d6e07036c9d0e0703789c6e01000000000000000000000000000000000000000000000000000076381c0da27d381c0d2282b81c0ce286b81c0ca28ab81c0c628e381c0c3291381c0c0294381c0bd297381c0ba299b81c0b729cb81c0b329f381c0ae2a1b81c0aa2a3b81c0a42a6381c0a02a8381c09d2aa381c09b2ac381c09a2adb81c09a2afb81c09a2b1381c09a2b2b81c09b2b4381c09c2b5381c09d2b6b81c09e2b8381c09f2b9381c0a12ba381c0a32bb381c0a52bbb81c0a82bcb81c0aa2bdb81c0ad2be381c0af2beb81c0b22bf381c0b52bfb81c0b82c0381c0bb2c0381c0be2c0b81c0c12c0b81c0c52c0b81c0c82c0b81c0cb2c0b81c0cf2c0b81c0d32c0b81c0d72c0381c0db2bfb806fee41bf3a86faf11bdbe46f50171b81c0db3bc421d6e070338eed0e78381c0c73ba449e8e070308ee5177c381c0bd3b8469f8e0702e4edb1e7fb81c0b63b548606e0702ccecf2583381c0b13b24a212e0702bcec12c85b81c0ad3ae4c21ce0702aceaf3588381c0aa3a8cf224e0702a4e28e0702a0a2ae07029ca2ee070298a30e070294a32e070294a34e070290a36e070290a38e07028ca3ae07028ca3ae07028ca3ae07028ca3ae07028ca36e07030984a338d381c0a428cb81c0a628c381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨216,224,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 26772 :=
  Segment.checked (readColumns 256 0x22ee0702a8a2ce0702aca28e0702b4a24e0702b8a20e0702bca1ae0702c4a16e0702c8a12e0702d0a10e0702d8a0ce0702e10e6f382381c0ba471a4e06e0702f12664380b81c0be4c180e00e0703053a5d37f381c0c350968dfae0703194a5737db81c0c954950df0e0703315a5237b381c0cf5913cde4e07034d6c4d376b81c0d75e12cdc8e07037986493659205a44616c9145bc44171b81c043273b81c042275b81c042277381c041279381c04127ab81c04127c381c04127db81c04127f381c041280b81c041282381c042283b81c043284b81c043286381c044287381c046288381c047289b81c04828ab81c04a28bb81c04c28cb81c04d28db81c04f28eb81c05228f381c05428fb81c057290381c059290381c05c290b81c05f290b81c063290b81c066290381c06a290381c06d28f381c07128eb81c07528d381c07928bb81c07d28a381c082288b81c086286b81c08b285381c091283381c096281b81c09c299cb1fee070288e6d267e381c0aa39cc89f0e0702c4e751d79b81c0ba39e461dce070314e7b1173381c0d439f42c67d0519f3fc67cfa19f3d467cf119ebb467aea19e39c676e519db8c674e019cb80670e070374a6ee07036ca6ce070368a6ae070360a68e07035ca64e070354a62e070350a5ee07034ca5ce070348a58e070344a56e070340a52e07033ca4ee07033ca4ae070338a46e070338a42e070338a3ce070338a38e070338a34e070338a2ee070338a2ae070338a24e070338a1ee070338a1ae07033ca14e07033ca10e070340a0ae070340a04e0703449fee0703489fae07034c9f4e07034c9eee0703509e8e0703549e2e07035c9dce0703609d6e0703649cee0703709c6e0100000000000000000000000000000000000000000005c2d456eb31000000077b81c0d827e381c0d2283381c0cd287381c0c928ab81c0c628e381c0c2291381c0bf294381c0bc297381c0b8299b81c0b429c381c0af29eb81c0a82a1381c0a12a3b81c09c2a5b81c0992a7b81c0982a9b81c0972abb81c0972adb81c0972af381c0972b0b81c0982b2381c0982b3b81c0992b5381c09b2b6381c09c2b7b81c09d2b8b81c09f2b9b81c0a12bab81c0a42bbb81c0a62bc381c0a82bd381c0ab2bdb81c0ae2be381c0b02beb81c0b32bf381c0b62bfb81c0b92c0381c0bd2c0381c0c02c0381c0c32c0b81c0c62c0b81c0ca2c0b81c0ce2c0381c0d12c0381c0d52c0381c0d92bfb81c0de2bf38c6fae91be3c46f6f81bd401cae07035cef10676381c0cd3bb42de0e070318ee9107ab81c0c13b944df2e0702f4ee1167e381c0b93b746600e0702d8ed71b81b81c0b33b450e871e83b81c0b14b2d0e872185381c0af4b150e872486381c0ad4af49e1ee0702aceb743a1cae22e0702a92ad3089b81c0a93a8cda28e0702a0e8f408ab81c0a738bb81c0a628c381c0a628cb81c0a528cb81c0a528d381c0a528db81c0a428db81c0a428e381c0a428e381c0a428db81c0a428d381c0a528c381c0a628bb81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨216,224,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 26570 :=
  Segment.checked (readColumns 256 0x232e0702a0a2ee0702a8a2ae0702aca26e0702b0a22e0702b8a1ee0702c0a1af67b381c0b1385bd5eae0702cce12e0702d4a0ee0702dd0c6c382b81c0b946198e08e0702ed2462381381c0be4b178e02e070301365a37fb81c0c34f95cdfae070315465437db81c0c854144df2e070331584f37b381c0cf58134de6e07034d6a4b377381c0d75d924dc8e07037984473659145a24416c10c5ba42171381c041273381c040275381c03f277381c03f278b81c03f27a381c03e27c381c03e27db81c03e27f381c03f280b81c03f281b81c040283381c040284381c041285b81c042286b81c043287b81c045288b81c046289b81c04828ab81c04928bb81c04b28cb81c04d28db81c05028e381c05228e381c05528eb81c05828eb81c05b28eb81c05e28eb81c06128eb81c06428e381c06828db81c06b28cb81c06f28c381c07328b381c07728a381c07c288b81c080287381c085286381c08a284b81c08f283381c095281b81c09b27fb81c0a127e381c0a927c381c0b129a491e8e0702e4e6f1d77bb5daeb75b9dcee070311a731673b81c0d439d43c6770919dc0c676fe19dbe4676f519dbc4674ee19d3ac672e919c398670e419bb8866ce019ab80668e070374a66e070370a64e070368a62e070364a5ee070360a5ce07035ca58e070354a56e070350a52e070350a50e07034ca4ce070348a48e070344a44e070344a40e070344a3ae070344a36e070340a32e070340a2ce070340a28e070340a22e070340a1ee070344a18e070344a14e070344a0ee070348a0ae070348a04e07034c9fee07034c9fae0703509f4e0703549eee0703549e8e0703589e2e07035c9dce0703609d6e0703649cee0703709c6e01000000000000000000000000000000000000000000000000000078381c0d827eb81c0d1283381c0cd287b81c0c928b381c0c628eb81c0c2291b81c0bf294b81c0bd297b81c0ba29a381c0b629d381c0b329fb81c0af2a2381c0aa2a4381c0a52a6b81c0a12a8b81c09e2aab81c09c2acb81c09b2ae381c09a2b0381c09a2b1b81c09a2b3381c09b2b4b81c09b2b6381c09c2b7381c09d2b8b81c09f2b9b81c0a12bab81c0a32bbb81c0a52bcb81c0a72bd381c0a92be381c0ac2beb81c0af2bf381c0b12bfb81c0b42c0381c0b72c0b81c0ba2c1381c0bd2c1381c0c12c1381c0c42c1b81c0c72c1b81c0cb2c1b81c0cf2c1381c0d22c1381c0d62c1381c0da2c0b80700e41bfba86fcf21bebe46f90172b81c0d73bd421d8e070334ef10d78b81c0c63bb445eae070300ee9157cb81c0bc3b9465fae0702e4edf1c80381c0b53b6c7e08e0702cced52183b81c0b03b3d168b2485381c0ae4b1d168b2786b81c0ac4b05168b2b87b81c0ab4ae5168b2f88b81c0a94abcd226e0702a0ea33a8ab81c0a738b381c0a628c381c0a528cb81c0a528d381c0a428db81c0a428e381c0a328e381c0a328eb81c0a228eb81c0a228eb81c0a228eb81c0a228db81c0a328d381c0a428cb81c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨208,216,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 26295 :=
  Segment.checked (readColumns 256 0x88381c0b3287b81c0b4286b81c0b6285b81c0b7285381c0cc662e0e10e0702e8a0ce0702eca08e0702f4a04e0702fca00e0703009fae0703089f6e0703109f4ed76b81c0c637c3b1d8e0703211e7147b381c0ca4b9acdeae0703313a66379b81c0cf51988de2e070345525f377381c0d457970dd6e07035d6c59372b81c0dc5e95cd8a5516614c5a45116c1405bc4f171381c04d273381c04c275381c04c276b81c04b278381c04b279b81c04a27b381c04a27cb81c04a27e381c04a27f381c04a280b81c04b281b81c04c282b81c04c284381c04d285381c04e286381c04f287381c051288381c052289381c05428a381c05628b381c05828bb81c05a28c381c05d28cb81c05f28cb81c06228d381c06528d381c06828cb81c06c28cb81c06f28c381c07328bb81c07628b381c07a28a381c07e288b81c082287b81c087286381c08b284b81c090283381c095281b81c09a280381c0a027eb81c0a627d381c0ac29a4a5ece0702cce732179381c0bb39e469dce070314e7f1374381c0d23a0434683061a0bfc684f71a13c4684ec1a13a0684e41a0b84682e070378a82e070370a80e070364a7ee07035ca7ee070354a7ce07034ca7ae070344a78e07033ca76e070334a74e07032ca72e070328a70e070320a6ce07031ca6ae070318a66e070310a64e07030ca60e070308a5ce070304a58e070304a54e070300a50e070300a4ae0702fca46e0702fca42e0702fca3ce0702fca38e0702fca32e0702fca2ce0702fca26e0702fca22e0702fca1ce070300a16e070304a10e070304a0ae070308a04e07030c9fce0703109f6e0703149f0e0703189e8e07031c9e0e070351a8c8376381c0d66b32cdcce070371b8d86c33d00000000000000000000000000000000000000000000000000001d4e0703689eee070350a00e070340a10e070334a1ee070328a2ae07031ca36e070310a42e070304a4ee0702f8a58e0702e8a64e0702d8a6ee0702c0a78e0702a4a80e070284a8ae070270a92e070264a9ae070260aa2e07025caaae07025cab2e07025cab8e07025cabee070260ac4e070260acae070264ad0e070268ad6e07026cadae070274adee070278ae2e070280ae6e07028caeae070294aeee0702a0af0e0702a8af2e0702b4af4e0702c0af6e0702ccaf8e0702d8afae0702e4afce0702f0afce0702fcafce07030cafee070318afee070328afee070334afce070344afce070354afce070368afae01be3946f6ed1bd3d86f2fe71b81c0dc3bc411d4e07033ceed0877b81c0c83ba431e6e070308ee50e7bb81c0bd3b850281107db81c0b94b74fe7f117fb81c0b54b64fe7f1381b81c0b24b4cfe7f1583b81c0b04b346214e0702b4ec71b86b81c0ab3b047a20e0702a4ebb3f9fcc2612994c8a24e07029dab3278a381c0a63aa50281369b4b22ae07029569d348b381c0a438b381c0a328bb81c0a228bb81c0a228bb81c0a228bb81c0a228bb81c0a228bb81c0a228b381c0a328ab81c0a428a381c0a5289b81c0a7288b81c0aa288381c0ac287b81c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨216,224,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 26417 :=
  Segment.checked (readColumns 256 0x226e0702c4a22e0702c8a1ee0702d0a1ae0702d4a18e0702dca14e0702e0a10e0702e8a0ce0702f0a08e0702f4a04e0702fca00e0703049fae0703089f6e0703109f2e0703189f0ec76381c0c8431e91eceb75b81c0ca491c11e8e070335346a379381c0cf50998de0e0703494e62377381c0d55717cdd4e070361685c371b81c0de5e164d8a571659545a25316b9485b85017013c5cae0701389d0e0701349d8e0701349dee0701309e4e0701309eae0701309f0e0701309f6e0701309fae070130a00e070130a04e070134a08e070138a0ee070138a12e070140a16e070144a1ae070148a1ee070150a22e070154a26e07015ca2ae070164a2ce07016ca2ee070178a2ee070184a30e07018ca30e070198a30e0701a8a30e0701b4a2ee0701c0a2ee0701d0a2ce0701dca28e0701eca24e0701fca20e070210a1ce070220a16e070230a10e070244a0ae070258a04e0702709fee0702849f8e07029c9f2e0702b89eae0702d4a6f2178b81c0bd39d469dae07031ce7b1373381c0d539fc30681051a03f4682f61a0bc0682eb1a0b98682e31a0380680e070374a80e07036ca7ee070360a7ee070358a7ce070350a7ae070348a78e070340a76e070338a74e070330a72e070328a70e070324a6ee07031ca6ce070318a68e070314a66e07030ca62e070308a5ee070304a5ae070300a56e0702fca52e0702fca4ee0702f8a4ae0702f8a44e0702f8a40e0702f4a3ae0702f4a36e0702f4a30e0702f4a2ce0702f4a26e0702f8a20e0702f8a1ae0702fca14e0702fca0ee070300a08e070300a02e0703049fce0703089f4e07030c9eee0703109e6e0703149dee0703189d6e070351a8c8372b81c0db6db59accc4000000000000000000000000000000000000000000000000000076b81c0d927c381c0d3280b81c0cf284b81c0cc288381c0c928b381c0c628e381c0c4291381c0c1294381c0be296b81c0ba299b81c0b629c381c0b129e381c0ab2a0b81c0a42a3381c09e2a5381c09b2a7381c0992a9381c0982ab381c0982acb81c0982aeb81c0982b0381c0982b1b81c0982b3381c0992b4b81c09a2b6381c09b2b7381c09c2b8381c09e2b9381c0a02ba381c0a22bb381c0a52bc381c0a72bcb81c0aa2bd381c0ad2bdb81c0af2be381c0b22beb81c0b52bf381c0b82bfb81c0bc2bfb81c0bf2c0381c0c22c0381c0c62c0381c0c92c0381c0cd2c0381c0d12bfb81c0d52bfb81c0da2bf3806fce51bebb86f8f71bdbf9cae070360ef30475b81c0cd3bc41ddee070318eed0a7a381c0c13ba502810c7c381c0bc4b94fe7f0d7eb81c0b84b84fe7f0e80b81c0b54b6cfa7d1083381c0b14b5cf67b269346e37158ac4216e0702bded1249246e371389c0a04e0702b1acd55aad12892391c4a250180b81c0aa7b1c8643108840200e0702a16bf1f8fc3e1eff7fb81c0a65ae4f67b2d96c7a3d0e873fdfee070295eb13e9f49636e0702912a73f9fcb234e07028d297358d381c0a238d381c0a128d381c0a128d381c0a028cb81c0a028cb81c0a028cb81c0a128c381c0a128bb81c0a328b381c0a428a381c0a6289381c0a9288b81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨208,216,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27753 :=
  Segment.checked (readColumns 256 0x8fb81c0ad28d381c0af28ab81c0b1288b81c0b3287381c0b52a2cfe16e0702e0e913c84381c0ba3a54ee0ce0702f0e953a82381c0be3a4cea04e070300e933a7fb81c0c23a54e5fae070310e95387d381c0d369b19295367c381c0d46a321297337b381c0cb3a5cc1e6e070334e972d78b81c0d86c351a8cf471e9a992a77381c0d24d1c52992676399cce070369b4d76bb51446b7a6485d2e472381c0d85599d6991d72b89c4e07037166635a5c6d78602a4c6d845e2a3c6d905c2a2c719a5a2a1c75a6582a047db05729ec85b85529c495c054272381c053273b81c052275b81c052277381c051278381c051279b81c05127ab81c05127bb81c05127cb81c05127db81c05227f381c053280381c053281381c054282381c056282b81c057283b81c058284b81c05a285b81c05c286381c05e286b81c060287381c063287b81c066287b81c069287b81c06c287b81c06f287b81c072287b81c076287381c079286b81c07d286381c081285b81c085285381c089284381c08e283381c092282381c097280b81c09c27fb81c0a227e381c0a727cb81c0ae27b381c0b5279381c0bc29a485dce070318e731874381c0d239e43c67d0819fc00680f81a0bc4684eb1a1b9c686e31a2380688e070370a88e070364a86e070358a86e070350a86e070344a84e07033ca82e070334a82e07032ca80e070320a7ee070318a7ce070310a7ae07030ca78e070304a74e0702fca72e0702f8a70e0702f0a6ce0702eca68e0702e4a64e0702e0a60e0702e0a5ce0702dca58e0702d8a52e0702d4a4ee0702d4a4ae0702d0a44e0702d0a3ee0702d0a3ae0702d0a34e0702d0a2ee0702d0a28e0702d0a22e0702d0a1ce0702d0a14e0702d4a0ee0702d4a06e0702d8a00e0702dc9f8e0702dc9f0e0702e09e6e0703359ab9377381c0ce672ecdd0e070361b0cf67af51b6c116fb105cae0703209d0e0703309d2e0703409d2e0703509cee07036c8000000000000000000000000000000000000000000001d2e07036c9ece0703509fce070340a0ce070334a1ae070328a26e070320a32e070318a3ee07030ca48e070304a54e0702fca5ee0702f0a68e0702e0a72e0702d4a7ce0702c0a84e0702b0a8ee07029ca96e070288a9ee07027caa6e070274aaee070270ab4e070270abce07026cac2e07026cac8e070270acee070270ad4e070274ad8e070278adee070280ae2e070284ae6e07028caeae070294aeee07029caf2e0702a4af4e0702acaf8e0702b8afae0702c4afce0702d0afee0702dcafee0702e8b00e0702f4b02e070300b02e070310b02e070320b02e07032cb02e07033cb02e07034cb02e070360b02e070370b00e21bfbac6fef41bf3f1c6e070370ef90175381c0ce3bdc15dee070318ef5077a381c0c03bc4fe7f077cb81c0bb4bb4fa7d0780381c0b64ba4aa550582b81c0b24b95369b2994c1208e0702b96e1289441208e0702ad2dd2793c0e06e07029d2d72592c0a04e0702952d32492381c0a23b348e46e070280ec72190b81c09d3b048240e07026ceb91e8f381c09a3ac47238e070260ea7198cb81c0963a6c5a2ce070254e891289381c093398381c092294b81c090293381c08f292381c08d290b81c08c28fb81c08a28e381c08928d381c08c28bb81c09228ab81c09a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨216,224,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27933 :=
  Segment.checked (readColumns 256 0x94381c0a9290381c0ab28db81c0ae28b381c0b0289381c0b22a1d061ee0702d0e933c85b81c0b73a54ea12e0702e4e973983381c0bb3a5ce208e0702f4e973981381c0bf3a5ce1fee070304e97387eb81c0c43a64d9f4e070318e99347c381c0d46a321299317ab81c0d56ab2929b2f79b81c0d76bb3529b2b78bb1d8e874381c0d86c33da9b2877381c0d24a9dd29b2476399cce0703553e705a6c7dd2e472381c0d8541ad69b1a71381c0de58999299195d18ca971960184a931963178a8f1965970a8b1a68168a871b6a964a811d6d15ca79206f158a712371381c055398ca5cce070150dd2e07014c9d8e07014c9dee07014c9e2e0701489e8e0701489ece0701489f0e07014c9f4e07014c9f8e0701509fce070154a00e070158a04e07015ca08e070160a0ce070168a10e07016ca12e070174a16e07017ca18e070188a18e070190a1ae07019ca1ae0701a8a1ce0701b4a1ce0701c0a1ce0701d0a1ae0701dca1ae0701eca18e0701f8a16e070208a14e070218a10e07022ca0ee07023ca0ae070250a06e070264a00e0702789fce07028c9f6e0702a49f0e0702bc9eae0702d89e2e0702f8a612276b81c0c839bc5dcce070358e750f19e41c67aff19f3dc680f01a0bac682e61a1388684e01a1b81c0db2a1b81c0d82a1381c0d62a1381c0d32a0b81c0d12a0b81c0ce2a0381c0cc2a0381c0ca29fb81c0c829f381c0c629eb81c0c429e381c0c229db81c0c029cb81c0be29c381c0bd29bb81c0bb29ab81c0ba299b81c0b9298b81c0b8297b81c0b7296b81c0b6295b81c0b5294b81c0b4293381c0b4292381c0b3290b81c0b328f381c0b328e381c0b328cb81c0b228b381c0b2289b81c0b3288381c0b3286b81c0b3284b81c0b4283381c0b4281381c0b527fb81c0b527db81c0b627bb81c0b7279381c0b8276b81c0cd66ae4dcce07035daece672ed1b8cd66af89c6e0703049cee0703149d4e0703209d8e0703309d8e0703409d8e0703549d4e07036c800000000000000000000000000000000000000000001dae0703649eee07034ca00e070340a0ee070330a1ce070328a28e07031ca34e070314a40e07030ca4ae070304a56e0702fca60e0702f0a6ae0702e4a74e0702d4a7ce0702c4a86e0702b4a8ee0702a4a98e070290aa0e070284aa8e07027caaee070274ab6e070274abce070270ac4e070270acae070270ad0e070274ad6e070278adae07027cadee070280ae4e070288ae8e07028caece070294af0e07029caf2e0702a4af6e0702acaf8e0702b8afce0702c0afee0702ccb00e0702d8b00e0702e8b02e0702f4b04e070300b04e070310b04e07031cb04e07032cb04e07033cb04e07034cb04e070360b04e070374b02e31c0bb0700f51bfbf1cae070360efd0175b81c0cc3be411e0e070314ef740a0415ece0702fd2f33e9f411f8e0702e52f12c9641a0cf379b81c0b55bb542a12b95c160ae0702c56e94fa7caa550582b81c0ad5b95369b2994c1208e0702a96df2793c0e06e07029d2db2693381c0a43b5c964ae070284ed12492381c09f3b2c8a44e070274ec52190b81c09b3af47e3ee070264eb51d8eb81c0973ab46e36e070254ea3188c381c0943a54562ae070248e831088381c09139a381c08f296b81c08d294b81c08c293381c08a291381c08728fb81c08728e381c08928d381c08e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨208,216,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26010 :=
  Segment.checked (readColumns 256 0x89b81c0b0289381c0b1288381c0b3287381c0b4286381c0b6285381c0b7284381c0b9283381c0bb282381c0bc281381c0be27fb81c0c027eb81c0c227db81c0c4421c8df4ed76b81c0c6471a91f0e0703252a6437b381c0cb4d980de8e070339425c379381c0d053964ddee0703515a56376381c0d75a150dcce070371765136213c5944d1689305ae4a16e1245c048172b81c047274381c046276381c046277b81c045279381c04527ab81c04527c381c04527d381c04527eb81c04527fb81c046280b81c047282381c048283381c049284381c04a285381c04b285b81c04c286b81c04e287b81c050288381c051289381c054289b81c05628a381c05928a381c05b28a381c05e28a381c06128a381c06528a381c068289b81c06c289381c06f288b81c073288381c077287b81c07b286b81c07f285b81c084284b81c089283b81c08d282b81c093281b81c098280381c09e27eb81c0a427d381c0ab27bb81c0b2279b81c0ba277b81c0c429ac79d0e070344e731519d43c6770719e40067af919ebd067aef19ebac67ae819eb9467ae219e380678e070374a76e07036ca76e070364a74e07035ca72e070354a70e07034ca6ee070344a6ce070340a6ae070338a68e070334a66e07032ca62e070328a60e070324a5ce070320a5ae07031ca56e070318a52e070314a4ee070314a48e070310a44e070310a40e07030ca3ae07030ca36e07030ca30e07030ca2ce07030ca26e07030ca20e07030ca1ce070310a16e070310a10e070314a0ae070314a04e0703189fee07031c9f6e0703209f0e0703209e8e0703249e0e070355aaca376381c0d76bb34dcee070375badb6db65b2d25000000000000000000000000000000000000000000000000000075381c0da27c381c0d4280b81c0cf284b81c0cc288381c0c928bb81c0c628eb81c0c4292381c0c1294b81c0bf297b81c0bc29a381c0b929cb81c0b629f381c0b32a1b81c0af2a4381c0ab2a6381c0a72a8381c0a32aa381c0a02ac381c09e2ae381c09d2afb81c09c2b1b81c09c2b3381c09c2b4b81c09c2b6381c09d2b7381c09e2b8b81c09f2b9b81c0a12bab81c0a32bbb81c0a52bcb81c0a72bd381c0aa2be381c0ac2beb81c0af2bf381c0b22bfb81c0b52c0381c0b82c0b81c0bb2c0b81c0be2c1381c0c12c1381c0c52c1381c0c82c1b81c0cc2c1381c0d02c1381c0d32c1381c0d82c0b81c0dc2c0b84700e71bfbc06fcf81bec01c6e070370ef70775381c0cf3bd431dee07031cef11079b81c0c13bb44deee0702f0ee9167db81c0b83b8c61fee0702d4edf45a2c6e04e0702c52d944a24760ce0702bd2d344a248212e0702b12cd44a248e18e0702a92c754aa5168b2787381c0a85afcae20e070298eb53089381c0a53aacda28e070290e9b3f8ab81c0a338b381c0a228bb81c0a128c381c0a128c381c0a028c381c0a028cb81c0a028cb81c0a028c381c0a128c381c0a228bb81c0a328b381c0a528a381c0a7289b81c0a9289381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨216,224,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 26054 :=
  Segment.checked (readColumns 256 0x22ce0702b8a28e0702bca24e0702c4a20e0702c8a1ce0702d0a18e0702d8a14e07033198b7384381c0b9283381c0bb282381c0bd281381c0bf27fb81c0c027eb81c0c227db81c0c527cbb1d8e07031d107047c3b1d8e070325226847b381c0cc4c18cde8e0703393e5f378b81c0d152970ddee0703515859375b81c0d859958dc6e07037976533619445924f1681385aa4c16d92c5be4a171b81c049273b81c048275381c047277381c047278b81c04727a381c04627bb81c04627cb81c04727e381c04727f381c047280381c048281b81c049282b81c04a283b81c04b284381c04c285381c04e286381c04f287381c051287b81c053288b81c055289381c057289381c05a289b81c05d289b81c060289b81c063289b81c066289b81c069289381c06d288b81c070288381c074287b81c078287381c07c286381c081285381c085284b81c08a283381c08f282381c094281381c09927fb81c09f27eb81c0a627d381c0ac27b381c0b4279381c0bc276b81c0c6299c79cce070354e6f1519cc386750619dbfc676f819e3cc678ee19e3a8678e719e390678e119db80676e070370a74e070368a74e070360a72e070358a70e070350a6ee070348a6ce070344a6ae07033ca68e070334a66e070330a64e070328a62e070324a5ee070320a5ce07031ca58e070318a54e070314a50e070310a4ce070310a46e07030ca42e07030ca3ee070308a3ae070308a34e070308a30e070308a2ae070308a24e070308a20e070308a1ae070308a14e07030ca0ee07030ca08e070310a02e0703109fce0703149f4e0703189eee07031c9e6e0703209dee0703209d6e070355aaca372b81c0dc6e35daece4000000000000000000000000000000000000000000000000000077381c0d827d381c0d96cb59acd46a349606e070338a14e07032ca24e070320a30e070318a3ce07030ca4ae070304a54e0702fca60e0702f0a6ae0702e4a74e0702d8a7ee0702cca88e0702c0a92e0702b0a9ae0702a0aa2e070290aaae070284ab2e07027cabae070278ac0e070274ac8e070274acee070270ad4e070274adae070274adee070278ae4e07027cae8e070284aece07028caf0e070294af4e07029caf6e0702a4afae0702b0afce0702bcafee0702c4b00e0702d0b02e0702dcb04e0702e8b06e0702f8b06e070304b06e070310b08e070320b08e07032cb08e07033cb08e07034cb06e07035cb06e070370b04e11c0ba0702f01c03e46fd0072b81c0d83bec19d6e070334ef70b78381c0c63bcc3de8e070300eef117c381c0bb3bac51f8e0702dcee744a245600e0702d12e344a245e08e0702c52dd44a246a10e0702b92d71c85b81c0ab3b447e1ce0702a4ecb2388b81c0a73b151289359acb65b268a381c0a66af4ae2ae070290eb344a24ea75359acc22ee07028daa7378c381c0a238cb81c0a128d381c0a028d381c0a028d381c09f28d381c09f28d381c09f28d381c09f28d381c0a028cb81c0a128c381c0a228bb81c0a428ab81c0a628a381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨208,216,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 27976 :=
  Segment.checked (readColumns 256 0x8fb81c0ab28d381c0ad28bb81c0af289b81c0b1288381c0b32a550e1ae0702d4e9b4085b81c0b73a7cfa10e0702e4ea13d83381c0bc3a84f208e0702f8ea33b80b81c0c03a94e9fee070308ea5387e381c0d2693112a7357cb81c0d46a31d2a9337bb81c0d56ab252a92f7a381c0d66b32d007e5aacb1e4e07035daece489bd6ab28783a1d0e07034534685aac91dae673381c0da6d35daed351191eab1f75395cae07035d54605aac6dcae271381c0dc591756ab185d968aa9176095caa51763954aa31766150a9f1769148a9d176b144a99186d93ca95196f938a911a71b81c04d3a3471cce070134e871d75381c04c3a0481dae070130e792277b81c04b39bc9de4e07012cde8e07012c9ece0701309f0e0701309f4e0701349f8e0701389fce0701389fee070140a02e070144a06e070148a0ae070150a0ce070154a10e07015ca12e070168a14e070170a16e07017ca16e070188a18e070194a18e0701a0a18e0701aca18e0701bca18e0701c8a18e0701d8a16e0701e8a14e0701f8a12e070208a10e070218a0ee07022ca0ae070240a06e070254a04e0702689fee0702809fae0702989f4e0702b09eee0702cc9e6e0702ec9dce0703109d0e070344a651a19b4486710919d404678fa19ebcc67cee19fba8680e61a0388680e01a0381c0dc2a0381c0da2a0381c0d729fb81c0d529fb81c0d329f381c0d029eb81c0ce29eb81c0cc29e381c0ca29db81c0c829d381c0c629cb81c0c529bb81c0c329b381c0c229ab81c0c0299b81c0bf298b81c0be297b81c0bd296b81c0bc295b81c0bb294b81c0ba293381c0b9292381c0b9291381c0b828fb81c0b828e381c0b828d381c0b828bb81c0b828a381c0b8288b81c0b8287381c0b8285381c0b8283b81c0b9282381c0b9280381c0ba27e381c0ba27c381c0bb27a381c0ce672f0ddce07033d9ebe374381c0d86c341a0c046d33d9ec426e3205c8e0703309cce0703409cee0703509cce07036880000000000000000000000000000000000000000000001d4e0703689eee070350a00e070340a0ee070330a1ce070324a2ae07031ca36e070314a42e07030ca4ee070304a58e0702fca64e0702f4a6ee0702eca78e0702e0a82e0702d8a8ae0702c8a94e0702bca9ce0702b0aa4e0702a0aace070294ab4e07028cabce070284ac2e070280ac8e070280ad0e07027cad6e070280adae070280ae0e070284ae4e070288aeae070290aeee070294af2e07029caf6e0702a4af8e0702acafce0702b4afee0702c0b02e0702ccb04e0702d8b04e0702e4b06e0702f0b08e0702fcb08e070308b0ae070318b0ae070328b0ae070334b0ae070344b0ae070354b0ae070368b08e01c2394706ed1c13d8702fe71b81c0db3c0411d4e070338efd0978381c0c63bec31e8e0702fcef70e7cb81c0ba3bcd0e870e7f381c0b54bbd0e870f81b81c0b14bad0a850f85381c0ad4b9d3a9d2994c5a2d0482381c0aa6b8d3299289445a2d0482381c0a76b749e4f0381b81c0a44b5c964b0281381c0a14b4c9248e07027cecd2391b81c09d3b148642e07026cebd3e9f47e3ee0702652b31c8e381c0973aa4de6f1a8d381c0964a5cc261158ab81c094494b81c093293b81c092292b81c090292381c08f291b81c08e290b81c08d28fb81c08c28eb81c08d28db81c09228cb81c09728bb81c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨216,224,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 28154 :=
  Segment.checked (readColumns 256 0x92b81c0a828fb81c0aa28db81c0ac28bb81c0ae28a381c0b0288381c0b22a65061ce0702d0e9f3e85b81c0b73a84f612e0702e4ea13c83381c0bb3a8cf208e0702f4ea53b80b81c0bf3a9ce5fee070308ea7377e381c0c43aa4d1f2e07034da6c64aacc5eee070355aac94aacb9e8e070359accb4ab4ade4ed76ba5d2e07035daece459d9ead2777b81c0d96cb452e6d5ab48ddae673381c0d45019d6ad1e74b91c8e070371b8d75418daad1971b85c0de5897d2ad165c970aab165f968aa71562960aa51565158aa31567950a9f156a14ca9b166c944a99166e940a95177013ca8f1972b81c04e3a2c69d0e070138e851c75b81c04d39fc79dce070134e772178381c04d39bc95e6e070134deae0701349eee0701389f2e0701389f4e07013c9f8e0701409fce070144a00e070148a04e07014ca06e070154a0ae07015ca0ee070164a10e07016ca12e070178a12e070180a14e07018ca16e070198a16e0701a4a16e0701b4a16e0701c0a16e0701d0a16e0701dca14e0701eca12e0701fca10e07020ca0ee070220a0ce070230a08e070244a06e070258a02e07026c9fee0702849f8e07029c9f2e0702b89ece0702d49e4e0702f49dae07031c9cce070354a5f1b199c4866d0919c404674f919dbcc67aee19eba467ce519fb8867ee019fb81c0dc29fb81c0d929f381c0d729f381c0d429eb81c0d229eb81c0d029e381c0ce29db81c0cc29db81c0ca29d381c0c829cb81c0c629bb81c0c429b381c0c229ab81c0c129a381c0bf299381c0be298381c0bd297381c0bc296381c0bb295381c0ba294381c0b9292b81c0b9291b81c0b8290b81c0b828f381c0b728db81c0b728cb81c0b728b381c0b7289b81c0b7288381c0b7286b81c0b7284b81c0b7283381c0b8281b81c0b827fb81c0b927db81c0b927bb81c0ba279381c0ba276b81c0ce672f0dcee070361b0cf67af91b6ce673049c6e0703149cee0703249d2e0703309d6e0703409d6e0703509d2e0703688000000000000000000000000000000000000000000001dae0703609f0e07034ca02e07033ca10e070330a1ee070324a2ce07031ca38e070310a44e070308a50e070304a5ae0702fca64e0702f4a70e0702eca7ae0702e4a82e0702d8a8ce0702cca96e0702c0a9ee0702b4aa6e0702a8aaee07029cab6e070290abce070288ac4e070284acae070280ad0e070280ad6e070280adce070284ae2e070288ae6e07028caeae070290af0e070294af4e07029caf8e0702a4afae0702acafee0702b4b00e0702c0b04e0702c8b06e0702d4b06e0702e0b08e0702f0b0ae0702fcb0ae070308b0ce070318b0ce070324b0ce070334b0ce070344b0ce070354b0ce070368b0ae01c2b94708ee1c1bdc704fe72b81c0d73c0c11d6e070330f010878381c0c43bf429eae0702f8efb44a242df4e0702e52f743a1c3200e0702d12f32c96466330f87c2a110683381c0b07bbd46a32b95c62310582b81c0ac6bad3e9f2a9545e2f0582b81c0a96b94a6530482381c0a64b84a2510482381c0a34b6c9a4ce070284ed72592b81c09e3b449248e070270ec92291381c09a3b048240e070260eb91e8f381c0973abc6e36e070254ea3188c381c0933a34b2591389b81c092497b81c091295b81c08f294b81c08e293b81c08d292381c08b291381c08a28fb81c08c28eb81c09028db81c0962) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨208,224,384,416,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 27847 :=
  Segment.checked (readColumns 256 0x29b168b381c0a43a7c5e2ee07029cea3188c381c0aa3a9c6632e0702b4ea9379bca2511a8d381c0b05ab4a62ce0702c8eb12b87b81c0b53acd0a852b85b81c0b84ad4aa0ee0702e8eb72981b81c0bd3adca600e0702fceb7287eb81c0c23adca1f4e070310eb7277c381c0c73ae499eae070324eb92579b81c0cc3ae48de0e070338eb92077381c0d13ae475d6e070350eb71974381c0d73adc51c6e070379bcdc4adc3d24842ad42d3e792acc294e732ac4255e6f2abc216a6b2aac2176682aa42182662a94218e642a842598622a7429a2602a642dac5e2a5431b45d2a4439bc5c2a2c3dc4e07016ce851172b81c05b39fc55cee07016ce731b74b81c05b398c91d6e07016cddae07016c9dee0701709e0e0701709e4e0701749e8e0701789ece07017c9f0e0701849f4e0701889f8e0701909fae07019c9fce0701a89fee0701b0a00e0701bca02e0701c8a04e0701d8a04e0701e4a06e0701f0a06e070200a06e07020ca04e07021ca04e07022ca02e07023ca02e07024ca00e0702609fce0702709fae0702849f6e0702989f2e0702ac9eee0702c49e8e0702dc9e2e0702fc9dae07031c9cee07034c802591a198c3c66b0519bbf0672f419dbb8678e819eb9067ce019f381c0dc29fb81c0d829fb81c0d529fb81c0d22a0381c0cf2a0381c0cc2a0381c0c929fb81c0c729f381c0c429f381c0c229eb81c0c029e381c0be29db81c0bc29cb81c0ba29c381c0b829bb81c0b729ab81c0b5299b81c0b4298b81c0b3297b81c0b2296381c0b1295381c0b1294381c0b0292b81c0b0291381c0af290381c0af28eb81c0ae28d381c0ae28bb81c0ae28a381c0ae288b81c0ae286b81c0ae285381c0ae283381c0ae281381c0ae27f381c0ae27d381c0ae27ab81c0ae278381c0c8642bcdd2e070355aac964ac51b8b316c31d8eb62703359aba274381c0be275b81c0c2277381c0c5277b81c0c9278381c0cc278b81c0d0278381c0d4277381c0da200000000000000000000000000000000000000000075b81c0d927ab81c0d427e381c0d1281b81c0ce284b81c0cc287b81c0ca28ab81c0c828db81c0c7290381c0c6293381c0c5295b81c0c3298381c0c129ab81c0bf29d381c0bd29fb81c0bb2a1b81c0b82a4381c0b52a6381c0b22a8381c0af2aa381c0ac2ac381c0aa2adb81c0a82afb81c0a62b1381c0a52b2b81c0a52b4381c0a52b5b81c0a62b6b81c0a72b8381c0a82b9381c0a92ba381c0ab2bb381c0ac2bbb81c0ae2bcb81c0b02bd381c0b32be381c0b52beb81c0b82bf381c0ba2bfb81c0bd2c0381c0c02c0b81c0c32c1381c0c72c1381c0ca2c1381c0ce2c1381c0d32c1381c0d72c1381c0dd2c1390704ee1c0bdc700fd1bfc09c8e070364efd0575381c0cd3bed06830677b81c0c54be50683077ab81c0bf4bd50281077db81c0ba4bc54aa52c96466330f87c1a0cf379b81c0b58bbd46a32b95c160ae0702c16eb4fa7caa550582b81c0ac5b9ca6530482381c0a94b8ca2510482381c0a54b749e4ee070288ed92693381c09f3b4c9248e070270ecd2391b81c09a3b1c8642e07025cec12090381c0953ae47a3ce070248eb11c8e381c0903aa46a34e070238e9f178bb81c08b3a54562ae070220e88e070218a7ce070208a70e070200a62e0701f0a56e0701e4a4ce0701dca44e0701d8a3ee0702a954743) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨208,224,416,448,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 29039 :=
  Segment.checked (readColumns 256 0x2b2e070260ab6e070270ab91e8f381c09f3af47e3ee07028cec12090381c0a63b0c8240e0702a4ec72190b81c0ac3b248a44e0702bcecb229140602e0702c92cd2391c4a250180b81c0b55b3cfe7f2b95c6212e0702e16d140a04b259229146606e0702edad1197fb81c0be3b4461f6e070304ed1187bb81c0c43b4d0281177a381c0c74b4c59e2e07032ced31577381c0ce3b4c49d6e070344ed10f74381c0d53b4429c6e07036ced1051b43fc6cefb1b33e06caf51b23cd36832b1bc94c7b2b13c55a762b03c568722afbc9746f2aebc97e6c2adbcd886a2acbd192682abbd99a672aabdda2662a9be9a8652a83f9ae642a6c09c4e070379b2644a541dcae070375bad96cb45a2c160a8944648a3c31cee070190e871174b81c06439f45dd6e070194e711e77381c065378381c066279381c06727a381c06927b381c06b27bb81c06d27cb81c07027d381c07327db81c07627e381c07927eb81c07c27f381c07f27fb81c08227fb81c08627fb81c08927fb81c08d27fb81c09127fb81c09427fb81c09827f381c09c27eb81c0a027e381c0a527d381c0a927cb81c0ae27b381c0b427a381c0b9278b81c0c0276b81c0c8273b81c0d32000090c5c65507197bf4664f519a3bc66ce919bb94672e019d381c0dd29db81c0d929db81c0d629e381c0d229e381c0cf29eb81c0cc29eb81c0c929eb81c0c629eb81c0c329e381c0c029e381c0be29db81c0bb29db81c0b829d381c0b629cb81c0b429bb81c0b229ab81c0b129a381c0b0299381c0ae297b81c0ad296b81c0ac295b81c0ab294381c0aa293381c0aa291b81c0a9290381c0a828eb81c0a828d381c0a728bb81c0a728a381c0a7288381c0a6286b81c0a6284b81c0a6282b81c0a6280b81c0a527e381c0a527bb81c0a5278b81c0c361a94dd4e070349a4c46229d1baa816caac5c8e0702b49d4e0702c09dee0702cc9e4e0702d49eae0702e09eee0702ec9f2e0702f89f4e0703049f6e0703109f8e07031c9f8e07032c9f6e07033c9f4e0703509f0e0703689e4e2100000000000000000000000000000000000075b81c0d9279b81c0d427d381c0d1280381c0cf282b81c0cd285b81c0cb288381c0c928b381c0c828db81c0c7290b81c0c6293381c0c6295b81c0c5298381c0c429ab81c0c329d381c0c229fb81c0c02a2381c0be2a4381c0bc2a6381c0ba2a8381c0b72aa381c0b42ac381c0b22ae381c0b02afb81c0ae2b1381c0ad2b2b81c0ac2b4381c0ac2b5381c0ad2b6b81c0ad2b7b81c0ae2b8b81c0af2b9b81c0b12bab81c0b22bbb81c0b42bc381c0b62bd381c0b82bdb81c0ba2be381c0bd2beb81c0bf2bf381c0c22bfb81c0c52c0381c0c82c0b81c0cb2c0b81c0cf2c1381c0d32c1381c0d72c1381c0dd2c1b8c706ed1c1bdc704fc1c0c01c8e070360f010375381c0cd3bfd06830478381c0c44bf50683047b381c0be4becfe7f2090446230984c09fee0702e1ef754aa4b65b0683381c0b35bd54ea72d96c1a0ce0702b96f12c9641a0ce0702a92ed2b95c160ae0702952eb2a95381c0a23b9ca652e070278ee12894381c09b3b749e4ee07025ced72592b81c0943b449248e070244ecb2291381c08e3b1381c08b2afb81c0882ae381c0852ac381c0822aa381c07f2a8b81c07c2a6b81c0782a4381c0752a1b81c07229eb81c06f29b381c06d298b81c06b296381c0692) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨208,216,384,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 28002 :=
  Segment.checked (readColumns 256 0x2ab1a8d381c0a53abc6e36e07029ceb31c8e381c0aa3adc763ae0702b4ebb3d9ec7a3ce0702bd2bd268d381c0b23b0512892889b81c0b44b0d1289369b4a21ce0702dd6c52885381c0b93b149e0ee0702ecec72781b81c0be3b1c9a02e070300ec7267f381c0c33b1d1289257db81c0c54b1c95f0e070320ec7237ab81c0ca3b1c85e4e070334ec71e77b81c0d03b1c69d8e070348ec91674b81c0d63b243dc8e07036cec9081b1c186c5044d1ecac303519d0ac102551c0abd02581b0abb025b1a4ab9025d998ab50260190ab10362988aaf0464980aab056697caa70768978aa3086a174a9d0a6b970a990d6c970a931172381c0dc6e361b0d0682fd7e9e4f17228b1573381c0d86c341a0bf5fa793c5c7a0c69d2e070170e7b1f76381c05c39ac9ddce070174de2e0701749e8e0701789ece07017c9f2e0701849f6e0701889fae0701949fce0701a0a00e0701aca02e0701b8a04e0701c4a04e0701d4a06e0701e0a08e0701f0a08e070200a08e07020ca08e07021ca08e07022ca08e070238a06e070248a06e070258a04e070268a00e07027c9fee07028c9fae0702a09f6e0702b49f2e0702c89ece0702e09e4e0702fc9dce07031c9d0e070348800024710195c1065efb198bd4668f019b3ac66ee719cb8c674e019db81c0db29e381c0d829e381c0d529eb81c0d229eb81c0cf29eb81c0cc29eb81c0c929eb81c0c629e381c0c429db81c0c229d381c0c029cb81c0be29c381c0bc29b381c0bb29a381c0b9299381c0b8298b81c0b7297381c0b6296381c0b4295381c0b4294381c0b3292b81c0b2291381c0b1290381c0b128eb81c0b028d381c0b028bb81c0b028a381c0b0288381c0b0286b81c0b0284b81c0b0283381c0b0281381c0b027f381c0b127cb81c0b127ab81c0c964ac4ddee0702cc9d2e070359accb65ad51b8ca6530582b7371381c0ba273b81c0bd275b81c0c0276b81c0c3277b81c0c6278381c0c9278381c0cd278381c0d2277381c0d8274b84400000000000000000000000000000000000000001d2e0703689e6e0703509f4e070340a00e070334a0ae07032ca16e070324a20e07031ca2ce070318a36e070310a40e07030ca4ce070308a56e070304a62e070304a6ce070300a76e070300a80e0702fca8ae0702f4a92e0702f0a9ce0702e8aa4e0702e0aace0702d4ab4e0702ccabce0702c4ac4e0702bcacae0702b4ad0e0702b0ad6e0702b4adce0702b4ae0e0702b8ae4e0702bcaeae0702c0aeee0702c4af0e0702c8af4e0702d0af8e0702d8afae0702e0afee0702e8b00e0702f0b02e0702f8b04e070304b06e070310b08e07031cb0ae070328b0ae070334b0ce070344b0ce070354b0ce070364b0ce070378b0ae41c2bb0708f61c1bf5c6e07036cf050375b81c0cd3c0c1de0e070314f01097ab81c0be3bf50e87097d381c0b94bed0e870980b81c0b44bdcb65b0683381c0af4bcd4aa52c9641a0ce0702ad6ef2b95c160ae0702a12eb2a954160ae0702952e72994c1208e0702852e32894381c09f3b749e4ee070270ed92693381c0993b4c9248e07025cecb2291381c0953b148642e070248ebd1f8fb81c0903acc7238e070238ea91a8d381c08c3a7c5e2ee070224e91148a381c08639fb81c08329bb81c080299381c07c296b81c077294381c073292381c071290b81c0a8541bce3ce07029d4e6d3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨216,224,384,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 28040 :=
  Segment.checked (readColumns 256 0x2a7198cb81c0a03aac6a34e07028ceaf1b8db81c0a63acc7238e0702a4eb71d8eb81c0ab3aec7a3ce0702b8ebf258db81c0b03b051289288a381c0b34b0d1289369b4a21ce0702d96c52885381c0b83b1c9e0ee0702ecec72781b81c0bd3b1c9a02e070300ec7267f381c0c23b1d1289257db81c0c54b1c91f0e07031cec9237ab81c0ca3b2485e4e070334ec91d77b81c0cf3b2465d8e070348ec91474381c0d63b2439c4e070374ec9061b1c106c5031b0c05387b2b04014a752afc0158702af401646d2ae401706a2adc017a672acc0584652abc098c632ab40d94622aa4119c602a9419a45f2a7c1daa5e2a6c29ae5e2a5439c6e070371b25e4a3c45cce070361b0d068301809f4f975e871674381c0d86c341a0c06027d3e5e79fc6dd6e070178e752177381c05e378381c05f279b81c06027b381c06127c381c06227db81c06427e381c06727f381c06a27fb81c06d280381c070280b81c073281381c077281381c07a281b81c07e281b81c081282381c085282381c089282381c08c281b81c090281b81c094281381c098280b81c09c280381c0a027f381c0a527e381c0a927d381c0ae27c381c0b427ab81c0ba278b81c0c1276b81c0c9273381c0d620000093418656fd1973d8662f0199bb066ae719b38c66ee019c381c0dc29cb81c0d929d381c0d529d381c0d229db81c0cf29db81c0cc29db81c0c929db81c0c629db81c0c429d381c0c129cb81c0bf29c381c0bd29b381c0bc29ab81c0ba299b81c0b9298b81c0b7297b81c0b6296b81c0b5295b81c0b4294b81c0b3293381c0b2292381c0b1290b81c0b128fb81c0b028e381c0b028cb81c0af28b381c0af289b81c0af287b81c0af286381c0af284381c0af282b81c0af280b81c0af27eb81c0b027c381c0b0279b81c0b0277381c0c964ac4dcee070355aaca652cd1b8c964ad49c8e0702e09d2e0702e89dae0702f49dee0703009e2e07030c9e6e07031c9e6e0703289e8e0703389e6e07034c9e2e0703649d8e21000000000000000000000000000000000000000076381c0dc6e369b4d847ab81c0d327db81c0d86c351a8d26933d602e070334a0ce070328a16e070320a22e07031ca2ce070314a36e070310a42e07030ca4ce070308a58e070304a62e070300a6ce070300a76e0702fca80e0702fca8ae0702f8a94e0702f0a9ce0702ecaa6e0702e4aaee0702dcab6e0702d0abee0702c8ac4e0702c0acce0702b8ad2e0702b8ad8e0702b8adce0702b8ae2e0702bcae6e0702c0aeae0702c0aeee0702c8af2e0702ccaf6e0702d0af8e0702d8afce0702e0afee0702e8b02e0702f0b04e0702fcb06e070304b08e070310b0ae07031cb0ae070328b0ce070334b0ce070344b0ee070354b0ee070364b0ee070378b0ee41c33b470af71c2bf9cae07035cf090376381c0cb3c1419e2e070310f0344a241dece0702f530143a1c1dfae0702e12fd2f97c1e0ef379b81c0b35be4ba5d0783b81c0af4bd4b65b0683381c0ab4bcd4aa52c9641a0ce07029d6ef64b2546a32b95c160ae070291ae92a95381c0a13b94a652e070278ee12894381c09b3b6c9a4ce070264ed52592b81c0963b3c8e46e070250ec72190b81c0923b048240e07023ceb71d8eb81c08d3abc6e36e07022cea5198cb81c0883a645a2ce070214e8ce070208a7ee0701f8a70e0701e8a62e0701d4a56e0701cca4ee0701c4a46e0702a1506f3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨208,224,448,480,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 27350 :=
  Segment.checked (readColumns 256 0x2aae07025caaee07026cab2e070278ab91e8f381c0a13af47e3ee07028cec32090381c0a63b1c8642e0702a4ecb2291381c0ac3b3c8e46e0702bced3249240a04e0702c92d541a0c621ce0702d52d943a1cba5d1a83381c0b85b6d0e872e97492491a80b81c0bb6b6c65f8e0702f8edd177c381c0c23b7d0a85167a381c0c54b7d06831478b81c0c94b844ddae070330ee11175381c0d03b8439cee070354ee10971b81c0dc3b84106e0fe1b7be46def31b73b86dae91b63986d6e41b53886d2e11b43812e8d2b33814a812b2b815a7c2b1b8168782b138574752b03917a732aeb997e722adba9c4e07037980714ac3bdc8e07037182704aabd1cee07036584704a93e5d2e07035d88704a7bf9d6e0703558c704a5c11dae07034d94704a3c29dee07034da6c562aa552716a1441e2e07034da6c562aa5527169e461e4e07034da6c562aa55272699c8de8e07034da6c6632ad567567ab81c07827b381c07b27bb81c07e27c381c08227cb81c08527d381c08927d381c08d27db81c09027db81c09427db81c09727db81c09b27db81c09e27db81c0a127d381c0a527d381c0a827cb81c0ab27c381c0af27bb81c0b327ab81c0b727a381c0bb279381c0c0277b81c0c6276381c0cd273b81c0d62000000000008dbe4644f01933a8652e419638065ce07036ca5ee070360a62e070350a64e070344a66e070334a66e070328a66e07031ca68e070310a68e070304a68e0702f8a66e0702eca64e0702e4a62e0702dca60e0702d4a5ee0702cca5ae0702c4a58e0702bca54e0702b8a50e0702b0a4ce0702aca48e0702a8a42e0702a4a3ce0702a0a36e0702a0a30e07029ca2ae070298a24e070298a1ce070294a14e070290a0ce070290a04e07028c9fae07028c9f0e0702889e4e07030582a2375381c0d168b0984a346ea905b2a6172381c0a8275b81c0ab278381c0ad27a381c0af27bb81c0b227d381c0b427e381c0b727f381c0b9280381c0bb280b81c0be281381c0c1281b81c0c4281b81c0c7281b81c0cb281381c0cf280381c0d327f381c0d927d3804000000000000000000000000000000001d2e0703689dee07036db6d86c3551e6e070365b2d66b3491f0e070361b0d46a349a4d057e381c0cf280381c0cd282b81c0cc285381c0cb287b81c0ca28ab81c0ca28d381c0c9290381c0c9293381c0c9296381c0c9299381c0c929bb81c0c929e381c0c92a0b81c0c82a3381c0c62a5381c0c52a7b81c0c32a9b81c0c12abb81c0bf2ad381c0bc2af381c0bb2b0b81c0b92b2381c0b82b3b81c0b82b4b81c0b72b5b81c0b72b7381c0b82b8381c0b92b8b81c0ba2b9b81c0bb2bab81c0bd2bb381c0be2bc381c0c02bcb81c0c22bd381c0c52bdb81c0c72be381c0ca2beb81c0cd2bf381c0d02bf381c0d32bfb81c0d72bfb81c0db2bfb806fee91bfbd06fefc1bfc086fd0672381c0d93bf429d2e07033cefb0c77381c0c73be512890d79381c0c04bdd12890e7c381c0bb4bd512890f7f381c0b54bc50e872994c72390f82b81c0b06bbd46a32b95c62310582b81c0ac6bad8ac54fa7caa550582b81c0a86b94a6530482381c0a44b84a250e070280edd2793b81c09d3b5c964ae070268ecf2391b81c0973b248a44e070250ec12090381c0913ae47a3ce070238eaf1b8db81c08b3a9b81c0892a7381c0862a4b81c0832a2b81c0802a1381c07d29f381c07a29d381c07729b381c074299381c072297b81c070296381c06e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨208,224,480,512,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 27113 :=
  Segment.checked (readColumns 256 0xae381c08f2af381c0932b0381c0962b1b81c0992b2b81c09c2b3c8e46e07027ced52592b81c0a23b649a4ce070298edd2793b81c0a93b84a250e0702b0ee32894381c0af3b9ca6530482381c0b24ba4aa550582b81c0b64bad028126934320ee0702e56ed5cae50a85289446e370f7f381c0bd7bb439f0e070304eef42a1435e6e0703152ef41a0c2ddee0703252f141a0c29d6e0703392f10873b81c0d33bc411c6e07036cef1001bc3e86eef31bbbac6ece51bb3806eae070374ae8e07036cae6e070364ae4e07035cae0e070358adee070354adce070350ad8e070350ad4e070350ad0e070354acce070359388f3b2381c0d751220ec4e0703654c853afb81c0da53a0cebae07036150823ad381c0d554a04eaee07034d54803aa46a34fd7ebb9dce07034556806a846230fc7e3b9dce07034158806a645a2cfb7dbb5dae0703395a816a3c4e26f97cbb1d8e0703315e826a0c4220f87c3c9e4ec76381c0cb57a19e71067cbc9e4ec76381c0d56ab3d9ecc663255e8b97c3c9e4ec76381c0d369b3198c558a45df0e07033d9ebd5ea651f0e070341a0c0602811f2e070345a2c2612911f2e070349a4c361a991f4e070349a4c46229d1f4e0702a09f4e0702a49f4e0702ac9f4e0702b09f4e0702b89f4e0702c09f2e0702c89f0e0702d09eee0702d89ece0702e49eae0702f09e6e0703009e2e0703109dee0703209d6e0703389cee0703588000000000000022af718e3b8642e719238464ee070374a52e070364a56e070354a58e070344a5ae070334a5ce070328a5ee07031ca5ee07030ca5ee070300a5ee0702f8a5ce0702eca5ae0702e4a58e0702dca56e0702d4a54e0702c8a50e0702c4a4ee0702bca4ae0702b4a46e0702aca42e0702a8a3ce0702a0a38e07029ca32e070294a2ce070290a26e07028ca20e070288a18e070284a10e070280a06e07027c9fce07027c9f2e0702789e6e0702fd7e9d375b81c0d0682fd7e9e46ea7c5b4bd5ea809cae0702889dae0702909e4e0702989ece0702a09f4e0702a89fae0702b0a00e0702b8a04e0702c0a08e0702c8a0ce0702d0a10e0702d8a12e0702e0a16e0702eca16e0702f4a18e070300a18e07030ca18e070318a18e070328a16e070338a14e070348a10e070358a0ae07036ca02e217b3bc4000000000000000000000000001cee371b81c0dd6eb651d8e673381c0da6d3511e0e874381c0d96cb451e6e974b81c0d86c33d1eaea75381c0d76bb351f0ec76381c0d66b345a2cc57dbb5dae070359acd168b315feef77b81c0d66b345a2ce6732da06e07032ca10e070328a1ce070328a28e070328a36e070328a44e070328a50e070328a5ee070328a6ae07032ca74e07032ca7ee070330a88e070334a92e070330a9ae07032caa2e070328aaae070320ab2e070318ab8e070310abee07030cac4e070308ac8e070304acee070300ad2e070300ad6e070300adae070304adee070308ae0e07030cae4e070310ae6e070314aeae07031caece070324aeee07032caf0e070338af2e070340af4e07034caf4e070358af6e070368af6e070378af8e31be3b06f8f51be3f46f9031be421c8e070368ef70c74b81c0cf3bd439dae070320ef344a2441e4e0703092f144a2445eee0702f12ef44a2449f8e0702dd2ed44a24ae571e8f462311281381c0b27bad6eb742a14a2511b8dc3e18e0702b9ee72994c1208e0702a52e52994c1208e0702952e12894381c0a13b749e4ee070274ed72592b81c0993b4c9248e070254ecd2391b81c0913b1c8642e070238ebf1f8fb81c08a3adb81c0872abb81c0842aa381c0812a8381c07e2a6b81c07b2a4b81c0772a3381c0752a1381c07129f381c06f29db81c06c29bb81c06929a381c0672) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨208,224,256,512,81920,98304⟩ := (cutB 384 (cutB 320 (cutF 90112 (cutB 288 (cutA 216 (cutF 86016 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutA 216 (cutF 86016 b4_ok b5_ok) (cutF 86016 b6_ok b7_ok))) (cutB 288 (cutA 216 (cutF 94208 b8_ok b9_ok) (cutF 94208 b10_ok (cutB 272 b11_ok b12_ok))) (cutA 216 (cutF 94208 b13_ok b14_ok) (cutF 94208 b15_ok b16_ok)))) (cutF 90112 (cutB 352 (cutA 216 b17_ok b18_ok) (cutA 216 b19_ok b20_ok)) (cutB 352 (cutA 216 b21_ok b22_ok) (cutA 216 b23_ok b24_ok)))) (cutB 448 (cutF 90112 (cutB 416 b25_ok b26_ok) (cutA 216 b27_ok b28_ok)) (cutB 480 b29_ok b30_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
