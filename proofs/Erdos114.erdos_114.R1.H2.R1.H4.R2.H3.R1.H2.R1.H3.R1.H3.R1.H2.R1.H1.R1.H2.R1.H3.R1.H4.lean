import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
def b0 : Box := ⟨96,104,256,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 27919 :=
  Segment.checked (readColumns 256 0x21ae0700fca16e0700f4a12e0700f0a0ce0702351a3a381381c08d468e4dfee070231183837d381c08c460dcdeae0702d96c8b458d91dce07032d96b65b22d1635571b81c0de6d0d0db633173b81c033276b81c033279381c03327bb81c03327e381c033280381c033282381c033284381c034285b81c034287b81c035289381c03628ab81c03728c381c03828db81c03a28f381c03b290b81c03d291b81c03e293381c040294381c042295381c044295b81c046296b81c049297381c04b298381c04e298b81c051299381c054299381c057299b81c05a299b81c05e299b81c062299b81c065299b81c069299b81c06e299c2612e0701c8e630884381c07639641a0ce0701ece3ce070200a30e070210a26e070224a1ee070238a16e070250a10e070264a0ae07027ca02e0702909fce0702a89f6e0702c09eee0702dca712779b81c0bf39dc7ddce070320e791873381c0d539ec446790d19dc246750619cc1066f0119b3fc668fe199bf4662fc197bec65afb195bec652fb193bec64afc1913f063efd18e3fc6330118a41040000000000000194c216aaec5b8b81702dc5c8e0702dc9cee0702dc9d2e0702e09d4e0702e49d4e0702ec9d6e0702f49d6e0703009d4e07030c9d4e07031c9d2e07032c9cee0703409c8e070360800001dce817a3845eee0703709f4e0703649f8e0703589fae0703489fee07033ca00e070330a02e070328a04e07031ca06e070310a08e070304a08e0702fca0ae0702f0a0ae0702e4a0ae0702dca0ce0702d0a0ce0702c8a0ce0702bca0ae0702b4a0ae0702aca0ae0702a0a08e07029ca06e070294a04e07028ca02e070284a00e0702809fee0702789fae0702749f8e07026c9f4e0702689f2e0702649eee0702609eae07025c9e6e0702589e2e0702549dee0702509d8e0702509d4e07024c9cee07024c9c8e0702489c09316e24c5ac93167a4c58e941602505dce070365749537d381c0d35aa5ce06e0703396299385b81c0ca57a70e22e07030d5c9e38bb81c0c0602c160a048eb81c0c160ac562a954a85644e07030180b0582a150a0593b81c0c0602c160a85429148a25127de56e070278a5ee070278a66e070278a6ee070278a76e07027ca7ce070280a82e070284a88e070288a8ee070290a94e070294a9ae07029ca9ee0702a0aa2e0702a8aa8e0702b0aace0702b8aaee0702c4ab2e0702d0ab4e0702dcab6e0702e8ab8e0702f4abae070300abae07030cabae070318abae070324abae070334abae070340abae07034cab8e07035cab6e07036cab4e01acb8c6b0e71ab3b06a8f11a93d869efb1a6404693081a243c67f1719ac8c41cce371b81c0d737739dcee07033cde6e974b81c0d66b32d1eceb75b81c0d46a3211f4ed76b81c0d369b151faee77381c0d26930d1feef77b81c0d168b05204f178b81c0d0682fd20af279381c0cf67af920ef379b81c0ce672f1214f57ab81c0cd66b1188ba586b81c0b9287b81c0b7289381c0b528ab81c0b328cb81c0b128e381c0b0290381c0ae292b81c0ad295b81c0ac299381c0ab29d381c0ab2a1381c0ab2a4b81c0aa2a8381c0aa2aab81c0aa2acb81c0aa2aeb81c0aa2b0381c0aa2b1b81c0aa2b3381c0aa2b4b81c0aa2b6381c0aa2b7b81c0aa2b9381c0ab2ba381c0ab2bbb81c0ac2bcb81c0ad2bdb81c0ae2beb81c0af2bfb81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨96,104,256,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27321 :=
  Segment.checked (readColumns 256 0x86b81c03d285b81c03b284b81c039283381c08c460e0e04e07022d163637fb81c08b458d4df4e0702d56a8a450d11eae0702d56a8a450cd1dce07032d96b55aa251232571b81c0de6c8c8db631173b81c031276b81c030279381c03027bb81c03027db81c030280381c030281b81c031283b81c031285b81c032287381c033288b81c03428ab81c03528c381c03628db81c03728eb81c039290381c03a291b81c03c292b81c03e293b81c040294381c042295381c044295b81c047296381c049296b81c04c297381c04f297b81c052297b81c055297b81c058297b81c05c297381c060296b81c064295b81c068294381c06c292381c070290381c07528e381c07928c381c07e28a381c083288b81c088287381c08d285b81c092284381c098282b81c09d281381c0a327f381c0a927db81c0b027bb81c0b6279b81c0be29ac99dce07031ce731d73381c0d539d4546751119cc386710b19b42466b0619a4106650319840865f01196c0065700194c0064f00192c006450019040463b0218d41062b071000000000000000662fc5acb916dadc5c0b6171b81c0b5273381c0b6274381c0b7274b81c0b8275381c0ba275381c0bd275381c0bf275381c0c2275381c0c6274b81c0cb273b81c0d0272381c0d720000000783885e8e0703749ece0703689f0e0703589f4e07034c9f6e0703409f8e0703349fae0703289fce07031c9fee070310a00e070308a00e0702fca02e0702f4a02e0702e8a02e0702dca02e0702d4a02e0702cca02e0702c0a02e0702b8a02e0702b0a00e0702a89fee0702a09fce0702989fae0702949f8e07028c9f6e0702849f4e0702809f0e07027c9eee0702749eae0702709e8e07026c9e4e0702689e0e0702649dce0702649d6e0702609d2e07025c9cee07025c9c8e0702589c09616ea585b296169a5c5969716226057a98177381c0d95b268df6e07034d609d382381c0ce53a8ce16e070328a24e070318a30e070300a3ce0702cca46e0702a8a50e070298a58e070290a60e070288a6ae070288a70e070288a78e070288a7ee070288a86e07028ca8ce070294a92e070298a96e07029ca9ce0702a0aa2e0702a8aa6e0702b0aaae0702b8aaee0702c0ab2e0702c8ab6e0702d4ab8e0702e0abae0702ecabce0702f8abce070304abee070310abee07031cabee070328abee070338abee070344abce070354abce070360abae070370ab8e01adb906b2e91ac3b46acf21aa3dc6a2fd1a740c695091a34406811919bc9041cee371b81c0d7377b9dcee07033cde8ea75381c0d56ab291eeeb75b81c0d46a31d1f6ed76b81c0d2693111fcef77b81c0d168b09202f078381c0d068301208f279381c0cf67af920cf379b81c0ce672f1212f47a381c0ce672ed218f67b381c0cd66b0d86b9587381c0cc6630984b7488b81c0b628a381c0b428bb81c0b228d381c0b028f381c0af291381c0ad293381c0ac296381c0ab29a381c0aa29e381c0aa2a2381c0a92a5b81c0a92a9381c0a92abb81c0a92adb81c0a92afb81c0aa2b1381c0aa2b2b81c0aa2b4b81c0aa2b6381c0aa2b7381c0aa2b8b81c0ab2ba381c0ab2bb381c0ab2bcb81c0ac2bdb81c0ad2beb81c0ae2bfb81c0af2c0b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨104,112,256,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 28001 :=
  Segment.checked (readColumns 256 0x87b81c042286b81c040285381c03e284381c03d282b81c08e470ece04e0702351a3a37f381c08c460e0df2e0702d96c8c460dd1e8e0702d96c8b458d91dae070359accb65ad96c8b458d59b03516f0d05d0e0700d09dce0700cc9e6e0700cc9eee0700cc9f8e0700cca00e0700cca08e0700d0a0ee0700d0a16e0700d4a1ce0700d8a24e0700dca2ae0700e0a30e0700e4a36e0700e8a3ce0700f0a42e0700f4a46e0700fca4ce070100a50e070108a54e070110a56e07011ca5ae070124a5ce070130a60e070138a62e070144a64e070150a64e07015ca66e07016ca66e070178a66e070188a66e070198a68e0701a8a68e0701b8a690a85381c072399c2612e0701dce5f0783b81c07b390381c08028c381c085289b81c08a287b81c08f285b81c094284381c09a282381c09f280b81c0a527eb81c0ab27d381c0b129acb5ece0702e0e732479381c0c039e475daeb75ba5d2e673381c0ca69ec55c8e070368e7d0f19ec2c6770719d4106730219c3fc66cfd19abf0666fb1993e8660f91973e0658f81953e0650f81933e4646f9190be863cfb18dbf462efe189c04619071000000000000065b185aebe16eaec5c0ba172381c0ba273b81c0bb274381c0bc274b81c0be274b81c0c0275381c0c2274b81c0c5274b81c0c9274381c0cd273381c0d2271b81c0da200000078b845eae0703749eee0703649f2e0703549f6e0703489fae07033c9fce0703309fee070324a00e07031ca02e070310a04e070304a04e0702f8a06e0702f0a06e0702e4a08e0702dca08e0702d0a08e0702c4a08e0702bca08e0702b4a06e0702a8a06e0702a0a04e070298a02e070290a02e07028ca00e0702849fee07027c9fae0702789f8e0702709f6e07026c9f2e0702689eee0702649ece0702609e8e07025c9e4e0702589dee0702549dae0702509d6e07024c9d0e07024c9cae0702489c4e0702489be9216d2485aa92166a4858a9315fa4c5e2e070361729437eb81c0d25a258e0ae0703356098386b81c0c957268e26e0703095c9d38cb81c0c0602c1609f48f381c0c0602c160a85427d646e07030180b0582a150a45227da50e070278a5ae070274a62e070274a6ae070270a72e070274a78e070274a80e070278a86e070280a8ce070284a92e070288a98e070290a9ce070298aa2e07029caa6e0702a4aaae0702acaaee0702b4ab2e0702bcab6e0702c8ab8e0702d4abae0702e0abce0702ecabee0702f8abee070304abee070314abee070320abee07032cabee070338abee070348abce070354abce070364abae070374ab8e11ad3946b2ea1abbb86aaf31a9be46a0fe1a6c106930b1a2c4867f1a1074391c8e070354ddee773b81c0ce379ba5d2e070355aaca47b3add6e070351a8c747d3b5dae070349a4c447e3b9dce070345a2c247fbbddee070341a0c04813c5e2e070341a0bf4823c9e4e07033d9ebd483bcde6e0703399cbc484bd1e8e0703359ac4622e9618f67b381c0cc6630984b8587381c0b7288b81c0b528a381c0b328bb81c0b128d381c0b028f381c0ae291381c0ad293b81c0ac297381c0ab29bb81c0ab2a0381c0ab2a4381c0aa2a7381c0aa2aa381c0aa2ac381c0aa2ae381c0aa2afb81c0ab2b1381c0ab2b2b81c0ab2b4381c0ab2b5b81c0ab2b7381c0ab2b8b81c0ab2b9b81c0ac2bb381c0ad2bc381c0ad2bd381c0af2be381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨104,112,256,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27377 :=
  Segment.checked (readColumns 256 0x87381c03f286381c03d285381c03c284381c08d468e8e0ae0702351a39381381c08c460dcdfce07022d163637cb81c0b65b22d163547a381c0cb65ad56a8a450d15dae070359accb65ad56a8a450cd9ae85428c89ba32174381c031276b81c031279381c03127bb81c03127db81c03127fb81c031281b81c031283b81c032285b81c033287381c033288b81c03428a381c03528bb81c03728d381c03828eb81c039290381c03b291381c03c292b81c03e293b81c040294b81c042295381c045295b81c047296381c04a297381c04c297b81c04f297b81c052297b81c055297b81c059297b81c05c297381c060296b81c064295b81c068294b81c06c292b81c071290b81c07528e381c07a28c381c07e28a381c083288b81c088287381c08e285b81c093284381c098282381c09e280b81c0a427f381c0aa27d381c0b027bbd1e8f178badd6e0702dd5e4e0702fca6f2376b81c0c939d469c8e070368e771319d43c6730c19c42466f0619ac1066902199c04662ff197bf865cfe1963f4654fd1943f464cfd1923f4642fe18fbfc6390018c404629041874244000000000000019ac216baf05baba1702e45c8e0702e49cce0702e89d0e0702ec9d0e0702f49d2e0702fc9d2e0703049d2e0703109d2e0703209d0e0703309cce0703489c6e07036880000001d8e4178b81c0de279b81c0da27b381c0d627bb81c0d327cb81c0d027d381c0cd27db81c0ca27e381c0c727eb81c0c427f381c0c227f381c0bf27fb81c0bc27fb81c0ba27fb81c0b727fb81c0b5280381c0b227fb81c0b027fb81c0ae27fb81c0ab27f381c0aa27eb81c0a827eb81c0a627e381c0a427db81c0a327d381c0a127c381c0a027bb81c09e27ab81c09d27a381c09c279381c09b278381c09a277381c099276381c098275381c097274381c097272b81c096271381c09626fa545b89516ba545a296164a585849715da5c5e2e07035d6a9937eb81c0d257270e0ce0703354ea1386b81c0c928a381c0c528d381c0be28fb81c0b1292381c0a9294b81c0a5297381c0a3299381c0a129b381c0a129d381c0a029f381c0a12a0b81c0a12a2381c0a22a3b81c0a32a5381c0a52a6b81c0a62a8381c0a72a9381c0a92aab81c0ab2abb81c0ac2acb81c0ae2adb81c0b12aeb81c0b42af381c0b72afb81c0ba2b0381c0bd2b0381c0c02b0b81c0c32b0b81c0c62b0b81c0c92b0b81c0cc2b0b81c0d02b0b81c0d32b0381c0d72b0381c0da2afb81c0de2af3886b8e71adbac6b2f01abbd46aafa1a940069f061a5c3068f141a0c7041d2e472381c0d5377b9dcee070334de8ea75381c0c937bbadd6e07034da6c647dbb5dae070349a4c347f3bddee070345a2c14803c1e0e070341a0bf481bc5e2e07033d9ebd4833cde6e0703399cbc4843d1e8e0703359aba485bd5eae0703359ac361ae561af67b381c0cc6630984b7588381c0cb65b0180b5489b81c0b428b381c0b228cb81c0b028e381c0ae28fb81c0ad291b81c0ac294b81c0ab298381c0aa29cb81c0a92a1381c0a92a5381c0a92a8381c0a92ab381c0a92ad381c0aa2af381c0aa2b0b81c0aa2b2381c0aa2b4381c0ab2b5b81c0ab2b7381c0ab2b8381c0ab2b9b81c0ac2bb381c0ac2bc381c0ad2bd381c0ae2beb81c0af2bfb81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨96,104,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26808 :=
  Segment.checked (readColumns 256 0x86b81c03a285b81c039284381c08c460dce0ce07022d1635381381c08a450d0dfee070229143337d381c0b55aa25123247ab81c0b55aa251231477381c0ca652d16888440c15c6e070379b084420bd1b42f173b81c02e276b81c02e279381c02e27bb81c02e27db81c02e27fb81c02e281b81c02e283b81c02f285381c030287381c030288b81c03128a381c03228bb81c03428d381c03528eb81c03628fb81c038291381c03a292381c03c293381c03e293b81c040294381c042294b81c045295381c047295b81c04a296381c04d296381c050296381c053295b81c057295381c05a294b81c05e293b81c062292381c066291381c06a28fb81c06e28e381c07328cb81c07828b381c07c289b81c081288381c087287381c08c285b81c091284381c097282b81c09c281381c0a227fb81c0a827db81c0af27c381c0b627a3bddeea75381c0bd477badd6e773b81c0c6499c91cee070350e6f1a19b45c66b1319a4446670e1994306630a197c2065d0719641865506194c1464f051924146450519041863b0718cc246290c1000000000000000066af05acb716dad45c0b4171b81c0b4273381c0b5274381c0b6274b81c0b7274b81c0b9275381c0bc275381c0bf275381c0c2275381c0c6274b81c0ca273b81c0d0272381c0d72000000000773805e2e0703709e6e0703609eae0703509eee0703449f0e0703389f2e07032c9f4e0703209f6e0703189f6e07030c9f8e0703009f8e0702f89fae0702ec9fae0702e49fae0702d89fae0702d09fae0702c49f8e0702bc9f8e0702b49f6e0702b09f4e0702a89f2e0702a09f0e0702989eee0702949ece07028c9eae0702889e6e0702849e4e0702809e0e07027c9dce0702789d8e0702749d4e0702709d0e0702709cce07026c9c6e0702689c09a16ea685b29a16aa6c59e9b163a7057e9c15ca785dee07036560a137db81c0d3282381c0ce286381c0cb289b81c0c728cb81c0c228fb81c0bd292381c0b6294b81c0af296b81c0aa299381c0a829b381c0a629d381c0a629eb81c0a52a0b81c0a62a2381c0a62a3b81c0a72a5381c0a82a6b81c0a92a8381c0aa2a9381c0ac2aab81c0ad2abb81c0af2acb81c0b12adb81c0b42ae381c0b62af381c0b92afb81c0bc2afb81c0bf2b0381c0c22b0b81c0c52b0b81c0c82b0b81c0cc2b0b81c0cf2b0b81c0d22b0381c0d62b0381c0da2afb81c0de2af3886bae61adba86b4ef1ac3d06aaf91a9bfc6a1041a642c691121a1468673261073b8dc6e07035cddee773b81c0ce37a3a9d4e070355aac947c3b1d8e07034da6c647e3b9dce070349a4c347fbbddee070345a2c14813c5e2e07033d9ebe482bc9e4e07033d9ebd4843d1e8e0703399cbb4853d5eae0703359ab9486bd9ece07033198c2612dd620e07032d96c160ad9226e07032994bf5fad122ce07032592be5f2e170b258cb81c0b128e381c0af290381c0ad291b81c0ac294381c0ab297381c0a929ab81c0a929f381c0a82a3381c0a82a6b81c0a82aa381c0a82acb81c0a82aeb81c0a92b0b81c0a92b2381c0a92b4381c0aa2b5b81c0aa2b7381c0aa2b8b81c0aa2ba381c0ab2bb381c0ab2bcb81c0ac2bdb81c0ad2bf381c0ad2c0381c0ae2c1381c0b02c2381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨96,104,256,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26256 :=
  Segment.checked (readColumns 256 0x21ae0700e0a16e0700d8a10e07022d1635383381c08a450cce04e070225123237fb81c088440c0df4e0702d16888440bd1eae0702d16887438b91dce07032994b45a21d0e2e571b81c0de6c0b4db42c173381c02c276381c02b279381c02b27b381c02b27db81c02b27fb81c02c281b81c02c283381c02d285381c02d286b81c02e288381c02f289b81c03028b381c03128cb81c03328e381c03428f381c036290381c038291b81c039292381c03b292b81c03e293b81c040293b81c043294381c045294b81c048294b81c04b294b81c04e294381c051293b81c055293381c058292b81c05c291b81c060290b81c06428f381c06828e381c06d28cb81c07128bb81c07628ab81c07b289381c080288381c085287381c08a285b81c090284381c095282b81c09b281381c0a127fb81c0a727e381c0ae27cbd5eaf2793b1d8e0702d55eaef77ba9d4e0702f11e0ec763a1d0e0703191cee070350a6322198c786631a19845c65f1519744c65b11195c3c6550e19443464f0c192c306470c19043063d0c18d43862b111000000000000000000672e85acb616dad05beb3171b81c0b3273381c0b4274381c0b5274381c0b6274b81c0b8274b81c0bb275381c0be275381c0c1275381c0c5274b81c0ca273b81c0cf272381c0d7200000000000743885dae07036c9dee07035c9e2e0703509e6e0703409e8e0703349eae0703289ece07031c9ece0703149eee0703089eee0702fc9eee0702f49f0e0702e89f0e0702e09f0e0702d49f0e0702cc9eee0702c49ece0702bc9ece0702b89eae0702b09e8e0702a89e6e0702a49e4e07029c9e0e0702989dee0702949dae0702909d8e07028c9d4e0702889d0e0702849cce0702809c8e0702809c4e07027c9c09f16ea785b29e16aa7c5a09f165280584a115d28c562a6177b81c0d927e381c0d3282b81c0ce286b81c0cb28a381c0c728d381c0c4290381c0c0292b81c0bc295381c0b7297381c0b2299b81c0ae29bb81c0ac29db81c0aa29fb81c0a92a1381c0a92a2b81c0a92a4b81c0aa2a6381c0aa2a7b81c0ab2a8b81c0ac2aa381c0ad2ab381c0af2ac381c0b02ad381c0b22ae381c0b52af381c0b82afb81c0bb2b0381c0be2b0b81c0c02b1381c0c32b1381c0c72b1b81c0ca2b1b81c0cd2b1b81c0d02b1381c0d42b1381c0d72b0b81c0db2b0b806c0e31af39c6baec1adbc06b2f51abbe86ab001a8c1869d0c1a54506891c19d4a041cee371b81c0d73783a1d0e070338deaea75381c0d46a3211f2ec76381c0d369b151faee77381c0d168b09200f078381c0d0682fd206f178b81c0cf67af520cf379b81c0ce672ed212f47a381c0cd66ae5218f67b381c0cc662e121ef77bb81c0cb65ad9224e07032994bf5fad1228e07032994bf5facd22ee07032592bd5eac5236e07032190bc5e2d96caf58f381c0ae290b81c0ac292b81c0ab295381c0a9298381c0a829bb81c0a72a0381c0a72a4381c0a72a7b81c0a72ab381c0a72adb81c0a72afb81c0a82b1b81c0a82b3381c0a92b5381c0a92b6b81c0aa2b8381c0aa2b9b81c0ab2bb381c0ab2bc381c0ab2bdb81c0ac2beb81c0ad2c0381c0ae2c1381c0af2c2381c0b02c3381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨104,112,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26832 :=
  Segment.checked (readColumns 256 0x87381c03d286381c03b285381c039284381c08c460e0e0ae07022d1636381381c08b458d4dfce070229143437cb81c0b55aa25125e2f0c95e8e07032d96b55aa251231576b81c0d66b32d96b55aa25123166b8c05ba2f173b81c02f276b81c02f279381c02e27bb81c02e27db81c02e27fb81c02f281b81c02f283b81c030285381c030286b81c031288b81c03228a381c03328bb81c03428cb81c03628e381c03728fb81c039290b81c03a291b81c03c292b81c03e293b81c040294381c043294b81c045295381c048295b81c04a296381c04d296381c050296381c054295b81c057295381c05b294b81c05e293b81c062292b81c066291381c06a28fb81c06f28e381c07328cb81c07828b381c07d289b81c082288381c087286b81c08c285381c092284381c097282b81c09d280b81c0a327f381c0a927db81c0b027bb81c0b7279bb9dce974b81c0bf4773a9d4e773b81c0c949b481c8e070364e711819bc5466d1119ac386690c1994286630819841865d05196c1065703194c086510219340864702190c0c63f0318e4106310618a420400000000000000019ebf16bae85b8b81702e05c8e0702e09cce0702e49cee0702e89d0e0702f09d2e0702f89d2e0703049d2e0703109d2e07031c9d0e0703309cce0703449c6e0703688000000001d2e2177381c0dc278b81c0d8279b81c0d527a381c0d127b381c0ce27bb81c0cb27c381c0c827c381c0c527cb81c0c327d381c0c027d381c0bd27db81c0bb27db81c0b827db81c0b627db81c0b327db81c0b127d381c0af27d381c0ad27cb81c0ab27c381c0a927c381c0a827bb81c0a627b381c0a527a381c0a3279b81c0a2279381c0a1278381c0a0277381c09e276b81c09e275b81c09d274b81c09c273b81c09b272381c09b271381c09a26fa685b89916c2645a69a166a6858a9b15f26c56e9d179381c0d757280dfae070348a0ce070334a1ce070328a2ae070318a36e070304a40e0702f0a4ae0702d4a54e0702b8a5ee0702a4a66e07029ca6ee070294a76e070294a7ee070290a84e070294a8ce070294a92e070298a98e07029ca9ee0702a0aa2e0702a4aa8e0702acaace0702b0ab2e0702b8ab6e0702c0abae0702c8abce0702d4abee0702e0ac0e0702ecac2e0702f8ac4e070304ac6e070310ac6e07031cac6e070328ac6e070334ac6e070344ac6e070350ac4e070360ac2e070370ac0e01afb906bce81aebb46b6f11acbd86acfc1aa4046a1081a6c38691151a147841d2e472381c0d43783a1d0e070334deaea75381c0c837c3b1d8e07034da6c547e3b9dce070345a2c247fbbddee070341a0c04813c5e2e07033d9ebe4823c9e4e0703399cbc483bcde6e0703359aba4853d5eae0703359ab94863d9ece07033198b7487bddeee07032d96c160ad9624e07032994bf5fad1228e07032592be5f2c922ee07032190bc5e2d96cb058db81c0af28f381c0ad290b81c0ac292b81c0aa295381c0a9298b81c0a929d381c0a82a2381c0a82a6381c0a82a9381c0a82ac381c0a82ae381c0a92b0381c0a92b1b81c0aa2b3b81c0aa2b5381c0aa2b6b81c0ab2b8381c0ab2b9b81c0ab2bab81c0ac2bc381c0ad2bd381c0ad2beb81c0ae2bfb81c0af2c0b81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨104,112,256,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26276 :=
  Segment.checked (readColumns 256 0x87381c03b286381c039285381c08c460dce10e07022d1635382b81c08a450d0e04e070225123237f381c089448c4df2e0702d16888440c11e8e07032994b45a221102f576b81c0d56ab2994b45a21d0e2e66b209042d26e0b45cee0700b09dae0700b09e4e0700b09ece0700b09f6e0700b09fee0700b0a06e0700b4a0ce0700b4a14e0700b8a1ae0700bca20e0700c0a26e0700c4a2ce0700c8a32e0700cca36e0700d4a3ce0700d8a40e0700e0a44e0700e8a48e0700f0a4ce0700f8a4ee070100a50e07010ca50e070118a52e070120a52e07012ca52e070138a50e070148a4ee070154a4ce070164a4ae070174a46e070180a42e070194a3ce0701a4a38e0701b4a32e0701c8a2ee0701dca28e0701eca24e070200a20e070218a1ae07022ca16e070240a10e070258a0ae070270a04e0702889fee0702a09f6e0702bc9f0f2793b1d8e0702d91e8ef77ba9d4e0702f91dcea7539dcee0703211c8e070364a671f19946c66318198c5466112197c4065b0e1964306570b194c2865109193424649081914206410818ec246350a18b43040000000000000000019ebd16bae45b8b71702d85c6e0702dc9cce0702dc9cee0702e49d0e0702ec9d0e0702f49d2e0703009d2e07030c9d2e07031c9d0e0703309cee0703449c6e0703688000000000001d2e0703749d8e0703609dce0703509e0e0703409e2e0703349e4e0703289e6e07031c9e8e0703149eae0703089eae0702fc9eae0702f49ece0702e89ece0702e09ece0702d49ece0702cc9eae0702c49e8e0702bc9e8e0702b49e6e0702b09e4e0702a89e2e0702a09e0e07029c9dee0702989dae0702949d8e0702909d4e0702889d2e0702889cee0702849cae0702809c6e07027c9c09f16f2785b69e16c2785a89e167a785909f160280570a2157a985e4e07035c9fce070348a0ee070334a1ee070328a2ae070318a38e07030ca42e0702fca4ce0702eca56e0702d8a60e0702c4a68e0702b8a72e0702aca78e0702a4a80e0702a4a88e0702a0a8ee0702a0a94e0702a4a9ae0702a4aa0e0702a8aa6e0702acaaae0702b0ab0e0702b8ab4e0702bcab8e0702c4abce0702ccac0e0702d8ac2e0702e4ac4e0702f0ac6e0702fcac8e070308ac8e070314acae070320acae07032cacae07033cacae070348ac8e070358ac8e070364ac6e070374ac4e11b0b946c0ea1af3b86baf31ad3e06b0fd1aac0c6a5091a7c40695171a247c41d2e472381c0d4378ba1d0e070330deaea75381c0c737cbb1d8e070349a4c447ebb9dce070345a2c14803c1e0e070341a0bf481bc5e2e07033d9ebd4833cde6e0703399cbb4843d1e8e0703359ab9485bd5eae07033198b74873ddeee07032d96b6488be1f0e07032994bf5fad1626e07032592be5f2c922ce07032592bd5eac5232e07032190bc5e2d96caf58e381c0ad28fb81c0ac291b81c0aa293b81c0a9296381c0a8299b81c0a729e381c0a72a3381c0a62a7381c0a62aa381c0a72ad381c0a72af381c0a82b1381c0a92b2b81c0a92b4b81c0aa2b6381c0aa2b7b81c0ab2b9381c0ab2bab81c0ac2bc381c0ac2bd381c0ad2beb81c0ad2bfb81c0ae2c0b81c0af2c1b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨96,104,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26944 :=
  Segment.checked (readColumns 256 0x20ce070114a08e0702492443381b81c09148904e00e070241204037f381c08f478f8df6e07023d1e3d37bb81c0b75ba391c3b479b81c0b75ba351a3a476b81c0cc662dd6e8d468e55c6e06c0e09b437173381c037276381c036278381c03627ab81c03627cb81c03627eb81c036280b81c036282381c036284381c037285b81c037287381c038288b81c03928a381c03a28b381c03b28cb81c03d28e381c03e28f381c040290381c041291381c043292b81c045293381c047294381c049295381c04c295b81c04e296b81c051297381c054297381c057297381c05a297381c05d297381c061296b81c065295b81c069294b81c06d293381c071291381c07628f381c07a28cb81c07f28ab81c084288b81c089286b81c08e284b81c093283381c099281b81c09e280381c0a427eb81c0aa27cb81c0b129e4b9ece0702e0e812779381c0bf3a1481dae070324e871973381c0d63a24486890d1a2420687031a13f8682fa1a0bdc680f419fbc467cef19ebb4678ec19d3a8672e919c3a066ce719ab98666e6199394660e5197390658e4195b90652e4193b9464ae519139463ee618e39c632e718b3a0626e9187ba8618eb1843b4608ef17f3c8400001c4e0703789c8e070375b2ca372b81c0db6db55aac9473b81c0c9273b81c0cb273b81c0cd273b81c0d0273381c0d4272381c0d9200000000000000000072b81c0d6274b81c0d0276381c0cc277381c0c8278381c0c5278b81c0c1279381c0be279b81c0bb27a381c0b827a381c0b627a381c0b327a381c0b127a381c0af27a381c0ad279b81c0ab279381c0a9279381c0a8278b81c0a6278381c0a5277381c0a3276b81c0a2275b81c0a1275381c0a0274381c09f273381c09e272381c09d271381c09d26fa705b69c16ba6c5a29b1642685809a15d2685dae070365689a37d381c0d457a70e06e070341549e385b81c0cb53288e22e070318a30e0702ed5ca338eb81c0c0602c160a854281646e0702fd7eaf57a9d4e9e594381c09d296381c09b298b81c09a29ab81c09a29cb81c09a29e381c09a2a0381c09b2a1b81c09c2a3b81c09d2a5381c09e2a6b81c0a02a8381c0a12a9381c0a32aab81c0a42abb81c0a62acb81c0a82adb81c0ab2aeb81c0ad2afb81c0b02b0381c0b32b0b81c0b62b1381c0b92b1381c0bc2b1b81c0bf2b1b81c0c22b2381c0c52b2381c0c82b2381c0cb2b1b81c0cf2b1b81c0d22b1381c0d62b1381c0da2b0b81c0dd2afb886bce61ae3ac6b6f01ac3d86acfc1a9c0c6a10a1a644868f1a19eca9cae070360dd8e974b99cce07033d1e0ec763a1d0e0703291e6e0703189ecf0783add6e07030d1f2f2793b1d8e0703051f6f47a3b5dae0702fd1fae0702f49fee0702f0a02f87c3c1e0e0703399cbb581be9f4f178b81c0cd66ae960afb7dbc9e4e0703359ab9583bcde6e07033198b8484bd1e8e07033198b74853d5eae07032d96b64863d9ece07032d96c0602d561af67b381c0b5387bddeee0702d0e20f87c381c0b3389381c0b228a381c0b228b381c0b128cb81c0b128eb81c0b1292b81c0b129d4361ae0702c4e8d1389b81c0b33a6c5a2ce0702d0ea7198cb81c0b43abc6e36e0702d4eb71d8eb81c0b63afc7e3ee0702d8ec72190b81c0b63b348e46e0702d8ed32492381c0b73b649a4ce0702dcedf2793b81c0b73b94a652e0702dcee92a95381c0b83bbcae56e0702e0ef32c96381c0b93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨104,112,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26912 :=
  Segment.checked (readColumns 256 0x20ce0702512848382b81c09349918e06e0702492444381381c09148908e00e070241204037eb81c090480fcdf4e0702e1708f478f51ece0702dd6e8e470f11e4e07033198b75ba391c3b575b81c0d66b33198b75ba351a3a66b0e45b838173381c038276381c037278b81c03727ab81c03727cb81c03627eb81c036280381c037282381c037283b81c038285381c038286b81c039288381c03a289b81c03b28b381c03c28cb81c03d28db81c03f28eb81c040290381c042291381c044292381c046293381c048294381c04a294b81c04c295b81c04f296381c051296b81c054297381c057297381c05a297381c05e297381c061296b81c065296381c069295381c06d293b81c072291381c07628eb81c07b28cb81c07f28a381c084288381c089286381c08e284b81c094283381c099281381c09f27fb81c0a527e381c0ab27cb81c0b229ecb1eae0702e4e812578b81c0c13a1479d8e07032ce891771b81c0da3a24406890b1a1c18687011a13f0682f81a03d467ef219fbc067cee19e3b0676ea19d3a4672e719c39866ce519ab94666e419938c660e319738c658e2195b88652e2193b88648e319138c63ee418e390632e518b398626e71883a061ae9184ba860aeb180bb45f6f110000071b81c0dd272b81c0dc6cb3cdcce070371b8d76bb351cee0703389cee0703409cee0703489cae0703589c6e07036c80000000000000000001c8e07034c9d0e0703389d6e0703289dae0703189dce0703089e0e0702fc9e2e0702f09e2e0702e49e4e0702d89e4e0702d09e4e0702c89e4e0702c09e2e0702b49e2e0702ac9e0e0702a89e0e0702a09dee0702989dce0702949d8e0702909d6e0702889d4e0702849d0e0702809cce07027c9c8e0702789c4e0702789c09d16ea705b29c16aa6c59c9b162a6c57a9a15c2685e0e070361649b37e381c0d356a70e0ae07033d529e386381c0ca289b81c0c528cb81c0bb5628ce3ee07030180b0582a150a0592381c0bf5fabd5ea753a8d469e694b81c09c297381c09b299381c09a29b381c09929d381c09929f381c0992a1381c09a2a2b81c09b2a4381c09c2a5b81c09e2a7381c09f2a8b81c0a02aa381c0a22ab381c0a42acb81c0a52adb81c0a72aeb81c0a92afb81c0ac2b0381c0af2b0b81c0b22b1b81c0b52b1b81c0b82b2381c0bb2b2b81c0be2b2b81c0c12b3381c0c42b3381c0c72b3381c0ca2b2b81c0ce2b2b81c0d12b2b81c0d52b2381c0d82b1b81c0dc2b13806c0e41afba46baee1adbd06b2fa1abc046a9081a843c699181a2c91cee070358ddae974b99cce0703391e0e0703249e8ef77ba9d4e0703191ece07030c9f2e0703009f6e0702f89fcf67b3bddee0702f5200f87c3c1e0e0702ed202e0702e8a06e0703359ab9382bedf6f279381c0cc662e160efd7ebcde6e07033198b75843f9fcf47a381c0cc662dd614f57ab81c0cb65ad9216f57ab81c0cb65b0180b5586bd9ece07032994bf5fad161cf77bb81c0b4387bddeee0702cce22f87c381c0b2389b81c0b128a381c0b128bb81c0b128d381c0b028f381c0b1294381c0b12a044220e0702c8e95158ab81c0b43a846230e0702d4eab1a8d381c0b53ad4763ae0702d8ebd1f8fb81c0b63b0c8240e0702dcecb2291381c0b73b449248e0702dced72592b81c0b83b749e4ee0702e0ee32894381c0b83b9ca652e0702e4eed2b95b81c0b93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨96,104,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27895 :=
  Segment.checked (readColumns 256 0x20ee070241203f382b81c08f478f4e06e0702391c3c380b81c08d468e8dfee0702351a3937e381c08c460dcdf0e0702d96c8b458d91e6e07032d96b65b22d1635576b81c0d66b32d96b55aa291434671b81c0de6b8ccdb432172b81c032275b81c031278381c03127ab81c03127cb81c03127eb81c031280b81c031282381c031283b81c032285b81c033287381c033288b81c03428a381c03528b381c03728cb81c03828e381c03928f381c03b290b81c03d291b81c03e292b81c040293b81c042294b81c045295b81c047296381c04a297381c04c297b81c04f298381c052298381c055298381c059298381c05c297b81c060297381c064296b81c068295381c06c293b81c071291381c07528eb81c07a28cb81c07f28ab81c084288b81c089287381c08e285381c094283b81c09a282381c0a029ccda00e070298e7f2e7e381c0ad3a14a1f0e0702d0e89227a381c0bc3a3471deeb75b9dcee07031968f1573b81c0d43a3c3c68f0a1a341868d021a2bf8688fb1a1be0686f61a13cc682f219fbc067cee19ebb4678ec19d3ac672ea19c3a466ce819aba0666e7198b9c65ee7197398658e6195398650e7192b9c644e718fba063ae818d3a462eea189ba8620eb186bb0612ed182bbc5fef21000071381c0de6b318dc8e070371b6c5373381c0dd6eb69b4d369b155cee07031c9d0e0703249d0e07032c9d0e0703389cee07034c9c8e0703608000000000000000000001c8e0703449cee0703309d4e0703209d6e0703109dae0703009dce0702f49dce0702e89dee0702e09dee0702d49dee0702cc9dee0702c49dce0702bc9dce0702b49dae0702ac9d8e0702a49d6e0702a09d4e0702989d2e0702949cee07028c9cce0702889c8e0702849c4e0702809c09f16f2785b69d16c2745a89c1672705909b160a6c5769a177b81c0d95aa6cdf8e07034d609c382b81c0ce5527ce1ae070328a28e070314a34e0702fca40e07032190bc5e2d96cb359ac562af792b81c0c2612cd66ac56291654e07030582b158aa552a552a85a5ee070280a68e070278a70e070274a78e070274a80e070274a86e070274a8ee070278a94e07027ca9ae070280aa0e070288aa6e07028caaae070290ab0e070298ab4e0702a0ab8e0702a8abee0702b0ac0e0702bcac4e0702c4ac6e0702d0ac8e0702dcacae0702e8acce0702f4acee070300acee07030cacee070318acee070324acee070334acee070340acee070350acce07035cacce07036cacae01b238c6c4e71b0bb06bef11aebd86b6fb1acc046ad071a9c3469f141a4c81cce07035ce7d307739dcee0703351e6e974b81c0c737b3add6e07030cdf4ed76b81c0bf37ebd5eaee77381c0bc47fbddeeef77b81c0ba4813c5e2e0702e0e08f279381c0b6383bcde6e07032d96b5484bd1e8e07032994b4485bd5eae07032592b2486bd9ece07032592b1487bddeee07032190b0488be1f0e07032190af489be5f2e07031d8eae48abe9f4e07031d8ebb5dab962efb7db81c0c763ae974ad58cbf1f8e0703198cb95cab1638e0702b0a3ee0702aca46e0702a8a52e0702a4a6ee0702a4a8d1389b81c0a93a7c5e2ee0702a8ea91a8d381c0ab3acc7238e0702b4ebb1e8f381c0ae3b048240e0702c0ec92291381c0b13b3c8e46e0702c8ed52592b81c0b23b6c9a4ce0702ccee12894381c0b43b9ca652e0702d0eeb2a95381c0b53bc4b258e0702d8ef52d96b81c0b63becba5ce0702dceff2f97b81c0b83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨96,104,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27411 :=
  Segment.checked (readColumns 256 0x83b81c08f478f4e0ae0702391c3b381b81c08d468e4e02e070231183837fb81c08b458d8df8e07022d163537c381c0b55aa29145f2f8cd5e6e07032d96b55aa251232576b81c0d66b32d96b55aa251231671b81c0de6b20d063046d0c05cae0700bc9d6e0700bc9e0e0700b89e8e0700b89f2e0700b89f8e0700b8a00e0700bca08e0700bca0ee0700c0a14e0700c0a1ae0700c4a20e0700c8a26e0700cca2ce0700d0a30e0700d8a36e0700dca3ae0700e4a3ee0700e8a42e0700f0a46e0700f8a4ae070100a4ee07010ca52e070114a54e070120a56e070128a58e070134a58e070140a58e07014ca56e07015ca54e070168a52e070178a4ee070188a4ae070198a46e0701aca40e0701bca3ae0701d0a32e0701e0a2ce0701f4a26e070208a20e070220a1ae070234a14e07024ca0ee070264a08e07027ca00e0702949fae0702b0a7b2f7cb81c0b33a0c9deaf2793bddeea75381c0bb6a1c81dee070314e8b1973b81c0d43a2c4868b0d1a2c24689051a2408686ff1a13f0682f91a03dc67ef519f3cc67af219e3c0676ef19d3b8672ed19bbb066ceb19a3ac666ea198ba865ee91973a4658e91953a4650e8192ba4646e91903a463aea18d3a8630ea18abac622ec1873b0616ed183bbc604f117d3dc401a2c6171381c0de6bb10dc8e070375b6d96cb49a4c3573381c0dd6eb65b2d2693115cee0703149d0e0703209d0e0703289d0e0703389cee0703489c8e0703608000000000000000000000001c0ce172381c0c8273381c0c4273b81c0c1273b81c0be274381c0bb274381c0b9274381c0b6274381c0b4274381c0b2274381c0b0273b81c0ae273381c0ad272b81c0ab272381c0aa271b81c0a827029c5c0a616f2945b8a416d28c5aea2169a8859ea1164a84584a115da8056aa1177b81c0d95728cdf8e07034ca0ce070338a1ce070328a2ae070318a36e070304a42e0702f0a4ce0702c8a56e0702a8a60e070298a6ae07028ca72e070284a7ae070280a82e070280a8ae070280a90e070284a96e070288a9ce070288aa2e07028caa8e070294aaee070298ab2e0702a0ab8e0702a4abce0702acac0e0702b4ac4e0702c0ac6e0702ccacae0702d8acce0702e0acee0702ecad0e0702f8ad0e070304ad2e070310ad2e070320ad2e07032cad2e070338ad2e070348ad0e070354ad0e070364acee070374acce11b2b946c8e91b1bb86c2f31afbe06bafd1ad40c6b1091aa43c6a3161a5489cee371b81c0d649f4d1dee773b81c0cc479ba5d2e070318deeeb75b81c0c237dbb5dae0702f8dfcef77b81c0bb3803c1e0e0702e4e06f178b81c0b73833cde6e0702d4e10f47a381c0ca652cd214f57ab81c0c964ac9218f67b381c0c964ac521ef77bb81c0c8642c1222f87c381c0c8642bd226f97cb81c0c763ab922afa7d381c0c763ab522efb7db81c0c6632b1232fc7e381c0c6632e572ab58dbf5fae0703198cb95caad63ce0702a8a42e0702a4a4ae0702a0a56e0702a0a74e07029ca93148a381c0a73a8c6230e0702a0eaf1b8db81c0aa3adc763ae0702acebf1f8fb81c0ad3b1c8642e0702b8ecd2391b81c0b03b4c9248e0702c4edb2693381c0b23b84a250e0702ccee52994b81c0b33bacaa54e0702d0ef12c96381c0b53bd4b65ae0702d4efb2e97381c0b63bfcbe5ee0702dcf033098381c0b83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨104,112,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 27861 :=
  Segment.checked (readColumns 256 0x20ee0702452242383381c09048100e08e07023d1e3e381b81c08f478f4e00e0702391c3b37f381c08d468e4df6e0702d96c8c460e11eee0702d96c8c460dd1e4e07032d96b65b22d1636576381c0d66b32d96b65b22d163566b0d05b833173381c032275b81c032278381c03227ab81c03227cb81c03127eb81c032280381c032282381c032283b81c033285381c033286b81c034288381c035289b81c03628b381c03728cb81c03928db81c03a28f381c03c290381c03d291381c03f292381c041293381c043294381c045295381c048296381c04a296b81c04d297381c050297b81c053297b81c056297b81c059297b81c05d297b81c061297381c064296b81c068295381c06d293b81c071291381c07628eb81c07a28c381c07f28a381c084288b81c08a286b81c08f285381c095283381c09a281b81c0a029e4cdfee07029ce812c7db81c0ae3a1499eee0702d4e892079b81c0be3a3469dcea7539dcee07032168f1372381c0d93a3c3468f091a341068b001a2bf0688f91a1bdc684f41a0bc8680f019fbb867ced19ebb0678ea19d3a4672e819bb9c66ce719a398666e6198b9465ee5196b94656e519539464ee5192b94644e518fb98638e618d39c62ee718a3a0620e9186ba8614eb1833b0602ee17dbc440001c6e070375a8cc372b81c0db6db55aaca473381c0db6db55aaca473b81c0cb273b81c0cd273b81c0d0273381c0d4271b81c0db2000000000000000000000071381c0ce273381c0c9274381c0c5275381c0c1275b81c0be275b81c0bb276381c0b8276381c0b6276381c0b3276381c0b1276381c0af275b81c0ad275b81c0ab275381c0a9274b81c0a8274381c0a6273b81c0a5272b81c0a4272381c0a2271381c0a12702805bc9f16e2785b29d16b2745a29c16627058a9b15f26c5709b179381c0d75926cdfce0703495a9c383b81c0cd54a78e1ee070324a2ce070310a38e0702f8a44e0702bca4ee07030984b359ab158a854291a58e07030582b158aa552a552a85a62e07027ca6ae070274a72e070274a7ae070270a82e070270a8ae070274a90e070278a96e07027ca9ee070280aa4e070284aa8e070288aaee070290ab4e070294ab8e07029cabce0702a4ac0e0702acac4e0702b8ac8e0702c0acae0702ccacce0702d8acee0702e4ad0e0702f0ad0e0702fcad2e070308ad2e070314ad2e070320ad2e070330ad2e07033cad2e070348ad0e070358ad0e070368acee070378acce21b2b986c8ea1b13bc6c0f41af3e86b8ff1ad4146af0b1a9c4c69d1d74381c0d43a3ca9dee773b81c0cb479bb9dce974b81c0c647bbc5e2eb75b81c0c247d3cde6ed76b81c0be47ebd5eaee77381c0bc47fbddeeef77b81c0b94813e5f2f178b81c0b74823edf6f279381c0b64833f1f8f379b81c0b4484bf9fcf47a381c0ca652cd616f57ab81c0c964ac921af67b381c0c964ac521ef77bb81c0c8642c1222f87c381c0c8642bd226f97cb81c0c763ab9228fa7d381c0c763ab522cfb7db81c0c763ae974ad58c3f1f8e0703198cb95cab1634fd7eb81c0ab38e381c0aa28fb81c0aa292381c0a9296381c0a92a144622e0702a4e9b168b381c0a93a946632e0702aceaf1b8db81c0ad3adc763ae0702b8ebf1f8fb81c0b03b148642e0702c4ecd2391b81c0b23b4c9248e0702cced92693381c0b33b7c9e4ee0702d0ee52994b81c0b53ba4aa54e0702d4eef2b95b81c0b63bccb258e0702dcef72d96b81c0b83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨104,112,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 27369 :=
  Segment.checked (readColumns 256 0x83b81c09048100e0ce07023d1e3e382381c08e470f0e04e0702351a3a380381c08d468e4dfce0702d96c8c460dd1f6e0702d96c8b458d91eee0702d56a8a450d11e4e07032d96b55aa291433576381c0d66b32d96b55aa25123266aa0d063126d8c45cce0700c09d6e0700c09e0e0700bc9e8e0700bc9f0e0700bc9f8e0700bca00e0700bca06e0700c0a0ee0700c0a14e0700c4a1ae0700c8a20e0700cca24e0700d0a2ae0700d4a30e0700d8a34e0700e0a38e0700e4a3ee0700eca42e0700f4a46e0700fca4ae070104a4ce07010ca50e070118a52e070120a54e07012ca56e070138a58e070144a58e070150a56e07015ca54e07016ca52e07017ca4ee07018ca4ae07019ca44e0701aca3ee0701c0a38e0701d0a32e0701e4a2ce0701f8a26e07020ca20e070220a1ae070238a14e07024ca0ce070264a06e07027ca00e0702989f8e0702b4a7d2d7c381c0b43a0c95e8ef77ba9d4e0702f56871e773a9d4e773b81c0c75a245dc8e070364e8b101a2c30689081a2410687001a13f4684fa1a0be0680f619fbd067cf219ebc0678ef19dbb8672ed19c3b066eeb19aba8668e91993a0662e8197b9c65ae7195b9c654e719439c64ae719139c640e718eba0634e818bba0628e9188ba461cea185bac610ec1823b45fef01000071b81c0dd6b324dcae070375bada6d351a8c8573b81c0db6db55aac9473b81c0ca274381c0cd273b81c0d0273381c0d4271b81c0da20000000000000000000000006c3505becb171381c0c6271b81c0c3272381c0bf272b81c0bc272b81c0ba273381c0b7273381c0b5273381c0b2272b81c0b0272b81c0af272381c0ad271b81c0ab271381c0aa2702a05bea716f2985b8a516d2905aea316aa885a2a216628458ca115fa84572a11592885e4e07035c9fce070344a10e070334a20e070324a2ee070314a3ae070304a46e0702eca50e0702c8a5ae0702a8a64e070294a6ce070288a76e070284a7ee070280a84e07027ca8ce070280a94e070280a9ae070284aa0e070288aa6e07028caace070290ab2e070294ab6e07029cabae0702a0ac0e0702a8ac4e0702b0ac8e0702bcacae0702c8acce0702d4ad0e0702dcad2e0702e8ad2e0702f4ad4e070300ad4e07030cad6e070318ad6e070328ad6e070334ad6e070340ad6e070350ad4e07035cad2e07036cad2e01b438c6cee81b2bb06c8f11b13d86c0fb1af4046b7071ac4346ab141a7c7dd2e472381c0d44a44b1dee773b81c0cb47a3a9d4e070314df0ec76381c0c137dbd1e8ed76b81c0bd47f3d9ecef77b81c0bb4803e1f0f078381c0b8481be9f4f178b81c0b64833f1f8f379b81c0b44843d1e8e0702cce14f57ab81c0c964ac5218f67b381c0c8642c121cf77bb81c0c8642bd220f87c381c0c763ab9224f97cb81c0c763ab5228fa7d381c0c6632b122cfb7db81c0c6632b1230fc7e381c0c6632e572ab58d3f5fae0703158ab85c2a9638fe7f381c0aa38f381c0a9290b81c0a8293381c0a8297b81c0a72a2c4a24e07029ce9f178bb81c0a83aac6a34e0702a4eb31c8e381c0ab3aec7a3ce0702b4ec32090381c0ae3b2c8a44e0702c0ed12492381c0b13b5c964ae0702c8edd2793b81c0b33b8ca250e0702d0ee92a95381c0b43bbcae56e0702d4ef32c96381c0b63be4ba5ce0702dcefd2f97b81c0b83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨96,104,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 27461 :=
  Segment.checked (readColumns 256 0x7f381c0964b130dfae0702552a4a37e381c0ba5d251284847db81c0ba5d24d264647cb81c0b95ca49244447bb81c0b95ca45224247a381c0b95ca452241478381c0cc662e17090481015d6e070359accc662e1708f478f99c4e06b229143d36c8f05c8e0700f09d4e0700ec9dce0700e89e4e0700e89ece0700e89f4e0700e89fae0700e8a00e0700e8a08e0700e8a0ee0700eca14e0700eca18e0700f0a1ee0700f4a24e0700f8a28e0700fca2ee070100a32e070108a38e07010ca3ce070114a40e07011ca44e070124a48e07012ca4ce070134a50e07013ca52e070148a54e070154a56e070160a58e07016ca5ae070178a5ae070184a5ae070194a5ce0701a0a5ce0701b0a60e0701c0a64e0701d0a691f8fc2a14e0701e1267289447a3d0984b81c07d58db81c08228ab81c087288b81c08c29ccda18e070244e7f3284381c0963a14be0ae070270e892d80b81c0a23a3ca9fce0702a0e91267d381c0af3a5489ece0702d8e971e79381c0be3a6461dae070320e9b1273381c0d63a743069d061a6c0069afa1a6bd4698f01a5bb4696ea1a539c692e41a438868ee01a3381c0de2a2b81c0dd2a2381c0db2a1b81c0da2a1381c0d82a0381c0d729fb81c0d629eb81c0d529e381c0d429d381c0d429c381c0d329bb81c0d329ab81c0d2299b81c0d2298381c0d2297381c0d2295b81c0d2294b81c0d2293381c0d3291b81c0d3290381c0d428eb81c0d428d381c0d528bb81c0d628a381c0d7288b81c0d8287381c0d9285381c0da283b81c0dc281b81c0de27fb81c0de27d3b5dae67338dc6e0703715e6e974b91c8e07036d1cce0703689cce0703649cee0703649cee070375badb373381c0da272381c0dc2000000000000000000000000000006db2c5bec5171381c0c0271b81c0bd272381c0ba272381c0b7272b81c0b4272b81c0b2272381c0b0272381c0ae271b81c0ac271381c0ab2702a45c0a816f2985b8a516d2905aca316928c598a2161a88578a115aa845dae0703655aa337cb81c0d4281381c0d0285381c0cc288b81c0c628c381c0c160ac562a148f381c0bf5fab95ca653275646e0702f57aac5628d469a594b81c0bc5e2a954a150a6165ce07025ca64e070258a6ce070258a74e070258a7ce070258a84e07025ca8ae070260a92e070264a98e070268a9ee07026caa4e070270aaae070278aaee07027cab4e070284ab8e07028cabce070294ac0e0702a0ac4e0702a8ac6e0702b4acae0702c0acce0702c8acee0702d4ad0e0702e0ad0e0702ecad2e0702f8ad2e070304ad2e070314ad2e070320ad2e07032cad2e07033cad2e070348ad0e070358acee070364acee070374acae11b23986c6eb1b0bc46bef71aebf86b7051ac4306ab1672b81c0d83a8481d8e070338e932a78381c0c8379b81c0c327b381c0c027cb81c0bd27db81c0ba27f381c0b8280381c0b6281381c0b4282381c0b3282b81c0b2283b81c0b1284381c0b1285381c0b0285b81c0b0285b81c0b0286381c0c8642c0e1ae07032592b1386b81c0c964ac4e1ce07032592b1387c0e06f77bb81c0c964af57ab1687c0e06f77bb81c0c964af57ab16883e1f0e0702c4e22f87c381c0b13893e5f2e0702c4e24f97cb81c0b2389b81c0b328a381c0b42a2cca2ce0702d8e9d228e381c0b73aa46a34e0702e4eb11c8e381c0bb3aec7a3ce0702f0ec12090381c0bd3b248a44e0702f8ecf2391b81c0bf3b54964ae0702fcedb2693381c0c03b7c9e4ee070304ee52994b81c0c13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨104,112,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 27328 :=
  Segment.checked (readColumns 256 0x7f381c0984c140dfae07025d2e4d37e381c0bb5da592c4b47db81c0bb5da552a4947d381c0ba5d251284747c381c0ba5d24d264547b381c0b95ca492444479b81c0cd66ae57291489095dee0703359ab95ca452241575381c0d969a25123f46a225123e26d8f45cae0700f49d4e0700f09dce0700ec9e4e0700ec9ece0700ec9f2e0700ec9fae0700eca00e0700eca06e0700eca0ce0700f0a12e0700f0a18e0700f4a1ee0700f8a22e0700fca28e070100a2ce070104a30e07010ca36e070110a3ae070118a3ee070120a42e070128a46e070130a4ae070138a4ee070140a50e07014ca52e070158a54e070160a56e070170a56e07017ca58e070188a58e070194a58e0701a4a5ae0701b4a5ae0701c0a60e0701d0a671e8f42612e0701e52652b95ca2512692381c07d58d381c08228ab81c087288381c08c29d4d618e070248e7f3184381c0973a14be08e070274e892c80381c0a33a34a5fae0702a4e91257cb81c0b03a4c85eae0702e0e971c78b81c0c03a645dd8e070328e9b1071b81c0da3a6c2869b041a6bf8698f81a63cc696ef1a5bac694e81a4b98692e31a438468ee01a3381c0dd2a2b81c0dc2a2381c0da2a1381c0d92a0b81c0d72a0381c0d629f381c0d529eb81c0d429db81c0d329d381c0d229c381c0d229b381c0d129a381c0d1299381c0d0298381c0d0296b81c0d0295b81c0d1294381c0d1292b81c0d1291b81c0d1290381c0d228eb81c0d328d381c0d328bb81c0d428a381c0d5288b81c0d6287381c0d7285381c0d8283b81c0da281b81c0dc27fb81c0de27db81c0dd27b3add6e572b89c4e07036d5dae67338dc6e0703691cce0703689cce0703689cce0703689cae07036c9c6e0703748000000000000000000000000000001b0ca16e3105bebf1702f05c0b9171381c0b6271381c0b4271381c0b12702bc5c0ad1702b05beaa16eaa45b8a716d2985aea516a29459ea416428c57ea315c28c562a3178381c0d827db81c0d3282381c0cf286381c0cb289b81c0c628cb81c0bd28fb81c0bf5fabd5ea753a7964ae0702f97cad56a91489b595381c099297b81c097299b81c09629c381c09529e381c0952a0381c0952a1b81c0962a3b81c0972a5381c0982a6b81c0992a8381c09a2a9b81c09c2ab381c09d2acb81c09f2adb81c0a02af381c0a22b0381c0a42b1381c0a72b1b81c0a92b2b81c0ac2b3381c0af2b3b81c0b22b4381c0b52b4b81c0b72b5381c0ba2b5381c0bd2b5b81c0c12b5b81c0c42b5b81c0c72b5b81c0ca2b5b81c0ce2b5b81c0d12b5381c0d52b4b81c0d92b4b81c0dc2b43806cce51b2ba86c8f01b13d86c0fd1af4106b70c1ac455cee070354ea71e76381c0cd3a749de0e07031ce8b337a381c0c237bb81c0bf27d381c0bc27e381c0b927f381c0b7280381c0b5281381c0b3282381c0b2283381c0b1283b81c0b0284b81c0b0285381c0af285b81c0af286381c0af286b81c0af286b81c0c8642c0e1ce07032190b0387381c0c8642c0e1f0984c0e06f77bb81c0c964ac5a1ee0702c4a1ee0702c4a2104823e1f0e0702c5220f87c381c0b1388be1f0e0702c8e22f87c381c0b3388b81c0b4289381c0b62a4cc226e0702dcea3258ab81c0b93ab46e36e0702eceb71d8eb81c0bc3af47e3ee0702f4ec52190b81c0be3b2c8a44e0702fced12492381c0c03b5c964ae070304edd2793b81c0c13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨96,104,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27219 :=
  Segment.checked (readColumns 256 0x1eee0702f57a9a4d1511ece0702f57a994c9491eae0703399cbc5e261305057a381c0ce672f178974b9355e6e0703399cbb5da592c4c579381c0ce672ed76954a9295e0e0703359aba5d2512848576b81c0d467a2d1646474b81c0d968914dc4e0699109b043171381c042273b81c041275b81c040277b81c03f279381c03f27b381c03f27cb81c03f27e381c03f27f381c03f280b81c03f282381c040283b81c040284b81c041286381c042287381c043288381c044289b81c04528ab81c04628bb81c04828cb81c04a28db81c04b28eb81c04d28fb81c04f290b81c052291b81c054292381c057292b81c05a292b81c05d293381c060293381c063293381c066293381c06a293381c06e292b81c071292381c075291381c07928f381c07d28d381c08228b381c08629f4ba24e07022ce872c87381c0903a3ca614e070254e932883381c09b3a5c9a04e070284e9b247f381c0a73a7485f6e0702b8ea11d7bb81c0b53a8c65e4e0702f4ea51476b81c0c73a9c3dcce070354ea7081a9c086a6fc1a9bd46a6ef1a9bac6a4e71a93906a2e01a8b81c0de2a8381c0db2a7b81c0d92a7381c0d72a6b81c0d52a6381c0d32a5b81c0d12a5381c0d02a4b81c0ce2a3b81c0cd2a3381c0cb2a2b81c0ca2a1b81c0c92a0b81c0c82a0381c0c729f381c0c629e381c0c529d381c0c529bb81c0c429ab81c0c4299381c0c4297b81c0c4296b81c0c4295381c0c4293b81c0c5292381c0c5290b81c0c628f381c0c628db81c0c728bb81c0c828a381c0c9288b81c0cb286b81c0cd284b81c0d1282b81c0d4280b81c0d727eb81c0d927c381c0d827a381c0d8277b81c0d9275381c0da273381c0dc20000000000000000000000000000000000000000065b1059cbf1672ec59ab9165ae0590b7160ae040001dae0703649f0e070350a02e070340a12e070334a20e070320a2ce070308a38e07031d8eae391381c0c160ac964aa552994ca2693b81c09e296381c09b298b81c09829b381c09729d381c09629f381c0962a1381c0962a3381c0962a5381c0972a6b81c0972a8381c0982a9b81c09a2ab381c09b2acb81c09c2ae381c09e2af381c0a02b0381c0a22b1381c0a42b2381c0a62b3381c0a92b3b81c0ab2b4b81c0ae2b5381c0b12b5b81c0b42b6381c0b62b6b81c0b92b6b81c0bc2b7381c0c02b7381c0c32b7381c0c62b7381c0c92b7381c0cd2b7381c0d02b6b81c0d42b6b81c0d82b6381c0db2b5b806d4e41b4ba86d0f01b33dc6cafe1b1c146c10e72b81c0d73aec59d8e070334eb51d78381c0c63ab491e8e070300ea32b7bb81c0bc3a54d1f4e0702e0dfae0702d49fee0702c8a04e0702bca08e0702b4a0ce0702aca0ee0702a4a12e0702a0a14e07029ca18e070298a1ae070294a1ae070294a1ce070294a1ce070294a1ee070298a1ee07029ca1ee0702a0a1ee0702a4a1ee0702a8a1ee0702b0a1ee07031d8ead387381c0c8642bce1ae07032592b1386381c0b3285b81c0b4285381c0b6284b81c0b7284381c0b92a64ca0ee0702ecea72a83381c0bd3ac48e0ae0702fceb91d82b81c0c13b046208e07030cec71282381c0c53b343208e070318ed3249244e270281381c0c85) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨104,112,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 26982 :=
  Segment.checked (readColumns 256 0x1f0e070309645937bb81c0c35b158dece0703117688441511eae0703157ea452221105157a381c0c8612994c894493d5e4e0703298ab65b29d4e89449359e2e07033990c160ae572a954a29144b777b81c0d2652291449476381c0d666120dd0e07036d9e8b459191a24516c9105c4e07010c9cee0701089d6e0701049dce0701049e4e0701009eae0701009f0e0701009f6e0701009fce070100a00e070100a06e070104a0ce070104a10e070108a16e07010ca1ae070110a1ee070114a24e070118a28e07011ca2ce070124a30e070128a34e070130a38e070138a3ce070140a40e070148a42e070154a44e070160a46e07016ca48e070178a48e070184a48e070190a48e07019ca48e0701aca46e0701bca44e0701c8a42e0701d8a3ee0701e8a38e0701f8a30e07020ca28e07021ca713588381c08c3a04ba18e070244e8b2b84381c0963a44a20ae070270e972680b81c0a23a648dfae0702a0e9d207d381c0af3a7c75ece0702dcea11878b81c0bf3a8c4dd8e070324ea50d71b81c0da3a941c6a7011a93e86a4f41a93b86a4ea1a8b986a2e31a83806a0e070374a9ee07036ca9ce070360a9ae070358a9ae070350a98e070348a94e070340a92e07033ca90e070334a8ee070330a8ae070328a88e070324a84e070320a82e07031ca7ee070318a7ae070314a76e070310a72e07030ca6ce07030ca68e07030ca62e07030ca5ee07030ca58e07030ca52e07030ca4ce07030ca46e070310a40e070310a3ae070314a34e070318a2ee07031ca28e070320a20e070324a1ae070328a12e070338a0ae070348a02e0703589fae0703609f0e0703649e8e0703649dee0703649d4e07036c9c8e07037480000000000000000000000000000000000000000000000000001dee0703609f4e07034ca06e070340a16e070330a22e070320a30e070308a3ce0702dca46e070294a50e07027ca5ae07026ca64e070264a6ee07025ca76e070258a7ee070258a86e070258a8ee070258a96e07025ca9ee07025caa4e070260aaae070264ab0e07026cab4e070270abae070274abee07027cac4e070284ac8e07028cacce070298acee0702a0ad2e0702acad4e0702b4ad6e0702c0ad8e0702ccadae0702d8adce0702e4adee0702f0adee0702fcae0e070308ae0e070314ae0e070324ae0e070330ae0e070340adee07034cadee07035cadce07036cadae01b63906d6e91b53bc6d2f71b3bf86cb061b1c39cee070354ec11576b81c0cb3aec71e2e070314eb3227ab81c0bf3aaca5f0e0702ecea1307db81c0b73a34edfae0702d0e00e0702c4a04e0702b8a08e0702b0a0ce0702a8a10e0702a0a14e07029ca16e070294a18e070290a1ae070290a1ce07028ca1ce07028ca1ee070290a1ee070290a1ee070294a1ee070298a20e07029ca1ee0702a4a1ee0702a8a1ee0702b0a1ce07031d8eae386b81c0c8642c0e18e07032592be5f2c9216e0702d0a14e0702d8a12e0702dca10e0702e4a893c83b81c0bb3a7cc20ae0702f4eab2882381c0bf3ad48a06e070304ebd1d81381c0c33b0c6202e070314ec91380381c0c73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨96,104,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 26513 :=
  Segment.checked (readColumns 256 0x7f381c09349918dfae0702e57292491111f8e0702e57291489091f6e0702e17090481011f2e0702e17090480fd1eee0702e1708f478f51e8e07033198b75ba391c3c578381c0cc662dd6e8d468e95d6e07035da8d269341a0cb65b0582ae5721d0e39971b81a886430e0db237172381c036274b81c036277381c035279381c03527b381c03527cb81c03527eb81c035280381c035281b81c035283381c036284381c036285b81c037287381c038288381c039289b81c03a28ab81c03c28bb81c03d28cb81c03f28db81c04128eb81c04228fb81c045290381c047291381c049291b81c04b292381c04e292b81c051292b81c054292b81c057292b81c05a292381c05e291b81c061291381c065290b81c06928fb81c06c28eb81c07128d381c07528bb81c07a28a381c07f288b81c084287381c089285b81c08f284381c094282b81c09a281381c0a027f381c0a729ecd5f6e0702b4e872d7bb81c0b53a3499e6e0702f4e912077381c0c73a5465cce070354e97121a5c30697071a5c04694fc1a53dc692f41a4bc0690ed1a43ac68ee81a339868ae41a2388686e01a1380682e070378a80e070370a7ee07036ca7ae070368a78e070364a74e070360a72e070360a6ee07035ca6ae070358a68e070358a62e070358a5ee070354a58e070354a54e070354a4ee070358a4ae070358a44e070358a3ee07035ca38e07035ca32e070360a2ce070360a26e070364a20e070368a1ae07036ca12e070370a0ce070378a04e0703789faee7739dcee371b81c0dc57bbadd6e572b81c0da473b95cae371b81c0d9473b81c0d9273b81c0d9273b81c0d9273381c0dd6eb64dc8e070379bcdb3000000000000000000000000000000000000673245a4c216a2f85a8bc16a2e45a8b7169ad45a4b4167acc598b31642cc57eb61000077381c0d927d381c0d4282381c0d0286381c0cc289b81c0c828cb81c0c3290381c0be292b81c0b0295b81c0a6298381c0a129a381c09e29cb81c09d29eb81c09c2a0b81c09b2a2b81c09c2a4381c09c2a5b81c09d2a7b81c09e2a9381c09f2aab81c0a02ac381c0a12ad381c0a22aeb81c0a42afb81c0a62b0b81c0a82b1b81c0aa2b2b81c0ad2b3381c0b02b4381c0b22b4b81c0b52b5381c0b82b5b81c0bb2b5b81c0be2b6381c0c12b6381c0c42b6381c0c72b6b81c0cb2b6381c0ce2b6381c0d12b6381c0d52b5b81c0d92b5381c0dd2b4b846d0e51b3ba86ccef1b23d46c4fb1b04086bb091adc406af1a73381c0d73a8c91d8e070334e933078b81c0c737a381c0c227c3d5eaf2793b1d8e0702f95f4e0702ec9fae0702e09fee0702d8a04e0702d0a08e0702c8a0ce0702c0a0ee0702bca12e0702b8a16e0702b4a18e0702b4a1ae0702b0a1ce0702b0a1ee07031d8ead388381c0c763ab4e2304823e1f0e07031d8ead588b81c0c763ab4e250582be5f2e07031d8ead589be5f2e07031d8ebb5dab9628fa7d381c0ae38a3e9f4e0702b8e2afa7d381c0ae38b3edf6e0702bce2ee0702c0a30e0702c4a99328d381c0b33aa4de6f2894486431a8d381c0b46acc7238e0702d8ebd1f8fb81c0b83b148642e0702e8ecd2391b81c0bb3b4c9248e0702f0ed92693381c0bd3b7c9e4ee0702f8ee52994b81c0bf3bacaa54e070300eef2b95b81c0c13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨104,112,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 26367 :=
  Segment.checked (readColumns 256 0x7fb81c0bb5da552a4a47f381c0ba5d251284847eb81c0ba5d24d264647db81c0b95ca49244347d381c0b95ca45224247c381c0b85c241204047b381c0cc662e1708f478f95e6e07033198b85c23d1e3d577b81c0d66b33198b75ba391c3b675381c0d968a190c3a4698e45b438172381c037274b81c037276b81c036278b81c03627ab81c03627cb81c03527e381c03627fb81c036281381c036282b81c037284381c037285381c038286b81c039287b81c03a289381c03b28a381c03d28b381c03e28c381c04028d381c04128e381c04328f381c04528fb81c047290b81c04a291381c04c291b81c04f292381c052292381c055292381c058292381c05b291b81c05e291381c062290b81c066290381c06928f381c06d28e381c07128cb81c07628b381c07b289b81c07f288381c085286b81c08a285381c08f283b81c095282381c09b280b81c0a127f381c0a829f4d1f4e0702bce872c7b381c0b63a3495e4e0702fce911e76b81c0c93a4c5dc8e070368e95111a542c695051a5400692fb1a4bd8692f21a43bc690ec1a3ba868ce71a2b9468ae31a2384686e01a1381c0de2a0b81c0dd29fb81c0db29f381c0da29eb81c0d929db81c0d829d381c0d729c381c0d629b381c0d629ab81c0d5299b81c0d5298b81c0d4297381c0d4296381c0d4294b81c0d4293b81c0d4292381c0d4290b81c0d528fb81c0d528e381c0d528cb81c0d628b381c0d7289b81c0d7288381c0d8286381c0d9284b81c0da283381c0dc281381c0de27eb81c0dc27c3b1d8e67338dc6e07036d5e4e974b91c8e0703691d0e472381c0d9373b81c0d9273b95cae371b81c0da473391c6e070375b8da471b81c0dd20000000000000000000000000000000000000065b1859cc0167af459ebb1672e459ab81652dc58cb7100000078b81c0d827e381c0d3282b81c0cf286b81c0cb28a381c0c728db81c0c3290b81c0be293b81c0b4296381c0a7298b81c0a229b381c09e29d381c09d29f381c09c2a1381c09b2a3381c09b2a5381c09c2a6b81c09c2a8381c09d2a9b81c09e2ab381c09f2acb81c0a02ae381c0a22af381c0a32b0b81c0a52b1b81c0a72b2b81c0aa2b3b81c0ac2b4381c0af2b4b81c0b22b5381c0b42b5b81c0b72b6381c0ba2b6b81c0bd2b7381c0c02b7381c0c32b7381c0c62b7381c0ca2b7381c0cd2b7381c0d12b7381c0d42b6b81c0d82b6381c0dc2b63806d6e41b4ba46d0ee1b33d06cafa1b1c046c1081af43c6b51973b81c0d43aac89dae070330e9f2c78b81c0c637ab81c0c127c381c0bd27db81c0ba27f381c0b7280381c0b5281381c0b3282381c0b1283381c0b0284381c0ae285381c0ad285b81c0ad286b81c0ac287381c0ac287b81c0ac28842a1504823e1f0e0702b1620e0703198cac388b81c0c6632b0e22e07031d8ead3894160af97cb81c0c763ab5624e07031d8eba5d2b522706833e5f2e07031d8eba5d2b5a28fa7d381c0ae38a3e9f4e0702b8e28fa7d381c0af38a3e9f4e0702c0e2ae0702c4a2ae0702ccaa1318b381c0b43abc9e30e0702d8eb91e8f381c0b83b0482410080381c0ba4b248a44e0702eced12492381c0bd3b5c964b0281381c0be4b749e4f0381b81c0bf4b8ca2510482381c0c04b9ca6530482381c0c14) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨96,104,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 26944 :=
  Segment.checked (readColumns 256 0x1f0e0702f178974b9391eee0703399cbb5da592c4c57b381c0ce672ed76954a9295eae0703359aba5d2512848579b81c0cd66ae97493499195e4e0703359ac361ae57292491119e0e07034196c361ae974a954a1d0e42776b81c0d566104dd2e0703699e87438fd1c4e0688f89ae3d1700f05cce0700ec9d6e0700ec9dce0700e89e4e0700e89eae0700e49f0e0700e49f6e0700e49fce0700e8a00e0700e8a06e0700e8a0ae0700eca10e0700f0a14e0700f4a18e0700f8a1ce0700fca20e070100a24e070108a28e07010ca2ce070114a30e07011ca34e070124a36e07012ca3ae070134a3ce070140a3ee07014ca3ee070158a3ee070164a3ee070170a3ee07017ca3ce07018ca3ce07019ca3ae0701a8a36e0701b8a34e0701c8a30e0701d8a2ce0701eca26e0701fca22e070210a1ce070224a16e070238a10e07024ca0ae070264a853481381c09f3a34bdfee070294e932a7db81c0ac3a5c95eee0702d0e9b2079b81c0bc3a7c6ddce070318ea11473381c0d53a8c386a3081a8c086a2fc1a8bd86a2f11a8bb46a0ea1a839869ee31a7b8469ce070378a9ce070370a9ae070368a98e070360a96e070358a94e070350a92e07034ca8ee070344a8ce070340a8ae070338a86e070334a84e070330a80e07032ca7ce070328a7ae070324a74e070324a70e070320a6ce070320a66e07031ca62e07031ca5ce07031ca56e07031ca50e07031ca4ae070320a46e070320a3ee070324a38e070328a32e070328a2ce07032ca24e070330a1ee070338a16e070348a0ee070354a06e0703609fee0703609f4e0703609eae0703609e0e0703649d6e0703689cce07037080000000000000000000000000000000000000000000000000001dae0703649f2e070350a06e070340a14e070334a24e070324a30e070314a3ce070304a48e0702eca52e0702bca5ee070298a66e070284a70e070278a7ae070270a82e07026ca8ae070268a92e070268a9ae07026caa0e07026caa6e070270aace070274ab2e070278ab8e07027cabce070284ac2e070288ac6e070290acae07029cacee0702a4ad2e0702acad4e0702b8ad8e0702c4adae0702ccadce0702d8adee0702e4ae0e0702f0ae0e0702fcae2e070308ae2e070314ae2e070324ae2e070330ae2e070340ae2e07034cae0e07035cae0e07036cadee01b738c6dae81b63b46d4f41b4bec6cf021b2c246c51273381c0d73afc69d8e070330eb92278b81c0c53abca5eae0702fcea3327c381c0bb3a2509f6e0702dcdfce0702cca02e0702c0a06e0702b4a0ae0702aca0ee0702a4a12e07029ca16e070294a1ae070290a1ce07028ca1ee070288a20e070288a22e070288a22e070288a22e070288a24e07028ca24e070290a24e070294a24e070298a24e0702a0a24e0703158aa9388b81c0c6632ace20e07031d8eae387b81c0b0287381c0b1286b81c0b3286381c0b52a5cf616e0702d8ea93285381c0b83ad4ae12f47a381c0ba4af49610e0702f4ec51f83b81c0bf3b346a0ce070304ed31582b81c0c33b64420ae070314edf0a82b81c0c63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨104,112,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26828 :=
  Segment.checked (readColumns 256 0x1f4e0703015e5337c381c0c259940deee0703116e83419391eae070319769f4fa0d064b57a381c0c95f124de6e07033184bb5dacd66a4522150a47778b81c0cf62114ddee07034d8e44376381c0d765108dd0e0703699a413680fc5b03e1700f45cce0700f09d4e0700f09dce0700ec9e2e0700ec9e8e0700e89eee0700e89f4e0700e89fae0700ec9fee0700eca04e0700eca08e0700f0a0ee0700f4a12e0700f8a16e0700fca1ae070100a1ee070104a22e07010ca26e070110a2ae070118a2ee070120a30e070128a34e070130a36e070138a3ae070144a3ae070150a3ce07015ca3ce070168a3ce070174a3ae070180a3ae070190a38e07019ca36e0701aca34e0701bca30e0701cca2ee0701dca2ae0701f0a24e070200a20e070214a1ae070228a14e07023ca0ee070250a0ae070268a833480b81c0a03a2cb9fce070298e912a7d381c0ad3a5495eee0702d4e991f79381c0be3a7469dae070324e9f1372381c0da3a84346a1071a84046a0fa1a83d46a0f01a83b069ee91a7b9869ce31a738069ae070378a9ae07036ca98e070364a96e07035ca94e070354a92e070350a90e070348a8ee070340a8ae07033ca88e070338a86e070330a82e07032ca7ee070328a7ce070324a78e070320a74e070320a6ee07031ca6ae07031ca64e070318a60e070318a5ae070318a54e070318a50e070318a4ae070318a44e07031ca3ee07031ca38e070320a30e070324a2ae070328a24e07032ca1ce070330a16e070340a0ee070350a04e07035c9fce0703609f4e0703609eae0703609e0e0703649d4e0703689cae07037480000000000000000000000000000000000000000000000000001e0e0703609f6e07034ca08e07033ca18e070330a26e070324a32e070314a3ee070304a4ae0702eca56e0702c8a60e0702a0a6ae07028ca72e07027ca7ce070274a84e07026ca8ce07026ca94e07026ca9ce07026caa2e07026caaae070270ab0e070274ab6e070278abae07027cac0e070280ac4e070288acae070290acee070298ad2e0702a0ad4e0702acad8e0702b4adae0702c0adce0702ccadee0702d8ae0e0702e4ae2e0702ecae4e0702fcae4e070308ae6e070314ae6e070320ae6e07032cae6e07033cae4e07034cae4e070358ae4e070368ae2e070378ae0e21b7b9c6dced1b6bcc6d6fa1b4c086cf091b2c45cee070350ec51976b81c0ca3afc81e4e07030ceb7277ab81c0be3ab4bdf2e0702e8e9f387e381c0b637fb81c0b2280b81c0af282381c0ac283381c0aa284381c0a8285381c0a6286381c0a5286b81c0a3287b81c0a2288381c0a1288381c0a1288b81c0a0289381c0a1289381c0a1289381c0a2289381c0a3289b81c0a4289b81c0a5289381c0a6289381c0a8288b81c0c6632ace20e07031d8ead387b81c0c8642bce1ce0702c4a1ae0702cca18e0702d0a16e0702d8a9f3984b81c0b83abcc210e0702e8eb92a83b81c0bc3b04920ae0702fcec91f82381c0c13b3c6a06e07030ced51580b81c0c53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨96,104,384,416,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 28337 :=
  Segment.checked (readColumns 256 0xa8ca1ece07032552604a84a1e8e0703295c5d4a7c9de2e070331645a4a7499e0e0703396e574a6c95dce07034576554a6491dae07034d7e534a5c8dd6e07035586514a5489d2e0703618c4f4a4485cee07036d948c4613568d20713819c4c3a1c89ac4a29fc99bc4929ccadc6e070120dcee07011c9d4e0701189dae0701189e0e0701149e6e0701149eae0701149f0e0701149f4e0701149f8e0701149fee070114a02e070118a06e070118a0ce07011ca10e070120a14e070124a18e070128a1ce070130a20e070134a24e07013ca28e070144a2ce07014ca30e070154a34e07015ca36e070168a36e070174a38e070180a38e07018ca3ae070198a3ae0701a4a38e0701b4a38e0701c0a36e0701d0a34e0701e0a30e0701f0a2ce070200a28e070210a22e070220a1ce070234a16e070248a773684381c0973a24ba0ae070270e912980b81c0a23a5c95fce07029ce9d217d381c0ae3a8475eee0702d4ea51879381c0bd3aa44ddae07031ceab0d73381c0d53ab41c6ad001abbe46aef21abbb46aee81ab3906ace01ab381c0dd2aab81c0da2aab81c0d72aa381c0d52a9b81c0d22a9b81c0d02a9381c0ce2a8b81c0cc2a8381c0ca2a7b81c0c82a6b81c0c62a6381c0c42a5b81c0c22a4b81c0c12a4381c0c02a3381c0be2a2381c0bd2a1381c0bc2a0381c0bb29f381c0ba29db81c0ba29cb81c0b929b381c0b9299b81c0b9298b81c0b8297381c0b8295b81c0b8294381c0b9292b81c0b9290b81c0ba28f381c0ba28db81c0bb28bb81c0bc289b81c0bd287b81c0d0682fce16e070345a2c2383b81c0d46a31ce06e0703389fce07034c9f2e0703589e8e0703609dce0703689cee07037080000000000000000000000000000000000000000000000000001d8e0703689f0e070350a00e070344a10e070338a1ce070328a2ae070318a36e070304a40e0702e4a4ae0702a8a56e07028ca5ee07027ca68e070270a70e07026ca7ae070268a82e0702f57a993a2b81c0992a4b81c0992a6381c0992a8381c09a2a9b81c09a2ab381c09b2acb81c09c2ae381c09d2afb81c09e2b0b81c0a02b1b81c0a22b2b81c0a42b3b81c0a62b4b81c0a92b5381c0ab2b6381c0ae2b6b81c0b02b7381c0b32b7b81c0b62b8381c0b92b8b81c0bc2b8b81c0bf2b9381c0c22b9381c0c62b9381c0c92b9381c0cc2b9381c0d02b9381c0d42b8b81c0d72b8b81c0db2b83806dee51b73ac6daf21b63e86d5011b4c25cae07035cecd1076381c0cc3b2459e2e070310ec31b7a381c0be3afc81f0e0702e4eb7257db81c0b43abca9fce0702c0ea73080b81c0ad3a64de08e0702a4e0ce070298a10e07028ca14e070284a18e070278a1ae070270a1ce070268a1ee070260a20e07025ca20e070254a20e070250a20e070248a20e070244a20e07023ca20e070234a20e070228a1ee070218a1ee0702c16080387381c0af579f4e18e0702b95c7b385b81c0ad56a4d2679485381c0a44c9dce12e0702b12875383b81c0b1499cce0ce0702d52472382b81c0cc662e12471481b81c0cd66b1188ba499c1604e0702f5266f3a34e200e0702fd286e4a7cb9fee0703052a6e4aac9dfae07030d2c6e4acc85f6e0703192e6e4aec71f2e0703212e6e4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨104,112,384,416,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 28411 :=
  Segment.checked (readColumns 256 0x2a7287c381c0c7501992a7277b381c0c9531892a5277a381c0cb5517d2a326793b5dae974b81c0cd57971aa12578381c0cf5a16529f2377381c0d15c15d29d2276381c0d35e15529b2075b81c0d66014d2991f74b81c0d8621452971e73381c0db6413d2931d67134a8f1f6a930a87216e928a812571381c04939d4a9cce070120dd4e0701209d8e07011c9dee0701189e4e0701189e8e0701189eee0701189f2e0701189f6e0701189fce070118a00e07011ca04e070120a08e070120a0ee070124a12e070128a16e07012ca1ae070134a1ee070138a22e070140a26e070148a2ae070150a2ce070158a30e070160a32e07016ca34e070178a34e070184a36e070190a36e07019ca36e0701a8a34e0701b8a34e0701c4a32e0701d4a30e0701e4a2ce0701f4a28e070204a24e070214a20e070228a1ae070238a14e07024ca0ee070260a813182381c09d3a2cae00e07028ce93267eb81c0a93a6489f4e0702bce9d1d7b381c0b73a8c61e2e0702fcea51376381c0c93aa431c6e070368eab061aabfc6aaf81ab3c46aaec1aab9c6aae31aab806aae070370aa8e070368aa8e07035caa6e070350aa4e070348aa4e07033caa2e070334aa0e07032ca9ee070324a9ce07031ca9ae070314a96e07030ca94e070308a90e070300a8ee0702fca8ae0702f4a86e0702f0a82e0702eca7ee0702e8a7ae0702e4a74e0702e4a70e0702e0a6ae0702e0a66e0702e0a60e0702dca5ae0702dca54e0702dca4ee0702e0a48e0702e0a42e0702e0a3ae0702e4a34e0702e8a2ce0702e8a26e0702eca1ee07033d9ebd385b81c0d068300e0ee070349a4c4381381c0ca27f381c0d227cb81c0d6279b81c0d8276b81c0da272b81c0dd2000000000000000000000000000000000000000000000000000077b81c0d827cb81c0d4281381c0d0284b81c0cd288381c0ca28b381c0c628e381c0c2290b81c0bb293381c0ae295b81c0a5298381c0a129ab81c09e29cb81c09b29f381c09a2a1381c09a2a3381c0992a5381c0992a6b81c09a2a8b81c09a2aa381c09b2abb81c09b2ad381c09c2aeb81c09d2b0381c09e2b1381c0a02b2b81c0a22b3b81c0a42b4b81c0a62b5381c0a82b6381c0ab2b6b81c0ad2b7381c0b02b7b81c0b32b8381c0b62b8b81c0b92b9381c0bc2b9381c0bf2b9b81c0c22b9b81c0c52b9b81c0c92b9b81c0cc2b9b81c0d02b9b81c0d32b9b81c0d72b9381c0db2b93806e2e41b83ac6def21b73e86d9021b5425cee070350ed11076b81c0ca3b3459e2e07030cec91b7ab81c0bd3b0c7df2e0702e0ebd237e381c0b33ad4a1fee0702bcead2c81381c0ac3a8cc60ae0702a0e953983b81c0a5384b81c0a2285b81c0a0286b81c09d287381c09b287b81c099288381c097288b81c095288b81c094288b81c092288b81c091288b81c08f288b81c08d288b81c08b288381c087288381c083287b81c0af579f4e1ce0702b95c7b386381c0ad569e4e16e0702b15877385381c0ab55a793c90481d5612e0702a52e74383b81c0af4a9c8e0ce0702cd2870382b81c0b74a1bce06e0702e9286e380b81c0bc4a9b4e00e0702fd2a6d3a54d5fce0703052c6c4a8cb1fae07030d2e6c4ab495f6e070315306c4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨96,112,384,416,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 26355 :=
  Segment.checked (readColumns 256 0xaacc1eae0703293a5f4aacbde6e070331445b4aacb9e2e0703394e584aa4b5dee07034156554aa4addae07034960534a9ca5d6e07035168514a9c9dd4e0703597284421396a52474381c0d95ea150a4c5a9489cce07036d824a4a8c818c492a848196472a7485a4462a5c89b4452a4c91c0442a2c99cae07010ce832a74b81c04239dcbdd8e070104ddce0701049e0e0701049e6e0701049eae0701049eee0701049f2e0701089f6e0701089fae07010c9fee070110a02e070114a06e070118a08e07011ca0ce070124a10e070128a14e070130a16e070138a1ae07013ca1ee070148a20e070150a22e07015ca24e070168a24e070174a24e070180a26e070190a26e07019ca24e0701aca24e0701b8a22e0701c8a20e0701d8a1ee0701e8a1ce0701f8a1ae07020ca16e07021ca12e070230a0ee070244a0ae070258a06e07026ca00e0702849fce07029c9f4e0702b4a83337bb81c0b43a44a9e6e0702f0e972377381c0c63a7471cce070354ea1171a8c446a30c1a8c146a2fe1a8be06a2f21a8bb46a2e91a8b946a2e11a8381c0de2a8381c0db2a7b81c0d92a7b81c0d62a7381c0d42a6b81c0d22a6381c0d02a5b81c0ce2a5381c0cc2a4b81c0ca2a3b81c0c82a3381c0c72a2b81c0c52a1b81c0c42a0b81c0c329fb81c0c229eb81c0c129db81c0c029c381c0c029b381c0bf299b81c0bf298381c0bf297381c0bf295b81c0bf294381c0bf292b81c0bf291381c0bf28f381c0c028db81c0c028bb81c0c128a381c0c1288381c0c3286381c0c7284381c0cd281b81c0d227f381c0d627cb81c0d827a381c0da277381c0db273381c0dd20000000000000000000000000000000000000000000000000000077b81c0d927cb81c0d4281381c0d1285381c0cf288381c0cc28bb81c0ca28eb81c0c7291b81c0c3294381c0bf296b81c0bb299381c0b629bb81c0b129db81c0ac2a0381c0a82a2381c0a52a4381c0a32a6381c0a22a8381c0a22a9b81c0a12abb81c0a12ad381c0a12aeb81c0a22b0381c0a22b1b81c0a42b2b81c0a52b3b81c0a72b4b81c0a92b5b81c0ac2b6381c0ae2b6b81c0b12b7b81c0b32b8381c0b62b8b81c0b92b9381c0bc2b9381c0bf2b9b81c0c22b9b81c0c62ba381c0c92ba381c0cc2ba381c0d02ba381c0d42b9b81c0d82b9b81c0dc2b93806e4e61b8bb06e0f31b7be86db021b64246d5101b445dcee070354ecb1d76b81c0cb3b148de2e07030cebd297ab81c0be3ad4bdf2e0702e4eab367e381c0b43a5d05fee0702c4e04e0702b4a08e0702a8a0ce07029ca12e070290a16e070288a1ae070280a1ce070274a20e07026ca22e070268a22e070264a22e070260a22e07025ca24e07025ca22e070258a22e070258a22e070258a22e070258a20e07025ca1ee070260a1ae07027ca18e070294a16e0702a8a12e0702bca10e0702c8a0ce0702d90476382b81c0cc662e10673481b81c0bb429c4e02e0702f50e6f380381c0bf449b4dfce070305166c3a8cddf8e070311186b4ac4bdf4e0703191c6b4aeca5f0e0703211e6b4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨96,112,416,448,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 27780 :=
  Segment.checked (readColumns 256 0xafc71eae070330ebf1b79b81c0ce3afc69e2e07034124744af465dee070349366d4af461dae07035142694aec5dd6e0703594e654ae455d0e0703615a624ae44dcce070369665f4adc45c8e070371705c4ad4397c5a2acc318a582abc3198562aac35a4542aa439b0532a943dba512a7c45c0502a6c4dc8e07013ce951573b81c04f3a2c69d2e070138e812175b81c04e39acb5d8e070138ddce0701389e0e0701389e4e0701389e8e0701389ece07013c9f0e0701409f4e0701409f8e0701449fce07014ca00e070150a04e070154a08e07015ca0ce070160a10e070168a12e070170a16e07017ca18e070188a1ae070194a1ae0701a0a1ce0701b0a1ce0701bca1ce0701c8a1ce0701d8a1ce0701e8a1ae0701f4a1ae070204a18e070214a14e070224a12e070234a0ee070244a0ce070258a08e07026ca02e07027c9fee0702949f8e0702a89f2e0702c0a812f7b381c0b73a3499e4e0702fce951f76b81c0c83a6c65cce070358e9f131a8c346a5071a9bfc6a6f81aa3c06a8ea1aab946aae01aab81c0dd2aab81c0d92aa381c0d62aa381c0d32a9b81c0d12a9b81c0ce2a9381c0cb2a8b81c0c92a8381c0c72a7b81c0c42a7381c0c22a6b81c0c02a6381c0be2a5381c0bd2a4b81c0bb2a3b81c0b92a3381c0b82a2381c0b62a0b81c0b529fb81c0b529eb81c0b429d381c0b329bb81c0b329ab81c0b2299381c0b2297b81c0b2296381c0b2294b81c0b1292b81c0b2291381c0b228fb81c0b228db81c0b228bb81c0b2289b81c0b3287b81c0cb65ad4e16e07033198b7383381c0ce672ece02e070345a2c137e381c0d027b381c0d6278381c0da274381c0dd20000000000000000000000000000000000000000000000000000076b81c0d927bb81c0d527fb81c0d2283381c0d0286381c0ce289b81c0cb28c381c0c928f381c0c5291b81c0c2294381c0be296b81c0b9299381c0b329b381c0ad29db81c0a929fb81c0a62a1b81c0a42a3b81c0a32a5b81c0a22a7381c0a22a9381c0a12aab81c0a12ac381c0a22adb81c0a22af381c0a32b0b81c0a42b1b81c0a62b2b81c0a82b3b81c0aa2b4b81c0ac2b5b81c0ae2b6381c0b02b7381c0b22b7b81c0b52b8381c0b72b8b81c0ba2b9381c0bd2b9381c0c02b9b81c0c42b9b81c0c72ba381c0ca2ba381c0ce2ba381c0d22ba381c0d62b9b81c0da2b9b81c0de2b9b906e4eb1b8bcc6e0fc1b7c0c6dd091b643dcee070354ed51476b81c0ca3b4465e2e07030cecd1d7ab81c0bc3b1c81f0e0702dcec3237e381c0b23af499fee0702b8eb52981b81c0aa3ab4b20ce070298ea540a04be12e07028d2993f9fcce16e07027d2853c87381c09c388381c099289381c09628a381c09328a381c09128ab81c08f28ab81c08c28a381c08a28a381c08728a381c085289b81c082289381c07e289381c07a288381c076287b81c072286b81c070285b81c0a7539b8e14e0702994c6c384381c0a6531ace0ce0702954a69382381c0a45219ce04e07028d4666380381c0c26128d466547fb81c0b452990dfae0702e9446337db81c0bf51188df2e07030d446137bb81c0c651184dece07032146613) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨96,112,416,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 28133 :=
  Segment.checked (readColumns 256 0x2cd1e7bb81c0cb3b3471e8e0703351a6f4b346de4e07033d2a694b3469e0e07034538644b2c61dae07034d44604b2c5dd6e0703554e5d4b2c55d2e07035d5a5a4b2449cee07036564574b1c41c8e07036d70554b1c317c522b14298a502b0c29984f2afc29a44d2af429ae4c2ae429b84b2adc2dc04a2acc31c8e070124ead0e73381c0483a9c49d0e070120ea13399c59d4e0701212991c76381c0483a4489dce070120e832a77b81c048378b81c048279b81c04927ab81c04927bb81c04a27cb81c04b27db81c04c27eb81c04d27fb81c04f280b81c050281b81c052282b81c054283381c056284381c058284b81c05b285381c05e285b81c061286381c064286381c068286b81c06b286b81c06f286b81c072286b81c076286381c07a286381c07e285b81c082285381c086284b81c08b283b81c08f283381c094282381c098281381c09d280381c0a327eb81c0a827d381c0af27bb81c0b6279b81c0bd2a24a5dce07031ce932073381c0d53a646869d131a7c346a1061a8bfc6a4f71a9bc46a6eb1aa3986a8e21aa3806a6e07036caa6e070360aa6e070358aa4e07034caa4e070340aa2e070338aa0e07032ca9ee070324a9ce07031ca9ae070314a98e07030ca96e070304a92e0702fca90e0702f4a8ce0702f0a88e0702e8a84e0702e4a80e0702e4a7ae0702e0a76e0702dca70e0702d8a6ce0702d8a66e0702d4a60e0702d4a5ae0702d4a54e0702d4a4ee0702d4a46e0702d4a40e0702d4a38e0702d4a32e0702d4a2ae0702d8a20e07033198b8386381c0ce672ece0ee070341a0c0381381c0cb27eb81c0d327bb81c0d7278381c0da274381c0dd20000000000000000000000000000000000000000000000000000077381c0d927c381c0d4280381c0d2283b81c0cf287381c0cd28a381c0cc28d381c0ca290381c0c7292b81c0c4295381c0c1297b81c0be29a381c0ba29cb81c0b629eb81c0b12a1381c0ad2a3381c0aa2a5381c0a82a7381c0a72a8b81c0a62aab81c0a52ac381c0a52adb81c0a52af381c0a52b0b81c0a62b2381c0a72b3381c0a92b4381c0ab2b5381c0ac2b6381c0ae2b7381c0b02b7b81c0b32b8b81c0b52b9381c0b72b9b81c0ba2ba381c0bd2bab81c0c02bab81c0c32bb381c0c62bb381c0ca2bb381c0cd2bb381c0d12bb381c0d52bb381c0d92bb381c0dd2bab886eae81ba3bc6e6f71b93fc6e3061b84346dd1373b81c0d43b6465dae070324ed51e79381c0c23b3c89ece0702f0ec9277cb81c0b63b0cadfae0702c4ebd2f80381c0ad3ad4ce06e0702a4ea93883381c0a53a650612e070284e16e070278a1ce07026ca20e070260a24e070254a28e070248a28e07023ca2ae070234a2ae070228a2ae070220a2ae070214a2ae07020ca28e0701fca28e0701f0a26e0701dca24e0701cca20e0701bca1ee0702994c6c386b81c0a5529a8e16e0702914868385381c0a351998e10e0702894464383381c0a150988e08e0702854261381381c0c0602c160a854281405f680381c0b350978dfee0702e53e5d37eb81c0bd4f970df6e0703053e5b37cb81c0c45016cdeee07031d425a3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨96,112,448,512,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 26400 :=
  Segment.checked (readColumns 256 0x2d50e7db81c0cc3b5439eee070338ed50d79b81c0d03b5431e0e070348ed50b76b81c0d43b4c29d6e070358ed10874b81c0d83b441dcee070368ecf0572381c0dc3b340c6ccff49a10acafb4f1ecac6fb531d4ac4fa561c4ac0fb589b8abefb5b1acabafc5d9a4ab6fe5f99cab32d96c0982944a1992ad2e9741982643a9cbe5f0b71b81c0dd6098d69f1172b81c0db609892991673b81c0d96098928f1d74381c0d7611852832475381c0d4621851d8e0703499061377381c0d168b0582a1509855e0e070345a2c160a854261579381c0d168b0582a1509855e8e0701889ece07018c9f0e07018c9f2e0701949f6e0701989fae07019c9fee0701a8a00e0701b4a04e0701c4a04e0701d4a06e0701e4a08e0701f8a08e070208a0ae070214a0ae070224a0ae070230a0ae070240a0ae07024ca0ae070258a08e070264a08e070270a06e07027ca04e07028ca00e0702989fee0702a89fae0702b89f4e0702c89f0e0702dc9eae0702f09e2e0703089dae0703289cce070358a6b2719f464683121a242868d031a43ec692f41a5bb8698e81a6b8c69ce01a7b81c0db2a7b81c0d82a7b81c0d42a8381c0d12a8381c0cd2a8381c0ca2a8381c0c72a7b81c0c42a7b81c0c12a7b81c0be2a7381c0bc2a6381c0ba2a5b81c0b82a5381c0b62a4381c0b42a3381c0b32a2381c0b12a1381c0b029fb81c0af29eb81c0ae29d381c0ad29bb81c0ad29ab81c0ac299381c0ac297381c0ab295b81c0ab294381c0ab292381c0aa290b81c0aa28eb81c0aa28cb81c0aa28ab81c0aa288b81c0c6632ace18e07031d8ead383b81c0c8642bce04e07032592b237eb81c0cb65ad8deee07033d9ebd378b81c0d8274381c0dd20000000000000000000000000000000000000000000000000000075b81c0d9279381c0d527bb81c0d327eb81c0d1281381c0d0283b81c0cf286b81c0ce289381c0cd28bb81c0cc28e381c0cc290b81c0ca293381c0c8295b81c0c6298381c0c329a381c0c029cb81c0bd29eb81c0b92a0b81c0b62a2b81c0b42a4b81c0b12a6b81c0b02a8b81c0af2aa381c0af2abb81c0af2adb81c0b02aeb81c0b12b0381c0b22b1381c0b32b2381c0b52b2b81c0b62b3b81c0b82b4b81c0ba2b5381c0bb2b6381c0bd2b6b81c0bf2b7381c0c22b7b81c0c42b8381c0c62b8b81c0c92b9381c0cc2b9b81c0cf2b9b81c0d22ba381c0d62ba381c0d92ba381c0dd2ba38c6e8e91b9bc86e6fa1b94046e3081b8435cee070350edd1276b81c0ca3b6459e2e070308ed5197ab81c0bb3b4471f2e0702d8ecd1d7eb81c0b13b2506831e80b81c0ac4b0d02811f82b81c0a84af4fe7f2085381c0a44add32993e9f4861ce0702816b12389381c09d3aac962ce070264ea5288cb81c0963a74f67b349a4c2612c8e381c0936a44ca3ce070240e3ce070234a3ce070228a3ce07021ca3ae070210a3ae070204a38e0701f8a36e0701e8a36e0701d8a34e0701c8a30e0701b8a2ce0701a4a26e07019ca22e070194a1ee07018ca1ae070188a16e070180a10e07027d3e5e383381c09f4f974e08e0702793c5c381381c09e4f16ce00e0702753a5937eb81c09d4e964df6e0702f97c9c4e1611f2e0702f97c9c4e15d1eee0702f56c573) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨96,112,448,512,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 26787 :=
  Segment.checked (readColumns 256 0xb8445f8e07032cee1117bb81c0cd3b8441e8e07033cee10e78b81c0d13b8435dce07034cee10b76381c0d53b7c29d2e07035cedf3b9dc21cee070375bad95b7419cae070370edd034c1d8adaff509c0ad8fb539b0ad6fa561a4ad4f958998ad2f95b18cacefa5d184accfa5f97cac8fb61a45225e3b14c260ff61974ebf3198c0d865c3aec21c6e070375865b4ad435cae07036d865a4abc49cee070361865a4a9c5dd2e070359885a4a7c75d6e07034d8c5a4a5491dae070361b0d46a33d985a6a24b1dee070341a0bf5fa753a5a678b81c0d0682fd7e9d4e9695e6e070341a0bf5fa793c5b57ab81c05b27bb81c05c27cb81c05e27db81c05f27eb81c06027fb81c062280b81c064281381c068282381c06c282381c070282b81c074283381c079283381c07d283b81c081283b81c085283b81c089283b81c08c283b81c08f283b81c093283381c096282b81c099282381c09d281b81c0a0281381c0a4280381c0a827f381c0ac27e381c0b027cb81c0b527b381c0bb279381c0c1276b81c0c9273381c0d6209a49c6771c19fc4c6850b1a2c0c68efc1a43d4694ef1a5ba8698e51a6b8469ce070374a9ee070364a9ee070358a9ee070348aa0e07033caa0e070330a9ee070324a9ee070318a9ee07030ca9ce070300a9ae0702f8a98e0702f0a94e0702e8a92e0702e0a8ee0702dca8ae0702d4a86e0702d0a80e0702cca7ce0702c8a76e0702c4a70e0702c4a6ce0702c0a66e0702bca60e0702bca58e0702b8a52e0702b8a4ce0702b8a44e0702b8a3ce0702b8a34e0702b4a2ce0702b8a24e07032190af386b81c0c964ac4e12e07032994b3381b81c0cc662dcdfce07033d9ebe37c381c0d3278b81c0d9274381c0dd20000000000000000000000000000000000000000000000000000076381c0d9279b81c0d527cb81c0d227f381c0d0282381c0cf284b81c0ce287b81c0cd28a381c0cc28d381c0cc28fb81c0cb292381c0cb294b81c0c9297381c0c8299b81c0c629bb81c0c329e381c0c02a0381c0bd2a2381c0ba2a4b81c0b72a6b81c0b52a8381c0b32aa381c0b22abb81c0b12adb81c0b12af381c0b22b0b81c0b32b1b81c0b52b2b81c0b62b3b81c0b72b4b81c0b92b5381c0ba2b6381c0bc2b6b81c0be2b7b81c0c02b8381c0c22b8b81c0c42b9381c0c72b9b81c0c92ba381c0cc2bab81c0cf2bab81c0d22bb381c0d52bb381c0d92bbb81c0dd2bbb846eee61bb3b46ecf61babf86e9051b9c2c6e31173b81c0d43b845ddae070324edd1b79381c0c13b647dece0702e8ed3237d381c0b53b3c99fce0702c0ec92880b81c0ab3b0cae0ae07029cebd45a2cb210e07028d2b544a24be18e07027d2ad43a1cc61ee07026d2a33589381c0983a5cea2ae070254e2ee070244a34e070238a36e07022ca36e070220a36e070214a36e070208a36e0701fca36e0701eca34e0701e0a34e0701cca32e0701bca30e0701a8a2ce070198a28e070190a24e070184a20e07017ca1ae070174a16e070170a12e0702753a5a383b81c09c4e160e0ae0702713857381b81c09b4d958e02e070269345437f381c0bd5ea69345347e381c0bd5ea65325247d381c0bd5eaad56994c9495f0e0702fd60513) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨96,112,256,512,81920,98304⟩ := (cutB 384 (cutB 320 (cutB 288 (cutF 90112 (cutA 104 (cutF 86016 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutA 104 (cutF 94208 b4_ok b5_ok) (cutF 94208 b6_ok b7_ok))) (cutF 90112 (cutA 104 b8_ok b9_ok) (cutA 104 (cutF 94208 b10_ok b11_ok) (cutF 94208 b12_ok b13_ok)))) (cutF 90112 (cutB 352 (cutA 104 b14_ok b15_ok) (cutA 104 b16_ok b17_ok)) (cutB 352 (cutA 104 b18_ok b19_ok) (cutA 104 b20_ok b21_ok)))) (cutB 448 (cutB 416 (cutF 90112 (cutA 104 b22_ok b23_ok) b24_ok) (cutF 90112 b25_ok b26_ok)) (cutF 90112 b27_ok b28_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
