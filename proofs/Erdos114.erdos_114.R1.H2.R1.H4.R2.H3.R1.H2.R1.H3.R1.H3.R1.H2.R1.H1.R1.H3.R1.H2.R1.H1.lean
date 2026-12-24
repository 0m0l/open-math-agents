import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
def b0 : Box := ⟨144,160,0,48,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26338 :=
  Segment.checked (readColumns 256 0x8e381c06628cb81c06528ab81c065288b81c064287381c063285381c063283381c063281b81c06227fb81c06227db81c0a150988deee0702854262379381c0c160a894463477381c0c160a894463474381c0d96cb55aad168b0582a251191dae9e4f1909ac9e4f1949b666172b81c068274381c069275b81c06a276b81c06c277b81c06e278381c06f278b81c071278b81c073278b81c075278b81c078278b81c07a278381c07d277381c080276b81c083275b81c086274381c089273381c08d273b81c091274381c0d76bb399cbc5e25d5d0e07035d7a9f374b81c0d6275381c0d5275b81c0d5276381c0d4276b81c0d4276b81c0d3276b81c0d3276b81c0d3277381c0d2277381c0d2277381c0d2277381c0d2277381c0d2276b81c0d227739dcee070348ddee773b81c0d2378b81c0d2279381c0d2279b81c0d227a381c0d227a381c0d327a381c0d427a381c0d4279381c0d5278b81c0d6277b81c0d7276381c0d9274381c0db27138040015ea515fa705a29716e24c5c4e0702449cce0702389d4e0702309dce0702289e2e0702249eae0702209f0e07021c9f6e0702189fee070214a04e070210a0ae070210a10e070210a16e070210a1ce070210a22e070210a28e070210a2ee070214a34e070214a3ae070218a3ee07021ca44e070224a48e070228a4ce070230a50e070238a54e070240a58e070248a5ae070250a5ee070258a62e070260a64e07026ca68e070274a6ae070280a6ee07028ca70e070298a72e0702a4a74e0702b4a76e0702c4a76e0702d4a78e0702e8a78e0702fca78e070310a790e87381c0ca39e43a1cf77bb81c0d149dc361af67b3add6e572b81c0da69d394672e619c381c0d729bb81c0d229ab81c0cd29a381c0c9299b81c0c5298b81c0c1298381c0be297381c0bc296b81c0b9295b81c0b7294b81c0b5293b81c0b3292b81c0b1291b81c0b0290b81c0ae28fb81c0ad28e381c0ac28d381c0ab28bb81c0ab28ab81c0aa289381c0aa287b81c0aa286381c0aa284b81c0aa283381c0aa281381c0ab27f381c0ad27d381c0af27b381c0b2279381c0b5276b81c0b9273b81c0bf27031c4000000000000000001c8e0703709cae07036c9cce0703689cee0703649d0e0703609d0e0703609d2e0703609d2e0703609d2e0703609d2e070371b8da6d35d1d2e07036db6d5374b81c0d0274b81c0c9274b81c0c3275381c0bc276381c0b6277b81c0b0279b81c0aa27bb81c0a527db81c09f280381c09a282381c095283381c090284381c08c284381c088284381c084284381c081284381c07f284381c07d283b81c07a283b81c078283381c076282b81c074282381c072281b81c070281381c06e280b81c06d27fb81c06b27f381c06a27e381c06827d381c06727bb81c06627ab81c064279381c063277b81c062275b81c061273b81c0602701805a65f16697c598954a9789d2e07036d9a964b1791e2e07034d9c964b1791f0e070301809f4f9791fce070301809f4f979206e07030180a05017d210e070281405f386b81c0a050180e24e070285426138b381c06228d381c06328fb81c064291b81c066293b81c067295b81c069297b81c06a299381c06c29ab81c06e29c381c07029db81c07329eb81c0752a0381c0772a1381c0792a2b81c07c2a3b81c07e2a5381c0802a6381c0832a7381c0862a8381c08a2a8b81c08d2a9b81c0902aa381c0932ab381c0962abb81c09a2ac381c09d2acb81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨144,160,0,48,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27882 :=
  Segment.checked (readColumns 256 0x23ce07016ca34e070168a2ee070164a26e070164a1ee070160a18e07015ca10e07015ca08e07015ca00e070271385737e381c09b4d958df0e070271385737a381c0be5f2713857477b81c0cf67af97c9c4e15d5d2e070365aa5836a2592c582699645b45a171b81c05b273b81c05c275381c05d276381c05f277381c060277b81c062278381c063278381c065278b81c067278381c069278381c06b277b81c06e276b81c070276381c072275381c075274b81c078274b81c07b275381c07e276381c0d56ab2592b158a055dce070355aaca652cd6685577b81c0d66b345a2cb652295e2e070339768f379381c0cd57a58de6e0703309e8e0703309eae07032c9eae07032c9eae07032c9ece0703289ece0703289ece0703249ece0703249eef178badd6e0703251f0ec76381c0c937d3b5dae070324df8ee77381c0c937eb81c0c927f381c0ca27fb81c0ca27fb81c0cb27f381c0cb27f381c0cc27e381c0cd27d381c0cf27c381c0d027ab81c0d2279381c0d5276b81c0d8271b81c0de20005aa7858298165a505a69016d2385be8b172381c089274381c088275b81c086277b81c085279b81c08427b381c08327cb81c08227e381c081280381c081281b81c081283381c081284b81c081286381c081287b81c081289381c08228ab81c08228c381c08328d381c08428eb81c08628fb81c087290b81c089291b81c08b292b81c08d293b81c08f294381c091295381c093296381c095296b81c098297b81c09b298381c09d299381c0a0299b81c0a429a381c0a729ab81c0ab29b381c0af29b381c0b329bb81c0b829bb81c0bd29bc2e16e070308e6f0b85b81c0c939bc2e16f57ab81c0d049b42e16f57aba9d4e572b81c0da69ab98668e7199b81c0d8298b81c0d2298381c0ce297b81c0ca296b81c0c6295b81c0c3295381c0c0294381c0bd293b81c0bb292b81c0b8291b81c0b6290b81c0b528fb81c0b328eb81c0b228d381c0b028c381c0af28b381c0ae289b81c0ae288381c0ad287381c0ad285b81c0ac284381c0ac282b81c0ad280b81c0ad27f381c0ae27d381c0af27ab81c0b2278b81c0b4275b81c0b8272b81c0bd26eb10400000000000000000001cce0703689d0e0703609d4e0703589d6e0703549d8e0703509dae0703509dae07034c9dce070365b2d66b3491dce070365b2d1377b81c0d76bb38ddee070355aac9377b81c0c2277b81c0bb277381c0b5277381c0af277381c0a9277b81c0a3278b81c09e27a381c09827bb81c09327db81c08f27fb81c08a281381c086282b81c082282b81c07e282b81c07a282b81c078282b81c076282b81c073282b81c071282381c06f282381c06d281b81c06b281381c069280b81c067280381c06627f381c06427eb81c06327db81c06127cb81c06027bb81c05e27ab81c05d279381c05c277b81c05b276381c05a274b81c059272381c05926e9605a45716595c59057175b81c0da64241205747a381c0d464a41205747db81c0cf67af97c9c4e15d604e0702f97c9c4e1e8f457583b81c0be5f2713858486b81c0be5f2713858489381c09d4e964e2ee0702753a5938db81c09d4e968e40e0702793c5b392b81c05c294b81c05e296b81c05f298b81c06129b381c06229cb81c06429e381c0662a0381c0692a1b81c06b2a2b81c06d2a4381c0702a5b81c0722a7381c0752a8381c0772a9b81c07a2aab81c07e2abb81c0812acb81c0852adb81c0882aeb81c08c2af381c0902b0381c0932b0b81c0972b1381c09b2b2381c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨144,160,0,48,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27718 :=
  Segment.checked (readColumns 256 0x23ae07015ca34e070158a2ce070154a24e070150a1ee07014ca16e07014ca10e070148a08e0702653252380381c0994c944df8e070265325137c381c0bd5ea65325147a381c0bd5ea653252477b81c0cf67af57a994c9495d2e070369a292491491a45316894c5b054171381c055273381c056274b81c057275b81c059276b81c05a277381c05b277b81c05d278381c05f278381c060277b81c062277b81c064277381c067276381c069275b81c06b274b81c06e274b81c070275381c073276381c076277381c0d46a31d8ead569e55dee070351a8c8642bd5e7d578b81c0d56ab2592b158a055e6e070355aad068329868557a381c0cb5b22cdece070329569237bb81c0ca27bb81c0c927c381c0c927c381c0c827c381c0c827c381c0c727cbd5eaf2793b1d8e07031d5f4f379bb5dae07031d1f6ed76b81c0c737ebb9dce07031cdfeef77b81c0c7380bc1e0e07031ce04e07031ca06e07031ca06e070320a04e070320a04e070324a02e0703289fee07032c9fae0703349f4e07033c9eee0703449e6e07034c9dce07035c9c8e070378800001789d163a5c59e9316b23c5b88d1702285cae0702249d2e07021c9dae0702189e0e0702109e8e07020c9eee07020c9f4e0702089fce070208a02e070204a08e070204a0ee070204a14e070208a1ae070208a20e070208a26e07020ca2ae070210a30e070218a34e07021ca38e070224a3ce070228a40e070230a44e070238a46e070240a4ae07024ca4ee070254a50e07025ca54e070268a56e070274a5ae070280a5ce07028ca60e070298a62e0702a8a62e0702b8a64e0702c8a64e0702dca64e0702f0a650984b81c0c239942612e070320e650984bd1e8e07033d26308843d1e8ea75395cae070369a610b85b9ca5ee8196b81c0da296381c0d4295381c0cf294b81c0cb293b81c0c7293381c0c4292381c0c1291381c0bf290381c0bc28fb81c0ba28eb81c0b828d381c0b728c381c0b528b381c0b428a381c0b3288b81c0b2287b81c0b2286381c0b1284b81c0b1283381c0b1281b81c0b1280381c0b127e381c0b227c381c0b327a381c0b5277b81c0b7275381c0bb271b81c0c026c32440000000000000000000001cee572b8dc6e0703691d2e07035c9d6e0703549d8e0703509dae07034c9dce0703489dee070365b2d56ab451dee070361b0cf378381c0d76bb34de0e070355aac9378381c0d26930cde0e0702f09e0e0702d89e0e0702bc9dee0702a49dee07028c9dce0702789e0e0702609e4e07024c9e8e0702389f0e0702289f6e0702149fce070204a02e0701f4a04e0701e4a04e0701d8a04e0701cca04e0701c4a04e0701bca04e0701b4a04e0701aca02e0701a4a00e07019c9fee0701949fce07018c9fae0701889f8e0701809f4e07017c9f0e0701749eee0701709e8e07016c9e4e0701689dee0701649d8e0701609d2e07015c9cae0701589c05516c95459e5416415058854176381c0da61150deae070351848b459511f8e070335888d46955204e07033d9ebe5f26d3655584381c0be5f26d36783c15561ce0702f97c9b4d959226e070271385738c381c09c4e15ce3ae0702713858390b81c09d4e964e4ce0702753a5a395381c05c297b81c05d299b81c05f29bb81c06129db81c06329fb81c0652a1381c0672a2b81c06a2a4381c06d2a5b81c06f2a7381c0722a8381c0752a9b81c0772ab381c07a2ac381c07e2adb81c0822aeb81c0852af381c0892b0381c08d2b1381c0912b2381c0942b2b81c0982b3381c09c2b4381c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨144,160,48,96,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26331 :=
  Segment.checked (readColumns 256 0x248e070180a40e07017ca38e070174a32e070174a2ae070170a22e07016ca1ae070168a12e070168a08e070164a00e0701649f6e070271385837b381c09c4e160de2e0702f97c9c4e1611d4e070341a0bf5fa753a5956c9645b05a1701685d0e07016c9d8e0701709e0e0701749e6e0701789ece0701809f0e0701849f4e07018c9f8e0701909fce0701989fee0701a0a00e0701a8a02e0701b0a02e0701b8a02e0701c0a02e0701cca02e0701d4a00e0701e09fee0701ec9fce0701f89fae0702049f6e0702109f2e07021c9eee07022c9e8e0702409e4e0702609e0e0702849dce0702b09dce0702e09dce07030c9dce07032c9dee070361b0d0377b81c0d96cb59acd2477381c0d2277381c0d2277381c0d2277381c0d3277381c0d3276b81c0d3276b81c0d3276381c0d3276381c0d4275b81c0d4275b81c0d5275381c0d6274b81c0d7274381c0d8273b81c0d9273381c0db27138040000000001a2b516eaa85c6e0702909cee07027c9d6e0702709dee0702649e6e07025c9ece0702549f4e07024c9fae070248a02e070244a08e070240a0ee070240a16e07023ca1ce07023ca22e07023ca28e070240a2ee070244a34e070248a38e070250a3ce070254a42e070258a46e070260a4ae070268a4ee070270a52e070274a56e070280a5ae070288a5ee070290a60e07029ca64e0702a8a68e0702b0a6ae0702c0a6ee0702cca70e0702dca72e0702eca76e0702fca78e070310a790e87381c0ca39ec3a1cf77bb81c0d149ec3a1cf77bbadd6e572b81c0da69f39067ce619eb81c0d729eb81c0d029e381c0cb29db81c0c629d381c0c229cb81c0be29c381c0bb29bb81c0b729b381c0b429a381c0b1299b81c0af298b81c0ad298381c0aa297381c0a8296b81c0a6295b81c0a5294b81c0a3293b81c0a1292b81c0a0291b81c09f290b81c09e28fb81c09c28eb81c09c28d381c09b28bb81c09a28ab81c09a288b81c09a287381c09a285b81c09b284381c09c282b81c09c281381c09e27fb81c09f27db81c0a027c381c0a227ab81c0a5278b81c0a7276b81c0ab274b81c0af272b81c0b42702f040000000001cae0703709d0e0703689d2e0703649d4e0703649d4e0703609d2e472381c0d7374381c0d7274381c0d7274381c0d7274381c0d7274381c0d7274381c0d7274381c0d7274381c0d8274381c0d8274381c0d9273b81c0d9273b81c0da273381c0da272b81c0db272b81c0dc272381c0dd65b00dc4e06eb69b4d46a31d8ead571b81c0a3273381c09c274b81c097276381c094277381c091278381c08e278b81c08b279b81c089279b81c08627a381c08427a381c08227ab81c07f27a381c07d27a381c07b27a381c079279b81c078279381c076278b81c074277b81c073276b81c071275b81c070274b81c06e273381c06d271381c06c26d1ac59e6a1649a4590994c9a49d0e07037190984c1a11dee07035d906837ab81c0d064b198cc361af57ab158a65326887d381c0c261291486747fb81c0c2612914867482381c0a45219ce10e0702914867386381c0a4521a0e22e070291486838ab81c06928cb81c06a28eb81c06c290b81c06d292b81c06e294b81c06f296b81c070298b81c07229ab81c07329c381c07429e381c07629fb81c0772a1b81c0792a3381c07a2a4b81c07c2a6381c07e2a7b81c0802a8b81c0822a9b81c0842aab81c0872abb81c08a2acb81c08d2adb81c0902ae381c0932af381c0962afb81c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨144,160,48,72,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27817 :=
  Segment.checked (readColumns 256 0x248e07015ca40e070158a3ae070154a32e070150a2ce070148a24e070148a1ce070144a14e070140a0ce07013ca02e070261304f37e381c0974b938deee0702f178974b9391e2e0702f178974b9391d4e07035daed369b399cbc5e25d2e4e76aa49244e26a13c5b64f173381c050275b81c051277b81c052279381c05327ab81c05427c381c05527d381c05727e381c05827eb81c05a27f381c05b27fb81c05d280381c05f280381c061280381c064280381c06627fb81c06827f381c06b27eb81c06e27db81c07027d381c07327c381c07727b381c07a27ab81c07d279b81c082279381c087279381c08e279b81c096279b81c0a027a381c0ad27a381c0b927a381c0c227a381c0d46a31cde8e070355aaca37a381c0d66b345a2cb47a381c0cc27a381c0d66b345a2cf67b315e6e0703349e6e0703349e8ea75381c0cd37a3a9d4e070338de8ea75381c0cf37ab81c0cf27a381c0d0279b81c0d1279381c0d3278381c0d4277381c0d6275381c0d9271b81c0de2000000000612c05a4a316d2745c099172b81c095274b81c093276b81c090278b81c08f27a381c08d27c381c08c27db81c08b27f381c08a281381c08a282b81c089284381c089285b81c089287381c08a288b81c08a289b81c08b28b381c08d28c381c08e28d381c08f28e381c09128f381c092290381c094291381c096292381c098293381c09b294381c09d294b81c0a0295b81c0a2296381c0a5297381c0a9297b81c0ac298b81c0b0299381c0b4299b81c0b829a381c0bd29ac2a14e070308e6b0a85381c0c839b42e16f57ab81c0cf49b42e16f57aba9d4e572b81c0da69ab98668e8199b81c0d8299381c0d2298b81c0cd298381c0c8297b81c0c4297381c0c0296b81c0bd296381c0ba295b81c0b7295381c0b4294381c0b2293b81c0b0292b81c0ae291b81c0ac291381c0aa290381c0a828f381c0a728e381c0a628d381c0a528c381c0a428b381c0a3289b81c0a2288b81c0a2287381c0a1286381c0a1284b81c0a1282b81c0a2281381c0a327fb81c0a427e381c0a527c381c0a727ab81c0a9278b81c0ab276b81c0ae274b81c0b1272381c0b626f2f0400000000000001d0e07036c9d6e0703609dce07035c9dee0703589e0e0703549e2e0703509e0e874381c0d4377b9dcee070350ddae974b99cce07034d1d8e07034c9d8e0703509d8e0703509d8e0703509d8e070369b4d76b3511d8e070365b2d1375b81c0d76bb359aba475381c0af275381c0a7274b81c0a0274381c09a275381c095276b81c090278381c08c279b81c08827b381c08427c381c08127cb81c07e27d381c07c27d381c07927d381c07727db81c07527d381c07327d381c07127d381c06f27cb81c06d27c381c06c27bb81c06a27b381c06827a381c067279b81c066278b81c064277b81c063276381c062275381c061273b81c060271b81c05f26f17c5a85e1651745885d1601745d4e07036d7c5d379381c0d75f2391c5d47c381c0d25f2391c5d47f381c0cc5f2391c5d481b81c0d06830180b85c2c1609f4f979e10e07030180b05827d3e5e586b81c0c060281405f489381c0a05017ce2ce070281406038db81c0a150984e3ee0702894463391b81c064294381c066296381c068298381c06a29a381c06c29c381c06d29db81c06f29fb81c0712a1b81c0732a3381c0752a4b81c0772a6b81c0792a8381c07b2a9381c07d2aab81c07f2abb81c0822ad381c0852ae381c0872af381c08a2b0381c08d2b1381c0902b2381c0932b2b81c0962b3b81c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨144,160,72,96,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 27639 :=
  Segment.checked (readColumns 256 0x24ce070158a46e070150a3ee07014ca38e070144a30e070140a28e07013ca20e070138a18e070134a10e070130a06e0702592c4c37f381c0964b12cdf2e0702ed76964b12d1e6e0702ed76964b12d1d6e07035daece672ed76964b12d9ac4b16a92c5b84b173b81c04c276381c04d278b81c04e27a381c04f27c381c05027d381c05127eb81c05227fb81c053280b81c055281b81c056282381c058283381c05a283381c05c283b81c05e283b81c060283b81c063283b81c065283b81c068283381c06a282b81c06d281b81c070281381c073280381c07627f381c07a27e381c07f27d381c08427c381c08927b381c08f27ab81c09527ab81c09c27ab81c0a427ab81c0ac27ab81c0b327ab81c0ba27a381c0bf27a381c0c427a381c0c7279b81c0d56ab24de6e070359accb379381c0d76bb34de2e07035daece378381c0d86c351a8cf4783b1d8e874381c0d86c351a8d0677b9dcee070348ddce773b81c0d3376b99cce070354dd8e673381c0d6374b81c0d9271381c0de2000000000000069aa85b8a3171381c09e273381c09b275b81c098277b81c096279b81c09427b381c09227d381c09127eb81c090280b81c090282381c08f283b81c08f285381c08f286b81c090288381c091289381c09228ab81c09328bb81c09428cb81c09628db81c09728f381c099290381c09b291381c09d291b81c09f292b81c0a2293b81c0a4294b81c0a7295b81c0aa296381c0ad297381c0b1297b81c0b5298b81c0b9299381c0bd299c2612e07030ce670984b81c0c839a42a14f57ab81c0d049a42a14f57aba9d4e572b81c0da69a39c668e8199b81c0d8299b81c0d2299381c0cc299381c0c8298b81c0c3298381c0c0297b81c0bc297381c0b9296b81c0b6296381c0b3295b81c0b0295381c0ae294381c0ab293b81c0a9292b81c0a7292381c0a6291381c0a4290381c0a228fb81c0a128eb81c0a028db81c09e28cb81c09d28bb81c09d28a381c09c289381c09b287b81c09b286381c09b285381c09b283b81c09c282381c09c280381c09d27eb81c09e27d381c09f27bb81c0a1279b81c0a3278381c0a5276381c0a8274381c0ab271b81c0af26f2d45aabf1000000000074b81c0db277381c0d8279381c0d727ab81c0d527bb81c0d427d381c0d427db81c0d327eb81c0d327eb81c0d327f381c0d327eb81c0d327e381c0d327c3b1d8e070350ddee773b81c0d4375b81c0d5275b81c0d5275381c0d6274b81c0d7274381c0d8273b81c0d963abcdcce070369a8a3372b81c0dc6e361b0cf67af97c9c671b81c096271b81c091273381c08d274b81c089275b81c086276b81c084277381c081277b81c07f278381c07d278381c07b278b81c079278b81c077278b81c075278381c073278381c071277b81c070277381c06e276b81c06d275b81c06b275381c06a274381c069272b81c068271381c06626f9985b06516799058e6316118c57c62174b81c0db5d988de0e07035d748e471891eee07034d748e471891f8e070339728e47189202e0703257263383381c0c160af97cba5d2c964a25118de16e07030582b2592894463587b81c0c160a89446448a381c0a251190e30e07028d466538e381c0a45219ce42e0702914868392b81c06a294b81c06b296b81c06d298b81c06f29ab81c07029cb81c07229eb81c0742a0381c0762a2381c0772a4381c0792a5b81c07b2a7381c07c2a9381c07e2aa381c0802abb81c0822ad381c0842ae381c0872afb81c0892b0b81c08b2b1b81c08e2b2b81c0912b3b81c0942b4b81c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨144,160,0,48,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 27567 :=
  Segment.checked (readColumns 256 0x8e381c05328cb81c05228ab81c051289381c050287381c04f285b81c04e283b81c0974b934e08e07025d2e4d380381c0974b934df8e0702ed76964b1311f0e0702ed76964b1311e8e0703399cbc5e25d2e4d577b81c0d367b2d96c763afd7eaf57a391c4d874b81c0da67134d9e8e471349a04e16b93c5c04f172b81c050274381c051275381c053276381c054276b81c055277381c057277b81c058277b81c05a277381c05c277381c05e276b81c060275b81c062275381c064274b81c067274b81c069275b81c06c276b81c06f277b81c0d369b158aa9549c95e2e07034da6c6632ad5675579b81c0d46a31d8ead569e55e8e070351a8ce6732190af579f59ece07034da6cc66315808257c381c0d46a3399ccb65b1d668767cb81c0d46a3399ccb65b2592c767cb81c0c727d381c0c627d381c0c627d381c0c527dbddeef47a3b5dae0703155f8f57abb9dce0703151fcef77b81c0c43803c1e0e070310e04f178b81c0c43823c9e4e070310e0cf379b81c0c4383381c0c5283b81c0c5283b81c0c6283381c0c6282b81c0c7282381c0c9281381c0ca27fb81c0cb27eb81c0cd27cb81c0d027ab81c0d2277b81c0d6272381c0dd20000005a28c5849a165a545a49116c2385bc8c171381c08a273381c088275381c086277381c085278b81c08427ab81c08327c381c08327db81c08227fb81c082281381c082282b81c082284381c082285b81c083287381c083288381c084289b81c08628ab81c08728bb81c08928cb81c08a28db81c08c28eb81c08e28fb81c090290b81c092291381c094292381c097292b81c099293b81c09c294381c09f295381c0a2295b81c0a5296381c0a9296b81c0ad296b81c0b2297381c0b729741e0ee0702f0e5d0783b81c0c1396c1a0ce070320e5b06833cde6e07033d25906833cde6e974b91c8e070365a570984ba0a52ea194381c0db293381c0d5292b81c0d0291b81c0cc290b81c0c928fb81c0c628f381c0c328e381c0c128d381c0be28c381c0bc28b381c0bb28a381c0b9289381c0b8287b81c0b7286b81c0b6285381c0b6283b81c0b5282381c0b5280b81c0b527f381c0b627d381c0b627b381c0b8279381c0b9277381c0bb274381c0be27031040000000000000000000000001cee0703649d4e0703589d8e0703509dae070365b2d66b3491dee070365b2d56ab451e0e070361b0cf378381c0d76bb38de2e070359accc378b81c0d46a320de2e070349a4c4379381c0d86c33d9ebd478b81c0b7278b81c0b0278b81c0aa278381c0a4278381c09e277b81c098277b81c093278381c08e279381c08927ab81c08527c381c08027db81c07c27f381c07827fb81c075280381c071280381c06f280381c06d280381c06b280381c06827fb81c06627fb81c06527f381c06327eb81c06127e381c05f27db81c05e27cb81c05c27c381c05b27b381c05a27a381c058279381c057277b81c056276b81c055275381c054273381c054271381c05326e9485aa5216614458a511601445d8e0703657a5137ab81c0d45d948dfae07033d788743949206e0703217c894494d212e0702f57a9a4d1dcee53587b81c0bd5ea6934773b951628e0702f57a9a4d1dcee5458cb81c09b4d954e3ce07026d3656391b81c09c4e15ce4ee0702713858396381c09d4e968e60e0702793c5c39ab81c05d29cb81c05f29eb81c0612a0b81c0642a2381c0662a3b81c0692a5381c06c2a6b81c06f2a8381c0722a9b81c0752ab381c0782acb81c07b2adb81c07f2af381c0832b0381c0872b1381c08b2b2381c08e2b2b81c0922b3b81c0962b4b81c0992b5381c09d2b6381c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨144,160,0,48,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 27445 :=
  Segment.checked (readColumns 256 0x8db81c04f28c381c04d28ab81c04c288b81c04b287381c0954a928e14e0702552a49383b81c0954a924e06e0702512848380381c0ba5d251284847e381c0ba5d251284747c381c0ba5d251284747a381c0cd66b1188ba5d251286e3711dddee0703559648374b81c0da65920d988a4512099c4816a9245bc4a171b81c04b273b81c04c274b81c04d275b81c04e276381c04f276b81c051277381c052277381c054277381c055276b81c057276381c059275b81c05c275381c05e274b81c060275381c063276381c065277381c068278381c0d26930d86a6531ad5e4e070349a4c46229d4e6e57a381c0d369b158aa9549c95ece07034da6c6632ad567557c381c0d46a3399cc763ab55a7a67d381c0c8642f178af579f95f6e070349a4cb65b11568857db81c0d26932d96c8643115f8e0703109f8e0703109faf97cbd5eaee77381c0c357fbddeeef77b81c0c3480bc1e0e07030ce08f279381c0c23833cde6e070308e10f47a381c0c23853d5eae070308e16f57ab81c0c2385b81c0c3285b81c0c3285381c0c4284b81c0c5284381c0c6283b81c0c7282381c0c8281381c0ca27fb81c0cc27db81c0ce27bb81c0d2278381c0d6272381c0dd2000000005e27858e9716724c5aa9016d2345be8a171b81c089273b81c087275b81c086277b81c085279b81c08427b381c08327cb81c08327eb81c083280381c082281b81c083283381c083284b81c083286381c084287381c086288381c087289381c08828ab81c08a28bb81c08c28c381c08d28d381c08f28e381c09128f381c09428fb81c096290b81c099291381c09b292381c09e292b81c0a1293b81c0a5294381c0a8294b81c0ad294b81c0b1295381c0b62954160ae0702ece530482381c0c1394c1208e07031ce5104823c9e4e07033d24f168b41a0ce572381c0d959342210ea2923ac644e070374a42e070358a3ee070344a3ae070338a36e070328a32e07031ca30e070314a2ce07030ca28e070304a24e0702fca20e0702f4a1ae0702f0a16e0702eca10e0702e8a0ae0702e8a04e0702e89fee0702e89f8e0702e89f0e0702ec9e8e0702f09e0e0702f89d6e0703009cae0703109b8ca100000000000000000000000000074381c0d8276399cce070354ddcea7539dcee070365b2d2577badd6e773b81c0d86c3415e0e07035daece378b81c0d76bb34de2e070355aaca379381c0d46a320de4e070349a4c4379b81c0cf67af8de6e070359accc662e11e6e0702c49e6e0702ac9e4e0702909e4e0702789e2e0702649e0e07024c9dee0702389dee0702249e2e0702149e6e0702009eae0701f09f0e0701e09f6e0701d09f8e0701c09fae0701b49fce0701ac9fce0701a09fce0701989fae0701909fae0701889f8e0701809f8e07017c9f6e0701749f2e07016c9f0e0701689eee0701609eae07015c9e6e0701589e2e0701549dee0701509d8e07014c9d4e0701489cce0701449c6e0701409be5016c93c5a24f1649385844e15e9385dae070365704f37b381c0d45b13cdfae07033d6a50382381c0ca5aa0d0650485381c0c45ba110851487b81c0bd5ead168ab55a6532763b149e2ae0702f57a9a4d14d234e0702f57a9a4d1dcee5358fb81c09a4d1dcee6633151648e07026d3656394381c09c4e15ce5ae0702713858399381c09d4e968e6ce0702793c5c39db81c05e29fb81c0602a1381c0632a3381c0662a4b81c0692a6381c06c2a7b81c06f2a9381c0722ab381c0762acb81c0792ae381c07c2af381c0812b0b81c0852b1b81c0892b2b81c08d2b3b81c0902b4b81c0942b5b81c0972b6b81c09b2b7381c09e2b8381c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨144,160,48,96,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27344 :=
  Segment.checked (readColumns 256 0x92b81c04e290b81c04c28f381c04b28d381c04a28b381c048289381c047287381c047285381c046283381c09349914e04e07024d264537eb81c09249110df0e0702e57292491111e4e0703359ab95ca492444575b81c0d869910da68c461109a44516d1145cae0701189d4e07011c9dae07011c9e2e0701209e6e0701249ece07012c9f0e0701309f2e0701349f6e07013c9f8e0701409f8e0701489fae0701509fae0701589fae0701609f8e0701689f6e0701749f6e07017c9f4e0701889f0e0701909eee07019c9eee0701a89ece0701b49ece0701c09eee0701d09f2e0701e49f4e0701fc9f6e0702189f6e0702389f8e0702609f8e07028c9f8e07032190af37e381c0cc662e0df8e07033d9ebd37e381c0d068300df6e070345a2c237db81c0d269310df4e07034da6cc663151f4e07034da6cd66b191f2e07031c9f2f2793b1d8e0703211f0f2793b1d8e0703251f0ec76381c0ca37bbadd6e07032cdeeeb75b81c0d66b345a2cf67b319eaea75381c0ce37a3a9d4e070340de2e874381c0d3376b81c0d6272381c0dd20000000000000632a45a0a116ba705ba99171381c096273b81c093275b81c091277b81c090279b81c08f27bb81c08e27d381c08d27f381c08d280b81c08d282381c08d283b81c08e285381c08f286b81c090287b81c091288b81c09328a381c09428b381c09628c381c09728d381c09928e381c09b28f381c09e290381c0a0291381c0a3292381c0a6292b81c0a9293b81c0ac294b81c0af295381c0b3295b81c0b8296c1a0ce0702f0e5b0683381c0c139741e0ee07031ce5d0783bcde6e07033d25d0783bcde6e974b91c8e070365a5ce81973a465ce070368a5ae07034ca58e070338a54e070328a52e070318a50e070308a4ee0702fca4ce0702f0a48e0702e4a46e0702dca42e0702d0a40e0702c8a3ce0702c0a38e0702bca36e0702b4a32e0702b0a2ee0702a8a2ae0702a4a26e0702a0a20e07029ca1ce070298a18e070298a12e070294a0ee070294a08e070294a00e0702949fae0702989f2e07029c9ece0702a49e4e0702a89dce0702b49d4e0702bc9cae0702c89c0b616c2f040000000000000001d6e0703649e0e0703589e6e0703509eae0703489eee0703449f0e0703409eeeb75b81c0cf37b3add6e07033cdeaea75381c0cf379ba5d2e07033cde2ec763a1d0e07033d1e0e07033c9e0e0703409dee0703449dee0703449dce0703489dae07034c9dae0703509d6e0703558aaa375381c0d76827cdd2e070371b8da6cb5daece672f17897773b81c0dc6e35daecd66ae57291672b81c0de6f36db6d66b32d96b65b22ddc4e0702189c8e0702089cce0701f89d2e0701f09d4e0701e49d6e0701dc9d8e0701d49dae0701cc9dae0701c49dce0701bc9dce0701b49dae0701ac9dae0701a89d8e0701a09d6e0701989d4e0701949d2e0701909d0e0701889cce0701849c8e0701809c05f16f1785b45d16a97059c5b16416c5825a15e1685d6e0703656e5a379b81c0d55a968df4e070345685b380381c0cc5aa21105b482b81c0c75b225125b485381c0c05b970e1ee0702fd7eaf57a793c5c589b81c0bf5fa793c7d3e9b4da5c68c381c09f4f974e3ae07027d3e5d390b81c09f4f978e4ce070281405f395381c0a150984e5ee0702854262399b81c06429c381c06529e381c0672a0b81c0692a2b81c06b2a4b81c06d2a6b81c06f2a8381c0712aa381c0742ac381c0762adb81c0782af381c07a2b0b81c07d2b1b81c0802b2b81c0832b3b81c0862b5381c08a2b6381c08d2b6b81c0902b7b81c0942b8b81c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨144,160,48,96,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27153 :=
  Segment.checked (readColumns 256 0x248e070128a42e070120a3ae07011ca32e070114a2ce070110a24e07010ca1ce070108a14e0702452241383381c09148904e04e070241204037eb81c0b85c241204047c381c0b85c2412040479381c0cc662e17090480fd5d6e070365a088440fd1a088440fc9a24016c1005c6e0701049d2e0701049d8e0701089e0e07010c9e4e0701109eae0701149eee0701189f0e0701209f4e0701249f6e07012c9f6e0701349f6e07013c9f6e0701449f6e07014c9f4e0701549f4e07015c9f2e0701649f0e0701709eee07017c9ece0701849ece0701909ece07019c9eee0701a89f2e0701b89f6e0701cc9f8e0701e49fae0702009fae07021c9fce0702409fce0702689fce070349a4c361a991fce07032190b037f381c0cc662dcdfce0703399cbb37eb81c0cf67af4dfae070341a0bf37ebe5f2f57abb9dce070345a2c167e381c0d168b08df8f57abb9dce070349a4cb65b0d9f8ee77381c0d369b3198c557e3b9dce07034da6cd66b195f6ed76b81c0d46a3399cc757d3b5dae070324df2ec76381c0d56ab41a0ca57c3b1d8e070359acd168b315eceb75b81c0cf379ba5d2e070348ddee0703589c8e07037480000000000000180ab1662885a89d16d2645c096172b81c093274b81c091276b81c090278b81c08f27ab81c08e27c381c08d27e381c08d27fb81c08d281381c08e282b81c08f284381c090285381c091286b81c092287b81c094288b81c09528a381c09728b381c09928c381c09b28d381c09d28e381c09f28eb81c0a228fb81c0a5290b81c0a8291b81c0ab292381c0af293381c0b3293b81c0b729441208e0702f0e530482381c0c1394c1208e07031ce5304823c9e4e07033925304823c9e4e974b99cce472381c0d9794c2612e9294bac650e07036ca4ee070350a4ce07033ca4ae07032ca48e07031ca44e070310a42e070304a40e0702f8a3ce0702eca3ae0702e4a36e0702dca34e0702d4a30e0702cca2ce0702c4a28e0702c0a24e0702bca20e0702b4a1ce0702b4a18e0702b0a12e0702aca0ee0702aca08e0702a8a04e0702a89fee0702a89f8e0702a89f0e0702ac9e8e0702b49e0e0702bc9d8e0702c49cee0702d09c4e0702dc9b6bc167b1c4000000000000000001d8e0703609e2e0703549eae07034c9f0e0703449f2e0703409f6e07033c9f6ed76b81c0ce37dbb5dae070338df2ec76381c0ce37bbadd6e070338de8ef77ba9d4e0703391e4ed76ba5d2e0703391e2e07033c9e2e07033c9e0e0703409dee0703449dee0703489dce07034d82ab376381c0d466a7cdd6e07035daed369b399cbc5e25d9d2e07036db6d96cb59accc662e17090773b81c0db6db59accb65ad56a8a672b81c0db6db55aaca652cd6685671381c081272381c07c273381c079274381c076274b81c074275381c072275b81c070275b81c06e276381c06c276381c06a275b81c068275b81c067275b81c065275381c064274b81c062274381c061273381c05f272b81c05e271b81c05d2701705bc5b16d1685ac591689645965816216057c5715c15c5d8e070365665837a381c0d457960df6e0703415a58380381c0cc56164e0ce0703215a8341965216e07030d5c8442169220e0702f55e8542969228e0702fd7eaf57a793c5b58cb81c0bf5fa793c7d3e9b0d85b68f381c09e4f170e44e07027d3e5d393b81c09f4f978e56e070281405f398381c0a150984e6ae070289446339cb81c06429f381c0662a1b81c0682a3b81c06b2a5b81c06d2a7b81c0702a9b81c0722abb81c0742ad381c0762af381c0792b0b81c07b2b2381c07e2b3381c0812b4381c0842b5b81c0882b6b81c08b2b7b81c08e2b8b81c0922b9b81c0952bab81c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨144,160,0,48,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27331 :=
  Segment.checked (readColumns 256 0x8d381c04b28bb81c04928a381c0944a120e22e0702512847386b81c09349918e14e07024d2645383b81c09249110e06e0702e572924910d200e0702e572924910d1f8e0702e572924910d1f0e0703359ab95ca49244357a381c0ce63a150a42477b81c0d56390cdd2e070369904336490c5984316a1105b844171381c045273381c046274381c047275381c048276381c049276b81c04b276b81c04c276b81c04e276b81c04f276381c051275b81c053275381c055274b81c058274b81c05a275b81c05c276b81c05f278381c062279381c0d168b0582a2511915e8e070345a2c261291486857b381c0d26930d86a6531ad5f0e070349a4c4622a1506f57d381c0d369b158aa9549c95f6e0703198cac561dd1fae07032190bc5e2c1607f57eb81c0d06832190c0512315fce070345a2c964b158ac15803e1f0f078381c0d168b2592c562b05e04f97cbc5e2e070305208f279381c0c1383bcde6e070300e14f57ab81c0c03863d9ece070300e1cf77bb81c0c0387bddeee070300e20f87c381c0c0388381c0c1287b81c0c1287381c0c2286b81c0c3285b81c0c4284b81c0c5283b81c0c7282381c0c9280b81c0cb27eb81c0cd27c381c0d1279381c0d5272b81c0dd20000000005a2905849a1652545a29116ba385b88b1702245cae0702209d2e0702189dae0702149e0e0702109e8e0702109eee07020c9f6e07020c9fce07020ca02e07020ca08e070210a0ee070214a12e070218a18e07021ca1ce070220a20e070228a24e07022ca28e070234a2ce07023ca30e070244a34e07024ca36e070258a3ae070260a3ce07026ca40e070278a42e070284a46e070290a48e0702a0a4ae0702b0a4ae0702c0a4ce0702d4a4d0381b81c0ba392c0a04e070300e490281381c0c7391c0602f078381c0ce49144e270482399c6e07036564106833b0a3eed18eb80636e070360a32e07034ca2ee07033ca2ae070330a26e070324a22e07031ca1ee070314a1ae07030ca16e070308a12e070300a0ce070300a08e0702fca02e0702fc9fae0702f89f4e0702fc9ece0703009e4e0703049dae07030c9d0e0703189c0ca100000000000000000000000000000074b91c8e070371b8da6d35d5dae673381c0da6d34d1dee773b81c0d86c3411e2ec763a1d0e07035daece578b81c0d66b330de4e070355aaca379b81c0d46a31cde6e070349a4c437a381c0d0682fcde8e07035daecd66ae51e8e070355aac964ac91e8e0702b09e8e0702949e6e07027c9e6e0702649e4e0702509e2e0702389e0e0702249dee0702149e0e0702009e2e0701f09e6e0701dc9ece0701cc9f0e0701c09f4e0701b09f6e0701a49f8e0701989f8e0701909f8e0701889f6e0701809f6e0701789f4e0701709f2e07016c9f0e0701649eee07015c9ece0701589e8e0701549e6e07014c9e2e0701489dce0701449d8e0701409d4e07013c9cee0701389c6e0701389c04d16d9345aa4c16693058c4c15f9305724c176b81c0d85a130deee07034d624d37f381c0cf57934e0ae0703295c4e385b81c0c5571fcfe4f488381c0bf57a01005048b381c0b7592b158a653269348241145e36e0702f57aab55a6532763b149a40e0702f57a9a4d14d24ae0702693454395381c09b4d9e0f06733978bc55697381c09c4e15ce66e0702753a5939c381c09e4f16ce78e07027d3e5d3a0b81c05f2a2381c0622a4381c0652a5b81c0692a7381c06c2a9381c0702aab81c0742ac381c0772adb81c07b2af381c07f2b0b81c0832b2381c0872b3381c08b2b4381c08f2b5381c0922b6381c0962b7381c0992b8381c09c2b9381c09f2ba381c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨144,160,0,48,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27560 :=
  Segment.checked (readColumns 256 0x232e07011ca2ce07024d2645389b81c09249110e20e0702492443386b81c09148908e14e0702452241383381c09048100e06e0702e17090480fd200e0702e1708f478f91f8e0702e1708f478f91f0e07033198c2612e1708f478f99e8e070341863e377b81c0d6620f8dd2e0703698a3e3638f85963e1690f85b43f1701005c8e0701049cee0701089d2e07010c9d6e0701109d8e0701149dae0701189dae0701209d8e0701289d6e07012c9d4e070134a6d2f74b81c04f39e4a9d2e070148e7f2875381c0543a0c9dd8e070158e872677381c0593a2499e2e07016ce892679b81c0d068301809f4f979a89267ab81c0d168b0582a150985a89257bb81c0d168b0984a351995a87257cb81c0d168b0984a4521a1a87247db81c0d26930d86a6531b1a85237eb81c0c4622a1507059f495fce0703198cac561dd600fc7e3e1f0f078381c0c8642f178b058202204f97cbc5e2e0703399cc562af1a08fb7dbc9e4e07033d9ec763af9a10f47a381c0cf67b1d8ebe5863d9ece07033d9ec763b0d86be687bddeee07033d9ec763b0d86be688be1f0e0702f8e26f97cb81c0be38a3e9f4e0702f8e2afa7d381c0be38abe9f4e0702fce28e0702fca26e070300a24e070300a20e070304a1ee070308a18e070310a14e070314a0ee07031ca06e0703289fee0703309f4e0703409e6e0703509cae0703748000000000017a9d163a5c59c9216a23c5b28c16f2285c6e0702209cee07021c9d6e0702189dce0702149e4e0702109ece0702109f2e0702109f8e0702109fee070210a04e070214a0ae070218a0ee07021ca14e070220a18e070224a1ce07022ca20e070234a24e07023ca28e070244a2ce07024ca2ee070254a32e07025ca34e070268a38e070274a3ae070280a3ee07028ca40e07029ca42e0702aca44e0702c0a450180b81c0b439140602e0702e8e430080381c0c039040200e070318e3eff7fbbddee07033923b0f87c0a04e871b81c0d958dc1208ee28cbc062ee418ab81c0da289b81c0d5288b81c0d1287b81c0ce286b81c0cc285b81c0c9284b81c0c8283b81c0c6282381c0c5281381c0c427fb81c0c427e381c0c327c381c0c427a381c0c4278381c0c6275b81c0c8272381c0cc200000000000000000000000000000000075395cae07036db6d6477b9dcee070365b2d2478ba1d0e070361b0cf4793a5d2e070359accc479bb9dce974b81c0d56ab255e8ef77ba9d4e070351a8c757a381c0d26930cde8e070341a0bf37ab81c0cd66ae8deae070355aaca652d11eae0702b49eae07029c9eae0702809e8e0702689e8e0702549e6e07023c9e4e0702289e0e0702149dee0702009dee0701f09e0e0701dc9e4e0701cc9e8e0701bc9ece0701ac9f0e0701a09f2e0701949f4e0701889f4e0701809f4e0701789f2e0701709f2e0701689f0e0701609eee07015c9ece0701549eae0701509e8e0701489e4e0701449e0e0701409dce07013c9d8e0701389d2e0701349cee0701309c8e07012c9c04a16e1285ae49168924594491619245784915b1245dce070361624a37bb81c0d256928dfee070339524b382b81c0ca53930e16e0703154c4d388b81c0c1531e8f44e48b381c0bb539ecf64f48e381c0b5541f0f850490b81c0bd5eaad56a25126532753a945e4ce0702f57a9a4d14d256e0702693454397b81c09b4d958e68e070271385839cb81c09d4e964e7ce0702793c5c3a1381c0a05017ce8ce07028542623a5381c0a351994e9ae0702954a693a8381c06e2aa381c0722abb81c0772ad381c07b2af381c07f2b0b81c0832b2381c0872b3b81c08b2b4b81c08e2b5b81c0922b7381c0952b8381c0982b9381c09b2ba381c09e2bb381c0a12bc381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨144,160,48,96,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26979 :=
  Segment.checked (readColumns 256 0x91b81c046290381c04428e381c04328cb81c04128ab81c040289381c03f287381c08f478f8e14e07023d1e3d383381c08e470f0e02e0702dd6e8e470f11fae0702dd6e8e470ed1f0e07033198b75ba391c3b579381c0d66b33198b75ba391c3b675b81c0d9670ecd9c85428ec99e3b16b8ec5c4e0700f09cee0700f09d6e0700f49dee0700f89e2e0700fc9e8e0701009ece0701049eee0701089f2e0701109f2e0701189f4e07011c9f4e0701249f4e07012c9f4e0701349f2e07013c9f0e0701489eee0701509eee07015c9ece0701649ece0701709ece07017c9eee0701889f2e0701949f6e0701a49fae0701b89fce0701cc9fee0701e49fee070200a00e070220a00e070248a00e070341a0bf5fa75200e07031188a8380381c0c8642c0e00e07032d96b53803f1f8f87c3c1e0e07033198b867fb81c0ce672ecdfef77bbbddee07033d9ebd57fbddeeef77b81c0d0682fd5fef77bbbddee070341a0c057fbbddee070345a2c247fbbddee070349a4cb65b0d5fcef77b81c0d369b3198c557ebb9dce07034da6cd66b195f8ee77381c0d46a3399cc857d3b5dae070355aad0683295f0ec76381c0d76bb49a4cd57aba9d4e070361b0d46a3415e0e0703549cae070374800000000000000172af164a8c5a29d16c2645bc96171b81c093273b81c091275b81c090277b81c08f279b81c08e27bb81c08d27d381c08e27eb81c08e280381c08f281b81c090283381c091284381c092285b81c093286b81c095287b81c096288b81c09828a381c09a28b381c09c28bb81c09f28cb81c0a128db81c0a428eb81c0a728fb81c0aa290381c0ae291381c0b2291b81c0b629240a04e0702ece4b0281381c0c0392c0a04e070318e4b02813c5e2e070339248e671b81c0d939241e0eeb2923b4646e070374a44e070358a40e070344a3ee070334a3ce070324a3ae070318a36e07030ca34e070300a32e0702f4a2ee0702eca2ae0702e4a28e0702dca24e0702d8a20e0702d0a1ce0702cca18e0702c8a12e0702c4a0ee0702c0a0ae0702c0a04e0702c09fee0702bc9f8e0702c09f2e0702c09ece0702c09e6e0702c49dce0702cc9d2e0702d49c8e0702e49bcbd169b184000000000000000000001dae0703609e6e0703509eee0703489f4e0703409f8e07033c9fce0703389feef77b81c0cd37fbbddee070334dfcef77b81c0cc37ebb9dce070330df4ed76b81c0cd37b3c1e0eb75b81c0cd479bc1e0ee773a5d2e0703355e4e0703389e2e07033c9e0e0703409e0e0703457aac377381c0d265a7cddae07035daed56ab4da6ce672ed7696776381c0d66b33198b85c23d5d4e07036db6d96cb59accb65ad56a8a774381c0db6db55aac964ac96484672b81c0dd6eb69b4d46a32190b058201dc6e0701ec9c6e0701dc9cae0701d09cee0701c49d0e0701bc9d2e0701b49d2e0701ac9d4e0701a49d4e07019c9d4e0701989d2e0701909d2e0701889d0e0701849cee07017c9cce0701789cae0701749c6e07016c9c4e0701689c05916e9605b45716b95c5a45616695458e551609545765415a9505d8e0703615e5537ab81c0d355954df6e07033d5056380b81c0cb53158e0ee0703214857386381c0c3529fcfe58488b81c0bf529fcfe5848ab81c0ba53201005948d381c0b254205026e3716963ee0702fd7eaf57a793c5b591b81c09e4f170e50e07027d3e5d396381c09f4f978e62e070281406039b381c0a150988e76e07028944643a0381c0a351998e88e07029148683a4b81c06b2a6b81c06e2a8b81c0712aab81c0732acb81c0762aeb81c0782b0381c07b2b2381c07d2b3381c0802b4b81c0832b6381c0862b7381c0892b8381c08d2b9b81c0902bab81c0932bbb81c0962bc381c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨144,160,48,96,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26817 :=
  Segment.checked (readColumns 256 0x244e070108a3ee070100a38e0700fca30e07023d1e3d38ab81c08e470f0e22e0702391c3b386b81c08d468e8e14e0702351a39383381c0b65b2311838480b81c0b65b231183747eb81c0b65b231183747c381c0cb65b0582b65b22d1661308d9de4e0703499436375b81c0d965a05023646620502362670d85aa361700dc5cce0700dc9d4e0700e09dce0700e49e2e0700e89e6e0700ec9eae0700f09eee0700f49f0e0700fc9f0e0701009f2e0701089f2e0701109f2e0701189f0e0701209f0e0701289eee0701309ece07013c9ece0701449ece0701509ece07015c9eee0701649f2e0701709f6e0701809fae0701909fce0701a0a00e0701b8a00e0701d0a02e0701e8a04e070208a04e07022ca04e0703399cbb5da55204e07030180a0381381c0c562aa4e04e07032190af3813f5faf97cbc5e2e07032994b36813e5f2f178b81c0cb65ad9604f97cbc5e2e0703359ab9581bc5e2e0703399cbb481bc5e2e0703399cbc481bc5e2e07033d9ebe4813c5e2e070341a0c0480bc1e0e070345a2c24803c1e0e070349a4c447fbbddee07034da6c647ebb9dce070351a8c847d3b5dae070359accb47bbadd6e070361b0cf478b81c0d4272b81c0dd2000000000000000006328c59e9d16b2645b89617024c5cce0702449d4e0702409dce07023c9e4e0702389ece0702389f2e0702389f8e07023c9fee070240a04e070244a08e070248a0ee07024ca12e070250a16e070258a1ce070260a20e070268a24e070270a28e070278a2ae070284a2ee07028ca32e070298a36e0702a8a3ae0702b4a3ee0702c4a410080381c0b539040200e0702e8e430080381c0c0390c0200e070318e4100803c1e0e0703392411188c0e06e771b81c0d958fc1a0ced28f3b863ae018e381c0d728db81c0d228cb81c0ce28c381c0cb28bb81c0c828ab81c0c528a381c0c2289381c0c0288b81c0be287b81c0bc286b81c0ba285b81c0b9284b81c0b8283b81c0b7282b81c0b6281381c0b627fb81c0b527eb81c0b527d381c0b527b381c0b5279b81c0b6277b81c0b7275b81c0b9273b81c0bb2702fc5aec6100000000000000000000000077381c0d727a381c0d427c381c0d127e381c0cf27fb81c0ce280b81c0cd2813c5e2e070330e06f178b81c0cb381bc5e2e07032ce06f178b81c0cb380bc1e0e07032cdfaee77381c0cc37bbc5e2eb75b81c0cc47a3c5e2ef77ba9d4e0703355e4e07035daed269341a0cd578b81c0d76bb4da6d168b3972b0678b81c0d06833198c864301809f677b81c0d76bb4da6ce672ed7696677381c0d66b33198b85c23d5d8e070359accb65ad56a89575381c0db6db55aac964ac96484674381c0da6d351a8c8642c1607f673381c0dd6eb69b4d46a31d8ead569e9dc6e0701d89c6e0701c89cae0701bc9cce0701b09cee0701a89d0e0701a09d0e0701989d0e0701949d0e07018c9d0e0701849d0e07017c9cee0701789cce0701709cae07016c9c8e0701689c6e0701649c05716f9585ba5616d1545ae5416994c59e531651485885215f144570511589485dae070361565237ab81c0d35394cdf8e07033d4653381381c0cb50150e0ee07031d3c55386b81c0c34e958e22e0702fd387a3d15d22ce0702ed3a7b3d961236e0702d93a7b3d965240e0702c13c7c3e1acd65a592381c0a850a653290481f8fc5b694b81c09e4f170e5ce07027d3e5e399381c0a05017ce6ee070285426139e381c0a25118ce82e07028d46663a3381c0a4521a0e96e0702994c6c3a7b81c06f2a9b81c0732abb81c0762adb81c0792afb81c07b2b1b81c07d2b3381c0802b4b81c0832b6381c0852b7b81c0882b8b81c08c2ba381c08f2bb381c0922bc381c0952bd381c0982be381c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨144,160,96,120,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 27945 :=
  Segment.checked (readColumns 256 0x94381c05d292b81c05b290b81c05a28f381c05828d381c05728b381c056289381c055286b81c054284b81c054282381c05327fb81c05227cb81c0994c948de6e0702f57a994c9491d6e07033d9ebd5ea65325256d1485b252171381c052275381c053277b81c05427a381c05427c381c05527e381c05627fb81c058281381c059282b81c05a283b81c05c284b81c05d285b81c05f286b81c061287b81c063288381c065288b81c067289381c069289b81c06b28a381c06e28ab81c07028ab81c07328ab81c07528ab81c07828a381c07b28a381c07e289b81c082288381c087286b81c08b284b81c090282b81c095280b81c09a27eb81c09f27d381c0a427bb81c0aa27a381c0af279381c0b5278381c0ba277b81c0bf277381c0c4277381c0c8276b81c0cb276b81c0cf276381c0d1275b81c0d3275381c0db6db54dd2e07036db6d6374381c0d8273b81c0d9272b81c0db20000000000000006dacc5c4e0702ac9cee0702989d8e0702889e0e07027c9e8e0702709f0e0702689f8e0702649fee070260a06e07025ca0ce070258a14e070258a1ae070258a20e070258a26e07025ca2ae070260a30e070264a34e070268a3ae07026ca3ee070274a44e070278a48e070280a4ce070288a50e070290a54e070298a58e0702a0a5ce0702aca60e0702b8a62e0702c4a66e0702d0a6ae0702e0a6ce0702eca70e070300a72e070314a750d86b81c0ca39dc361af67b381c0d149dc361af67b3add6e572b81c0da69e394678e619e381c0d729e381c0d029db81c0cb29db81c0c629db81c0c229db81c0bd29d381c0b929d381c0b629cb81c0b229cb81c0af29c381c0ab29bb81c0a929b381c0a629a381c0a4299b81c0a1299381c09f298381c09d297b81c09b296b81c099295b81c098295381c096294381c094293381c093292381c092291381c09128fb81c09028eb81c08f28d381c08f28bb81c08f28ab81c08e289381c08e287b81c08e286381c08f284b81c08f283381c08f281b81c090280381c09127e381c09227cb81c09327b381c094279381c096277b81c098275b81c09a273b81c09c271381c09f26da8858ca71000074381c0dc277381c0da279b81c0d827b381c0d627d381c0d427e381c0d327fb81c0d2280b81c0d2281b81c0d2282381c0d2282b81c0d2283381c0d3283b81c0d4283b81c0d5283b81c0d7283381c0d8282b81c0d8281381c0d927c3bdcce070368dcae07036c9c8e07036c9c6e0703749c4e07037880194aa1692905b09f16f26c5c098172381c095273381c092274381c08f274b81c08c275b81c08a275b81c087276381c085276381c083276381c081275b81c07f275b81c07d275381c07b274381c079273b81c078272381c076271381c07526e9cc5a6721659c458e701621bc5cee070371889a4d1bd1dce07036188994c9b91e8e07034d886e37cb81c0cc629b4dfce07031188a7539b5204e07030d86a6531b120ee0702994c6c385b81c0a7539b4e1ee07029d4e6d389b81c06e28bb81c06f28db81c07028fb81c071291b81c072293b81c073295b81c074297b81c075299b81c07629b381c07729d381c07829f381c07a2a0b81c07b2a2381c07c2a4381c07e2a5b81c07f2a7381c0812a8381c0832a9b81c0852aab81c0872abb81c0892ad381c08c2ae381c08e2af381c0902b0381c0932b1381c0952) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨144,160,120,144,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 27712 :=
  Segment.checked (readColumns 256 0x93381c05e292381c05c290b81c05a28eb81c05928d381c05728b381c056289b81c054287381c053285381c052282b81c051280381c05127d381c0984c140de8e0702f178984c1411d8e0703399cbc5e261305056da552a4f26c9405c4e0701409d6e0701409e0e0701449eae0701489f2e0701489fae07014ca02e070150a08e070158a0ee07015ca14e070160a18e070168a1ee07016ca22e070174a26e07017ca2ae070184a2ce07018ca30e070194a32e07019ca34e0701a4a36e0701aca38e0701b8a3ae0701c0a3ae0701cca3ce0701d8a3ce0701e4a3ce0701f4a3ae070204a38e070214a34e070224a2ee070234a26e070248a1ce070258a14e07026ca0ae070280a00e0702909f8e0702a49f2e0702b89ece0702cc9e6e0702dc9e2e0702f09dee0703009dce0703109dae0703209d8e0703309d6e07033c9d4e0703489d0e0703549cee07035c9cae0703689c0de10000000000000000006e2e05c6e0702c09d2e0702ac9dce07029c9e4e0702909ece0702889f6e0702809fce07027ca04e070278a0ce070278a12e070278a18e07027ca1ee07027ca24e070280a28e070284a2ee070288a34e07028ca38e070290a3ce070298a42e07029ca46e0702a4a4ae0702b0a4ee0702b8a54e0702c0a58e0702cca5ce0702d8a5ee0702e4a62e0702f4a66e070304a68e070318a6b0a85381c0cb39b42e16f57ab81c0d149bc2e16f57aba9d4e572b81c0da69c394670e619c381c0d729c381c0d129c381c0cc29c381c0c729c381c0c329c381c0be29c381c0ba29c381c0b729c381c0b329bb81c0b029bb81c0ac29b381c0a929ab81c0a629ab81c0a329a381c0a1299b81c09e299381c09c298381c09a297b81c098297381c096296381c094295381c092294381c091293b81c08f292b81c08e291381c08d290381c08c28eb81c08c28db81c08b28c381c08b28ab81c08a289b81c08a288381c08a286b81c08a285381c08a283b81c08a282381c08b280b81c08b27eb81c08c27d381c08c27bb81c08d279b81c08e277b81c090275b81c091273b81c092271b81c09426ca5459297160a645769c15ba805d4e07037160a8378381c0d827ab81c0d527d381c0d227f381c0cf280b81c0cd282381c0cb283b81c0c9285381c0c8286381c0c7287381c0c7288381c0c7289381c0c728a381c0c828ab81c0c928b381c0cb28c381c0cd28cb81c0cf28d381c0d128db81c0d328e381c0d628e381c0d928eb81c0dc28eb8063ae618dbb462cf610000061aa4596a2168a745aa9916ca585b89316f2405be8d16fa2c5be8816fa185ba8416da085ae801689fc5947d1631ec5847a15f9e45cce0703717a78376381c0d95ea693477478b81c0d65f1dcdece0703497c7637d381c0cc5f1d4dfee0703198cb95caad5675581b81c0c562aa95474483b81c0aa551d0e16e0702a95474387b81c0aa551d0e26e0702ad567538bb81c07628db81c07728fb81c077291b81c078293b81c079295b81c07a297b81c07b299b81c07c29b381c07d29d381c07e29f381c07f2a0b81c0802a2b81c0812a4381c0822a5b81c0842a7381c0862a8381c0882a9b81c08a2aab81c08c2ac381c08e2ad381c0902ae381c0922af381c0942b0381c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨144,160,96,120,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27482 :=
  Segment.checked (readColumns 256 0x250e070154a4ae07014ca42e070148a3ae070140a34e07013ca2ce070138a24e070130a1ce07012ca12e070128a08e0702552a4a37fb81c0954a924df4e0702ed76954a9251e6e0702e974944a1211d8e0703359aba5d251284856b9205aa8f479209ba48174381c049277381c04a279381c04a27b381c04b27d381c04c27eb81c04d280381c04e281381c04f282b81c051283b81c052284b81c054285381c056286381c058286b81c05a287381c05c287381c05e287b81c060287b81c063287b81c065287381c068287381c06b286b81c06e285b81c071285381c074284381c078282b81c07d281381c081280381c08627eb81c08b27db81c09127cb81c09627c381c09c27b381c0a227ab81c0a827ab81c0ae27ab81c0b427a381c0b927a381c0bd279b81c0c1279381c0c5279381c0c8278b81c0ca278381c0cd277381c0d86c33cddae070365b2d13763a5d2e673381c0da6d34d5d4e773b95cae07036db6d6573b81c0d9271381c0de2000000000000000067ad05b4ab1702945cce0702849d6e0702789dee07026c9e6e0702689eee0702609f6e07025c9fce070258a04e070258a0ae070258a10e07025ca16e07025ca1ae070260a20e070264a24e070268a2ae07026ca2ee070274a34e070278a38e070280a3ce070288a40e070290a44e07029ca48e0702a4a4ce0702b0a50e0702bca54e0702c8a56e0702d8a5ae0702e8a5d0783b81c0be397c1e0ee07030ce610884381c0c9398c2210f47a381c0d0498c2210f47a3a9d4e572b81c0da698b9c662e8198b81c0d9298b81c0d2298381c0cd298381c0c8298381c0c4297b81c0c0297b81c0bc297b81c0b9297381c0b5297381c0b2296b81c0af296381c0ac295b81c0aa294b81c0a8294381c0a6293b81c0a4292b81c0a2292381c0a0291381c09e290381c09d28fb81c09b28eb81c09a28db81c09928cb81c09828bb81c09728a381c097288b81c096287b81c096286381c096284b81c096283381c097281b81c097280b81c09827eb81c09827d381c09927bb81c09b27a381c09c278381c09e276b81c0a1274b81c0a3272b81c0a72702ac5b2b210000000075381c0db278381c0d827ab81c0d627cb81c0d527eb81c0d4280381c0d3281b81c0d3283381c0d2284381c0d2285381c0d2286381c0d2287381c0d2288381c0d3288b81c0d3289b81c0d428a381c0d528ab81c0d528b381c0d628bbedf6ed76b99cce07035d62eed73b81c0d938c3d9cce070368e32fc72b81c0db38cc01c6e070374e330471381c0de6228522d0866a689a49616ba485b48f16ea305c08a171381c087271b81c085272381c083272b81c080273381c07e273381c07c273381c07b273381c079272b81c077272b81c075272381c074271b81c0722701c45be7016d9bc5ae6d1681b05926b1619ac57c6a15d1a85d0e07036d6c69377b81c0d85a1a4deae070351668e471a51f4e070345668e471a51fee070335668e471a5206e070321668e471f0f869584381c0c15a2c160ab55a89448f479a9e18e07030d86b45a2954a6a588381c0c361a954a6a48ab81c0a6531ace32e0702994c6c38eb81c0a7539b4e42e0702a1506f392b81c070294b81c072296b81c073299381c07529b381c07629d381c07829eb81c07a2a0b81c07b2a2b81c07c2a4b81c07e2a6381c07f2a8381c0812a9b81c0832ab381c0852ac381c0872adb81c0892af381c08b2b0381c08d2b1381c08f2b2b81c0912b3b81c0932b4b81c0962) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨144,160,120,144,49152,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 26920 :=
  Segment.checked (readColumns 256 0x24ce070158a46e070150a40e070148a3ae070140a34e07013ca2ce070134a26e070130a1ee070128a14e070124a0ae0702512848380381c0944a120df4e070251284737a381c0ba5d2512847476381c0cd66ae97493499195ae4616b1185bc46174b81c047277b81c047279b81c04827bb81c04827db81c04927fb81c04a281381c04b282b81c04c284381c04e285381c04f286381c051287381c052288381c054288b81c056289b81c05828a381c05a28ab81c05c28ab81c05f28b381c06128b381c06428b381c06628b381c06928ab81c06c28ab81c06f289b81c073288b81c077287381c07b285b81c080284381c084282b81c089281381c08e27fb81c09327eb81c09827db81c09d27cb81c0a327bb81c0a827b381c0ad27ab81c0b227a381c0b7279b81c0bb279381c0bf278b81c0c3278381c0c7277b81c0ca276b81c0cd276381c0d0275381c0d3273b81c0d7271381c0de2000000000000000000006a2d45bcad172381c0a8274b81c0a5277381c0a2279381c0a027b381c09f27d381c09e27eb81c09e280b81c09e282381c09e283b81c09f285381c0a0286b81c0a0287b81c0a1289381c0a328a381c0a428bb81c0a628cb81c0a828db81c0aa28eb81c0ac290381c0af291381c0b1292381c0b5293381c0b8293b81c0bc294c1208e070300e550582b81c0c5395c160ae070328e5906833cde6e07034525906833cde6e974b91c8e070369a5ae7196ba465ae070368a5ae07034ca5ae070338a5ae070324a5ae070314a5ae070304a5ae0702f4a58e0702e8a58e0702d8a58e0702cca56e0702c0a56e0702b4a54e0702a8a54e0702a0a52e070294a50e07028ca4ee070280a4ce070278a48e070274a46e07026ca42e070264a3ee070260a3ce07025ca38e070254a34e070250a2ee07024ca2ae07024ca26e070248a20e070248a1ae070248a16e070248a10e070248a0ae070248a04e0702489fee07024c9f8e0702509f2e0702549ece0702589e4e07025c9dee0702649d6e07026c9cee0702749c6e0702809bca316aaa0574b710000075b81c0da279381c0d827c381c0d627eb81c0d4280b81c0d2282b81c0d1284381c0cf286381c0ce287b81c0ce289381c0cd28ab81c0cd28bb81c0cd28d381c0cd28e381c0ce28f381c0cf290381c0d0291381c0d1292381c0d2293381c0d4294381c0d6294b81c0d8295b81c0da296381c0dc296b81c0de29739065ae9195bb8650f5191bf576a428cc2d809e26226859096165a4859c8f168a305a68a16a2205aa8516b20c5ac8216b2005aa7e16a1f05a27b1671e4594781629dc5807615e1d4570741599cc5d0e07036d5e73377381c0d8561ccde6e070355567337bb81c0d3551ccdf8e07033d548f479cd200e0703315473382381c0c8552391c80401c9610e07030d5472386381c0bd551c8e20e0702cd5ea050245227358a381c0aa5523d1e7348c381c0aa5523d1e7448e381c0ab559d8e40e0702b15877392381c079294b81c07a296b81c07c298b81c07d29ab81c07e29cb81c07f29eb81c0802a0b81c0812a2b81c0822a4b81c0832a6b81c0852a8381c0862a9b81c0882ab381c08a2acb81c08c2ae381c08d2af381c08f2b0b81c0912b1b81c0932b3381c0952b4381c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨144,160,144,168,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27549 :=
  Segment.checked (readColumns 256 0x92381c060291381c05e28fb81c05c28e381c05a28c381c05828ab81c057288b81c055287381c054284b81c053282b81c052280381c05127d381c0984c140de8e0702f178984c13d1d8e0703399cbc5e25d2e4e56d9385b24e171b81c04e275b81c04f278b81c04f27b381c05027d381c05027f381c051281381c052283381c053284b81c054286381c055287b81c057288b81c05828a381c05a28b381c05c28c381c05d28d381c05f28e381c06128eb81c06328fb81c065290381c068291381c06a291b81c06d292381c06f292b81c072293381c075293b81c078293b81c07c293381c080293381c083292b81c087291b81c08c291381c09028fb81c09428e381c09828b381c09d287381c0a1283381c0a6280b81c0aa27e381c0af27c381c0b327ab81c0b8279381c0bc277b81c0c0276b81c0c5276381c0c9275381c0cd274b81c0d1273b81c0d5272b81c0d927037840000000000000000000001b2bf171b81c0b6274b81c0b0277381c0ad279b81c0ab27bb81c0a927db81c0a827fb81c0a8281b81c0a7283381c0a7284b81c0a8286381c0a8287b81c0a9289381c0aa28ab81c0ab28c381c0ac28d381c0ae28eb81c0af28fb81c0b1291381c0b4292381c0b6293381c0b9294381c0bc295381c0bf296381c0c329741e0ee07031ce5f0783b81c0cc39842210f47a381c0d2498c2210f47a3a9d4e572b81c0db699394666e6199b81c0d8299b81c0d229a381c0cd29a381c0c829a381c0c429a381c0c029a381c0bc29ab81c0b829ab81c0b529a381c0b129a381c0ae29a381c0ab299b81c0a8299b81c0a5299381c0a2298b81c09f298b81c09d298381c09a297b81c098297381c096296b81c093295b81c091295381c08f294381c08e293381c08c292381c08b291381c08a290381c08928eb81c08928db81c08828c381c08728ab81c087289b81c086288381c086286b81c086285381c086283b81c086282381c086280381c08627eb81c08727d381c08727b381c088279b81c088277b81c089275b81c08a273381c08b2702305a08d163a345848f160a445d6e07036d84ab55a4d1e4e07035d86ac562511f0e070349889637e381c0cd62a5ce02e07033d9ec6632f57a99582b81c0bd5ea68e10e0702f97c9c386381c0bf5fa78e1ee07030180a0389381c0c26128ce28e07030d86a638bb81c0c562aa4e32e0702b4a36e0702c0a3ae0702cca3ee0702d8a42e0702e0a46e0702eca4ae0702f4a4ce0702fca50e070308a52e070310a54e07031ca56e070328a58e070338a58e070344a56e070354a54e070364a50e070378a4ae41903b4632f910000000005ba945789f15f26857e9715f24c57a9015e2385748b15ba2456888172b81c0dd5921cdd4e0703696286377381c0d858a6d3685479381c0d55926d368347b381c0d259a08df4e070339688037f381c0c95a1fce04e07030d6cb0582a5529b4d9fda0ce07032190af579f9212e0702bd5e7e386b81c0af579f8e22e0702c1607f38ab81c07f28cb81c08028eb81c080290b81c081292b81c081294b81c082296b81c082298b81c08329ab81c08429cb81c08429eb81c0852a0b81c0862a2b81c0872a4381c0892a5b81c08a2a6b81c08c2a8381c08e2a9b81c08f2aab81c0912ac381c0932ad381c0952ae381c0972af381c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨144,160,168,192,32768,49152⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27078 :=
  Segment.checked (readColumns 256 0x90b81c06228fb81c06028e381c05e28cb81c05d28b381c05b289b81c059288381c057286381c056284381c054282381c05327fb81c05227d381c0994c944de8e0702f178984c1411d8e0703399cbc5e261304f56d93c5b2944a1389c6e0701389d6e0701389e2e0701389eee07013c9f6e07013c9fee070140a06e070144a0ee070148a14e07014ca1ce070150a22e070154a26e070158a2ce070160a30e070164a36e07016ca3ae070174a3ee07017ca42e070184a46e07018ca48e070194a4ce07019ca4ee0701a8a52e0701b0a54e0701bca56e0701c4a5ae0701d4a5ae0701e0a5ae0701f0a5ce0701fca5ce07020ca5ce07021ca5ae07022ca5ae07023ca5ae07024ca5ae07025ca58e070270a59198cc1a0ce070281259198cc1a0ce070291255178bc160ae0702a524f1482b81c0ad390c69fce0702c8df2e0702d89eae0702ec9e2e0702fc9dce0703109d8e0703249d2e0703349cee0703489cae07035c9c0de1000000000000000000000000000702fc5cee0702e89d8e0702d89e2e0702d09ece0702cc9f4e0702c89fce0702c4a04e0702c4a0ae0702c4a10e0702c8a18e0702c8a1ee0702cca24e0702d0a2ae0702d8a2ee0702e0a34e0702e8a3ae0702f0a3ee0702fca44e070308a490281381c0c539340e06e070324e4f0381b81c0cd394c1208f279381c0d34954160af2793a5d2e472381c0db695b94658e7196381c0d9296b81c0d3297381c0ce297381c0ca297b81c0c6297b81c0c2298381c0be298381c0ba298381c0b7298381c0b3298381c0b0298381c0ad298381c0aa298381c0a7297b81c0a4297b81c0a1297381c09f296b81c09c296b81c09a296381c097295b81c095295381c093294b81c091294381c08f293381c08d292381c08b291b81c08a290b81c08828fb81c08728e381c08628d381c08528bb81c08528ab81c084289381c084287b81c083286381c083284b81c083283381c083281b81c08227fb81c08327e381c08327c381c08327ab81c083278b81c083276b81c084274381c084271b81c08526b2145948616321858c87175b81c0db642a55289479b81c0d564aa9549a4d2295f2e070359acd168b399ccb65b2592c66330582b65b22e9fee07032d96b65b231206e07033198b75ba35210e0702dd6e8e386381c0b85c23ce1ee0702e57291389b81c0ba5d24ce2ce0702ed769538cb81c0bc5e25ce38e0702f57a9938f381c0be5f270e42e070278a46e070284a4ce070290a50e070298a54e0702a4a58e0702aca5ce0702b8a60e0702c4a64e0702cca66e0702d8a68e0702e4a6ce0702f4a6ce070304a6ce070310a6ce070320a6ae070330a68e07033ca64e07034ca62e07035ca5ce07036ca56e0193ba0644f218bc0c400000000000001c8e0703749d0e0703689d6e0703649dce07035c9e2e0703549eae07034c9f0e0703409f6e0703349fee0703294094381381c0c551244e0ce070301469f4fa693490585381c0b85326d368f487381c0b85c23ce24e0702e1708f38b381c08f28d381c08e28f381c08d291381c08d293381c08d295b81c08c297b81c08c299b81c08c29c381c08c29e381c08c2a0381c08d2a1b81c08e2a3381c0902a4b81c0912a6381c0922a7b81c0942a9381c0952aa381c0972abb81c0992acb81c09b2adb81c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨144,160,144,168,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 28631 :=
  Segment.checked (readColumns 256 0x93b81c056292381c054290b81c05228f381c05028db81c04e28bb81c04d289b81c04b287b81c04a285b81c049283b81c048281381c0944a11cdf8e07024d264637ab81c0ba5d24d2645476b81c0cd66ae97493499155b28f479109b08e471109c045175381c045278381c04527ab81c04627d381c04627f381c047281381c048282b81c049284381c04a285b81c04b287381c04d288b81c04e289b81c05028ab81c05128bb81c05328cb81c05528db81c05728eb81c05928f381c05b290381c05d290b81c060291381c062291b81c065292381c067292b81c06a292b81c06e292b81c071292381c075291b81c079290b81c07d28fb81c08128e381c08528bb81c089289381c08e286381c092284381c097282381c09c280381c0a027eb81c0a527db81c0aa27cb81c0ae27bb81c0b327ab81c0b827a381c0bc279381c0c1278381c0c5277381c0ca275b81c0ce274381c0d4271381c0dd20000000000000000000000662f05b2b21702b05cee0702a49d8e07029c9e2e0702949eae0702949f2e0702909fae070290a00e070290a08e070290a0ee070294a14e070298a1ae07029ca20e0702a0a24e0702a4a2ae0702aca2ee0702b4a34e0702bca38e0702c4a3ee0702d0a42e0702d8a46e0702e8a4ae0702f4a4ee070304a530482381c0c63954160ae07032ce570582bc9e4e07034525906833cde6e974b91c8e070369a5b0984b98a5ae7197381c0d9297381c0d3297381c0ce297381c0c9297b81c0c5297b81c0c1297b81c0bd297b81c0ba297b81c0b6297b81c0b3297381c0b0297381c0ac297381c0a9296b81c0a7296b81c0a4296381c0a1295b81c09e295381c09c294b81c09a294381c097293b81c095293381c093292b81c091291b81c08f290b81c08e28fb81c08d28eb81c08c28d381c08b28c381c08a28b381c089289b81c089288381c088287381c088285b81c088284381c087282b81c087281381c08827fb81c08827e381c08827c381c08927ab81c089278b81c08a277381c08b275381c08b272b81c08c2702385b08f166a4058a9215f25057297177381c0d95a26cdece0703595ea037e381c0d2281381c0ce283381c0cb285b81c0c7287b81c0c3289b81c0c028b381c0be28cb81c0bc28e381c0bc28fb81c0bc291381c0bc292381c0bc293b81c0bd294b81c0be295b81c0c0296b81c0c1297b81c0c3298b81c0c4299b81c0c629a381c0c829b381c0cb29bb81c0cd29c381c0d029cb81c0d329c381c0d629bb81c0da29b381c0de29ab8c664e9197bc0656f8192c0440162a315ca6c57c961612485888e16322c58e89163a1858e84163208588801611f857e7c15d9ec56c7a174381c0db591e8ddce07035d5e79379b81c0d4569e0deee0703455a7837db81c0ce5724d267747fb81c0cb57a4d2676481b81c0c758a4d2684421d560ee0703096475385b81c0c562ae170aa551d161ee0702a95474389b81c0aa551cce30e0702a9547438e381c0aa551d0e40e0702ad5675392b81c075294b81c076296b81c077299381c07829b381c07929d381c07a29fb81c07b2a1b81c07d2a3b81c07e2a5b81c07f2a7381c0812a9381c0832aab81c0852abb81c0872ad381c0892aeb81c08b2afb81c08d2b1381c0902b2381c0922b3381c0942b4381c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨144,160,144,168,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 28220 :=
  Segment.checked (readColumns 256 0x93b81c051292381c04f290b81c04e28f381c04c28db81c04a28bb81c04828a381c047288381c046285b81c044283b81c0924910ce04e070245224237e381c09148904deae0702e57291489051dae07033198b85c241204056c1005ac4016f9005d2e0701009dee0701049e8e0701049f2e0701089fae070108a00e07010ca08e070110a0ee070114a14e070118a1ae070120a1ee070124a24e07012ca28e070130a2ce070138a30e070140a32e070148a36e070150a38e070158a3ae070164a3ce07016ca3ee070178a3ee070180a40e07018ca40e070198a40e0701a4a3ee0701b4a3ae0701c4a36e0701d0a30e0701e0a28e0701f4a22e070204a1ae070214a14e070228a0ce07023ca08e07024ca02e0702609fee0702749fae0702889f6e07029c9f4e0702b09f0e0702c09eee0702d49eae0702e89e6e0702f89e2e07030c9dee0703209d8e0703309d2e0703489c4e0703708000000000000000000000019ab816cabc5c0aa173381c0a8275b81c0a6278381c0a527a381c0a427c381c0a427db81c0a427fb81c0a4281381c0a4282b81c0a5284381c0a6285b81c0a7286b81c0a8288381c0aa289b81c0ac28ab81c0ae28c381c0b028d381c0b328e381c0b628fb81c0b9290b81c0bc29140602e070300e490281381c0c5392c0a04e070328e4d0381bc5e2e07034524d0381bc5e2e874391c8e070369a4ee81943a4650e070368a50e070350a50e07033ca52e07032ca52e07031ca52e07030ca52e0702fca52e0702eca52e0702e0a52e0702d4a52e0702c4a50e0702b8a50e0702b0a4ee0702a4a4ee070298a4ce07028ca4ce070284a4ae070278a48e070270a46e070268a44e070260a42e070258a3ee070250a3ce070248a38e070244a34e070240a2ee07023ca2ae070238a26e070238a20e070234a1ce070234a16e070230a10e070230a0ce070230a06e070230a00e0702309fae0702309f4e0702349ece0702349e6e0702389dee07023c9d8e0702409d0e0702449c8e0702489be9416c25459c97161a645769c15928441dce0703649eee0703549fce070348a06e070340a10e070334a1ae07032ca22e070320a2ae07031ca32e070314a38e070310a3ee07030ca44e07030ca4ae070308a50e070308a56e07030ca5ae07030ca60e070310a64e070314a68e07031ca6ce070320a70e070328a74e07032ca76e070334a78e07033ca7ce070348a7ce070354a7ce070360a7ae07036ca7ae019db90672e919bbbc668f51983f46530757a8096a9915d25057a901602345848a16221c58885162a08588801619fc5847d1601ec57c7a15d9e056e771591dc5d2e0703695a76377b81c0d6549d8de8e07034d4c7637c381c0d0529d4df8e0703354875380381c0cb521d4e08e07031d4c8d469d1210e0703114e74386381c0bf542391c81409e8f473688381c0b9551cce2ae0703158aaa551cd232e0702a9547338eb81c0aa551cce42e0702a95474393381c0ab559d4e54e0702ad5676397b81c07729a381c07829c381c07929eb81c07a2a0b81c07c2a2b81c07d2a4b81c07e2a6b81c0802a8b81c0812aab81c0842ac381c0862adb81c0882aeb81c08a2b0381c08c2b1b81c08e2b2b81c0902b4381c0922b5381c0952b6381c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨144,160,168,192,49152,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 28143 :=
  Segment.checked (readColumns 256 0x92381c058290b81c05628f381c05428e381c05228c381c05028ab81c04f289381c04d287381c04c285381c04a282b81c049280b81c0944a120df6e070251284737ab81c0ba5d24d2646476b81c0cd66ae97493499b0d84566c9145b0451701105d4e0701109e0e0701109ece0701149f4e0701149fee070118a06e07011ca0ce070120a14e070124a1ae070128a20e07012ca26e070130a2ae070138a30e07013ca34e070144a38e07014ca3ce070154a40e07015ca44e070164a48e07016ca4ae070174a4ee070180a50e070188a54e070194a56e07019ca58e0701aca58e0701b8a58e0701c4a58e0701d4a58e0701e4a58e0701f4a56e070204a54e070214a52e070224a50e070238a4d0381b81c092390c7239188c442210080381c097686b81c09b283b81c0a0281381c0a427f381c0a927d381c0ae27bb81c0b327ab81c0b8279b81c0bc278b81c0c1277381c0c7276381c0cc274381c0d2271381c0dd20000000000000000000000000006baec5c0b5173381c0b2276381c0b0278381c0af27ab81c0ae27cb81c0ad27e381c0ad280381c0ae281b81c0ae283381c0af284b81c0b0286381c0b2287b81c0b3289381c0b528ab81c0b728c381c0ba28d381c0bc28eb81c0c028fbfdfee07030ce410080381c0c739140602e070330e470180bc1e0e07034924902813c5e2e874391c8e07036da4ae71933a064ee070368a4ee070350a50e07033ca50e07032ca52e07031ca52e07030ca54e0702fca54e0702f0a54e0702e0a54e0702d4a54e0702c8a54e0702bca54e0702b0a54e0702a4a52e070298a52e07028ca52e070280a50e070278a4ee07026ca4ce070264a4ce07025ca4ae070250a46e070248a44e070240a42e070238a3ee070234a3ae07022ca38e070228a34e070224a2ee070220a2ae07021ca24e070218a20e070218a1ae070214a14e070214a0ee070210a08e070210a02e0702109fce0702109f6e0702109eee0702149e8e0702149e0e0702149d8e0702189d0e0702189c6e07021c9ba88168a205908916122857e8c177381c0d95e238deee0703557aa753a411fce07034182aa5524d208e07032588ad56a854295584b81c0ce672ed76a954a814096686b81c0bc5e260e24e0702f57a9938b381c0bd5ea68e34e0702f97c9b38eb81c0bf5fa74e40e070301809f391b81c0c160a84e4ce07030984a4394b81c0a6296381c0a9297b81c0ab298b81c0ae299b81c0b029ab81c0b229c381c0b429cb81c0b629db81c0b829eb81c0ba29f381c0bd2a0381c0c02a0b81c0c42a0b81c0c72a0b81c0ca2a0381c0ce2a0381c0d129fb81c0d529f381c0d929e381c0dd29d388670e719abb8662f51963fc6450c10000000054a605569315524454890173b81c0db4fa44dd8e07035d3492378381c0d54b24cde6e070349289237bb81c0d04b238df4e070339308b37f381c0cb4e220e02e0703214086382b81c0c55120ce12e0703054881386b81c0bd53200e22e0702d5529f4fa51287f58ab81c0b058261307f48cb81c0b058261307f48eb81c0b0581fce44e0702c16080393381c080295b81c081298381c08129a381c08229cb81c08329eb81c0842a1381c0842a3381c0852a5381c0872a7381c0892a8b81c08b2aa381c08c2abb81c08e2acb81c0902ae381c0922afb81c0942b0b81c0962b1b81c0982b3381c09a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨144,160,168,192,57344,65536⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 27081 :=
  Segment.checked (readColumns 256 0x246e070150a42e070148a3ce070140a36e070138a30e070130a2ae070128a24e070124a1ce07011ca14e070118a0ce0702492444380b81c0924910cdf6e0702e57291489091eae0702e57291489091dae0703359ab95ca45224156ba31184026b1005be40174b81c040278381c04027ab81c04027cb81c04127f381c041281381c042282b81c043284b81c044286381c045287b81c046289381c04728a381c04928b381c04a28cb81c04c28db81c04e28eb81c05028f381c052290381c054290b81c056291b81c059292381c05b292b81c05d293381c060293b81c063294381c066293b81c06a293b81c06d293381c071292381c075291381c07928fb81c07d28e381c08128bb81c086289381c08a286b81c08f284b81c093282b81c098281381c09d27fb81c0a227e381c0a727d381c0ab27c381c0b027b381c0b527a381c0ba279381c0bf278381c0c5276b81c0cb274b81c0d1271381c0dc200000000000000000000000000065b085b2b71702cc5cce0702c09d6e0702b89e0e0702b49e8e0702b49f0e0702b49f6e0702b49fee0702b4a04e0702b8a0ae0702bca10e0702c4a16e0702c8a1ae0702d0a20e0702d8a26e0702e4a2ce0702eca30e0702fca34fd7eb81c0c238dbf5fae07031ce3afe7f381c0cc38f3fdfeef77b81c0d248f395c6e070368e3ee91903a8642e070370a42e070358a44e070344a44e070330a46e070320a46e070314a48e070304a48e0702f8a48e0702e8a48e0702dca48e0702d0a48e0702c4a48e0702b8a48e0702aca48e0702a0a46e070294a46e07028ca44e070280a44e070278a42e070270a40e070264a3ee07025ca3ce070254a3ae07024ca38e070244a34e070240a30e070238a2ce070234a28e070230a24e07022ca20e07022ca1ae070228a14e070224a10e070224a0ae070224a04e0702249fee0702249f8e0702249f2e0702249ece0702249e4e0702289dee0702289d6e07022c9cee0702309c6e0702349ba8d16a23c59290160a445769315aa585dee0703655e9a37c381c0d553a88dfee070344a0ae070334a16e070324a1ee070314a28e070304a30e0702f0a38e0702dca40e0702d0a46e0702cca4ee0702cca54e0702cca5ae0702d0a60e0702d0a64e0702d4a6ae0702d8a6ee0702dca74e0702e0a78e0702e4a7ce0702eca80e0702f4a84e0702f8a86e070300a8ae07030ca8ce070318a8ce070324a8ce070334a8ce070340a8ae07034ca88e07035ca86e070368a84e01a0b8c67ee919e3bc672f519a3f465d0719046040000014e941542405508d1532305408c174381c0da4ca38ddae0703589e2e07034c9eae0703449f0e0703389f8e0703309fee070328a06e07031ca0ce070314a14e0703092886387381c0be4ba0ce24e0702e9328138b381c0b54da00e34e0702b93a8f47a0123ce0702c562994ca05246e0702c56281394381c0b158a08e5ae0702c96483398b81c08429b381c08529db81c0852a0381c0862a2381c0872a4b81c0872a6b81c0892a8b81c08a2aa381c08c2abb81c08e2ad381c0902aeb81c0912b0381c0932b1381c0952b2b81c0972b3b81c0992b5381c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨144,160,96,144,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 26791 :=
  Segment.checked (readColumns 256 0x94381c04c292b81c04a291381c04828fb81c04728e381c04528bb81c044289b81c043287b81c042285381c09148904e0ae0702412040380381c090480fcdf6e0702e17090480fd1e8e07033198b85c241203f576381c0d66b33198b85c241203f66aa29143e26a0fc5b83f173b81c03f276381c040278b81c04127ab81c04127c381c04227db81c04327f381c044280b81c046281b81c047282b81c048283381c04a284381c04c284b81c04e285381c050285381c052285b81c054285b81c056285b81c058285b81c05b285381c05d285381c060284b81c063284381c066283b81c069282b81c06d281b81c072281381c077280381c07c27fb81c08127f381c08727f381c08c27f381c09227f381c09927f381c09f27eb81c0a527eb81c0aa27e381c0af27db81c0b427d381c0b827cb81c0bb27c381c0bf27bb81c0c227ab81c0c427a381c0d46a31cde4e070355aaca378381c0d76bb34ddae070361b0d037539dcee572b81c0db6db555c6e07037480000000000000000000188b71692b05b6a61702885cce0702809d6e0702789e0e0702749e6e0702709eee0702709f6e0702709fce070274a02e070274a08e070278a0ee07027ca14e070280a18e070288a1ee07028ca22e070294a26e07029ca2ce0702a4a30e0702aca34e0702b8a38e0702c4a3ee0702d0a42e0702dca44e0702eca490281381c0bf392c0a04e070310e4d0381b81c0c939340e06f178b81c0d049340e06f178ba1d0e472381c0da693c2210e9293ba864ee07036ca4ee070354a4ee07033ca4ee07032ca4ee07031ca4ee07030ca4ce0702fca4ce0702f0a4ce0702e0a4ce0702d4a4ae0702c8a4ae0702bca48e0702b4a46e0702a8a44e0702a0a40e070298a3ee070290a3ae07028ca36e070284a34e070280a30e070278a2ce070274a28e070270a24e07026ca20e070268a1ae070268a14e070264a10e070264a0ae070264a04e0702689fee0702689f8e07026c9f2e07026c9ece0702709e6e0702749dee07027c9d6e0702849cee07028c9c6e0702949bea916cab45a2b3100000000076b81c0d927a381c0d527cb81c0d327f381c0d1280b81c0d0282b81c0cf284381c0ce285b81c0cd287381c0cd288381c0cd289381c0cd28a381c0ce28b381c0ce28c381c0cf28d381c0d028e381c0d128f381c0d229040200f0783a1d0e07034d6450180bc1e0e874381c0d459240a04f178ba1d0e07035964cf074381c0d83943d1cce070364e54f872381c0db3963e9c4e070378e5cfb5aa78a56ff5e264a4f0560254a3d1261a4498c8e16422c5948816621859c831682045a27e1691f05a67a16a1e45a87716a1d45a6741699c85a2711681bc59a6e1659b458e6c1619ac57e6a15c9a456669175381c0d9571a4de2e070355546937b381c0d2539a8df6e0703394a6a37fb81c0cb529a8e06e0703214c88441a9210e0703114e89449a9218e070301506a388381c0ba549a8e28e0702c55aa552a753a8c461a9a30e07030d86a5529a9238e0702954a6a390b81c0a6531ace4ae0702994c6c395381c0a7539b4e5ce0702a1506f399b81c07029c381c07229eb81c0732a0b81c0752a3381c0772a5381c0792a7b81c07b2a9b81c07c2abb81c07e2ad381c0812aeb81c0842b0381c0862b1b81c0882b3381c08a2b4381c08d2b5b81c08f2b6b81c0912b7b81c0932b9381c0962) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨144,160,96,144,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26714 :=
  Segment.checked (readColumns 256 0x93b81c048292381c046291381c04428fb81c04328db81c04128bb81c040289b81c03e287b81c03d285381c08e470f0e0ae0702391c3c380381c08e470ecdf6e0702dd6e8e470ed1e8e07033198b75ba351a3a576381c0d7698e8da63a1690e85b43a173381c03b275b81c03b278381c03c27a381c03c27bb81c03d27d381c03e27eb81c03f280381c041281381c042281b81c043282b81c045283381c047283b81c049284381c04a284b81c04c284b81c04f284b81c051284b81c053284381c056284381c058283b81c05b283381c05e282b81c061282381c064281b81c068281381c06d280b81c072280381c07727fb81c07c27fb81c082280381c088280381c08e280381c094280381c09a27fb81c0a027fb81c0a627f381c0ab27eb81c0b027e381c0b427db81c0b827d381c0bb27cb81c0be27bb81c0c127ab81c0d269310de8ef77ba9d4e070351a8c7578b81c0d66b32cddeeb75b9dcee07035daece575ba1d0e572b81c0da6d34d5c6e07037480000000000000000000018ab41692a85b4a51702845cae07027c9d4e0702789dce0702749e4e0702709ece0702709f2e0702749f8e0702749fee070278a04e070278a0ae070280a10e070284a14e070288a1ae070290a1ee070298a22e0702a0a28e0702a8a2ce0702b4a30e0702c0a34e0702cca3ae0702d8a3ce0702e8a3eff7fb81c0be39040200e07030ce430080381c0c9390c0200f078381c0d0490b99c6e070368e4506833a8a44ec191381c0dd290b81c0d6290b81c0d1290b81c0cc290b81c0c8290b81c0c5290b81c0c1290381c0be290381c0ba290381c0b728fb81c0b428fb81c0b228f381c0af28eb81c0ad28e381c0ab28d381c0a928cb81c0a728bb81c0a628ab81c0a428a381c0a3289381c0a2288381c0a1287381c0a0286381c09f284b81c09e283b81c09e282381c09e280b81c09e27f381c09f27db81c09f27c381c0a027ab81c0a1278b81c0a2277381c0a3275381c0a5273381c0a7271381c0aa26eab45acb2166ae8400000000001dce0703609eae0703509f6e0703489fee070340a06e07033ca0ee070338a16e070334a1ce070330a22e070330a26e070330a2ce070330a32e070334a36e070334a3ce070338a40e07033ca44e070340a4ae070344a4f0381bc5e2e874381c0d2594c1208f2793a5d2e07034d65906833cde6e974b81c0d55973b5d2e07035ce60f173b81c0d93993d1cae07036ce68f671381c0de5aa6926cf85ea48a68fb61238a64ff62a2ca5d0663a20a510f64a189948316620459a7f1679f05a07a1689e05a4761691d45a4731691c45a2701689bc5a06d1671b05986b1651a858e691619a057e6715d99856c661579985d6e0703655266379381c0d45299cdeee070345426737e381c0cd4f1a0e00e0703293a68382b81c0c74e1a0e12e0703113a83419a521ae0703013c84421a5222e0702f13e84421dcee6958ab81c0b74f9a4e32e0702c9406938f381c0c361ad168a552a5d2e88441a9e44e0702954a88441a924ce0702994c89449ad256e07029d4e8a451b5260e07029d4e6e39ab81c0a8541c0e74e0702a5527239f381c0742a1b81c0772a4381c0792a6b81c07b2a8b81c07c2aab81c07e2ad381c0802aeb81c0832b0381c0862b1b81c0882b3381c08a2b4b81c08c2b6381c08e2b7381c0902b8b81c0922b9b81c0942bab81c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨144,160,96,144,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 26560 :=
  Segment.checked (readColumns 256 0x24ce070114a48e070108a42e070100a3ce0700fca36e0700f4a2ee0700f0a26e0700e8a1ce0702351a39385381c08c460e0e0ae0702311837380381c0b65b231183747db81c0b65b22d163647a381c0cb65ad96c8b458d95d8e070361a083418d51a083418d49a23516c8d45c8e0700d89d4e0700d89dee0700dc9e6e0700e09ece0700e09f2e0700e49f8e0700e89fee0700f0a02e0700f4a04e0700f8a08e070100a0ae070108a0ce070110a0ce070114a0ee070120a0ee070128a0ee070130a0ce070138a0ce070144a0ae07014ca08e070158a08e070164a06e070170a04e070180a04e070190a02e0701a0a00e0701b4a00e0701c8a02e0701dca02e0701f4a04e07020ca04e070224a04e07023ca04e070258a02e070270a02e070288a00e07029c9fee0702b09fce0702c09fae0702d09f8e0702e09f4e0702ec9f2f57abc9e4ec76381c0be57bb81c0d168b04decf0783add6e07034da6c5579bb9dce974b81c0d46a3215e0e874381c0d76bb351d8e673381c0d96cb491c6e070374800000000000000000000018cb1168aa05b2a31702805cae07027c9d2e0702749dae0702749e2e0702709eae0702709f0e0702749f6e0702749fce070278a02e07027ca08e070280a0ce070288a12e07028ca16e070294a1ae07029ca20e0702a8a24e0702b0a28e0702bca2ee0702c8a32e0702d4a34fd7eb81c0b938dbf5fae0702f8e38fe7f381c0c338e3f9fce070320e38fe7f3bddee07033d238e771b81c0d938e41208ec28e3b8638e018e381c0d728db81c0d228db81c0ce28db81c0ca28db81c0c628db81c0c328d381c0c028d381c0bd28d381c0ba28cb81c0b728cb81c0b428c381c0b228bb81c0af28b381c0ae28a381c0ac289381c0aa288b81c0a9287b81c0a8286b81c0a7285b81c0a6284b81c0a5283b81c0a4282b81c0a3281381c0a327fb81c0a327e381c0a327cb81c0a427b381c0a4279b81c0a5277b81c0a7276381c0a8274381c0aa272381c0ac2702b85b4b31692e4400000000000001dee0703609ece0703509f8e070344a02e07033ca0ae070338a12e070334a1ae070330a22e07032ca28e07032ca2ee07032ca34e07032ca3ae07032ca40e070330a44e070334a4ae070334a50e070338a56e070340a5b06833cde6e974b81c0d159842210f47a3a9d4e07034d6650984bd1e8ea75381c0d459ac2a14f57aba9d4e873b95cae070359e6eef73b81c0d839cbc9cae07036d669749dbd1c6e070375788f49ebd5848929e3e18a8629dbed908329c405928129ac1d967f297c3d987c2669e859c781679d85a0741689c85a2711689bc5a26e1681b059e6b1671a859a691659a059267163998586651601905786315c18c5646215598c5d6e0703654a63379381c0d450190df0e070341386537eb81c0cd4c194e02e0703252c66383381c0c64a19ce14e07030d2668387381c0c0499a0e24e0702f1287f3f9a522ce0702e12a7f3f9d0e86958d381c0b44a9a8e3ee0702bd2c6a391b81c0aa4b1ace4ee070281369048211086c596381c0a753a29146d498b81c0a8541bce6ce0702a5527239db81c0aa551d0e80e0702b158773a2b81c07a2a5381c07d2a7b81c07f2a9b81c0802ac381c0822ae381c0842b0381c0862b1b81c0882b3381c08a2b4b81c08c2b6381c08e2b7b81c0902b9381c0922ba381c0942bbb81c0962bcb81c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨144,160,96,144,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 26348 :=
  Segment.checked (readColumns 256 0x24ae070104a46e0700fca40e0700f4a3ae0700eca34e0700e4a2ce0700dca24e07022d1636387381c08b458d4e14e0702291434382b81c0b55aa291433480381c0b55aa25123247db81c0b55aa25123247a381c0cb65ad56a89448c55d8e0703659c80400c519c80400c499e3116b8c45c6e0700c49d2e0700c89dce0700c89e4e0700cc9eae0700d09f0e0700d49f6e0700d89fce0700dca00e0700e0a02e0700e4a06e0700eca06e0700f4a08e0700fca0ae070104a0ae07010ca0ae070114a0ae07011ca08e070128a08e070130a06e07013ca04e070144a04e070150a02e07015ca02e07016ca02e07017ca02e070190a02e0701a0a04e0701b4a06e0701cca06e0701e0a06e0701f8a08e070214a08e07022ca06e070244a06e070260a04e070278a04e07028ca02e0702a0a00e0702b49fee0702c49fcfa7d3d9ecef77b81c0b457e381c0b827dbd1e8ed76b81c0bb47cbc9e4ec76381c0d0682fd5f0ec76381c0d168b091eaea75381c0d369b191e4e974b81c0d66b32d1dae673381c0d96cb451c6e070379bcdc30000000000000000000000063ab85a4a616ca885bea0172381c09e274b81c09d276b81c09d278381c09c27a381c09d27bb81c09d27d381c09e27eb81c09e280381c0a0281b81c0a1282b81c0a3284381c0a4285381c0a6286381c0a9287381c0ab288b81c0ae289b81c0b128ab81c0b528bbedf6e0702e4e30fc7e381c0bd38c3f1f8e070308e30fc7e381c0c838c3f1f8ee77381c0cf48bba5c6e070364e2f0381bbca2ef018b39462ce070364a2ae070350a2ae070340a2ae070330a2ae070320a2ae070314a2ae070308a28e0702fca28e0702f0a26e0702e4a26e0702dca24e0702d4a22e0702cca1ee0702c4a1ce0702bca18e0702b8a14e0702b4a10e0702b0a0ce0702aca08e0702a8a04e0702a4a00e0702a49fae0702a49f4e0702a09eee0702a49e8e0702a89e0e0702ac9dae0702b09d2e0702b89cae0702c09c0b216dad85a8ba10000000000000000078381c0d727bb81c0d327f381c0d0281b81c0ce283b81c0cd286381c0cc288381c0cb289b81c0ca28bb81c0ca28d381c0ca28f381c0ca290b81c0ca292381c0cb293b81c0cc295381c0cc296b81c0ce298381c0cf299c2612f47a3a9d4e07034166d0b85bd5eaea75381c0d259c43218f67b3add6e0703516770d86bd9eceb75ba1d0e572b81c0d679ebb5d0e070361629549fbc1cae070369748d4a0bc9c6e07037580874a1bcd8a822a1bd5907f2a13e1947c2a03f5967a29f4099a7829d4259c7629ac419c742964759e722681c05a06e1681b45a06b1681a859e6916719c59a661661945966416498c58c621621885806115e9805726015a17c55e5f1541805d8e0703614460379b81c0d34e184df2e07033d2e6237f381c0cc4998ce04e0703211e65383b81c0c546198e16e0703091467387b81c0bf449a4e26e0702f1106a38bb81c0b8441e8f46b48e381c0b5449b0e40e0702c5146c392381c0ac451b4e52e0702a1146e396b81c0a2449bce64e07026d147e3f1c926ee0702ad5691489d927ae0702b55a7a3a1381c0812a3b81c0842a6381c0862a8b81c0862ab381c0872ad381c0872afb81c0882b1b81c08a2b3381c08c2b4b81c08d2b6381c08f2b8381c0902b9381c0922bab81c0942bc381c0952bd381c0972beb81c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨144,160,144,168,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 27896 :=
  Segment.checked (readColumns 256 0x93381c04e291b81c04b290b81c04928f381c04828d381c04628bb81c04428a381c043288381c041285b81c09048100e0ee070241203f381381c08f478f8df8e0702e1708f478f51ece0702dd6e8e470f11dae070359accc662dd6e8e470f19ac89448ec9a83b16e8ec5d0e0700ec9dce0700f09e6e0700f09f0e0700f49f8e0700f89fee0700f8a06e0700fca0ce070100a12e070108a18e07010ca1ce070110a20e070118a24e070120a28e070124a2ce07012ca2ee070134a30e07013ca32e070148a34e070150a36e070158a36e070164a36e07016ca36e070178a36e070184a34e070194a30e0701a0a2ce0701b0a26e0701c0a22e0701d0a1ce0701e0a16e0701f4a12e070204a0ce070218a08e07022ca04e070240a00e0702549fee0702689fce07027c9fae0702909f6e0702a49f4e0702b89f2e0702cc9eee0702dc9eae0702f09e6e0703049e0e0703189dae07032c9d4e0703449c6e07037080000000000000000000000019eb416cab45c0a9172b81c0a7275381c0a5277381c0a4279b81c0a427b381c0a327d381c0a327eb81c0a4280381c0a4281b81c0a5283381c0a6284b81c0a8285b81c0a9287381c0ab288b81c0ad289b81c0af28b381c0b228c381c0b528d381c0b828e381c0bc28f3fdfee070300e3eff7fb81c0c439040200e070328e4300803c1e0e070341242e571b81c0da3914160ae92913ac644e070370a44e070354a46e070340a46e070330a46e070320a46e070310a46e070304a46e0702f4a46e0702e8a46e0702dca46e0702cca46e0702c4a44e0702b8a44e0702aca42e0702a0a40e070298a40e07028ca3ee070284a3ce07027ca3ae070274a38e07026ca36e070264a34e07025ca30e070258a2ce070250a28e070250a24e07024ca1ee070248a1ae070244a14e070244a10e070244a0ae070240a06e070240a00e0702409fae0702409f4e0702449eee0702449e8e0702489e0e07024c9dae0702509d2e0702549cae07025c9c09816e2685aa9d165a8057ea41000077b81c0d827c381c0d527fb81c0d2282b81c0d0285381c0ce287b81c0cc289b81c0ca28bb81c0c928db81c0c828fb81c0c7291381c0c6293381c0c6294b81c0c6296381c0c6297b81c0c6298b81c0c729a381c0c729b381c0c829c381c0c929db81c0cb29eb81c0cc29fb81c0ce2a0381c0cf2a1381c0d12a1b81c0d32a2381c0d62a2381c0d92a1b81c0dc2a1b80684e41a03a467cee54a88a78f458a68a70fa5aa54a69025c244a5b0c5da3497a8a15fa1c58085161208586801619f85847d1611ec5807915f9e05787715d1d456e741599cc55a73175381c0da541ccde0e070355487337ab81c0d2501ccdf2e07033d3c7337f381c0cc4e1cce04e0703253474383381c0c74d1d0e14e07030d3687439cd21ce0703013a88441cd224e0702f13c7338b381c0b74f9cce34e0702c5429c4e2592c8a451c9a3ce0702a9548f479cd244e0702a9548f479cd24ee0702a9548f479d1258e0702ad5676398381c0ac561dce6ae0702b1587839d381c07a29f381c07c2a1b81c07d2a4381c07f2a6381c0802a8381c0812aa381c0832ac381c0852adb81c0872af381c0892b0b81c08b2b2381c08d2b3381c08f2b4b81c0912b6381c0932b7381c0952b8381c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨144,160,144,168,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 27599 :=
  Segment.checked (readColumns 256 0x24ae070128a46e07011ca40e070114a3ae07010ca34e070108a2ee070100a26e0700f8a20e0700f4a16e0702391c3b383b81c08d468e8e04e0702351a3937e381c0b65b231183847b381c0cb65ad96c8c460e15dae070359acd168b2d96b65b231183776a0dc5a63716d8dc5cee0700dc9dae0700dc9e4e0700e09eee0700e09f6e0700e49fce0700e8a04e0700eca0ae0700f0a10e0700f4a16e0700f8a1ae070100a1ee070104a22e07010ca24e070114a28e070118a2ae070124a2ce07012ca2ee070134a2ee07013ca30e070148a30e070150a2ee07015ca2ee070168a2ce070174a2ae070180a26e070190a22e0701a0a1ee0701b0a18e0701c0a14e0701d0a10e0701e4a0ce0701f8a0ae070208a06e07021ca04e070230a02e070244a00e07025c9fee0702709fce0702849fae0702989f8e0702ac9f4e0702c09f0e0702d49ece0702e89e8e0702fc9e4ef77bb5dae974b81c0c4577badd6e773b81c0c9475ba1d0e572b81c0d0471b81c0dc20000000000000000000000000682c05b2ab1702a05cae0702989d4e0702909dce0702909e4e07028c9eae07028c9f2e07028c9f8e0702909fee070290a04e070294a0ae07029ca0ee0702a0a14e0702a8a18e0702b0a1ee0702b8a22e0702c4a28e0702d0a2ce0702dca30fc7e381c0bb38d3f5fae0702fce36fd7eb81c0c438dbf5fae070324e38fe7f3bddee070341238e671b81c0da38e40e06eb28ebb463ae018eb81c0d728eb81c0d228eb81c0ce28eb81c0ca28eb81c0c628eb81c0c228eb81c0bf28eb81c0bc28eb81c0b928eb81c0b628eb81c0b328e381c0b028e381c0ae28db81c0ab28db81c0a928d381c0a628cb81c0a428c381c0a228bb81c0a028b381c09e28ab81c09c28a381c09b289381c099288381c098287381c097286381c097284b81c096283b81c096282381c095281381c09527fb81c09527e381c09527cb81c09527bb81c096279b81c096278381c097276b81c098274b81c09a273381c09b271381c09d26ea7c5aea2168298588ac100000078381c0d827cb81c0d4280381c0d1283381c0cf286381c0cd288b81c0cc28b381c0cb28d381c0c928f381c0c9291381c0c8292b81c0c8294b81c0c7296381c0c7297b81c0c8299381c0c829ab81c0c929c381c0c929d381c0ca29eb81c0cb29fb81c0cd2a0b81c0ce2a1b81c0d02a2b81c0d12a3b81c0d32a4381c0d52a4b81c0d72a4b81c0d92a4b81c0dd2a4381589d2a3b9160972a33a568932a2bb96c902a13cd708d2a03e5748a29e401788729c41d7a84298c497e822602005827e1609f05847a1609e05807715f9d857c7415e1cc5727215b1c4566701579c055470175381c0d9521c0de2e0703553e7037b381c0d14d9c4df4e0703392e7137fb81c0cb4a1c8e06e0703212473383b81c0c5481cce16e07030d2074387b81c0bf481d0e26e0702f12283419d122ee0702e5267438db81c0b44a1d0e3ee0702c12874391b81c0aa4a9d4e50e07027d3689449d925ae0702b15892491dd264e0702b55a7939bb81c0ae571ece78e0702bd5e7e3a0381c0802a2b81c0822a5381c0832a7381c0842a9b81c0852abb81c0862adb81c0882af381c08a2b0b81c08c2b2381c08d2b3b81c08f2b5381c0912b6b81c0932b7b81c0952b9381c0962ba381c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨144,160,168,192,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 26373 :=
  Segment.checked (readColumns 256 0x244e070140a40e070138a3ce070130a36e070128a30e070120a2ae070118a24e070110a1ce07010ca14e0702452241383381c09048100e02e070241203f37db81c0b85c23d1e3e47ab81c0b85c23d1e3d476b81c0d66b33198b75ba391c3c66b0f05a83b16e8ec5d0e0700ec9dee0700ec9e8e0700ec9f0e0700f09fae0700f0a02e0700f4a08e0700f8a10e0700fca16e070100a1ce070104a20e07010ca26e070110a2ae070118a2ee07011ca32e070124a36e07012ca38e070134a3ce07013ca3ee070148a40e070150a42e070158a44e070164a44e070170a44e07017ca44e070188a42e070194a40e0701a4a3ce0701b4a36e0701c4a30e0701d4a2ae0701e4a24e0701f4a1ce070208a16e07021ca10e07022ca0ae070240a06e070254a02e0702689fee07027c9fae0702909f6e0702a49f4e0702b89f0e0702cc9ece0702e09e6e0702f89e2e07030c9dce0703249d4e0703409c6e07037080000000000000000000000000001a0bb16d2d05c0b1173b81c0ae275b81c0ad278381c0ac279b81c0ac27bb81c0ac27d381c0ad27f381c0ad280b81c0ae281b81c0b0283381c0b1284b81c0b3286381c0b5287b81c0b8289381c0bb28a3e9f4e0702f8e2afa7d381c0c238bbedf6e070318e30fc7e381c0cb38c3f1f8ee77381c0d148cb99c6e070368e3502813aca34ec18db81c0de28db81c0d728e381c0d228e381c0ce28eb81c0ca28eb81c0c628f381c0c328f381c0bf28f381c0bc28f381c0b928f381c0b628f381c0b328f381c0b028f381c0ad28f381c0ab28eb81c0a828eb81c0a628e381c0a328e381c0a128db81c09f28d381c09c28cb81c09a28c381c09828bb81c09628b381c09528a381c093289381c092288b81c091287b81c090286381c08f285381c08f283b81c08e282b81c08e281381c08d280381c08d27eb81c08d27d381c08d27bb81c08e279b81c08e278381c08f276b81c090274b81c090272b81c09127024c5b69416a2545929715fa6456c9c15628841e0e0703609f2e070350a00e070344a0ee070338a18e07032ca22e070324a2ce070318a34e070310a3ee070308a44e070300a4ce0702f8a54e0702f4a5ae0702f0a60e0702f0a66e0702f0a6ce0702f0a72e0702f0a76e0702f4a7ce0702f4a80e0702f8a84e0702fca88e070300a8ce070308a90e07030ca92e070318a94e070320a96e07032ca96e070338a96e070344a94e070354a94e070360a92e070370a90e01a3b9468aea1a1bbc680f519e3f066f0519843c40001449415323c54e8c153a2854c88151a1c53888174b81c0da49a30ddce0703589e4e0703489ece0703409f4e0703349fae070328a02e070320a08e070318a10e07030ca16e070304a1ee0702f8a26e0702eca2ee0702dca36e0702cca3ee0702b8a48e0702a0a52e07027ca5ce0702d96c8c399b81c08c29c381c08c29eb81c08b2a1381c08b2a3b81c08b2a5b81c08b2a8381c08c2aa381c08d2abb81c08f2ad381c0902aeb81c0922b0381c0932b1b81c0952b3381c0962b4b81c0982b5b81c09a2b7381c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨144,152,168,192,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 28209 :=
  Segment.checked (readColumns 256 0x24ce070124a46e070118a42e070110a3ce07010ca36e070104a30e0700fca28e0700f8a20e0700f0a18e0702391c3b384381c08d468e8e06e0702351a3937eb81c0b65b231183847bb81c0cb65ad96c8c460dd5dce070359accb65ad96c8c460dd9ac86430d89b836173b81c036276b81c036279b81c03627bb81c03627e381c037280381c037281b81c038283b81c039285381c03a286b81c03b288381c03c289381c03d28ab81c03f28bb81c04128cb81c04228db81c04428e381c04628f381c04828fb81c04a290381c04d290b81c04f291381c052291381c054291381c057291381c05a290b81c05d290381c06128f381c06428db81c06828cb81c06c28b381c070289b81c074288381c079286b81c07d285b81c082284b81c086283b81c08b282b81c090281b81c095281381c09a280381c0a027f381c0a527e381c0aa27d381c0af27c381c0b527ab81c0ba279bc1e0ee773a5d2e0703015dee07031c9d6e0703389c6e07036c80000000000000000000000000188bd169ac45b8ad171381c0aa273b81c0a8275b81c0a7278381c0a627a381c0a627bb81c0a627db81c0a727f381c0a8280b81c0a9282381c0aa283381c0ac284b81c0ae285b81c0b0287381c0b2288381c0b5289381c0b828a381c0bc28abe9f4e070300e2cfb7db81c0c438bbedf6e070328e2efb7dbb5dae070341230ff7fb9dc6e070365232ea18d381c0de28d381c0d828db81c0d328db81c0cf28e381c0cb28e381c0c728eb81c0c428eb81c0c128eb81c0be28eb81c0ba28eb81c0b828eb81c0b528e381c0b228e381c0af28e381c0ad28db81c0aa28d381c0a828d381c0a628cb81c0a428c381c0a128bb81c09f28b381c09e28ab81c09c28a381c09a289381c098288b81c097287b81c096286b81c094285b81c093284b81c093283b81c092282381c092281381c09127fb81c09127eb81c09127d381c09127bb81c09127ab81c091279381c091277b81c092276381c092274381c093272b81c094271381c09526f25c5b298169a685949c16027c56ca21077b81c0d827cb81c0d4280b81c0d0284381c0cd287381c0cb289b81c0c828c381c0c628eb81c0c4290b81c0c2293381c0c0294b81c0bf296b81c0bd298b81c0bd29a381c0bc29bb81c0bc29d381c0bc29eb81c0bc2a0381c0bc2a1381c0bd2a2b81c0be2a3b81c0bf2a4b81c0c02a5b81c0c12a6381c0c32a7381c0c42a7b81c0c72a8381c0ca2a8381c0cd2a8381c0d02a8381c0d32a8381c0d62a7b81c0d92a7b81c0dd2a738469ae51a5ba8692ef51a70a8ef554a54a88fb56240a810257a34a770a58a28a67155921c9668515a20c5688115a1fc5667d1589f05607b1571e855479174b81c0da521e4de0e0703553c7a37ab81c0d14c9e8df2e070339287c37eb81c0cb479f4e02e070321147f382b81c0c6284b81c0c3286381c0c0288381c0be28a381c0bb28c381c0b828e381c0b5290381c0b1292381c0ad294b81c0a9296b81c0a3299381c09a29bb81c08e29e381c08b2a0b81c08a2a3381c0892a5b81c0892a8381c0892aa381c0882ac381c0892ae381c08b2afb81c08c2b1381c08d2b2b81c08f2b4381c0902b5b81c0912b7381c0932b8381c0952b9b81c0962bab81c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨152,160,168,192,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 28112 :=
  Segment.checked (readColumns 256 0x24ee07012ca4ae070124a44e07011ca40e070114a3ae07010ca34e070104a2ee070100a26e0700f8a20e07023d1e3d385b81c08e470ece0ee0702351a3a381381c0b75ba351a3947e381c0b65b231183847ab81c0cb65ad96c8c460e15d8e070359accb65ad96c8c460dd9aa3616f8d85d0e0700d89dce0700d89e6e0700d89f0e0700d89f8e0700dca00e0700dca08e0700e0a0ee0700e4a14e0700e8a1ae0700eca20e0700f0a26e0700f8a2ae0700fca2ee070104a32e070108a36e070110a3ae070118a3ce070120a40e07012ca42e070134a44e07013ca44e070148a46e070150a46e07015ca46e070168a44e070178a42e070184a3ee070194a3ae0701a0a34e0701b0a2ee0701c0a28e0701d0a22e0701e4a1ce0701f4a16e070208a12e07021ca0ee07022ca0ae070240a06e070254a02e07026ca00e0702809fce0702949f8e0702a89f4e0702c09eee0702d49eae0702ec9e4e0703049deeb75b9dcee0703211d4e070340800000000000000000000000000018ebe16aad05baaf171b81c0ad274381c0ab276b81c0aa278b81c0a927ab81c0a927c381c0aa27db81c0aa27fb81c0ab281381c0ac282381c0ae283b81c0b0285381c0b2286381c0b4287381c0b7288b81c0ba289381c0bd28a381c0c128abe9f4e070318e2afa7d381c0cb38b3edf6ed76b81c0d248bbfdfee770374e30e818cb81c0dc28cb81c0d628d381c0d228d381c0ce28db81c0ca28db81c0c628e381c0c328e381c0c028e381c0bd28e381c0b928e381c0b728e381c0b428e381c0b128db81c0ae28db81c0ac28d381c0a928d381c0a728cb81c0a528c381c0a328bb81c0a128b381c09f28ab81c09d28a381c09b289b81c099288b81c097288381c096287381c095286381c093285b81c092284b81c091283381c091282381c090280b81c09027fb81c08f27e381c08f27d381c08f27bb81c08f27a381c08f278b81c090277381c090275b81c091274381c092272b81c09227024c5ba9516c2585a498164a6857e9c15b27c41e2e07035c9f6e07034ca06e07033ca14e070330a1ee070328a2ae07031ca34e070314a3ee070308a46e070300a4ee0702fca56e0702f4a5ee0702f0a64e0702eca6ce0702e8a72e0702e8a78e0702e8a7ee0702e8a82e0702eca88e0702eca8ce0702f0a92e0702f4a96e0702f8a9ae0702fca9ce070304aa0e07030caa2e070314aa4e070320aa4e07032caa4e070334aa4e070340aa4e070350aa4e07035caa2e070368aa0e070378a9ee21a739c698ec1a53c4690f653254a8afd55240a830456230a770c57224a671757a1c96084158a08562801581fc55e7d1571f05587b1541e85d6e070371b8da6d361447b578b81c0d44e1ecdeae0703452e7c37cb81c0ce489f8dfae07032d1880380b81c0c8282381c0c5284381c0c3285b81c0c0287b81c0be289b81c0bb28b381c0b828d381c0b528f381c0b2291b81c0ae293b81c0a9296381c0a4298b81c09d29b381c09329db81c08e2a0381c08c2a2b81c08a2a5381c08a2a7b81c0892a9b81c0892ac381c08a2adb81c08c2af381c08d2b0b81c08e2b2b81c08f2b4381c0912b5381c0922b6b81c0942b8381c0952b9381c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨144,160,144,168,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 27192 :=
  Segment.checked (readColumns 256 0x248e070118a44e070110a3ee070104a3ae0700fca34e0700f8a2ce0700f0a26e0700e8a1ee0702351a39385b81c08c460dce0ee07022d1636381381c0b65b22d163547e381c0b55aa29143447b381c0cb65ad56a8a450cd5dae07035da43336920904322688c85b432173381c032276381c033278b81c03327b381c03427d381c03427eb81c035280b81c036282381c037283b81c038284b81c039286381c03b287381c03c287b81c03e288b81c040289381c042289b81c04428a381c04628a381c04828a381c04b28a381c04d28a381c050289b81c052289b81c055289381c058288b81c05c287b81c060286b81c064285b81c068285381c06c284381c070283b81c075283381c07a282b81c07f282381c084281b81c089281b81c08e281381c093280b81c099280381c09e27fb81c0a327eb81c0a827e381c0ad27d381c0b227c381c0b727b3cde6f0783add6e0702f15e6e0703089e0ec763a1d0e07031d1d8e974b99cce0703391c6e07036c8000000000000000000000000188b81692b85b4aa17029c5cae0702949d2e0702909dce07028c9e2e07028c9eae07028c9f0e07028c9f6e0702909fce070294a02e070298a08e0702a0a0ce0702a4a12e0702aca16e0702b8a1ce0702c0a20e0702cca26e0702d8a28fa7d381c0ba38b3edf6e0702f8e2cfb7db81c0c338bbedf6e070324e2efb7dbb5dae07033d22f0b85bfdfee871b81c0da58bc0a04ee28bbbc62ee218bb81c0d928bb81c0d428bb81c0cf28bb81c0cb28bb81c0c828bb81c0c428bb81c0c128bb81c0be28bb81c0bb28bb81c0b828bb81c0b528b381c0b328b381c0b028ab81c0ae28a381c0ac28a381c0aa289b81c0a7289381c0a5288b81c0a3288381c0a2287b81c0a0286b81c09e286381c09d285381c09c283b81c09c282b81c09b281b81c09b280381c09b27eb81c09a27db81c09a27c381c09b27ab81c09b279381c09b277b81c09c276381c09d274381c09e272b81c0a02702885b8a516baa05a0ac1622d4400000001e2e07035c9f4e07034ca04e070344a10e070338a1ce070334a26e07032ca30e070328a38e070324a42e070324a4ae070320a50e070320a58e070320a60e070320a66e070324a6ce070324a72e070328a78e07032ca7ee070330a82e070334a86e070338a8ce070340a90e070344a94e070348a96e070350a9ae070358a9ce0703615e983a7381c0da59a4ce9ce0703756a903a73856e8d2a6b91708b2a63a574882a5bb576862a4bc978832a3be17c812a23f97c7f2a04157e7d29dc35807b299c6180792609dc582761609d05807315f9c857a7115d9c05726f15b1b85666d1581b05586c1531b05d6e070365406d379381c0d44d9b8deee0703412c6f37e381c0cd489c0e00e0703291a71382381c0c7451c8e10e0703110e74386381c0c1421d8e20e0702f9027938a381c0bb28c381c0b828e381c0b5411f0e40e0702c5087a392b81c0ad421ece52e0702a1047d397381c0a3299b81c09c29c381c09129eb81c08d2a1381c08c2a3b81c08b2a6381c08a2a8b81c08a2aab81c08a2ad381c08b2af381c08c2b0b81c08d2b2381c08f2b3b81c0902b5381c0912b6b81c0932b8381c0942b9b81c0962bab81c0982bc381c09a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨144,160,144,168,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 26987 :=
  Segment.checked (readColumns 256 0x246e070108a42e070100a3ce0700f4a38e0700eca32e0700e4a2ce0700e0a26e07022d1636387b81c08a450d0e16e0702291433383b81c089448c8e04e0702d56a89448c51f8e0702d16888440c11ece07032994b45a221102f576b81c0d8679fcfe2e4681fcfe2e2680b85b02e172b81c02e275b81c02e278381c02e27ab81c02f27cb81c03027e381c030280381c031281b81c032283381c033284381c035285381c036286381c038287381c039287b81c03b288381c03d288b81c03f288b81c041288b81c044288b81c046288b81c049288b81c04b288381c04e287b81c051287381c054286b81c058286381c05c285b81c060284b81c064284381c068283b81c06c283b81c071283381c076283381c07b282b81c080282b81c085282381c08b282381c090281b81c096280b81c09b280381c0a027fb81c0a627eb81c0ab27db81c0b027cb81c0b527bbc5e2eb75b81c0ba47abbddeea75381c0c0478bb1d8e874381c0c6476ba5d2e673381c0cd471b81c0db20000000000000000000000000064acc5a6ac16d2a05c0a6172b81c0a4274b81c0a3277381c0a2278b81c0a227ab81c0a327c381c0a327db81c0a427f381c0a5280381c0a7281b81c0a9282b81c0ab284381c0ad285381c0af286b81c0b2287b81c0b5288be1f0e0702e4e24f97cb81c0be3893e5f2e070308e24f97cb81c0c83893e5f2ec76381c0cf488c1e0efd7eba9c4e0703656230180bc4a22f21883a4620e07036ca20e070354a20e070344a22e070334a22e070328a22e07031ca22e07030ca22e070300a22e0702f8a22e0702eca20e0702e0a20e0702d8a1ee0702d0a1ee0702c4a1ce0702bca1ae0702b4a18e0702aca16e0702a4a14e07029ca12e070298a10e070290a0ee07028ca0ae070288a06e070284a00e0702809fce0702809f6e0702809f2e0702809ece0702809e6e0702849e0e0702849dae0702889d4e0702889cee0702909c6e0702949bea816d2a85a8ae1662d0400000000001e4e07035c9f6e07034ca06e070340a12e070338a1ee070330a2ae070328a34e070324a3ee070324a46e070320a4ee070320a56e070320a5ee070320a66e070324a6ce070324a74e070328a7ae07032ca80e070330a86e070334a8ae070338a90e07033ca94e070344a98e070348a9ce07034caa0e0703555c943a8b81c0d659a3cea6e0703616e8b3a9b81c0db5d220ea6e07037976863a9b8578842a93957a812a93a57c7f2a83b57e7d2a7bc97e7b2a6bdd807a2a5bf580782a440d82762a2429827429f449827329ac7d82712601c05806f15f9b857a6d15d9b05726b15b9a85686a1581a455a691549a054669176381c0d84e1a8de6e07034d2c6b37c381c0cf489b0dfae070331186e380b81c0c9439c0e0ae0703190274384b81c0c3286b81c0c0288b81c0bd28ab81c0ba28cb81c0b728eb81c0b4290b81c0b1293381c0ae295381c0aa297b81c0a629a381c0a229d381c09d29fb81c09a2a2381c0972a4b81c0942a7381c0922a9b81c0912ac381c08f2ae381c08f2b0381c0902b2381c0912b3b81c0922b5381c0932b7381c0942b8b81c0952ba381c0962bb381c0982bcb81c0992be381c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)

def b35 : Box := ⟨144,152,168,192,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b35c0 : Segment b35 0 256 27994 :=
  Segment.checked (readColumns 256 0x92b81c044291b81c042290381c04028eb81c03e28db81c03d28c381c03b28a381c039288b81c08c460e0e18e07022d1636384381c08b458d4e06e0702d56a8a450d11fae0702d56a8a450cd1eee07032d96b55aa291433577381c0d66b32d96b55aa25123266a20d063126d0c45cce0700c49d8e0700c49e4e0700c49ece0700c49f6e0700c89fee0700c8a04e0700cca0ce0700d0a12e0700d4a18e0700d8a1ee0700dca22e0700e4a26e0700e8a2ae0700f0a2ee0700f8a32e070100a34e070104a38e070110a38e070118a3ae070120a3ce07012ca3ce070134a3ce070140a3ce07014ca3ae070158a38e070164a34e070174a30e070180a2ce070190a28e0701a0a22e0701b0a1ee0701c4a1ae0701d4a18e0701e8a14e0701f8a10e07020ca0ee070220a0ce070234a08e070248a06e070260a02e0702749fee0702889fae0702a09f6e0702b49f2e0702cc9eef178badd6e0702e11e8ef77ba9d4e0702f91e2ec763a1d0e0703151dae673381c0cd371b81c0db2000000000000000000000000000662d05acae16eaa85c6e0702a09d0e07029c9d8e0702989e0e0702989e8e0702989eee0702989f4e07029c9fae0702a0a00e0702a4a06e0702aca0ce0702b4a10e0702bca14e0702c4a1ae0702d0a1ee0702dca20e0702eca22f87c381c0bf3893e5f2e070310e24f97cb81c0c9389c1a0cf97cbb1d8e070341626fe7f3a5c6e070365228ec18ab8062ae070364a2ce070350a2ce070340a2ce070334a2ee070324a2ee070318a2ee07030ca2ee070300a2ee0702f4a2ee0702e8a2ee0702dca2ee0702d4a2ce0702c8a2ce0702c0a2ae0702b4a28e0702aca28e0702a4a26e07029ca24e070294a22e07028ca20e070284a1ce070280a1ae070278a18e070270a14e07026ca12e070268a0ee070264a0ae070260a06e07025ca00e07025c9fce07025c9f6e0702589f2e0702589ece0702589e8e0702589e2e07025c9dce07025c9d6e0702609d0e0702649cae0702649c09b16f2705b49e16aa8059ca2162a9856ab0100078381c0d827d381c0d3281381c0d0284b81c0cd288381c0ca28ab81c0c828d381c0c628fb81c0c5292381c0c3294381c0c2296381c0c1298381c0c029a381c0c029bb81c0bf29d381c0bf29f381c0bf2a0b81c0c02a1b81c0c02a3381c0c12a4381c0c12a5b81c0c22a6b81c0c32a7b81c0c42a8b81c0c52a9381c0c72a9b81c0c92aa381c0cb2aab81c0ce2aab81c0d12aab81c0d42aab81c0d72aa381c0db2aa381c0de52268ea6e254250aa4e655a40aa0eb56a34a9ef057a28a9af558220a94fb59214a8f015920ca850959a04a7b11599fca671e5a1f49687c1599e8564791589e055e771569d8556751539d45d4e0703654275378b81c0d44d9d8dece0703412a7737db81c0cd479e4dfee070329107d381b81c0c7283381c0c4285381c0c1287381c0bf289381c0bc28ab81c0ba28cb81c0b728eb81c0b4290b81c0b1292b81c0ae295381c0ab297b81c0a729a381c0a329cb81c09e29f381c09b2a1b81c0972a4b81c0942a7381c0912a9381c08f2abb81c08e2adb81c08e2afb81c08f2b1381c08f2b3381c0902b4b81c0912b6381c0922b7b81c0932b9381c0952ba381c0962bbb81c0972bcb81c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b35_ok : Covered b35 := finish b35c0 (by decide)

def b36 : Box := ⟨152,160,168,192,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b36c0 : Segment b36 0 256 27903 :=
  Segment.checked (readColumns 256 0x93381c047292381c045291381c04328fb81c04128eb81c03f28d381c03d28bb81c03b289b81c03a288381c08c460e0e18e0702311837383b81c08b458d8e04e0702d96c8b458d51f8e0702d56a8a450d11eae07032d96b55aa291433576381c0d86a0ccda63216e8c85cee0700c89dae0700c49e4e0700c89eee0700c89f6e0700c89fee0700cca06e0700d0a0ce0700d0a12e0700d4a18e0700d8a1ee0700e0a24e0700e4a28e0700eca2ce0700f0a30e0700f8a32e070100a36e070108a38e070110a3ae070118a3ce070120a3ce07012ca3ee070134a3ee070140a3ee07014ca3ce070158a3ae070164a36e070174a32e070184a2ee070190a28e0701a0a24e0701b0a20e0701c4a1ce0701d4a18e0701e8a14e0701f8a10e07020ca0ee070220a0ce070234a08e070248a06e070260a02e0702749fee0702889fae0702a09f6e0702b89f2f57abc9e4ec76381c0b357b381c0b9279b81c0bf2783b1d8e874381c0c6475ba1d0e572b81c0cf400000000000000000000000000000672d85b0b016fab45c8e0702ac9d2e0702a89dae0702a49e2e0702a49eae0702a49f0e0702a49f6e0702a89fce0702b0a02e0702b4a08e0702bca0ce0702c4a12e0702cca16e0702d8a1ae0702e4a1ee0702f4a20f87c381c0c1388be1f0e070314e22f87c381c0cb388be1f0ec76381c0d24893f5fae970374e26ea18a381c0dd28a381c0d728ab81c0d328ab81c0cf28b381c0cb28b381c0c828b381c0c528b381c0c228b381c0bf28b381c0bc28b381c0b928b381c0b628b381c0b428ab81c0b128ab81c0af28a381c0ac28a381c0aa289b81c0a8289381c0a6288b81c0a4288381c0a2287b81c0a0287381c09e286381c09d285b81c09b285381c09a284381c099283381c098282381c097281381c096280381c09527eb81c09527db81c09527cb81c09527b381c095279b81c095278b81c095277381c095275b81c096274381c097272381c0982702645ba9a16ca705a89e16728058aa415baa84001e4e07035c9f8e070348a08e07033ca16e070330a22e070324a2ee07031ca38e070318a42e070310a4ae070308a54e070304a5ce070300a64e0702fca6ae0702f8a72e0702f8a78e0702f8a7ee0702f8a84e0702f8a8ae0702f8a90e0702fca94e070300a9ae070300a9ee070304aa2e070308aa4e070310aa8e070314aaae07031caace070328aaee070330aaee07033caaee070348aaee070354aaee070360aace070370aace04fa6caaae353250aa6e854a40aa4ed55a30aa0f156a24a9cf75721ca96fd57a14a910358208a870b58a00a7b14589fca6522589f49627b1581e855e791571e0558771549d854a76175b81c0d84f9d8de4e070369b4d76bb4d327757bb81c0d0499e4df6e070335187b37fb81c0ca281381c0c7283381c0c4285381c0c1286b81c0bf288b81c0bc28a381c0b928c381c0b728e381c0b4290381c0b1292381c0ae294381c0ab296b81c0a7299381c0a329bb81c09f29eb81c09b2a1381c0972a3b81c0942a6381c0922a8b81c0902ab381c08e2ad381c08f2af381c08f2b0b81c0902b2b81c0912b4381c0922b5b81c0932b7381c0942b8b81c0952ba381c0962bb381c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b36_ok : Covered b36 := finish b36c0 (by decide)

def b37 : Box := ⟨144,152,168,192,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b37c0 : Segment b37 0 256 27958 :=
  Segment.checked (readColumns 256 0x92381c041291381c03e290381c03c28eb81c03a28d381c03828bb81c03728a381c08b458d4e20e0702291434386b81c089448c8e10e0702251231381b81c0b45a221103047f381c0b45a221102f47bb81c0ca652d16887438b95dee070355aad369b41a0ca652d16887438ba1a62d16c8b45cae0700b09d8e0700b09e2e0700b49eae0700b49f4e0700b49fce0700b8a02e0700bca0ae0700bca10e0700c0a16e0700c8a1ce0700cca20e0700d0a24e0700d8a28e0700dca2ce0700e4a2ee0700eca30e0700f4a32e0700fca34e070104a34e070110a34e070118a34e070124a34e070130a32e07013ca32e070148a2ee070154a2ce070164a28e070170a24e070180a22e070190a1ee0701a0a1ce0701b4a18e0701c4a16e0701d8a14e0701eca12e070200a10e070214a0ee070228a0ce07023ca08e070254a06e070268a02e0702809fee0702949fae0702ac9f6f47a3b5dae0702c51f2f2793b1d8e0702d91ecf0783add6e0702f51e6e974b81c0c437739dcee070330dc4e070368800000000000000000000000000180bc1682c05b2ab16faa05c8e07029c9d2e0702989dae0702949e2e0702949e8e0702949eee0702989f4e07029c9fae0702a0a00e0702a8a06e0702b0a0ae0702b8a0ee0702c0a14e0702cca18f67b381c0b6386b81c0ba2873ddeee0702f8e1cf77bb81c0c33873ddeee070320e1d02813ddeeeb75b81c0cf5873f5faec71b81c0d9487bb4620e2188381c0db288381c0d6288b81c0d2288b81c0ce288b81c0cb289381c0c8289381c0c5289381c0c2289381c0bf288b81c0bc288b81c0ba288b81c0b7288381c0b5288381c0b3287b81c0b1287381c0af286b81c0ad286381c0ab285b81c0a9285381c0a7284b81c0a5284381c0a4283b81c0a2282b81c0a1282381c0a0281381c09f280381c09e27f381c09d27e381c09d27cb81c09c27bb81c09c27a381c09c279381c09c277b81c09c276381c09d274b81c09e273381c09e271b81c09f2702845b8a216c2905a6a7166aa858ab0100000078381c0d727db81c0d2282381c0cf285b81c0cc288b81c0ca28bb81c0c828eb81c0c6291381c0c5293381c0c4295b81c0c3297b81c0c2299b81c0c229bb81c0c129d381c0c129f381c0c12a0b81c0c22a2381c0c22a3b81c0c22a5381c0c32a6381c0c42a7b81c0c52a8b81c0c62a9b81c0c72aab81c0c82ab381c0c92ac381c0cb2acb81c0cd2acb81c0cf53a60eb2e07034954943ad381c0d556244eb4e0703615c8e3acb81c0dc57a2ceb2e058224ab0e358a18aaee759210aacec59a08aa8f05a200aa4f65a1fcaa0fb5a1f4a9b015a9eca93085a9e8a8b105a1e0a7d195a1dc966761599d0562731581cc55c721559c4550711529c45d4e070371b8d84f1c51e4e070369b4d76bb4d2e7357c381c0d86c351a8cf489d15f8e0703311477380381c0c9282381c0c6284381c0c3286381c0c0288381c0bd289b81c0ba28bb81c0b828db81c0b528fb81c0b3291b81c0b0293b81c0ad295b81c0ab298381c0a829ab81c0a429db81c0a12a0381c09e2a2b81c09c2a5b81c0992a8381c0972aab81c0952ad381c0932af381c0922b1381c0922b3381c0932b4b81c0932b6381c0942b7b81c0942b9381c0952bab81c0962bc381c0972bdb81c0992beb81c09a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b37_ok : Covered b37 := finish b37c0 (by decide)

def b38 : Box := ⟨152,160,168,192,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b38c0 : Segment b38 0 256 27884 :=
  Segment.checked (readColumns 256 0x24ae070110a46e070104a42e0700fca3ee0700f4a38e0700eca34e0700e4a2ee0700dca26e07022d1636388381c08a450d0e18e0702291433383b81c089448c8e04e0702d56a89448c51fae0702d16888440c11ece07032994b45a221102f576b81c0d969201002e4690b85b82d173381c02d276381c02d278b81c02d27b381c02d27d381c02e27f381c02e281381c02f282b81c030284381c031285b81c032287381c033288381c035289381c03628a381c03828b381c03928bb81c03b28cb81c03d28d381c03f28d381c04228db81c04428db81c04728db81c04928db81c04c28d381c04f28cb81c05228c381c05528b381c05928ab81c05d289b81c060288b81c065287b81c069287381c06d286b81c072285b81c076285381c07b284b81c080284381c085283b81c08a283381c090282381c095281381c09a280381c0a027f381c0a627e381c0ab27d381c0b127c3c9e4ec76381c0b747abbddeea75381c0be4793a5d2e070314dd8e673381c0ce30000000000000000000000000000061af85a4b216d2b85c0ab173381c0a9275381c0a9277381c0a8279381c0a827ab81c0a927c381c0aa27db81c0ab27f381c0ac280b81c0ae281b81c0b0283381c0b2284381c0b5285381c0b82863d9ece0702f0e1af67b381c0c0386bd9ece070314e1af67b381c0ca386c0602f67b3add6e07034561cfc7e3adc0dd3873ac61ee0187b81c0d9287b81c0d5288381c0d1288381c0cd288b81c0ca288b81c0c7288b81c0c4288b81c0c1288b81c0be288b81c0bb288381c0b9288381c0b6287b81c0b4287b81c0b2287381c0b0286b81c0ad286381c0ab285b81c0a9285b81c0a8284b81c0a6284381c0a4283b81c0a3283381c0a1282381c0a0281b81c09e280b81c09d27fb81c09d27eb81c09c27db81c09b27cb81c09b27b381c09b27a381c09a278b81c09a277b81c09b276381c09b274b81c09c273381c09c271b81c09d27027c5b8a016c2885a6a4166a9c58aac100000079b81c0d627eb81c0d2283381c0ce286b81c0cb289b81c0c928cb81c0c728f381c0c5291b81c0c4294381c0c3296381c0c2298b81c0c129ab81c0c129c381c0c029e381c0c029fb81c0c02a1b81c0c02a3381c0c12a4b81c0c12a5b81c0c22a7381c0c22a8381c0c32a9b81c0c42aab81c0c52abb81c0c62ac381c0c72ad381c0c92adb81c0cb2adb81c0ce2ae381c0d052260eb8e07034d50933ae381c0d655240eb8e070365588d3adb81c0dd56a28eb6e057220ab4e557a14ab2e95820caaeed58a04aacf2591fcaa6f7591f8aa2fd591f0a9d03591e8a950a591e4a8b12591dca7d1c589d8962751581d055c731561c8554721539c454671176381c0dc6e35d3872479b81c0d96cb492c7347c381c0d76bb4da6ce479d95f8e070359acd168b2d1079580381c0c8282381c0c5284381c0c3285b81c0c0287b81c0bd289381c0ba28b381c0b828d381c0b528eb81c0b3290b81c0b0292b81c0ad295381c0ab297381c0a8299b81c0a529cb81c0a129f381c09f2a2381c09c2a4b81c0992a7b81c0972aa381c0952acb81c0932aeb81c0932b0b81c0932b2b81c0932b4381c0932b5b81c0942b7b81c0952b9381c0952bab81c0972bbb81c0982bd381c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b38_ok : Covered b38 := finish b38c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨144,160,0,192,32768,98304⟩ := (cutB 96 (cutF 65536 (cutB 48 (cutF 49152 b0_ok (cutF 57344 b1_ok b2_ok)) (cutF 49152 b3_ok (cutB 72 b4_ok b5_ok))) (cutF 81920 (cutB 48 (cutF 73728 b6_ok b7_ok) (cutF 73728 b8_ok b9_ok)) (cutB 48 (cutF 90112 b10_ok b11_ok) (cutF 90112 b12_ok b13_ok)))) (cutF 65536 (cutB 144 (cutF 49152 (cutB 120 b14_ok b15_ok) (cutB 120 b16_ok b17_ok)) (cutF 49152 (cutB 168 b18_ok b19_ok) (cutB 168 (cutF 57344 b20_ok b21_ok) (cutF 57344 b22_ok b23_ok)))) (cutB 144 (cutF 81920 (cutF 73728 b24_ok b25_ok) (cutF 90112 b26_ok b27_ok)) (cutF 81920 (cutB 168 (cutF 73728 b28_ok b29_ok) (cutF 73728 b30_ok (cutA 152 b31_ok b32_ok))) (cutB 168 (cutF 90112 b33_ok b34_ok) (cutF 90112 (cutA 152 b35_ok b36_ok) (cutA 152 b37_ok b38_ok)))))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
