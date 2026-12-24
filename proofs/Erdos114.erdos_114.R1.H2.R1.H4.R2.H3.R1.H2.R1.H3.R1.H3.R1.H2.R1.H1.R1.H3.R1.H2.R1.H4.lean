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
def b0 : Box := ⟨144,152,256,288,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26093 :=
  Segment.checked (readColumns 256 0x86b81c09a4d150e1ae0702653251386381c0984c13ce16e0702592c4c385381c0954a928e12e0702512847383b81c09349914e0ae0702492443381381c0b95ca452242480381c0b85c241204047e381c0b85c241203f47c381c0cc662e1708f478f55e6e07033198b75ba391c3c576381c0d868a190c3b4688e85b239172381c038274b81c038277381c037279b81c03727bb81c03727db81c03727f381c037281381c038283381c038284b81c039286381c039287b81c03a289381c03b28ab81c03c28bb81c03d28d381c03f28e381c04028fb81c042290b81c044291b81c046292b81c048293b81c04a294381c04c295381c04f295b81c051296381c054296381c057296381c05b295b81c05e295b81c062294b81c065294381c069292b81c06d291381c07228f381c07628d381c07b28ab81c07f288b81c084287381c089285381c08e283b81c094282381c099280b81c09f27f381c0a527db81c0ab27c381c0b227ab81c0b9278b81c0c1276381c0cb299485c6e070368e6b1819ac4c6690e199c2466505198c04662fe1983ec65cf9196bdc658f6195bd4652f41943cc64cf21923c8646f2190bc863ef218ebc8634f218c3cc62af4189bd4620f71863e460afd100000000000000006e3385c0cc171381c0cc271b81c0ce272381c0cf272b81c0d2272381c0d6271381c0dc20000000000072b81c0da274b81c0d5275b81c0d1276b81c0ce277b81c0cb278381c0c8278b81c0c5279381c0c2279b81c0bf27a381c0bd27ab81c0ba27ab81c0b727b381c0b527b381c0b227b381c0b027b381c0ae27b381c0ac27ab81c0aa27ab81c0a827a381c0a6279b81c0a4279381c0a3278b81c0a1278381c0a0277b81c09e277381c09d276381c09c275b81c09b274b81c09a273b81c09a272b81c099271b81c0982702605bc9716da5c5ae97168a5c5949716125c5749715a25c5e2e0703615a9937e381c0d352278e0ae070338a1ae07032ca28e07031ca34e070308a40e0702f4a4ae0702cca54e070294a5ee070284a66e070278a6ee070274a76e070270a7ee070270a86e070270a8ee070274a94e070278a9ae07027caa0e070280aa6e070284aace070288ab2e070290ab6e070294abae07029cabee0702a4ac2e0702acac6e0702b8ac8e0702c4acae0702d0acce0702dcacee0702e8ad0e0702f4ad0e070300ad2e07030cad2e070318ad2e070324ad2e070330ad2e07033cad0e07034cad0e070358acee070368acce070378acae21b1b9c6c4ec1b03c46bcf71ae3f86b3041ab42c6a5131a6c79cee070358e8b2b76381c0cf3783b1d8e874381c0cb479b81c0c827b3c1e0eb75b81c0c547c381c0c327dbd1e8ed76b81c0c147ebd5eaee77381c0c047fbddeeef77b81c0cf67af9602f87c3c1e0e07033d9ebd581be9f4f178b81c0ce672f1608fb7dbc9e4e0703399cbb5833cde6e0703359aba4843d1e8e07033198c2612e1612f47a381c0cc6630984b7585bd5eae0702d8e1af67b381c0b4387bddeee0702cce20e0702c8a24e0702c4a26e0702c0a2ae0702bca2ee0702bca34e0702bca3ae0702bca46e0702c0a58e0702c0a851188b81c0b13a5c562ae0702c4ea3188c381c0b13ab46e36e0702c4eb71d8eb81c0b23afc7e3ee0702c8ec52190b81c0b23b348e46e0702c8ed32492381c0b23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨152,160,256,288,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26072 :=
  Segment.checked (readColumns 256 0x86b81c09c4e160e1ae07026d3655386381c09a4d14ce16e0702613050385381c0974b934e12e0702592c4b384381c0954a924e0ce0702512847382381c0ba5d24d2645481381c0b95ca49244347fb81c0b95ca45224147db81c0b85c241204047bb81c0cc662e1708f478f95e4e070359acd168b3d9ecc662e1708f478f61d6e0703699e86430f11a23b16d0e85c8e0700e49d4e0700e49dce0700e09e6e0700e09eee0700e09f6e0700e09fce0700e0a04e0700e0a0ae0700e4a12e0700e4a18e0700e8a1ee0700eca22e0700f0a28e0700f4a2ee0700f8a32e070100a38e070104a3ce07010ca40e070114a44e070118a48e070120a4ce07012ca50e070134a52e07013ca56e070148a56e070154a58e070160a58e07016ca56e070178a56e070188a54e070198a50e0701a8a4ce0701b8a46e0701c8a3ce0701d8a34e0701eca2ae070200a22e070214a1ce070228a14e07023ca0ee070250a08e070268a02e0702809fce0702989f6e0702b09f0e0702cc9e8e0702e89e0e07030c9d6e070334a671e19ac5866b1119a43066707199c08664ff198bf0660f9197bdc65cf51963d0656f21953c4650f1193bc064aef191bbc642ef18fbbc63aef18dbbc632f018bbc4628f1188bcc61cf41853d8606fb100000000000000006eb445c0d0171b81c0d0272381c0d2272381c0d4272381c0d82703784000000000001cae07035c9d0e0703489d4e07033c9d8e07032c9dae0703209dee0703149e0e0703089e2e0703009e4e0702f49e4e0702e89e6e0702dc9e6e0702d49e8e0702c89e8e0702c09e8e0702b89e8e0702b09e6e0702a89e6e0702a09e4e0702989e2e0702909e2e07028c9e0e0702849dee0702809dce0702789d8e0702749d6e0702709d2e07026c9d0e0702689cce0702649c8e0702649c4e0702609be9816e25c5b29716aa5c59e9716425857e9715c25c56497179b81c0d655a64dfce070349449e383b81c0ce287381c0ca28ab81c0c628db81c0c1290b81c0bc293381c0b1295b81c0a4298381c0a029ab81c09d29cb81c09c29eb81c09b2a0b81c09b2a2381c09b2a4381c09c2a5b81c09d2a7b81c09e2a9381c09f2aab81c0a02abb81c0a12ad381c0a32aeb81c0a42afb81c0a62b0b81c0a82b1b81c0ab2b2381c0ad2b3381c0b02b3b81c0b32b4381c0b62b4b81c0b92b5381c0bb2b5381c0be2b5381c0c12b5b81c0c42b5b81c0c82b5b81c0cb2b5b81c0ce2b5381c0d22b5381c0d52b4b81c0d92b4381c0dd2b3b846cce51b23a86c4f01b0bd46bcfc1ae40c6b3091ab4446a31b74381c0d43a5c99dae974b99cce0703395e0e0703289e6e07031c9ece0703149f0e0703089f6e0703049fae0702fc9fee0702f8a02e07033d9ebd381be9f4f178b81c0ce672f1608e0703359aba3833f1f8f379b81c0cd66ae5610fe7f3d1e8e07033198b8584bd1e8e07033198c2612dd616f57ab81c0b63863d9ece0702d0e1cf77bb81c0b3387bddeee0702c8e22e0702c4a24e0702c0a28e0702bca2ae0702bca2ee0702bca34e0702bca3ae0702c0a40e0702c4a4ee0702c4a8d1389b81c0b13a745e2ee0702c8ea91a8d381c0b23acc7238e0702c8ebb1e8f381c0b23b0c8240e0702c8ec92291381c0b33) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨144,152,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 26975 :=
  Segment.checked (readColumns 256 0x220e07025d2e4d387b81c0964b12ce1ce0702512848386b81c09349918e18e0702492444385381c09148908e10e0702412040383381c0b85c23d1e3e482381c0b75ba391c3c480b81c0b75ba391c3b47eb81c0b75ba351a63318e55f2e07032d96b65b231183857a381c0cb65ad96c8c460dd5dae070361a083418d91a23516c0d05c6e0700cc9d2e0700cc9dce0700cc9e4e0700c89ece0700c89f4e0700c89fce0700cca04e0700cca0ae0700cca12e0700d0a18e0700d4a1ee0700d4a24e0700d8a2ae0700e0a2ee0700e4a34e0700e8a38e0700f0a3ee0700f4a42e0700fca46e070104a4ae07010ca4ee070114a50e070120a54e070128a56e070134a58e070140a58e07014ca58e070158a58e070164a56e070174a54e070184a50e070194a4ce0701a4a46e0701b4a3ee0701c4a38e0701d8a30e0701eca28e0701fca22e070214a1ce070228a16e07023ca10e070254a0ae07026ca04e0702849fce07029c9f6e0702b89eee0702d49e6f0783b9dce974b81c0be599c95dae070320e6f1b72381c0d939cc4c6730f19c42c66f0719b41066b0119a3fc664fd198bec660fa197be465af81963dc654f61943d864ef5192bd4646f5190bd463ef518ebd4634f618c3dc62af81893e461efa184bf84000000000000001a8d116eb2c5c0ca171381c0ca272381c0cc272b81c0ce272b81c0d1272b81c0d5271381c0db200000000000007036c5cae0703509d0e0703409d2e0703349d6e0703249d8e0703189dae07030c9dce0703009dee0702f49e0e0702ec9e0e0702e09e2e0702d49e2e0702cc9e2e0702c09e2e0702b89e0e0702b09e0e0702ac9dee0702a49dee07029c9dce0702949dae0702909d8e0702889d6e0702809d4e07027c9d0e0702789cee0702749cae0702709c6e07026c9c09a16fa645ba9916d2605ae98169a5c59e97164a5c5849715da5c56c97179381c0d757a60dfee0703454e9c384381c0cd288381c0c928bb81c0c528eb81c0c1291b81c0bc294381c0b7296b81c0af299381c0a829b381c0a429db81c0a229fb81c0a02a1b81c0a02a3381c09f2a5381c0a02a6b81c0a02a8b81c0a12aa381c0a22abb81c0a32acb81c0a42ae381c0a52af381c0a72b0b81c0a82b1b81c0aa2b2b81c0ad2b3381c0af2b4381c0b22b4b81c0b52b5381c0b82b5b81c0bb2b6381c0be2b6381c0c12b6b81c0c42b6b81c0c72b6b81c0ca2b6b81c0cd2b6b81c0d12b6381c0d42b6381c0d82b5b81c0db2b53806d2e41b43a06ceec1b2bc46c6f71b0bf06bf021aec206b50f1aac65d0e472381c0d54a848ddce773b81c0cd4a44b9e4ed76ba5d2e0703215ecf0783add6e0703111f2f2793b1d8e0703051f8f57abb9dce0702fd1fcf67b3bddee0702f5202f87c3c1e0e0702ed206fa7d3c5e2e0703359ab9582bedf6f279381c0cc662e1610f47a381c0cb65ad9214f57ab81c0cb65ad5218f67b381c0ca652d121cf77bb81c0c964ac9220f87c381c0c964af57ab15893e5f2e0702c0e28fa7d381c0ae38b3edf6e0702b0e30e0702aca34e0702a4a3ae0702a0a3ee0702a0a46e07029ca50e07029ca6ce07029ca91148a381c0a83a7c5e2ee0702a4ea91a8d381c0aa3ac47238e0702aceb91e8f381c0ac3b048240e0702b0ec72190b81c0ad3b3c8e46e0702b4ed52592b81c0ae3b6c9a4ce0702bcee12894381c0af3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨144,152,256,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26374 :=
  Segment.checked (readColumns 256 0x220e0702592c4b387b81c0954a924e1ce07024d2646386b81c09249110e18e0702452242385381c090480fce10e07023d1e3e383381c0b75ba391c3c482381c0b75ba351a3a480b81c0b75ba351a3947eb81c0b65b231183747cb81c0cb65ad96c8b458d95e8e070359accb65ad96c8b458d59dae0703619e81408cd1a03216c0c85c4e0700c49d0e0700c49dae0700c09e4e0700c09ece0700c09f4e0700c09fce0700c0a02e0700c0a0ae0700c4a10e0700c8a16e0700c8a1ce0700cca22e0700d0a28e0700d4a2ce0700dca32e0700e0a36e0700e8a3ae0700eca40e0700f4a44e0700fca46e070104a4ae07010ca4ce070118a50e070120a52e07012ca52e070138a52e070144a50e070150a4ee070160a4ce07016ca4ae07017ca46e07018ca40e07019ca3ce0701aca36e0701c0a30e0701d0a2ae0701e4a26e0701f8a20e07020ca1ae070220a16e070238a10e070250a0ae070264a04e0702809fee0702989f6e0702b49f0f57abc9e4ec76381c0b5579b81c0bd2773a9d4e773b81c0c7498c8dc8e070364e6b1919a45066911199c346650a198c1c66105197c0c65d01196bfc658fe1953f4652fc193bec64cfb1923e8644fa1903e863cfa18e3e8634fa18bbec62afc1893f461efe18540440000000000000001accd16eb245c0c9171381c0ca272381c0cb272b81c0ce272b81c0d1272b81c0d5271b81c0db200000000000000006f35c5c4e0703449c8e0703349cce0703249d0e0703189d2e07030c9d4e0703009d4e0702f49d6e0702e89d6e0702dc9d6e0702d49d6e0702cc9d6e0702c49d6e0702bc9d4e0702b49d4e0702ac9d2e0702a49d0e0702a09cee0702989cce0702949cae07028c9c8e0702889c4e0702849c0a016fa7c5ba9e16da785b09d16aa745a49c1672705949c161a7057a9c15b27455e9e179b81c0d727fb81c0d1284381c0cd288381c0c928bb81c0c528f381c0c2292381c0be294b81c0ba297381c0b6299b81c0b229c381c0ad29e381c0a92a0381c0a62a2381c0a52a4381c0a42a5b81c0a42a7b81c0a42a9381c0a42aab81c0a42ac381c0a52adb81c0a62af381c0a72b0381c0a82b1b81c0aa2b2b81c0ac2b3b81c0ae2b4381c0b12b5381c0b32b5b81c0b62b6381c0b92b6b81c0bc2b7381c0bf2b7381c0c22b7b81c0c52b7b81c0c82b7b81c0cb2b7b81c0ce2b7b81c0d22b7381c0d52b7381c0d92b6b81c0dd2b63846d6e51b53a46d2ee1b3bcc6caf81b1bf86c3031af4246b7101abc69d0e472381c0d44a9491dee773b81c0cc4a54c1e6e974b81c0c747b3c1e0eb75b81c0c347d3cde6ed76b81c0c047ebd5eaee77381c0be47fbddeeef77b81c0bc4813e5f2f178b81c0ba4823c9e4e07033198b8483bcde6e07032d96b6484bd1e8e07032d96b5485bd5eae07032994b4486bd9ece07032592b2487bddeee07032592b14893e5f2e07032190af48a3e9f4e07031d8ebb5dab962cfb7db81c0c6632e572ac58c3f1f8e0702ace34e0702a4a38e0702a0a3ce07029ca42e070298a48e070294a54e070294a6ee070294a95158ab81c0a63a8c6230e0702a0ead1b8db81c0a93ad4763ae0702a8ebd1f8fb81c0ab3b148642e0702acecd2391b81c0ac3b4c9248e0702b4ed92693381c0ae3b7c9e4ee0702b8ee52994b81c0af3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨152,160,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26980 :=
  Segment.checked (readColumns 256 0x88381c0994c948e1ee070261304f387b81c0964b130e1ce0702552a4a386381c0944a11ce16e07024d2645385381c0924910ce10e0702e572914890520ce0702e17090480fd206e0702e1708f478f9200e0702dd6e8e470f11f8e0702dd6e8e470ed1f0e07033198b75ba351a39579b81c0d66b345a2ce6732d96b65b2311838875b81c0d96720d06374688d85b435171b81c034274b81c034277381c034279381c03327b381c03327d381c03327f381c033280b81c034282b81c034284381c035285b81c035287381c036288b81c03728a381c03828bb81c03a28cb81c03b28e381c03d28f381c03e290381c040291381c042292381c044293381c046294381c048294b81c04b295b81c04e295b81c050296381c053296381c057296381c05a295b81c05e295381c061294381c065293381c069291b81c06d290381c07228e381c07628c381c07b28a381c080288b81c085287381c08a285381c090283b81c096282381c09b280b81c0a227f381c0a827d381c0af27b381c0b72793bddeed76ba5d2e0702fd66b2276381c0ca39c4646731219c4346710919bc1866d0219abfc668fd199bec662f91983e065ef7196bd8658f51953d0652f3193bcc64af3191bc8642f218fbc863af318dbcc632f418b3d0626f51883d8618f81833f040000000000000001bace1703345c6e0703389c8e0703409cae07034c9c8e07035c9c0de1000000000000007035c5c8e0703449cce0703349d0e0703289d4e07031c9d6e07030c9d8e0703009dae0702f89dae0702ec9dce0702e09dee0702d49dee0702cc9dee0702c49dee0702b89dce0702b09dce0702a89dae0702a49dae07029c9d8e0702949d6e07028c9d4e0702889d2e0702809d0e07027c9cee0702789cae0702749c6e0702709c4e07026c9c09a16f2645b69816c2605aa97168a5c59a97163a5c5809615ca585689717ab81c0d556a60e02e0703414c9b385381c0cc288b81c0c828c381c0c428f381c0c0292381c0bb295381c0b6297b81c0ae299b81c0a729c381c0a329e381c0a12a0381c09f2a2381c09f2a4381c09f2a5b81c09f2a7b81c09f2a9381c0a02aab81c0a12ac381c0a22adb81c0a32af381c0a42b0381c0a62b1381c0a72b2381c0a92b3381c0ac2b4381c0ae2b4b81c0b12b5b81c0b42b6381c0b72b6b81c0ba2b6b81c0bd2b7381c0bf2b7381c0c22b7b81c0c62b7b81c0c92b7b81c0cc2b7b81c0cf2b7381c0d32b7381c0d62b6b81c0da2b6b81c0de2b63886d4e61b4bac6d0f01b33d46c8fb1b14006c1061aec386b31774b81c0d33aa481deeb75b9dcee07033169d2a79bb9dce974b81c0c75a1ce5ecf0783add6e07030d5f2f2793b1d8e0703051f8f57abb9dce0702f91fce0702f0a02f87c3c1e0e0702e9206fa7d3c5e2e0702e520cfc7e3cde6e07033198b75843f9fcf47a381c0cb65ad9614ff7fbd5eae07032d96b55863d9ece07032994b34873ddeee07032592b24883e1f0e07032592b1488be1f0e07032190bc5e2bd626f97cb81c0ae38abe9f4e0702b0e2efb7db81c0ab38cb81c0a928db81c0a828eb81c0a7290381c0a7292381c0a7295b81c0a72a1c4622e0702a0e97158ab81c0a93a8c6230e0702a8ead1b8db81c0ab3ad4763ae0702b0ebd1f8fb81c0ad3b148642e0702b4ecb2291381c0ae3b449248e0702bced92693381c0af3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨152,160,256,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26355 :=
  Segment.checked (readColumns 256 0x88b81c0984c13ce20e07025d2e4d387b81c0954a928e1ce0702512847386b81c09349914e16e0702492443385381c09148904e10e0702e17090480fd20ce0702e1708f478f5206e0702dd6e8e470ed200e0702dd6e8d468e91fae07032d96b65b231183857c381c0cb65ad96c8c460dd5e6e0703499a36375b81c0d966a0502344680cc5b233171b81c032274b81c032276b81c031279381c03127b381c03127d381c03127eb81c031280b81c031282381c032284381c032285b81c033287381c034288b81c035289b81c03628b381c03728c381c03928db81c03a28eb81c03c28fb81c03e290b81c040291b81c042292381c044293381c046293b81c049294381c04c294b81c04e294b81c051294381c055293b81c058293381c05c292b81c060291b81c063290381c06828f381c06c28db81c07028c381c07528ab81c07a289381c07f288381c084286b81c089285381c08f283b81c094282381c09a280b81c0a127f381c0a727d381c0ae27bbd1e8f178badd6e0702d95e4e0702fc9d8e070328a651f19a45c6691319a43c6670b1994206630519840c65f011973fc65afd1963f0654fb194be864ef91933e0648f81913e0642f718fbdc63af718dbe0630f818b3e4626f9188be861afc183c0040000000000000001acd116eb345c0cd171b81c0ce272381c0d0272b81c0d3272381c0d7270378400000000000000001bad31703385c6e0703289cae0703189cce07030c9cee0703009d0e0702f49d2e0702e89d2e0702dc9d2e0702d49d2e0702cc9d2e0702c49d2e0702bc9d0e0702b49d0e0702ac9cee0702a49cce0702a09cae0702989cae0702909c6e07028c9c4e0702889c0a116fa805ba9f16da785b29e16b2745a89c1682705989c163a705829c15d2705669d156a785ece070354a02e070340a14e070330a24e070320a32e070310a3ee070304a4ae0702f4a56e0702e8a60e0702d4a6ae0702c4a72e0702b0a7ce0702a0a84e070298a8ce070290a92e07028ca9ae07028caa0e07028caa8e07028caaee070290ab4e070290abae070294abee070298ac4e07029cac8e0702a4acce0702acad0e0702b4ad4e0702c0ad6e0702c8ad8e0702d4adce0702e0adce0702ecadee0702f8ae0e070304ae0e070310ae2e07031cae2e070328ae2e070334ae2e070340ae0e070350ae0e070360adee07036cadce01b738c6d8e81b5bb06d4f11b43d86ccfc1b24086c5081afc3c6b71974b81c0d23ab489deeb75b9dcee07032d6a12c79bb9dce974b81c0c65a24edeef178badd6e07030d5f4f379bb5dae0703011faf57abb9dce0702f51fef77bbbddee0702ed204f97cbc5e2e0702e5208fb7dbc9e4e0702dd20efd7ebcde6e07032d96b6584bf9fcf47a381c0cb65ad561700803d5eae07032994b3586bd9ece07032592b2487bddeee07032592b1488be1f0e07032190af489be5f2e07031d8ebb5dab962afa7d381c0c6632e572ac58bbedf6e0702ace32fc7e381c0a938db81c0a828eb81c0a728fb81c0a6291381c0a5292b81c0a5296381c0a52a244a24e070298e9b168b381c0a83a9c6632e0702a4eb11c8e381c0aa3ae47a3ce0702acec12090381c0ac3b248a44e0702b4ecf2391b81c0ad3b5c964ae0702b8edd2793b81c0af3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨144,152,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26666 :=
  Segment.checked (readColumns 256 0x82b81c09f4f974e0ae0702fd7e9d4e969208e0702f97c9b4d959206e0702f57a9a4d151206e0702f57a994c945204e0702f178984c13d200e0702ed76964b1311fee0702ed76954a9291fae0702e974944a1211f6e0702e97493499191f2e0703359aba5d24d264557ab81c0cd66b0d86b95ca492443678b81c0d366108dd6e0703659a87439011a03f16b8f85c4e0700f49cee0700f09d8e0700f09e0e0700ec9e8e0700ec9f0e0700ec9f6e0700ec9fee0700eca04e0700eca0ae0700f0a10e0700f0a16e0700f4a1ce0700f8a22e0700fca26e070100a2ce070104a30e070108a34e070110a3ae070118a3ee07011ca42e070124a46e07012ca4ae070134a4ce070140a50e070148a52e070154a54e070160a54e07016ca56e070178a56e070184a56e070194a56e0701a0a56e0701b0a56e0701c0a50e0701d0a46e0701e4a3ae0701f4a2ee070208a24e07021ca1ce070230a14e070248a0ce07025ca06e0702749fee07028c9f8e0702a8a71307cb81c0b039e4a1eae0702e0e7f2278b81c0c03a0c71d8e070328e851571b81c0da3a1c38685081a140c682fd1a0be0680f419fbc067eed19f3ac67ae819e398676e419d38c672e119c38066ce019ab81c0de29a381c0dd299381c0dc298b81c0db297b81c0db296b81c0da296381c0da295381c0da294381c0d9293381c0d9292381c0d9290b81c0da28f381c0da28e381c0da28cb81c0db28b381c0db28a381c0dc288b81c0dc287381c0dd285b81c0de28438060ae01813845fee217db8c5f0e4179b984001c6e0703749c8e0703709c8e0703709c8e0703709c4e0703788000000000000000000000001aecf16eb1c5c0c3171381c0bf271b81c0bc272381c0b9272b81c0b6272b81c0b3272b81c0b1272b81c0af272b81c0ad272b81c0aa272381c0a9272381c0a7271b81c0a6271381c0a427028c5bea216ea845b6a016c27c5aa9f1692785989e162a7857a9e15b27455e9e178381c0d827e381c0d3282b81c0cf286b81c0cb28a381c0c728d381c0c2290381c0ba293381c0c0602c160a85427d656e0702f97cad56a91489b598381c0bd5eaad56a2512793c9969ab81c09829cb81c09729eb81c0962a0b81c0962a2b81c0962a4b81c0972a6381c0982a7b81c0992a9b81c09a2ab381c09b2ac381c09c2adb81c09e2af381c09f2b0381c0a12b1381c0a32b2381c0a52b3381c0a82b4381c0ab2b4b81c0ad2b5381c0b02b5b81c0b32b6381c0b62b6b81c0b92b7381c0bc2b7381c0bf2b7b81c0c22b7b81c0c52b7b81c0c82b7b81c0cc2b7381c0cf2b7381c0d32b6b81c0d62b6b81c0da2b6381c0de2b5b8c6d2e81b43b46ccf31b2be86c7011b04206bb1173b81c0d63acc69d8e070338eab2278381c0c93a84a9e6e070310e8d367b381c0c137cb81c0bf27db81c0bc27f381c0ba280381c0b9281381c0b8281b81c0b7282b81c0b6283b81c0b5284381c0b4284b81c0b4285b81c0b3286381c0ca652cce1ae07032592b2387381c0c964ac8e1ce07032592b1387b81c0b1287b81c0b1288381c0b0288be1f0e0702c0e22f87c381c0af3893e5f2e0702c0e24e0702c4a24e0702c8a26e0702cca26e0702d0a28e0702d8a95328a381c0b73a949e2ce0702e0eaf1b8db81c0b93ae47a3ce0702e8ec12090381c0ba3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨152,160,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26570 :=
  Segment.checked (readColumns 256 0x20ae07030582b158a854262582b81c0c060281405f482381c0bf5fa793c5b481b81c0be5f2713858481b81c0be5f26d3655481381c0bd5ea693453480b81c0bc5e2613050480381c0bc5e25d2e4e47f381c0bb5da592c4c47e381c0bb5da552a4a47d381c0cd66ae974944a1215f0e0703359ac4622e97493499199e8e0703419287439111e0e07035594874390d1d4e07036998413681005b03f171381c03e273b81c03e276381c03d278381c03d27a381c03c27bb81c03c27db81c03c27f381c03c280b81c03c282b81c03d284381c03d285381c03e286b81c03f288381c040289381c04128ab81c04228bb81c04328d381c04528e381c04628f381c048290381c04a291381c04c292381c04e293381c051293b81c053294381c056294b81c059295381c05c295381c05f295381c062295381c066295b81c069295381c06d295381c071294b81c075291b81c07928e381c07e28bb81c083289381c088286b81c08d284b81c092283381c098281381c09e27fb81c0a427e381c0ab29ccb5f0e0702c8e7b267a381c0b939fc85e0e070308e811a75b81c0cc3a144c6850d1a141c683011a0bec680f61a03c867eef19f3b067ce919eb9c678e519db8c674e119cb8066ee019b381c0dd29ab81c0dc299b81c0db299381c0db298381c0da297b81c0d9296b81c0d9296381c0d8295381c0d8294381c0d8293381c0d8291b81c0d8290b81c0d828f381c0d828e381c0d828cb81c0d928b381c0d928a381c0da288b81c0db287381c0db285b81c0dc284381c0dd282b81c0de281381c0de27fb805f8e017cb845eae3178394401c4e0703789c6e0703749c8e0703709c6e070374800000000000000000000000001accd16db185bac116faf85c0ba1702dc5c4e0702d49c6e0702c89c6e0702c09c6e0702b49c6e0702ac9c4e0702a49c0a81702985c0a516f2905baa316da885b2a116b2805a69f167a7c5929f160a785749f159a7c554a1179b81c0d627f381c0d2283381c0ce287381c0ca28ab81c0c628e381c0c1291381c0bb293b81c0c2612cd66ab55a9d4ea3696b81c0be5f2b55aa452281409b699381c0bd5ea64e6ce07025ca74e070258a7ee070254a86e070254a8ce070258a94e070258a9ae07025caa2e070260aa8e070264aaee070268ab4e070270abae070274abee07027cac4e070280ac8e070288acce070294ad0e07029cad2e0702a8ad4e0702b4ad8e0702bcadae0702c8adce0702d4adee0702e0adee0702ecae0e0702f8ae0e070304ae0e070310ae0e070320ae0e07032cae0e070338ae0e070348adee070358adce070364adce070374adae21b5b9c6d4ec1b4bc86cef91b2c006c7081b0445d0e070350eb91976b81c0cc3acc81e0e07031cea9277a381c0c43a74c1eee070300df2e0702f89f8e0702f09fce0702e8a00e0702e0a04e0702dca08e0702d8a0ce0702d4a0ee0702d0a12e0702d0a14e0702cca16e0702c8a18e0702c8a1ae07032592b2387381c0c964ac4e1ee07032592b1387b81c0b1288381c0b0288381c0b0288381c0af288b81c0af288b81c0b0288be1f0e0702c4e22e0702c8a22e0702cca22e0702d0a22e0702d8a22e0702dca9d3088b81c0b83aa4a224e0702e4eb32089b81c0ba3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨144,152,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27686 :=
  Segment.checked (readColumns 256 0x84b81c09b4d954e10e0702f57a994c94920ee0702f178984c14120ce0702f178974b93520ae0702ed76964b12d208e0702e974944a121204e0702e9749349919202e0702e57292491111fee0702e57291489091f8e0702e57291489051f4e07033198b85c241203f57b381c0cc662e1708f478f95e4e07034d9884420f11d8e0703659a84420ed19e3a16b8e45c038173b81c037275b81c037278381c03627a381c03627bb81c03627db81c03627f381c036281381c036282b81c037284381c037285b81c038287381c039288381c03a289b81c03b28ab81c03c28c381c03e28d381c03f28e381c04128fb81c043290b81c045291b81c047292b81c049293381c04b294381c04e294b81c051295381c053295b81c056295b81c05a295b81c05d296381c060296381c064296381c067296381c06b295381c070293381c07428fb81c07928d381c07d28ab81c082288b81c088286b81c08d285381c093283381c099281b81c09f29d4bdfee070294e7d297db81c0ac3a0491eee0702d0e851f79b81c0bd3a1c65dae07031ce891272381c0d93a2c2c68b061a2404688fd1a1be4684f61a13cc682f01a03b867eeb19f3a867ae819e398676e519d38c670e219bb8466ce019a380666e070378a62e070378a5ee070374a5ce070374a58e070370a54e070370a50e070370a4ae070370a46e070370a40e070370a3ce070370a36e070374a32e070374a2ce070374a26e070378a20e070378a1ae0185380610e0182384602e217f38c5f6e417b3945e0e910703785c6e0703749c8e0703709cae0703709c8e0703709c4e06fb748000000000000000000000000001a8ca16c3105b6bf16e2f05bcb816f2d45beb316fac05beae16fab05bcaa16eaa05b8a716da945b4a416c28c5aca116a2805a2a016727c5929e16227857c9d15ba745629d179381c0d753a88dfce070344a10e070334a20e070324a2ee070314a3ae070300a46e0702eca52e0702c0a5ee07030582b2592a954a653289a66e0702fd7eaf57a9d4ea351a79a70e0702f97cad56a954aa150a7d3e9c79e381c09b2a0b81c0992a2b81c0992a4381c0992a6381c0992a7b81c09a2a9b81c09b2ab381c09c2acb81c09d2ae381c09e2afb81c0a02b0b81c0a12b2381c0a32b3381c0a42b4381c0a72b5381c0a92b5b81c0ac2b6b81c0af2b7381c0b12b7b81c0b42b8381c0b72b8b81c0ba2b8b81c0bd2b9381c0c02b9381c0c32b9b81c0c62b9b81c0ca2b9b81c0cd2b9381c0d02b9381c0d42b8b81c0d82b8b81c0dc2b83806dee41b73a46daee1b5bcc6d4f91b43fc6cd061b1c3dcee070350ec11776b81c0cb3ae479e4e070314eb1267ab81c0c13a9cb5f2e0702f4e97377e381c0ba37fbf5fafb7dbddeeef77b81c0b8680b81c0b6282381c0b4283381c0b2284381c0b1285381c0b0286381c0ae286b81c0ae287b81c0ad288b81c0ac289381c0c6632ace290d86c1e0efa7d381c0c562aa9a2b0783be9f4e0703158aaa58b42210fb7db81c0c562aa962f0984bedf6e0703158ab75baa5a2f0984bedf6e0702a5230fc7e381c0a838cbf1f8e0702a0e36fd7eb81c0a738e3f9fce0702a0e3ae0702a4a3ce0702a8a8b3a8fb81c0ac3a7cae46e0702b8eab379bc6a34e0702c12b31c8e381c0b13aec7a3ce0702ccec32090381c0b43b2c8a44e0702d4ed12492381c0b63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨144,152,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27124 :=
  Segment.checked (readColumns 256 0x84b81c09a4d14ce10e0702f178984c14120ee0702f178974b93520ce0702ed76964b12d20ae0702e974944a121208e0702e9749349919204e0702e5729249111202e0702e57291489091fee0702e17090481011fae07033198b85c23d1e3e57d381c0cc662e1708f478f55ece07033198c763b0984b75ba391c3b779381c0d365209043a476381c0d9658e0d9e3716b8d85c036173381c035275b81c034277b81c034279b81c03427bb81c03427d381c03427f381c034280b81c034282381c034283b81c035285381c036286b81c037287b81c038289381c03928a381c03a28bb81c03c28cb81c03d28db81c03f28eb81c04128fb81c043290b81c045291b81c047292381c049292b81c04c293381c04f293b81c052293b81c055293b81c058293b81c05b293381c05e293381c062292b81c066291b81c06a290381c06e28eb81c07328cb81c07728b381c07c289b81c081288381c086286b81c08c285381c092283381c098281b81c09e27fb81c0a427e381c0ac29d4adf0e0702cce7d2479b81c0bc3a0475dcea7539dcee07031d6851672381c0d93a143c6850a1a1414683011a0bf4680f91a03d867ef419f3c467aef19ebb4678eb19dba8674e819c39c66ee619b39066ae3199b88664e119838465ee0196b80656e0194b80650e070378a4ae070378a46e070378a40e070378a3ce070378a36e018cb8062ce0189b80622e0187380616e118438460ae21813885fee317e3905f0e5179ba041c4e0703789c6e0703749c8e0703709cae07036c9c8e070379badb371381bedd20000000000000000000000000000000683145a6bf16aaec5acb816bad45aeb316bac45acaf16b2b45aaab169aa85a4a91682a059ca7165a9858ea5161294578a515aa98401e6e07035c9fee070344a10e070334a20e070324a30e070314a3ce070304a48e0702f4a54e0702e0a60e0702c4a6ae0702a4a72e070290a7ce070280a84e070278a8ce070274a94e070274a9ae070274aa2e070274aa8e070278aaee070278ab4e07027cabae070280ac0e070284ac6e07028cacae070290acee070298ad4e0702a0ad6e0702a8adae0702b4adce0702c0ae0e0702ccae2e0702d4ae4e0702e0ae6e0702ecae6e0702f8ae8e070304ae8e070310ae8e070320ae8e07032cae8e070338ae8e070348ae8e070354ae6e070364ae6e070374ae4e11b8b946e0ea1b73bc6daf51b5bec6d3011b3c206cb1074399cce472381c0d45b0c61dcea7539dcee07032d6bd2079381c0c53ad49dece070300ea9307cb81c0bd3a64e9f8e0702e4dfee0702dca04e0702d4a08e0702cca0ee0702c4a12e0702bca16e0702b8a1ae0702b4a1ee0702b0a20e0702aca24e0702a8a290d86c1e0efa7d381c0c562aa5a2ae0703158aa938b381c0c4622a0e2ee07031188a838c42a14fc7e381c0c46229d6330a853f1f8e07031188b65b29da34fd7eb81c0a738dbf5fae070298e3afe7f381c0a638f3fdfee070298e3ee07029ca3ee0702a4a913a90b81c0aa3a8cb24ae0702b0eaf399cc6e36e0702b92b91e8f381c0b03b048240e0702c8ec92291381c0b33b3c8e46e0702d0ed52592b81c0b53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨152,160,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27588 :=
  Segment.checked (readColumns 256 0x212e0702753a5a384381c09c4e15ce0ee0702f57a9a4d15120ce0702f57a994c94520ae0702f178974b939208e0702ed76964b131206e0702ed76954a929202e0702e974944a121200e0702e97493499191fce0702e57292491111f8e0703359ab95ca45224257cb81c0cc6630984b85c241204067ab81c0ce64a11083f478b81c0d464a0d063d475381c0da658f0d9e3b16c0e85c039173b81c038275b81c038277b81c037279b81c03727bb81c03727d381c03727f381c037280b81c037282381c038283b81c038285381c039286b81c03a288381c03b289381c03c28ab81c03d28bb81c03f28cb81c04028e381c04228f381c044290381c046291381c048292381c04a293381c04c293b81c04f294381c051294b81c054295381c057295381c05a295381c05e295b81c061295b81c065295b81c068295b81c06c295381c070292b81c07528fb81c07928cb81c07e28ab81c083288b81c088286b81c08e284b81c094283381c09a281381c0a029dcb5fce070298e7d287db81c0ae3a048dece0702d8e831d79381c0bf3a1c5dd8e070328e89101a2428689051a1c00686fb1a13e0684f41a0bc4680ef19fbb067eea19f3a067ae619e394674e319cb88670e119bb8066ae019a381c0de299381c0dd298b81c0dc297b81c0dc296b81c0db295b81c0db295381c0da293b81c0da292b81c0da291b81c0da290381c0da28eb81c0db28db81c0db28c381c0db28b381c0dc289b81c0dc288381c0dd286b81c0dd285381c0de283b80608e0180b805fce117db885f0e3179b90401c4e0703749c8e0703709c8e0703709c8e070370800000000000000000000000000001a0ca16b30c5b0be16d2e85b6b716e2d05b8b116e2bc5b8ad16e2ac5b6a916d29c5b2a616ba905aca316a2885a4a1167a805969f163a7c5829e15da7856a9e156a7c5eae070354a00e070340a12e070330a22e070320a30e070310a3ee070300a4ae0702e8a54e0702c4a60e07030984b359aad56a753a8da6ae0702fd7eaf57a9d4ea351a79a72e070270a7ce070268a84e070264a8ce070260a94e070260a9ae070264aa2e070268aa8e070268aaee07026cab4e070270abae070278ac0e07027cac4e070280acae070288acee070290ad2e070298ad6e0702a0adae0702acadce0702b8adee0702c4ae0e0702ccae2e0702d8ae4e0702e4ae6e0702f0ae8e0702fcae8e070308ae8e070314ae8e070324ae8e070330ae8e070340ae8e07034cae6e07035cae6e07036cae4e01b8b8c6e0e81b7bb46daf21b63e06d4ff1b44186cb0f74b81c0d23b1c59dce070328ebf1d79381c0c43ae491ece070300eaf2b7cb81c0bd3a8cc9f8e0702e8e8b407fb81c0b7381381c0b5282381c0b3283381c0b1284b81c0b0285b81c0af286381c0ae287381c0ad288381c0ac288b81c0ab289b81c0ab28a381c0c562aa8e2ae0703158aa938b381c0c562aa4e2ee0703158aa938bb81c0c4622d96ca848c381c0a828cc2a14fc7e381c0a748d3f5fae07029ce36fd7eb81c0a738dbf5fae0702a4e36e0702a8a36e0702b0a93388e381c0ae3a8cba3ae0702bceaf399ccaa55229146e36e0702c5ab71d8eb81c0b33afc7e3ee0702d0ec72190b81c0b53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨152,160,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27041 :=
  Segment.checked (readColumns 256 0x214e0702713857384b81c0bd5ea693454484381c0bd5ea653251483b81c0bc5e261304f483381c0bb5da592c4c482381c0bb5da552a4a481b81c0ba5d2512847481381c0ba5d24d2645480381c0b95ca49244347f381c0b95ca45224147e381c0cc662e17090481015f2e07033198c2612e1708f478f99eae07033d8e82410f11e2e0703559082410ed1d4e070369943a3678e05ae371700dc5cce0700d89d6e0700d49dee0700d49e6e0700d49ece0700d49f4e0700d49fae0700d4a02e0700d4a08e0700d4a0ee0700d8a12e0700dca18e0700e0a1ee0700e4a22e0700e8a28e0700eca2ce0700f0a30e0700f8a34e070100a38e070104a3ce07010ca40e070114a44e070120a46e070128a4ae070134a4ae07013ca4ce070148a4ce070154a4ce070164a4ce070170a4ae07017ca48e07018ca46e07019ca44e0701aca3ee0701bca38e0701cca32e0701e0a2ae0701f4a24e070208a1ee07021ca18e070234a12e070248a0ce070260a04e07027c9fee0702989f6e0702b4a77297bb81c0b539f489e4e0702f8e811b76381c0c93a0c506850e1a1424683041a0bfc680fc1a03e067ef519f3c867cf019ebb8678ec19dba8674e819cb9c670e619bb9066ae319a388666e1198b80660e0197380658e070378a56e070374a52e070374a4ee070374a4ae070374a44e070374a40e070374a3ae070374a36e070374a30e070374a2ce070374a26e070378a20e070378a1ce070378a16e018438060ae01813845fee117e3885f2e317ab905dce81071381c0dd272381c0dc272381c0dc272381c0dc200000000000000000000000000000000065b185a0bf1692e85a6b716a2d05a8b2169ac05a6ae1692b05a2ab167aa859aa9165aa0590a716229c57ea715c29c55cab1007ab81c0d5280b81c0d0285381c0cc289381c0c828cb81c0c4290381c0c1293381c0bd296381c0b8298b81c0b129b381c0a929db81c0a329fb81c0a02a1b81c09e2a3b81c09d2a5b81c09c2a7b81c09c2a9381c09d2ab381c09d2acb81c09e2ae381c09e2afb81c09f2b1381c0a12b2381c0a22b3b81c0a32b4b81c0a52b5b81c0a72b6b81c0aa2b7381c0ac2b8381c0af2b8b81c0b22b9381c0b52b9b81c0b72ba381c0ba2bab81c0bd2bab81c0c02bb381c0c32bb381c0c72bb381c0ca2bb381c0cd2bb381c0d12bb381c0d42bab81c0d82bab81c0dc2ba3806e6e41b93a46e2ee1b7bd06dcfa1b64006d5081b3c41d2e070348ec91877badd6e773b81c0c95b0c7de6e070310ebb267bbd1e8f178badd6e0702fdab32d7d381c0bc3a94d5fae0702e4e00e0702d8a04e0702d0a0ae0702c8a0ee0702c0a14e0702bca18e0702b8a1ae0702b0a1ee0702aca22e0702aca270f87c321906833e5f2e0702a9a28e0702a4a2ae07031188a838bb81c0c4622a0e311188c2a14fc7e381c0c46229da30e07031188a738cb81c0c4622d96ca748d42e16fd7eb81c0c361ad56aa668dc3218fd7eb81c0a648e3f9fce070294e38fe7f381c0a638ebf9fce07029ce3ae0702a0a3ae0702a8a99398eb81c0ac3aa4be3ce0702b8eb33a9d4ae572391c7238e0702c1abd1f8fb81c0b23b148642e0702ccecb2291381c0b43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨144,152,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26459 :=
  Segment.checked (readColumns 256 0x202e0702ed2e6a37fb81c0bc4e194dfce0702f5426137eb81c0bf53178df8e07030156974ba0d065b57db81c0c257960df4e070311665537cb81c0c65bac562ab55a793c854294ddeee070325745037b381c0cc5e938de8e07033d8086431311e4e0703498687439291dce0703598c49375381c0da6491cd9a4616a9105bc43172381c042274b81c042276b81c041278381c04027a381c04027bb81c04027d381c04027eb81c040280381c040281b81c040283381c041284381c042285b81c042286b81c043288381c044289381c04628a381c04728b381c04828cb81c04a28db81c04c28eb81c04e28f381c050290381c052291381c054291b81c057292381c05a292381c05d292b81c060292b81c063292b81c066292b81c06a292381c06e291b81c071291381c07528fb81c07928e381c07d28c381c08228a381c086287b81c08b286381c09029ccc610e070258e7b2e82381c09b3a04ae00e070288e85287eb81c0a83a2491f2e0702bce8d207ab81c0b73a3c71e2e0702fce911676381c0ca3a4c41c6e070368e950a1a540c692fd1a4bdc692f11a43b4690e91a3b9868ee31a338068ae070378a8ae070370a88e070368a86e070360a84e070358a82e070354a80e07034ca7ce070348a7ae070344a78e07033ca74e070338a72e070334a6ee070330a6ae07032ca68e07032ca64e070328a5ee070328a5ae070324a56e070324a50e070324a4ce070324a46e070324a40e070328a3ce070328a36e070328a30e07032ca2ae070330a24e070330a1ee070334a18e070338a12e07033ca0ce070344a06e0703489fee07034c9f8e0703589f0e0703649e8e0703709dee0703709d6e0703709cee0703709c6e07037880000000000000000000000000000000000000192c3166af459cb91672dc59cb41662cc594b2163ac4584b110000078381c0d827db81c0d3282381c0cf286381c0cb289b81c0c828cb81c0c428fb81c0be292b81c0b6295381c0a4297b81c09d29a381c09929cb81c09729eb81c0952a1381c0952a3381c0942a5381c0942a7381c0952a8b81c0962aa381c0972abb81c0982ad381c0992aeb81c09a2b0381c09c2b1381c09d2b2381c09f2b3b81c0a12b4381c0a42b5381c0a62b6381c0a92b6b81c0ac2b7381c0ae2b8381c0b12b8b81c0b42b8b81c0b72b9381c0ba2b9b81c0bd2b9b81c0c02b9b81c0c32b9b81c0c72b9b81c0ca2b9b81c0cd2b9b81c0d12b9b81c0d52b9381c0d92b8b81c0dd2b83846dee61b73b06daf41b5bec6d5031b3c2dcee070354ecb1276381c0cc3b1461e0e070318ebf1e7a381c0c13adc91eee0702f4eaf2a7d381c0ba3a94c1fae0702dce933a7fb81c0b4380b81c0b2282381c0b0282b81c0af283b81c0ae284b81c0ac285381c0ac286381c0ab286b81c0ab287381c0aa287b81c0aa287b81c0aa288381c0ab288381c0ab288381c0ac288b81c0ad288b81c0ad288b81c0c763ab8e20e07032190af387b81c0b0287b81c0b1287381c0b2286b81c0b3286381c0b5285b81c0b6285381c0b8284b81c0ba2a44ea10e0702f0ea33083381c0bd3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨152,160,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26280 :=
  Segment.checked (readColumns 256 0x81b81c0ba451d0e02e0702f1246d37fb81c0bd4c1a0dfce0702fd3c6437eb81c0c051980df6e0703094e5d37d381c0c455968df2e070319605737c381c0c859a11086c361515eee07032d6e5237ab81c0cd5d140de6e0703417c4e378b81c0d360a1d0e4c476b81c0d762128dd0e07036d8e4836691c5aa4616f1145c8e0701109d0e07010c9d8e0701089e0e0701089e6e0701049ece0701049f2e0701049f8e0701049fee070104a04e070104a0ae070108a0ee07010ca14e07010ca18e070110a1ee070114a22e070118a26e070120a2ce070124a30e07012ca34e070134a38e07013ca3ce070144a3ee07014ca42e070154a44e070160a46e07016ca46e070178a46e070184a48e070190a48e07019ca46e0701aca44e0701bca42e0701c8a40e0701d8a3ae0701e8a34e0701fca2ce07020ca24e070220a1ce070230a14e070244a0ee07025ca7b2d81b81c09c39fca9fee07028ce85277e381c0a93a248df0e0702c0e8b1f7ab81c0b83a346de0e070304e8f1575b81c0cc3a443c693081a4c08692fb1a43d4690f01a43b068ee81a3b9468ce21a2b8068ae070374a88e07036ca86e070364a84e07035ca82e070354a80e070350a7ee070348a7ce070344a78e07033ca76e070338a74e070334a70e070330a6ce07032ca6ae070328a66e070324a62e070324a5ee070320a58e070320a54e070320a50e070320a4ae070320a44e070320a40e070320a3ae070324a34e070324a30e070324a2ae070328a24e07032ca1ee070330a18e070334a12e070338a0ae07033ca04e0703409fee0703449f6e07034c9f0e07035c9e8e07036c9dee0703709d6e0703709cce0703709c4e0100000000000000000000000000000000000000000632f458eba1632e0586b715eae44000001e4e07035c9fae070348a0ae070338a1ae07032ca28e07031ca34e07030ca40e0702f8a4ce0702e0a56e070298a60e070278a6ae070268a74e070260a7ce070258a86e070254a8ee070250a96e070254a9ee070254aa4e070258aaae070258ab0e07025cab6e070264abce070268ac2e07026cac6e070274acce07027cad0e070284ad4e07028cad6e070298adae0702a0adce0702acae0e0702b8ae2e0702c0ae4e0702ccae6e0702d8ae6e0702e4ae8e0702f0aeae0702fcaeae07030caeae070318aeae070324aeae070334aeae070340ae8e070350ae8e070360ae6e070370ae4e11b8b986e0ec1b7bd06dafb1b640c6d50b74381c0d33b3c45dae07032cecb1778b81c0c53b1475eae070300ebd227c381c0bc3adc9df6e0702e4ead2d7eb81c0b63a84d200e0702d0e04e0702c4a08e0702bca0ce0702b8a10e0702b4a12e0702aca16e0702aca18e0702a8a1ae0702a4a1ce0702a4a1ee0702a4a20e0702a4a20e0702a8a22e0702a8a22e0702aca22e0702b0a22e0702b4a22e0702b4a20e07031d8eae387b81c0b0287b81c0b1287381c0b2286b81c0b3286381c0b4285b81c0b6285381c0b8284381c0b9283b81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨144,152,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26706 :=
  Segment.checked (readColumns 256 0x81381c0be280381c0bf27f381c0c1451d4df8e07030d266e37d381c0c54c9a4df0e07031d3e6537b381c0c952184de8e07032d525e379b81c0cd5696cde2e07033d6285429611dee0703456c56377381c0d45d150dd6e07035d7c51374381c0da6193cd944e1691305b24b16f9285c8e0701249d0e0701209d6e07011c9dce0701189e2e0701189e8e0701189eee0701149f4e0701149f8e0701189fce070118a02e070118a06e07011ca0ae070120a10e070124a14e070128a18e07012ca1ce070130a20e070138a24e07013ca28e070144a2ce07014ca30e070154a32e07015ca34e070168a36e070170a36e07017ca38e070188a38e070198a38e0701a4a36e0701b0a36e0701c0a34e0701d0a30e0701dca2ee0701eca2ae070200a24e070210a1ee070220a1ae070234a14e070248a0ce07025ca06e070270a792f80381c0a23a0ca1fae0702a0e8b247cb81c0af3a3c7deae0702d8e951a78b81c0bf3a5c51d8e070324e9b0e71b81c0da3a6c2069b011a6be869af31a6bb869ae91a6b9469ae21a6380698e070370a96e070364a96e07035ca94e070354a92e070348a90e070340a8ee070338a8ce070330a8ae07032ca88e070324a86e07031ca84e070318a80e070310a7ee07030ca7ae070308a76e070304a72e070300a6ee0702fca6ae0702f8a66e0702f8a60e0702f4a5ce0702f4a56e0702f4a50e0702f4a4ce0702f4a46e0702f4a40e0702f4a3ae0702f4a34e0702f8a2ee0702f8a28e0702fca20e070300a1ae070304a14e070308a0ce07030ca04e070349a4c437f381c0d46a31cdf4e070359accc37b381c0d5278b81c0d9275b81c0dc272381c0de2000000000000000000000000000000000000000000000000000077b81c0d827d381c0d3281b81c0cf285381c0cc288b81c0c928bb81c0c628eb81c0c2291b81c0be294381c0b8296b81c0ac299381c0a329bb81c09e29e381c09b2a0381c0992a2381c0982a4381c0972a6381c0972a8381c0972aa381c0982abb81c0982ad381c0992aeb81c09a2b0381c09b2b1b81c09c2b3381c09d2b4381c09f2b5381c0a12b6381c0a32b6b81c0a62b7b81c0a82b8381c0ab2b9381c0ae2b9b81c0b12ba381c0b32bab81c0b62bb381c0b92bb381c0bc2bbb81c0c02bbb81c0c32bbb81c0c62bbb81c0ca2bbb81c0cd2bbb81c0d12bbb81c0d52bb381c0d92bb381c0dd2bab886e8e81b9bbc6e4f71b8bfc6df0773b81c0d53b6c35d8e07032ced71278b81c0c43b4c5deae0702f8ecd1b7c381c0ba3b1c7df6e0702d8ec1237fb81c0b23aec9a02e0702bceb32a82381c0ac3aa4be0ce0702a4e9d3584b81c0a7385b81c0a5286381c0a3287381c0a1287b81c0a0288381c09f288b81c09e289381c09d289381c09c289381c09c289381c09c289381c09c289381c09d288b81c09e288b81c09f288381c0a1287b81c0a5287381c0a9286b81c0ac286381c0af285381c0b1284b81c0b4284381c0b6283b81c0b8282b81c0b9282381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨152,160,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 26685 :=
  Segment.checked (readColumns 256 0x82b81c0bd281b81c0be280381c0c027f381c0c127e381c0c3461d0df4e070315286d37c381c0c74d9a0deceb75b81c0c9501911e8e07032d4a60379381c0cd55174de2e07033d5c5a377b81c0d259960ddae0703517055375b81c0d75e14cdcee07036d845136493c5a24e16c1305bc4b171b81c04a273b81c049275381c048276b81c048278381c047279b81c04727b381c04727cb81c04727db81c04727eb81c047280381c048281381c048282381c049283b81c04a284b81c04b285b81c04c286b81c04d287b81c04f288b81c050289b81c05228ab81c05428b381c05628c381c05828cb81c05b28cb81c05e28d381c06028d381c06328d381c06728d381c06a28d381c06d28cb81c07128c381c07528bb81c07928ab81c07d289b81c081288b81c085287381c089285b81c08e284381c093282b81c098281381c09e29b4d1fee07028ce7f297e381c0aa3a1c91f0e0702c0e8d1f7ab81c0b83a4465e0e070304e951375b81c0cc3a5c34699071a6400698f81a63c8698ed1a63a0698e41a6384696e070378a96e07036ca94e070364a94e070358a92e070350a90e070348a8ee070340a8ee070338a8ce070330a88e070328a86e070320a84e070318a82e070314a7ee07030ca7ce070308a78e070304a74e070300a72e0702fca6ce0702f8a68e0702f4a64e0702f4a5ee0702f0a5ae0702f0a54e0702f0a50e0702eca4ae0702eca44e0702eca3ee0702f0a38e0702f0a32e0702f0a2ce0702f4a26e0702f8a20e0702f8a18e0702fca12e070300a0ae070304a04e070345a2c237f381c0d369b14df2e070351a8c837ab81c0d86c33cde0e0703649d4e0703709c4e01000000000000000000000000000000000000000000000000000079381c0d727e381c0d2282381c0cf285b81c0cc289381c0c928c381c0c628f381c0c2292381c0be294b81c0b9297381c0b1299b81c0a529c381c0a029eb81c09c2a0b81c09a2a2b81c0992a4b81c0982a6b81c0982a8b81c0982aab81c0982ac381c0982adb81c0992af381c09a2b0b81c09b2b2381c09c2b3b81c09d2b4b81c09f2b5b81c0a12b6b81c0a32b7b81c0a62b8381c0a82b9381c0ab2b9b81c0ad2ba381c0b02bab81c0b32bb381c0b62bbb81c0b92bbb81c0bc2bc381c0bf2bc381c0c22bcb81c0c62bcb81c0c92bcb81c0cd2bcb81c0d12bc381c0d42bc381c0d82bbb81c0dd2bbb886ece81babbc6e8f81b94006e30774381c0d23b7c35dae070324edb1279381c0c33b5c59eae0702f4ed1197cb81c0b93b3475f8e0702d4ec72080381c0b13b048e06e0702b8eb92682b81c0ab3ac506832a84381c0a84a9d02812e85381c0a64a6d02813486381c0a4487381c0a2287b81c0a0288b81c09f289381c09e289381c09c289b81c09b289b81c09b289b81c09a289b81c09a289b81c09b289381c09b289381c09c288b81c09d288381c09f287b81c0a3287381c0a7286b81c0ab286381c0ae285381c0b1284b81c0b3284381c0b5283381c0b7282b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨144,152,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 26046 :=
  Segment.checked (readColumns 256 0x206e0702e52863381381c0ba4d17ce00e0702f13c5b37fb81c0bd51960dfae0702fd4e5537e381c0c156148df6e070311604f37cb81c0c659934df0e0703256e4b37b381c0cc5d124de8e07033d7a47379381c0d26020d0645477b81c0d66190cdd4e0703698e423661005a83f16e8f85c6e0700f49d0e0700f09d8e0700f09dee0700ec9e6e0700ec9ece0700ec9f2e0700ec9f8e0700ec9fee0700eca04e0700eca08e0700f0a0ee0700f4a12e0700f4a16e0700f8a1ce070100a20e070104a24e070108a28e070110a2ce070114a2ee07011ca32e070124a34e07012ca38e070138a3ae070140a3ce07014ca3ce070158a3ce070164a3ce070170a3ce07017ca3ae07018ca38e070198a36e0701a8a34e0701b8a30e0701c8a2ce0701d8a28e0701eca22e0701fca1ee070210a18e070224a12e070238a0ce07024ca08e070264a02e0702809fae0702989f4e0702b4a792d7b381c0b53a0495e4e0702f8e851f76b81c0c93a245dc8e070368e8b111a2c2c68b041a2bf868af91a2bd068af01a23b4688ea1a239c686e41a1388684e01a0b81c0de2a0381c0dc29fb81c0db29f381c0d929eb81c0d729e381c0d629db81c0d529cb81c0d429c381c0d229b381c0d129ab81c0d0299b81c0d0298b81c0cf297b81c0ce296b81c0ce295b81c0ce294381c0cd293381c0cd291b81c0cd290b81c0cd28f381c0cd28e381c0ce28cb81c0ce28b381c0ce289b81c0cf288381c0d0286b81c0d0285381c0d1283b81c0d2282381c0d3280b81c0d427eb81c0d727cb81c0da27ab81c0dc278b81c0dc276381c0db273b81c0dc271b81c0de2000000000000000000000000000000000000000000000000000078b81c0d727e381c0d2282b81c0ce286b81c0cb28a381c0c828db81c0c5290b81c0c1293b81c0bd296381c0b9299381c0b329bb81c0aa29db81c0a32a0381c09f2a2381c09c2a4b81c09b2a6b81c09a2a8381c09a2aa381c09a2abb81c09b2ad381c09c2aeb81c09d2b0381c09e2b1b81c09f2b2b81c0a02b4381c0a22b5381c0a42b6381c0a62b7381c0a92b7b81c0ab2b8b81c0ae2b9381c0b12b9b81c0b32ba381c0b62bab81c0b92bb381c0bc2bb381c0bf2bbb81c0c22bbb81c0c62bbb81c0c92bbb81c0cc2bbb81c0d02bb381c0d42bb381c0d72bab81c0db2bab806e8e41b9ba86e2f01b83dc6dcfe1b6c186d50e73b81c0d53b4455dae07032cecb1c78b81c0c53b1489eae070300ebd297c381c0bc3accbdf6e0702e4ea7377f381c0b5380b81c0b3281b81c0b1282b81c0af283b81c0ad284b81c0ac285b81c0aa286b81c0a9287381c0a9287b81c0a8288381c0a7289381c0a7289381c0a7289b81c0a8289b81c0a8289b81c0a928a381c0a928a381c0aa28a381c0c6632ace26e0703198cab389b81c0ad289381c0ae288b81c0af288381c0b0287b81c0b2287381c0b3286b81c0b5286381c0b72a84ee14e0702e4eaf3284b81c0bb3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨152,160,320,352,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27547 :=
  Segment.checked (readColumns 256 0x210e0702d12a66382b81c0b54d188e06e0702dd3c5e381381c0b95196ce00e0702ed4e5837f381c0bd55954dfae0703015c5237e381c0c259140df4e0703156a4e37cb81c0c85c130deee07032d764a37ab81c0ce5f120de4e0703498083419191dce0703598644374b81c0da6390cd9a4116b1005bc3f171b81c03e274381c03d276381c03d277b81c03c279b81c03c27b381c03c27cb81c03c27e381c03c27fb81c03c281381c03c282381c03d283b81c03e284b81c03e286381c03f287381c040288b81c042289b81c04328ab81c04528bb81c04628cb81c04828db81c04a28eb81c04c28fb81c04e290b81c051291381c053291381c056291b81c059291b81c05c292381c05f292381c063291b81c066291b81c06a291381c06e290b81c07228fb81c07628e381c07a28cb81c07e28ab81c083289381c088287381c08d29ecb614e070248e832a83b81c0983a1c9e06e070278e89247fb81c0a53a3485f6e0702b0e8f1d7bb81c0b53a4461e4e0702f8e931376381c0c93a5434695071a5404694fb1a53d8694f21a4bb8692eb1a43a0690e51a3b8868ce01a3381c0de2a2b81c0dc2a2381c0da2a1b81c0d82a1381c0d72a0381c0d529fb81c0d429f381c0d229eb81c0d129db81c0d029d381c0cf29c381c0ce29b381c0cd29ab81c0cc299b81c0cb298381c0cb297381c0ca296381c0ca294b81c0ca293b81c0ca292381c0ca290b81c0ca28fb81c0ca28e381c0cb28cb81c0cb28b381c0cc289b81c0cc288381c0cd286b81c0ce285381c0cf283b81c0d0282381c0d1280381c0d227eb81c0da6d34cdf2e0703609eae07036c9e2e0703709d8e0703709cee0703709c4e0100000000000000000000000000000000000000000000000000007ab81c0d627fb81c0d0284381c0cc288381c0c928bb81c0c528eb81c0c2291b81c0bd294b81c0b8297381c0af29a381c0a629cb81c0a029eb81c09c2a1381c0992a3381c0982a5381c0972a7381c0972a9381c0972aab81c0982acb81c0982ae381c0992afb81c09a2b1381c09c2b2381c09d2b3b81c09e2b4b81c0a02b5b81c0a22b6b81c0a42b7b81c0a72b8381c0a92b9381c0ac2b9b81c0af2ba381c0b22bab81c0b42bb381c0b72bbb81c0ba2bc381c0bd2bc381c0c12bcb81c0c42bcb81c0c72bcb81c0cb2bcb81c0ce2bcb81c0d22bc381c0d52bc381c0d92bbb81c0de2bb3886ece71ba3b46e6f31b93e86e1021b7425d2e070344ed91077381c0c83b5459e6e070308ecf1b7bb81c0bd3b2481f6e0702e4ec3257f381c0b53af4a602e0702c8eb52e82381c0af3aacd20ee0702b0e9b3c84b81c0aa386381c0a8287381c0a7288381c0a5288b81c0a4289b81c0a328a381c0a228b381c0a128bb81c0a128c381c0a028c381c0a028cb81c0a128cb81c0a128cb81c0a228cb81c0a328cb81c0a328cb81c0c261290e30e07030d86a638bb81c0a828b381c0aa28a381c0ab289b81c0ad289381c0af288b81c0b12a7ce21ee0702d0ead3187381c0b63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨152,160,320,352,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27416 :=
  Segment.checked (readColumns 256 0x212e0702cd2863383381c0b44c97ce08e0702d93a5b381b81c0b850960e02e0702e94a5537fb81c0bd54948dfce0702fd5a5037e381c0c258134df6e070315664b37cb81c0c85b924deee07032d724737ab81c0ce5e2050245479381c0d25f90cddee0703598442374b81c0da63100d9a3f16a8f45ba3c171b81c03c273b81c03b275b81c03a277b81c03a279381c03927ab81c03927cb81c03927e381c03927f381c03a280b81c03a282381c03b283381c03b284b81c03c285b81c03d286b81c03e287b81c03f289381c04128a381c04228b381c04428c381c04628cb81c04828db81c04a28eb81c04c28f381c04f28fb81c05128fb81c054290381c057290381c05a290381c05e290381c06128fb81c06528f381c06828eb81c06c28e381c07028d381c07428c381c07928ab81c07d289381c082288381c087286b81c08c285381c091283381c09729ecbe06e070274e812a7fb81c0a43a1495f6e0702b0e89217bb81c0b43a3471e4e0702f4e8f1676381c0c93a44406910a1a4c10690ff1a43e8690f51a43c468eee1a3bac68ce81a339868ae31a2384688e01a1b81c0dd2a1381c0db2a0b81c0da2a0381c0d829fb81c0d629eb81c0d529e381c0d429db81c0d329cb81c0d129c381c0d029b381c0cf29a381c0ce299381c0ce298381c0cd297381c0cd296381c0cc294b81c0cc293b81c0cc292381c0cc291381c0cc28fb81c0cc28e381c0cc28cb81c0cd28bb81c0cd28a381c0cd288b81c0ce287381c0cf285b81c0d0284381c0d0282381c0d2280b81c0d327eb81c0d427d381c0d827b381c0db278b81c0dc276381c0db274381c0dc27138040000000000000000000000000000000000000000000000000001eae070354a00e070340a12e070330a22e070324a30e070314a3ce070308a48e0702fca54e0702eca60e0702d8a6ae0702c0a74e0702a0a7ee070288a86e07027ca90e070270a98e07026caa0e070268aa6e070268aaee070268ab4e07026cabae07026cac0e070270ac6e070274acce070278ad0e070280ad6e070284adae07028cadee070298ae2e0702a0ae4e0702acae8e0702b4aeae0702c0aece0702ccaeee0702d8af0e0702e4af2e0702f0af4e0702fcaf4e070308af4e070314af6e070320af6e070330af6e07033caf4e07034caf4e07035caf2e07036caf2e01bc38c6eee81bb3b86eaf51ba3ec6e5031b842dd2e070344edd1277b81c0c83b5c61e6e070304ed31d7bb81c0bc3b3489f6e0702e0ec7277f381c0b43afcb204e0702c4eb73282b81c0ae3aace20ee0702b0e974285381c0a9386381c0a7287381c0a6288381c0a4289381c0a328a381c0a228ab81c0a128bb81c0a028c381c09f28cb81c09f28d381c09f28d381c09f28d381c09f28db81c0a028db81c0a128db81c0a128d381c0c160a88e32e07030d86a538c381c0c361ad56aa648bb81c0a828b381c0aa28ab81c0ac289b81c0ae289381c0b02a9ce222e0702c8eb33287b81c0b53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨144,152,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 26793 :=
  Segment.checked (readColumns 256 0x20ae0702eca06e0702f4fe77380381c0bf459b0dfce070305246637db81c0c34c188df2e0703153a5e37bb81c0c7511f8fc5a47ab81c0c9539fcfe574a2cede8e07033156554a3cdde4e0703395e524a3cd1e0e07034566504a44c1dce07034d704d4a44b5d8e070359784b4a3cadd0e070369844a4a3ca190482a24a9a0462a0cb1b04529ecbdbc44271b81c043273b81c042275381c041277381c041278b81c040279b81c04027b381c04027cb81c04027db81c04027eb81c04127fb81c041281381c042282381c043283381c044284381c045285381c046286381c047286b81c049287b81c04b288b81c04c289381c04e28a381c05028ab81c05328b381c05628b381c05828bb81c05b28bb81c05f28bb81c06228bb81c06528b381c06928ab81c06c28ab81c070289b81c074289381c078288b81c07d287b81c081286b81c086285b81c08a284381c08f283381c095281b81c09a280381c0a027eb81c0a627d381c0ad2a04a5ece0702d4e892279381c0be3a3c6ddae070320e911472381c0da3a4c38695081a5404694fa1a53d4694f01a53b0694e81a5394694e21a4b80692e070370a90e070368a90e070360a8ee070358a8ce070350a8ae070348a88e070340a86e070338a84e070330a82e07032ca7ee070324a7ce070320a7ae07031ca76e070314a72e070310a6ee07030ca6ae07030ca66e070308a60e070304a5ce070304a58e070304a52e070300a4ce070300a48e070300a42e070300a3ce070304a36e070304a30e070304a2ae070308a24e07030ca1ce07030ca16e070310a0ee070314a06e07034da6c637fb81c0d56ab28df6e070361b0cf37b381c0d6278b81c0da276381c0db272b81c0de2000000000000000000000000000000000000000000000000000078381c0d727db81c0d2282381c0cf286381c0cc289b81c0c928cb81c0c628fb81c0c4292b81c0c0295381c0bd298381c0b929ab81c0b429d381c0ae29f381c0a72a1b81c0a32a3b81c0a02a5b81c09e2a7b81c09d2a9b81c09c2abb81c09c2ad381c09c2aeb81c09c2b0b81c09d2b2381c09e2b3381c09f2b4b81c0a02b5b81c0a22b6b81c0a42b7b81c0a62b8b81c0a82b9381c0ab2ba381c0ae2bab81c0b02bb381c0b32bbb81c0b62bc381c0b92bcb81c0bc2bd381c0bf2bd381c0c22bd381c0c52bdb81c0c92bdb81c0cc2bdb81c0d02bd381c0d42bd381c0d72bd381c0db2bcb806f0e51bbbac6ecf21babe86e9021b9429cee070350ee11176b81c0ca3b7459e4e07030ced71b7ab81c0bd3b4481f2e0702e4ecb257e381c0b53b14a600e0702c4ebd2e81381c0ae3ad4ce0ae0702acea93984381c0a8385381c0a6286381c0a3287381c0a2287b81c0a0288b81c09e289381c09d289b81c09c28a381c09b28a381c09a28ab81c09a28ab81c09a28ab81c09a28a381c09b28a381c09c28a381c09d289b81c09f289381c0a2288b81c0a6288381c0a9287b81c0ac286b81c0ae286381c0b1285b81c0b3284b81c0b5284381c0b7283381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨152,160,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 26857 :=
  Segment.checked (readColumns 256 0x83b81c0ba282b81c0bc281b81c0be280381c0bf411d0dfce070305186b37e381c0c349994df2e07031532613a34fdeee07031d3c5d4a44edeae070329465a4a4cdde8e07033150574a54d1e4e07033d58544a54c5e0e07034562524a54b5dce0703516c4f4a54a9d6e07035d764d4a549dcee07036d824b4a4c9590492a3c99a0482a2ca1ae472a14a9ba4529f4b5c4e070110dcce07010c9d2e07010c9dae0701089e0e0701089e4e0701049eae0701049f0e0701049f4e0701089f8e0701089fce070108a00e07010ca06e070110a0ae070114a0ee070118a12e07011ca14e070120a18e070128a1ce070130a20e070134a22e07013ca26e070144a28e070150a2ae07015ca2ae070164a2ae070170a2ce070180a2ae07018ca2ae070198a2ae0701a8a28e0701b8a26e0701c4a24e0701d4a22e0701e4a1ee0701f8a1ce070208a18e07021ca14e070230a0ee070244a0ae070258a04e070270a00e0702889f8e0702a09f2e0702bca7b2a7ab81c0b73a0c89e2e070300e891b75b81c0cb3a3c4c6910d1a4418693001a4be4692f41a4bbc692eb1a4b9c692e41a4b84690e070378a90e070370a8ee070364a8ee07035ca8ce070354a8ae07034ca88e070344a86e07033ca84e070334a82e070330a80e070328a7ee070320a7ae07031ca78e070318a74e070310a70e07030ca6ce070308a68e070308a64e070304a60e070300a5ae070300a56e070300a50e0702fca4ae0702fca46e0702fca40e0702fca3ae0702fca34e070300a2ee070300a28e070304a22e070304a1ae070308a14e07030ca0ce07030ca06e070349a4c437fb81c0d46a31cdf4e070359accb37b381c0d4278b81c0d9275b81c0dc27138040000000000000000000000000000000000000000000000000001e6e0703589fae070348a0ae070338a1ae07032ca28e070320a34e070318a40e07030ca4ce070300a56e0702f4a62e0702e4a6ce0702d4a76e0702c0a7ee0702a8a88e070294a90e070284a98e07027caa0e070278aa8e070274ab0e070270ab6e070270abce070270ac4e070274acae070278acee07027cad4e070280ad8e070284adce07028cae0e070298ae4e0702a0ae8e0702acaeae0702b4aece0702c0af0e0702c8af2e0702d4af2e0702e0af4e0702ecaf6e0702f8af6e070308af8e070314af8e070320af8e070330af8e07033caf8e07034caf8e07035caf6e07036caf4e01bd3946f2eb1bc3cc6eefb1bac086e90a74381c0d23b9441dce070324ee11679381c0c23b6c69ece0702f0ed71f7d381c0b83b448dfae0702d0ecb2780381c0b03b0cae06e0702b4ebb2f83381c0aa3accd212e07029cea53b85b81c0a5386b81c0a3287b81c0a1288381c09f289381c09d289b81c09c28a381c09b28ab81c09a28ab81c09928b381c09928ab81c09928ab81c09928ab81c09928ab81c09a28a381c09b289b81c09d289381c0a1288b81c0a5288381c0a8287b81c0ab286b81c0ae286381c0b0285b81c0b2284b81c0b5283b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨144,160,384,416,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26658 :=
  Segment.checked (readColumns 256 0x2a73081b81c0c13aa4be00e07030ceab2e7f381c0c53aacb5f8e070318eab2c7d381c0c83aacadeee070328ea92b7ab81c0cc3aa4a9e6e070338ea72978b81c0d0451e92a72877381c0d24a9c12a52576381c0d44e9ad2a52375381c0d6521992a52074381c0d85598d2a31d72b81c0db589812a3195c174a9f1860168a9d1964160a991966958a951a69954a8f1c6c14ca891e6e948a832070144a792472b81c05039b4a9d0e07013cdd6e07013c9dae0701389dee0701389e2e0701389e6e0701389eae07013c9eee07013c9f2e0701409f6e0701449fae0701449fce07014ca00e070150a04e070154a08e07015ca0ce070160a0ee070168a12e070170a14e07017ca16e070188a18e070194a18e0701a0a1ae0701aca1ae0701b8a1ae0701c8a1ae0701d4a18e0701e4a18e0701f0a16e070200a14e070210a12e070220a0ee070234a0ce070244a08e070258a04e07026ca00e0702809fae0702949f6e0702ac9f0e0702c49eae0702e0a6d2f78b81c0c039fc8dd8e070328e871b71b81c0db3a34546910e1a4c1c695001a53e0696f11a5bac698e61a6388698e070378a98e07036ca96e070360a96e070354a94e070348a94e070340a92e070334a90e07032ca8ee070324a8ce07031ca8ae070314a88e07030ca86e070304a84e0702fca80e0702f8a7ee0702f0a7ae0702eca76e0702e4a72e0702e4a6ee0702e0a6ae0702dca64e0702dca60e0702d8a5ae0702d8a54e0702d4a4ee0702d4a4ae0702d4a44e0702d4a3ce0702d4a36e0702d8a30e0702d8a2ae0702d8a22e0702dca1ce0702dca14e0702dca0ce0702dca04e0703359ab937eb81c0ce672ecdf2e070341a0bf379b81c0d369b14ddae0703689cae070378800000000000000000000000000000000000000000000000000001e0e07035c9f4e07034ca02e070340a10e070338a1ee070330a2ae070328a36e070320a40e070314a4ce070308a56e0702fca60e0702eca6ae0702dca74e0702c8a7ce0702b8a84e0702a4a8ee070298a96e070290a9ee070288aa4e070284aace070280ab2e070280abae070280ac0e070280ac6e070284acae070288ad0e07028cad4e070294ad8e070298adce0702a0ae0e0702a8ae2e0702b4ae6e0702bcae8e0702c4aeae0702d0aece0702dcaeee0702e8af0e0702f4af0e070304af2e070310af2e070320af2e07032caf2e07033caf2e07034caf2e07035caf2e070370af0e11bc3a06eef11bb3e46eb001ba41c6e70c74381c0d33b8c45dae070328edf1478b81c0c33b6c5deae0702f4ed71a7cb81c0b83b450a851c7e381c0b44b350a851e80381c0b04b1d06832082381c0ac4b0506832283b81c0a94ae49614e070298eb32886b81c0a33aacae20e070280ea13089381c09e3a54de28e070270e2ce070264a2ee07025ca30e070254a32e07024ca32e070244a30e070240a2ee070238a2ee070230a2ce070228a2ae07021ca26e07020ca24e0701fca20e0702bd5e7e387381c0ae571f0e18e0702b55a7a385381c09c4c1e0e10e07029d2076383b81c0ae471d0e0ae0702c91c72381b81c0b6471c0e02e0702e91e6e3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨144,160,416,448,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 28396 :=
  Segment.checked (readColumns 256 0xb0c82410080381c0bc4b145e1ce0702f8ec71b83381c0c13b246e02e07030cec91b7eb81c0c53b2469f4e070320ec9197bb81c0ca3b2461e8e070330ec91779381c0cf3b24f67b1677b81c0d14b2455dae07034cec71375381c0d63b1c45d0e070371b8d84a9e56c50d72b81c0db509c92c509551b4ac304589a4ac1035b198abf025e18cabb0160984ab9016317cab50266174ab3026896caaf036a968aab056d164aa7066f15caa1087015ca9b0c72381c0563a5445cae070158e8d1673b81c0563a0c75d2e070158e732575b81c056376b81c057277b81c057279381c05827a381c05927b381c05a27c381c05b27d381c05c27e381c05d27f381c05f27fb81c061280b81c064281381c067281b81c06a282381c06d282b81c070283381c073283381c076283381c07a283381c07e283381c081283381c085283381c089282b81c08d282381c091281b81c095281381c099280381c09e27f381c0a327e381c0a827d381c0ad27bb81c0b327a381c0ba278381c0c1276381c0cb29c495c6e07036ce7d1a1a0c486870b1a2c1068cfc1a3bd4690ee1a4ba4692e41a5380696e070370a96e070360a96e070354a96e070348a96e070338a96e07032ca96e070324a94e070318a92e070310a90e070304a8ee0702fca8ce0702f4a8ae0702eca88e0702e4a86e0702dca82e0702d8a7ee0702d0a7ae0702cca76e0702c8a72e0702c4a6ce0702c0a68e0702bca62e0702bca5ee0702b8a58e0702b8a52e0702b4a4ce0702b4a46e0702b4a40e0702b0a38e0702b0a32e0702b0a2ae0702b0a24e0702b0a1ce0702b0a14e0702b0a0ae07031d8ead380381c0c8642bcdf6e07032592b137b381c0ca652d0ddee070359accc662e11cce070379a4be30000000000000000000000000000000000000000000000000000077b81c0d827c381c0d427fb81c0d1283381c0cf286381c0cd289381c0cb28bb81c0ca28eb81c0c8291381c0c7293b81c0c5296381c0c2298b81c0bf29b381c0bc29db81c0b929fb81c0b52a1b81c0b12a4381c0ae2a6381c0ab2a7b81c0a82a9b81c0a72abb81c0a62ad381c0a52aeb81c0a52b0381c0a52b1b81c0a62b3381c0a72b4381c0a82b5381c0aa2b6381c0ab2b7381c0ad2b8381c0af2b8b81c0b12b9b81c0b32ba381c0b62bb381c0b82bbb81c0bb2bc381c0bd2bcb81c0c02bd381c0c32bd381c0c62bdb81c0ca2bdb81c0cd2bdb81c0d12bdb81c0d52bdb81c0da2bdb806f6e61bd3bc6f4f81bcbfc6f1051bbc29d0e070348eeb0e76b81c0c93ba445e2e070304ee5137b381c0bb3b850683137d381c0b64b750683147fb81c0b14b6502811582381c0ac4b54fe7f1585381c0a84b3c8e471a8d44a250180b81c0a46b2d52a943a1c8a451188c0602e070285ec52190c0200e0702752bf1f8fb81c09a3ae47a3ce07025ceb33a9d47238e0702512ab379bc6a34e0702452a1188c381c08e3a4c5228e07022ce7d0f87b81c088395b81c085294381c083292b81c080291b81c07d291381c079290381c07628f381c07228db81c06f28cb81c06d28b381c06b28a381c069289381c0a4521a0e1ee07028d4666386b81c0a251190e16e0702894463384b81c0a150984e0ce07028140603) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨144,152,384,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 27104 :=
  Segment.checked (readColumns 256 0x2bb2b84381c0be3af4aa0ae070300ebf2981381c0c23afca200e070310ebf277eb81c0c63afc9df6e070320ebd267c381c0ca3af495ece070330ebd2479b81c0ce3aec8de2e070340ebb2177381c0d2489c52bb1e75b81c0d54d9a92bb1b74b81c0d7519992b91773381c0da559892b9115a978ab7105e170ab51060964ab11063160aaf1065958aab1167950aa7126a14caa3146c148a9f156e144a99176f940a951a71381c04f3a3479c8e07013ce832373381c04e39d4a9d0e070138dd4e0701389d8e07013c9dce07013c9e0e07013c9e4e0701409eae0701449eee0701489f2e07014c9f6e0701509fae070158a00e07015ca04e070164a08e07016ca0ae07017ca0ce070188a0ee070194a10e0701a0a12e0701b0a14e0701c0a14e0701cca14e0701dca14e0701eca14e0701fca14e070208a12e070218a12e07022ca10e07023ca0ce07024ca0ae07025ca06e070270a02e0702849fee0702989f8e0702ac9f2e0702c49ece0702e09e4e0703009daeb75ba5d2e673381c0ca59cc81c8e070368e7f151a0c38687061a2bfc68cf81a3bc8692ed1a53a4694e41a5b84696e070374a98e070368a96e070360a96e070354a94e07034ca94e070340a92e070338a90e070330a8ee070328a8ce070320a8ae070318a88e070310a86e070308a82e070304a80e0702fca7ce0702f8a78e0702f4a74e0702f0a6ee0702eca6ae0702e8a66e0702e4a60e0702e0a5ae0702e0a56e0702dca50e0702dca4ae0702dca44e0702dca3ee0702dca36e0702dca30e0702dca28e0702e0a22e0702e0a1ae0702e4a12e0702e4a0ae0703359aba380b81c0ce672f0dfae070341a0bf37c381c0d269310de6e07035daecd376b81c0da272b81c0de2000000000000000000000000000000000000000000000000000077381c0d827bb81c0d327fb81c0d0282b81c0cd285b81c0cb288b81c0c928bb81c0c728eb81c0c6291381c0c4294381c0c3296b81c0c1299381c0bf29bb81c0bc29db81c0b92a0381c0b62a2b81c0b32a4b81c0af2a6b81c0ac2a8b81c0a92aab81c0a72acb81c0a62ae381c0a62afb81c0a52b1b81c0a62b3381c0a62b4381c0a72b5b81c0a92b6b81c0aa2b7b81c0ac2b8b81c0ae2b9b81c0af2ba381c0b12bb381c0b32bbb81c0b62bcb81c0b82bd381c0ba2bdb81c0bd2be381c0c02be381c0c32be381c0c72beb81c0ca2beb81c0ce2beb81c0d12beb81c0d52be381c0d92be381c0dd2bdb886f6e81bd3c06f2f81bc4006ed0873b81c0d43bac3ddae070328ee71479381c0c23b8c61ece0702f4edd1c7d381c0b83b647dfce0702cced32280b81c0af3b34920ae0702b0ec745a2c9e10e0702a12c144a24a616e0702952b944a24b21ce07028d2af3088381c0a03a94d626e070278e973d8ab81c09c38b381c09928bb81c09728cb81c09528cb81c09328d381c09228d381c09028cb81c08e28cb81c08c28c381c08928c381c08528bb81c07f28b381c07828a381c0ab559d4e24e0702a95473388381c0a9549c4e1ee07029d4e6e386b81c0a6531b0e16e0702954a974ba21106a584b81c0a74b1a0e0ee0702b52867382b81c0b14a194e08e0702d528643) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨152,160,384,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 27192 :=
  Segment.checked (readColumns 256 0xaecae16e0702f0ebd2b84381c0be3afcaa0ae070300ebf2981b81c0c23b04a200e070310ec1277eb81c0c63b0499f6e070320ebf267c381c0ca3afc95ece070330ebf2479b81c0ce3af489e0e070340ebd2077381c0d3449e52bd1d75b81c0d54b1bd2bd1974381c0d8501a52bb1572b81c0db549952bb0f59984ab90e5c978ab70e5f170ab30e61968ab10e64160aad0f66158aab1068954aa7116a94caa1136c948a9d156e944a991770144a931a71b81c0503a2c79c8e070140e812373381c05039c4b1d0e070140dd4e0701409dae0701409dee0701449e2e0701449e6e0701489ece07014c9f0e0701509f4e0701589f8e07015c9fce070164a02e070168a06e070174a08e070180a0ae07018ca0ce070198a0ee0701a8a10e0701b4a12e0701c4a12e0701d4a12e0701e0a12e0701f0a12e070200a12e070210a12e070220a10e070230a0ee070240a0ce070250a08e070264a04e070274a00e0702889fce07029c9f6e0702b49f0e0702cc9eae0702e89e2e0703089d6e070330a692219dc5867d0e1a0418684ff1a23e068af21a33b468ee91a4390692e11a4b81c0dd2a5381c0da2a5381c0d72a5381c0d52a4b81c0d22a4381c0d02a4381c0cd2a3b81c0cb2a3381c0c92a2b81c0c72a2381c0c52a1b81c0c42a0b81c0c22a0381c0c029fb81c0bf29eb81c0bd29db81c0bc29cb81c0bb29b381c0ba29a381c0b9299381c0b8297b81c0b8296381c0b7295381c0b7293b81c0b6292381c0b6290b81c0b628f381c0b628d381c0b628bb81c0b628a381c0b7288381c0b7286381c0b7284b81c0b8282b81c0b9280381c0cd66ae8df8e07033d9ebd37bb81c0d168b04de4e070351a8c7376381c0da271b8040000000000000000000000000000000000000000000000000001e0e0703589f2e070348a00e07033ca0ce070330a18e070328a24e070320a30e07031ca3ae070314a46e070310a50e07030ca5ae070304a64e0702fca6ee0702f4a78e0702e8a82e0702dca8ae0702d0a94e0702c4a9ce0702b8aa4e0702acaace0702a4ab2e07029cabae070298ac0e070298ac6e070298acce07029cad2e0702a0ad8e0702a4adce0702acae0e0702b0ae4e0702b8ae8e0702c0aeae0702c8aeee0702d0af0e0702d8af4e0702e0af6e0702e8af8e0702f4afae070300afae07030cafce070318afce070328afce070334afce070344afce070354afce070364afae070374afae21be3a06f6f01bd3e46f3011bc421d2e070344eed0e77381c0c83ba44de6e070304ee5177bb81c0bb3b846df6e0702d8edd1d7fb81c0b23b5c7e04e0702b8ed345a2c860ce0702ad2cd44a248e14e07029d2c543a1c961ae0702952bf51a8d0e872888381c0a25adcb226e07027ceaf308ab81c09d3a94d62ee07026ce953e8cb81c09838d381c09628db81c09428e381c09228e381c09028e381c08f28db81c08d28db81c08a28d381c08728cb81c08328cb81c07d28bb81c07628ab81c0aa551d0e26e0702a55272388b81c0a8541c0e1ee07029d4e6e386b81c0a6531ace18e0702954a87439a5214e0702953068384381c0ac4a998e0ce0702c52a643) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨144,160,448,512,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26682 :=
  Segment.checked (readColumns 256 0x2d32492381c0b73b54964ae0702e4ed72592b81c0bc3b649a4d0381b81c0bf4b6c9a4d0381b81c0c14b6c9a4d148a42e170381b81c0c46b74f67b2592c35fce0703196dd0d7c381c0c93b7431e8e070330edd0b78b81c0ce3b6c29dce070344edb0975b81c0d43b6cea750874381c0d74b6419cae070368ed9021b63f46d6f61b53cc6d2f01b43bc6ceef1b2bbc6c8ef4ea0cac4f0531f0ac0f2561e0abcf3591d4ab8f85a1ccab2fc5b1c4aaf0171b81c0dd5b9bd2a90672b81c0db5c1b92a30b74381c0d85c1b529b1075381c0d65c1b52931676381c0d45c9b12891c77381c0d15d9b127d2378381c0cf5e9b11e4e070335826c37a381c0d26932d96c46229d4e6d67b381c0d26931188a7539b55eee070349a4c46229d4e6e57cb81c0d26931188a8541bd5f6e0703158aa9549c51fae0701d49fce0701e49fee0701f49fee070208a00e070218a02e07022ca02e070238a02e070248a04e070254a04e070260a04e07026ca02e070274a02e070280a00e07028ca00e0702949fee0702a09fae0702ac9f8e0702bc9f4e0702c89f0e0702d89ece0702e89e6e0702fc9e0e0703149d6e0703349c6e07036c800024d1919742c6670119b3e4672f219dbb467ae719fb8c680e070378a82e07036ca84e07035ca86e07034ca86e070340a88e070334a88e070324a88e070318a88e07030ca88e070300a86e0702f8a86e0702eca84e0702e0a82e0702d4a80e0702cca7ee0702c4a7ae0702bca76e0702b8a72e0702b4a6ce0702b0a68e0702aca62e0702a8a5ce0702a4a56e0702a4a50e0702a0a4ae07029ca44e07029ca3ce07029ca36e070298a2ee070298a26e070298a1ee070294a16e070294a0ce07030d86a5380b81c0c361a98df8e07031188a837b381c0c562aa8ddee07034da6c6632b11cce070379acb0367b0984b4266ad85a2bb1702fc5cae0703089cee0703149d2e07031c9d4e0703289d2e0703389d0e07034c9c4e0703748000000000000000000000000000000000000000001d8e0703609e4e0703509ece0703489f4e0703409fee070338a06e070334a10e070330a1ae07032ca24e07032ca2ee07032ca3ae070328a44e070328a4ee07032ca58e070328a62e070324a6ce070320a76e070318a80e070310a88e070304a92e0702f8a9ae0702f0aa2e0702e4aaae0702dcab0e0702d4ab8e0702d4abee0702d4ac2e0702d8ac6e0702dcacae0702e0acee0702e4ad2e0702e8ad6e0702ecadae0702f4adce0702f8ae0e070300ae2e070308ae4e070310ae6e070318ae8e070324aeae07032caece070338aeee070344af0e070350af0e070360af2e070370af2e11bcb9c6f2ef1bcbe06f2ff1bcc106f10974381c0d23bbc31dae070320eed0f79381c0c03ba441eee0702e8ee741a0c41f8e0702d12e340a044202e0702bd2df3f9fc3e12e0702ad2db49a4c9a4d148a40e06e070299ad72592c0a04e0702892d32492381c09e3b3c8e46e07026cecb2291381c0973b148642e070250ebf1f8fb81c0913ae47a3ce070234eb11c8e381c08a3aa46a34e07021cea1188c381c0843a54562ae070204e84e0701f8a76e0701e8a6ae0701dca62e0701cca5ae0701bca54e0701b0a4ae0701a0a44e070198a3ee070190a38e070188a32e070180a2ce070178a28e070174a22e0702793c5b387381c09d4e964e18e07027138583) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨144,160,448,512,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 26913 :=
  Segment.checked (readColumns 256 0xb6c9a4ce0702d8edf2793b81c0b93b84a2510482381c0bc4b8ca2510482381c0be4b94a653168b41208e0703056e541a0c4606e07030d2e7127eb81c0c63b9c45f0e070320ee7107ab81c0cb3b9c3de2e070338ee70d77381c0d03b9cfe7f0c75b81c0d34b9cfa7d0a74b81c0d64b9c21cae070368ee5041b93f86e2f71b8bd06e0f11b7bbc6daef4d1f0ad8ee511d8ad6ef541c8ad2ef571b8ad0f0599b0accf25b9a8ac8f65c9a0ac2fa5d19cabeff72381c0dd5d1992b90373381c0da5d1952b30874381c0d85d1952ad0d75381c0d55d9952a71276b81c0d35e19129f1777b81c0d05e9912971d78b81c0ce6019528d2479b81c0d168b399cca6530984a35199627d2d7ab81c0d168b0984a3519999eee070345a2c26128d466657cb81c0d168b0984a45219d5f6e070349a4c361a954a6957eb81c0c361a994c6b47f381c06f280381c073280381c077280b81c07c281381c080281381c085281b81c089281b81c08d281b81c090281b81c094281b81c097281b81c09a281b81c09d281381c0a0280b81c0a2280381c0a627fb81c0a927eb81c0ac27e381c0b027d381c0b427bb81c0b927a381c0be278b81c0c4276381c0cc271b81c0db20000009444465f0519a3f466ef619cbc0676ea19eb9467ee11a0381c0dd2a0b81c0d92a1381c0d62a1381c0d22a1b81c0cf2a1b81c0cc2a1b81c0c82a1b81c0c52a1b81c0c22a1381c0c02a1381c0bd2a0b81c0ba2a0381c0b829fb81c0b529eb81c0b429db81c0b229cb81c0b129b381c0b029a381c0af298b81c0ae297b81c0ad296381c0ad294b81c0ac293381c0ab291b81c0ab28fb81c0aa28e381c0aa28c381c0aa28a381c0a9288381c0a9286381c0a9283b81c0c562aa4e04e0703158aaa37eb81c0c6632b0deee07031d8eae378381c0d56ab2592b1473381c0de6a2d8d90bd1000703385c6e07033c9c6e0703449c4e0703588000000000000000000000000000000000000000000001dae07035c9e6e0703509f0e0703449f8e07033ca02e070334a0ce070330a16e07032ca20e070328a2ae070328a36e070328a40e070324a4ae070324a56e070328a60e070328a6ae070328a74e070324a7ee070320a88e070318a90e070310a98e070304aa2e0702fcaaae0702f0ab0e0702e8ab8e0702e0abee0702e0ac4e0702e0acae0702e0acee0702e4ad2e0702e8ad6e0702ecadae0702f0adee0702f8ae0e0702fcae4e070304ae6e070308ae8e070310aece070318aeee070324af0e07032caf2e070338af2e070344af4e070350af6e07035caf6e07036caf8e01be3906f8eb1be3cc6f8fb1be4086f7071bdc31d0e070348ef51077381c0c73bc451e4e070300eef167bb81c0b93bac61f6e0702d0ee746a346600e0702b92e345a2c660ae0702a92df44a246a14e0702952db43a1cba5d2391c7a3d1988b81c0a17b54964b1389c0a04e0702756d1249240a04e0702692cb2291381c0963b1c8642e07024cec12090381c0903ae4f67b1e8f381c08c4ac47238e070224ea7198cb81c0863a6c5a2ce070208e831088381c07f39ab81c07c298381c079296b81c075295b81c071294b81c06d293381c069291b81c065290381c06328f381c06128db81c05f28cb81c05d28b381c05b28a381c09d4e964e22e0702713857387b81c09b4d954e18e07026934543) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨144,160,256,512,81920,98304⟩ := (cutB 384 (cutB 320 (cutB 288 (cutF 90112 (cutA 152 b0_ok b1_ok) (cutA 152 (cutF 94208 b2_ok b3_ok) (cutF 94208 b4_ok b5_ok))) (cutF 90112 (cutA 152 b6_ok b7_ok) (cutA 152 (cutF 94208 b8_ok b9_ok) (cutF 94208 b10_ok b11_ok)))) (cutF 90112 (cutB 352 (cutA 152 b12_ok b13_ok) (cutA 152 b14_ok b15_ok)) (cutB 352 (cutA 152 b16_ok (cutF 94208 b17_ok b18_ok)) (cutA 152 b19_ok b20_ok)))) (cutB 448 (cutF 90112 (cutB 416 b21_ok b22_ok) (cutA 152 b23_ok b24_ok)) (cutF 90112 b25_ok b26_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
