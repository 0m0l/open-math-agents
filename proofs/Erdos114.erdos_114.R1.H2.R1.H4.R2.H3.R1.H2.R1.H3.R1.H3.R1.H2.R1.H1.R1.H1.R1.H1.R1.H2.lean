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
def b0 : Box := ⟨0,16,0,64,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26049 :=
  Segment.checked (readColumns 256 0xa2c81ac532a4c69ac552a6461a2562a74599a582a8451c4e070379905a4a944dc6e070375865c4a9c4dcae07036d7c8e471796ab1373381c0da5c9852ad1474381c0d8599912af359ac51d4e0703595c675ac4da6d1576381c0d4549ad6b1379bc59dce07034d466f5acc5de0e07034538744acc61e4e07033d267b4acc65e8e070334eb3197b381c0cb3acc61f2e070328eb3187db81c0c83ac459feef77b81c0c64ac4420ef379b81c0c54abc6e36fd7eb81c0c34ab46e36e070304eab1a8d381c0c03a9c6632e0702f8ea3188c381c0bc3a8381c0bb2a5b81c0b92a2b81c0b829fb81c0b829cb81c0b729a381c0b7298b81c0b7297381c0b6295b81c0b6294b81c0b6293b81c0b7292b81c0b7291b81c0b7290b81c0b828fb81c0b928eb81c0ba28d381c0bb28bb81c0bd28a381c0bf288b81c0c1286b81c0c4284b81c0c7282381c0ca27f381c0ce27c381c0d24520cddce07035d34773521c855a6e15a1ac576691619a0594661689945ae6416e18c5c062172b81c061274b81c061276381c060278381c060279b81c06027bb81c06027d381c06127eb81c061280381c061281b81c062283381c063284b81c064285b81c065287381c066288381c068288b81c06a289b81c06c28ab81c06e28b381c07028bb81c07328c381c07628cb81c07928cb81c07c28d381c07f28db81c08228db81c08528db81c08928db81c08d28d381c09128d381c09528cbf1f8e070264e2efb7db81c09e38a3e9f4e070288e22f87c381c0a73853d5eae0702b0df8e0702c49eae0702dc9e0e0702f49d8e07030c9d2e0703289cce070348800000000000000000000000000000000000000000000000000001c8e0703689cee07034c9d4e0703389d6e0703209d8e07030c9dae0702f89dae0702e49dce0702d09e0e0702c09e4e0702ac9eae0702989f2e0702889fae070274a02e070264a0ae070254a0ee070244a12e070234a14e070224a14e070218a14e070208a14e0701fca14e0701f0a14e0701e4a12e0701d8a12e0701cca10e0701c0a0ce0701b8a0ae0701b0a08e0701a8a04e0701a0a02e07019c9fee0701949fce0701909f8e0701889f4e0701849f0e0701809eae07017c9e6e0701789e0e0701749dce0701709d6e0701709d0e07016c9c8e07016c9c05b16e1685ae5a1689685945a16116c5765c15a1745cae0703755c5e37a381c0d554980dfce0703414862382b81c0cb4f994e18e07031d3667388b81c0c44b9a8e2ee070301286e38e381c0bc481c8e40e0702e51878392381c0b6294381c0b4296381c0b2298381c0b0299b81c0af29bb81c0ad29d381c0ac29f381c0ac2a0b81c0ab2a2b81c0ab2a4381c0ab2a6381c0ab2a8381c0ac2a9b81c0ac2abb81c0ad2adb81c0ae2afb81c0b02b0b81c0b22b1b81c0b42b2b81c0b62b3b81c0b82b4381c0ba2b5381c0bc2b5b81c0be2b6b81c0c02b7381c0c22b7b81c0c52b7b81c0c72b8381c0c92b8b81c0cb2b8b81c0ce2b8b81c0d02b94a652e070348ee52994b81c0d43b8ca2510482381c0d64b8ca2510482381c0d84b8ca25104823c9e4e0703696e1289441208f2793b5dae974b81c0dc7b83b9c8e070378edeed1b73b12e832) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨0,16,0,64,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 26618 :=
  Segment.checked (readColumns 256 0xaac59ac4c2abc49ac4d2acc41a44f2ad43d9a8f47940eb90f71381c0de641492bb0f71b81c0dd619512bd1072b81c0db5f22914565afc41cee07036572594b04e2711174b81c0d75a221105b6b044dd6e0703555e87439796c33a9d451dae07034d548643185ac31577b81c0d2529952c31678b81c0d04fa1108685b0c5de6e0703393283419b56c3187b381c0cc489d12c3187c381c0ca3b0461f4e070320ec1177f3d9ecef77b81c0c65afc5606f178b81c0c44af47e3f0f87bfdfee07030d6bb1e8f3fdfee0703052b91e8f381c0bf3adc763ae0702f4eb31c8e381c0bc3abc6e36e0702e8eaae0702e0aa0e0702dca94e0702d8a88e0702d4a7ce0702d4a72e0702d0a6ae0702d0a64e0702d0a5ee0702d0a58e0702d0a54e0702d0a50e0702d4a4ce0702d4a48e0702d8a42e0702dca3ee0702e0a38e0702e8a34e0702eca2ce0702f4a26e070300a1ee07030ca14e070318a0ae070324a00e0703349f2e0703449dee07035d207c34e9d054e6f1579b056c6a15e9a0588661659945a26316b9885b8611701805c8e0701809d0e07017c9d8e07017c9dee07017c9e6e07017c9ece07017c9f2e07017c9f8e0701809fee070180a04e070184a0ae070188a10e07018ca14e070190a18e070198a1ce0701a0a20e0701a8a22e0701b0a24e0701b8a26e0701c4a28e0701d0a2ae0701d8a2ce0701e4a2ee0701f4a2ee070200a30e07020ca30e07021ca2ee07022ca2ee07023ca2ae07024ca28fa7d381c097388be1f0e070270e1af67b381c0a1383381c0a627eb81c0ab27bb81c0b0279381c0b6277b81c0bc276381c0c2274b81c0c9273b81c0d220000000000000000000000000000000000000000000000000000072381c0da274381c0d2275381c0cd275b81c0c7276381c0c2276b81c0bd276b81c0b7277381c0b2277b81c0ad278b81c0a9279b81c0a427b381c09f27d381c09b27f381c097280b81c092282381c08e283381c08a283b81c087283b81c083283b81c080283b81c07c283b81c079283b81c076283381c073282b81c070282381c06e281b81c06c281381c06a280b81c06827fb81c06627f381c06527e381c06327d381c06227c381c06127b381c05f27a381c05e279381c05d277b81c05c276381c05c275381c05b273b81c05b272381c05a2701685b85a16c1645a45916616458a5a15e96c56c5c1581745cae070375545f37ab81c0d451984dfee07033d3c63383381c0ca4c198e1ae0703192669389b81c0c3469b8e30e0702fd0e7438eb81c0bc291381c0b9293381c0b6295381c0b4297381c0b2299381c0b129b381c0b029cb81c0ae29eb81c0ae2a0381c0ad2a2381c0ad2a4381c0ac2a6381c0ac2a7b81c0ac2a9b81c0ad2abb81c0ad2adb81c0ae2afb81c0af2b1b81c0b02b3381c0b22b4381c0b42b5381c0b62b6381c0b82b6b81c0ba2b7b81c0bc2b8381c0be2b9381c0c02b9b81c0c22ba381c0c52bab81c0c72bb381c0c92bb381c0cb2bbcae56e070334eef2b95b81c0d03bc4b258e070348ef12c96381c0d43bc4b2590683381c0d64bc4b2590683381c0d84bbcae570582bc9e4e0703696eeee74b81c0dc3bb3bdc8e0703792e794bb3b93e732babb14a6f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨0,16,64,96,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27148 :=
  Segment.checked (readColumns 256 0x6e9045bc42172b81c043274381c045275381c046275b81c047276381c049276381c04b276381c04d29ecc1d8e07013ce812e76381c0994c9452852d76b81c09a4d14d2872d77b81c09b4d9552892d78b81c0be5f27138585a2cb9e6e0702fd7e9e4f16d68b307ab81c0c06027d3e5d5a2cc5eee070345a2c160ac562a150985e8b327cb81c0d168b0562645a24cdf6e070345a2c1549a1687347eb81c0d168b2592c1511b5a85357fb81c0c04d9c92813680b81c0bf491e927d3681bf9fcfa7d3c5e2e0702f9a773782bedf6f279381c0bc584bd1e8e0702ece1cf77bb81c0ba389be5f2e0702e4e2efb7db81c0b838db81c0b828eb81c0b828fb81c0b828fb81c0b7290381c0b7290381c0b7290381c0b828fb81c0b828f381c0b828eb81c0b928e381c0ba28db81c0bb28cb81c0bc28bb81c0bd28ab81c0be289381c0c0287b81c0c2285b81c0c5283b81c0c7281b81c0ca27eb81c0ce27bb81c0d2277381c0d724d20054a791569d456a7215e1c05866e1659b05a26a16b9a45b8671701985cae0701949d0e0701949d8e0701909e0e0701909e6e0701909eee0701909f4e0701909fae070190a00e070190a06e070194a0ce070198a12e070198a18e07019ca1ee0701a0a22e0701a8a28e0701aca2ce0701b4a30e0701bca34e0701c4a38e0701cca3ae0701d4a3ee0701e0a40e0701e8a44e0701f4a46e070200a48e07020ca48e07021ca4ae07022ca4ae07023ca4ae07024ca4b0281381c097392c0a04e070270e490281381c0a139140602e070298e410080381c0ab38ebf9fce0702c4e30fc7e381c0b7387409e2e0702f8dd6e0703189cee07034080000001f4ee17cbac5eeea1793b04000000000000000000000000000000000000000001c8e07036c9cee0703549d2e0703409d4e07032c9d6e0703189d8e0703049d8e0702f09d8e0702dc9d8e0702c89d6e0702b49d8e0702a49dce0702909e2e0702809e8e0702709eee0702609f6e0702509fae0702409fee070234a00e070224a00e070218a02e07020ca02e070200a02e0701f4a02e0701e8a02e0701dca00e0701d49fee0701c89fee0701c09fce0701bc9f8e0701b49f6e0701ac9f4e0701a49f0e0701a09eee0701989eae0701949e6e0701909e2e07018c9dee0701889dae0701849d4e0701809d0e07017c9cae0701789c4e0701789bc5d16d1745aa5d1679705905c1609705745c15a9705cae070375605d37ab81c0d555978dfee07033d4e5f383b81c0cb5217ce1ce07031d446038ab81c0c250188e36e0702f94063390b81c0b950990e4ee0702cd488542999258e0702b54a87439a1262e0702994c89449ad26ae07029d4e8b459f4fa6e59cb81c0a954a71388e4720100793c9c9e7ae0702ad5691489d9282e0702b95c954a9ed28ae0702cd669c4e215292e070250a9ae070258aa2e070258aa8e07025cab0e07025cab6e070260abce070264ac2e070264acae070268ad0e070270ad4e070278ad8e070280adee070288ae2e070290ae6e070298ae8e0702a0aece0702acaf0e0702b4af2e0702bcaf4e0702c8af8e0702d0afae0702dcafce0702e4afce0702f0afee0702f8b00e070304b00e070310b00e07031cb02e070324b02e070330b00e070340b00e07034cb013098381c0d73bfcbe5f0783b81c0dc4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨0,16,96,128,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27123 :=
  Segment.checked (readColumns 256 0x6f0ec5bc3c173b81c03d275b81c03e277381c03f278381c040279381c042279b81c04327a381c04527a381c04727ab81c04927ab81c04b27ab81c04d27ab81c04f27ab81c05227b381c05427bb81c05727c381c09d4e968df4e07027d3e5d37e381c0a050180dfce0702894464380381c0a4521a0e02e0702994c6c381b81c0a8541c0e08e0703198cab559d920ce0703198cac4e1fd20ee07032592b1383b81c0ca652d0e10e07032d96b5384bf9fcf47a381c0cb65b0582b66853d5eae07033198c2612dd616f57ab81c0cc6630984b75863d9ece0702e0e1af67b381c0cc6630984bd5eae1a1cf77bb81c0b9387bddeee0702e4e20e0702e8a20e0702e8a20e0702eca20e0702f0a1ee0702f4a1ce0702f8a1ae070300a18e070304a12e07030ca0ee070318a06e070320a00e07032c9f6e0703389eae0703489dce07035c80014a851571fc56e7b15f9e058c751669c85a67016c1bc5ba6d1701b05cae0701ac9d2e0701a89dae0701a49e2e0701a49e8e0701a49eee0701a49f6e0701a49fce0701a4a02e0701a4a08e0701a8a0ee0701aca14e0701aca1ae0701b4a20e0701b8a24e0701bca28e0701c4a2ce0701cca30e0701d4a34e0701dca38e0701e8a3ce0701f0a40e0701fca42e070204a44e070210a46e070220a48e07022ca4ae07023ca4ce070248a4f0381b81c096393c0e06e07026ce4f0381b81c09f39340e06e070290e4b0281381c0aa391c7a3d1a8d44a250180b81c0b0690c6231108840200e0702d963d148a42e16f87ab81c0bd58dc15d8e070314e330b73b81c0cf38bc2c62d0918a414626ff1893cc622e9188b8c620e0187b81c0dc287381c0da286381c0d9285b81c0d7284b81c0d6283b81c0d6282b81c0d5281381c0d527fb81c0d527e381c0d627c381c0d827a381c0da276b81c0de20000000000000000000000000000000072381c0dc274391c8e070364dd4e572b81c0d7375381c0db6db61b0d5475b81c0da6d350dd6e070365b2d2375b81c0d76bb38dd6e070369b4d369b191d6e070361b0cf67af91d4e0702e09d2e0702c89d0e0702b49cee0702a49cee0702909d2e0702809d6e0702709dce0702609e0e0702509e2e0702449e4e0702389e6e0702289e8e07021c9e8e0702109eae0702049eae0701f89eae0701f09eae0701e49e8e0701dc9e8e0701d49e6e0701d09e4e0701c89e2e0701c09e0e0701bc9dee0701b49dce0701b09d8e0701a89d4e0701a49d2e0701a09cee07019c9cae0701989c4e0701949c06416e9905b26316a9885a0621659885886115f184570611591845cae0703755a6137a381c0d554188dfce0703414863383381c0cb50190e1ae07031d3c65389b81c0c34e198e34e0702fd366738fb81c0ba4e1a0e4ae0702d53c84421a5256e0702c14086431ad260e0702a94488441b526ae0702a150a150a69348c461f8fc6f79d381c0a954a6d368d469fcfe7169f381c0aa5523d1e744a1b81c0ac5624924774a3b81c0ae572552a7b4a6381c0b158a04e9ee070224aa6e070230aaee070238ab4e07023cabae070240ac2e070244ac8e070248acee07024cad4e070254adae07025cadee070264ae2e07026cae8e070274aece07027caf0e070284af2e070290af6e070298afae0702a0afce0702acb00e0702b4b02e0702c0b04e0702ccb06e0702d4b08e0702e0b08e0702ecb0ae0702f8b0ae070304b0ce070314b0ce070320b0ce070330b0ce070340b0ce070354b0b3299381c0db3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨0,16,64,96,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 27541 :=
  Segment.checked (readColumns 256 0x1ba3c16f0f06832d72b81c03d3a2ca5d0e0700fce912775381c0403a5495d6e070104e992475b81c0433a7491d6e070114e9f2476381c0463a8491d8e070120ea32576b81c0954a9292a53b9dc95dce07025d2e4d5a9499e0e0702f178984c13d6a53d9eca1e4e0702f57a994c945aa5297a381c0bd5ea6934545a94adeee0702f97c9c4e15d6a52c7cb81c0d0682fd7e9d4e969aa32d7db81c0cf67af5645d5a84b9fae07033d9ebe5518569f2f7fb81c0cf67b1d8ebe51995a9d3080b81c0cf67b198cbd4e1a9a9b3081b81c0ce673158abc4a9c1a9730833f1f8f379b81c0bb451e5a932f84bf9fcf47a381c0ba5a3cba1cf77bb81c0b94a2caa28fa7d381c0b849f4aa38fe7f381c0b7490c0200e0702d8e48e0702d8a48e0702d4a4ae0702d4a4ae0702d4a48e0702d4a48e0702d4a46e0702d4a46e0702d8a44e0702d8a40e0702dca3ee0702e0a3ae0702e4a38e0702e8a32e0702eca2ee0702f4a28e0702fca22e070304a1ae07030ca12e070318a08e0703249fee0703349f0e0703449dee07035c813a7c1539dc55c7315b1c057a6e1629b05966a1689a05ae6716e1945c064172381c063274381c063276381c062277b81c062279b81c06227b381c06227cb81c06227eb81c063280381c063281b81c064283381c065284381c066285b81c067287381c068288381c069289381c06b28a381c06d28b381c06f28c381c07128d381c07328e381c07628eb81c07828fb81c07b290381c07e290381c081290b81c085290b81c089290b81c08d290c0200e070244e430080381c09639040200e070268e3cff7fb81c09f38dbf5fae070290e2efb7db81c0aa388be1f0e0702c0dece0702d89e0e0702f49d6e0703149cee07033c800000000000000000000000000000000000000000000000000001c8e07036c9d0e0703509d4e07033c9d6e0703289d8e0703149d8e0702fc9dae0702e89dae0702d09d8e0702bc9d8e0702ac9d8e0702989dae0702889dee0702749e4e0702649eae0702549f0e0702449f6e0702349fae0702289fae07021c9fce07020c9fce0702009fce0701f49fce0701e89fce0701dc9fce0701d49fae0701c89f8e0701c09f6e0701b89f4e0701b09f2e0701ac9f0e0701a49eee07019c9eae0701989e6e0701949e4e07018c9e0e0701889dae0701849d6e0701809d2e07017c9cce0701789c8e0701789c05d16e9745b25c16a9705a05c1651705865c15e17056c5c1581705cae070375565d37ab81c0d453178e00e07033d425f384381c0ca4f180e20e070319366138b381c0c24c18ce3ae0702f92c64391b81c0ba4a998e52e0702d52868397381c0b2489ace66e0702bd1c7039bb81c0ab449d8e78e0702a4a80e070298a88e070290a90e070288a98e070284aa0e070280aa8e07027caaee070278ab6e070278abce070278ac4e070278acae070278ad0e07027cad6e070280adce070288ae0e07028cae6e070294aeae07029caeee0702a4af2e0702acaf6e0702b4af8e0702bcafce0702c4afee0702ccb02e0702d8b04e0702e0b06e0702e8b08e0702f4b08e0702fcb0ae070308b0ae070314b0ce07031cb0ce070328b0ce070334b0ce070340b0d3399b81c0d33c34ce66e07035cf0b329942612f47a381c0dc5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨0,16,96,128,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26250 :=
  Segment.checked (readColumns 256 0x1bc3616f0d85cee0700dc9d6e0700e09dce0700e49e0e0700ec9e2e0700f09e6e0700f89e6e0700fc9e8e0701049e8e07010c9e8e0701149eae07011c9eae0701289ece0701309eee07013c9f0e070265325137d381c09a4d150df8e070271385737f381c09d4e968e00e07027d3e5e381381c0a150988e08e07028d4666382b81c0a5529a8e0ee07031188a8541c1210e0703198cac56249247758541e0f04823fdfef57ab81c0c6632ade170582c0200f57ab81c0c8642bda190180bd9ece07032592b1586c0602f67b381c0c964ac961cf77bb81c0ca652fd7eb3587bddeee07032994bf5fad1620f87c381c0ca652fd7eb45893e5f2e07032d96c0602d5626f97cb81c0cb65b0582b6589be5f2e07032d96c160ad9628e0702dca28e0702e0a28e0702e4a26e0702e8a26e0702eca24e0702f0a20e0702f8a1ce070341a0c86431188bf586381c0d168b2592c562b05612e070310a0ae07031ca02e0703289fae0703349eee0703449dce07035c8001308c1532085607c15c1e0580751639c859a701699b85b06c16e9ac5c06a172b81c069274b81c068276b81c067278381c06727a381c06727bb81c06727d381c06727f381c068280b81c068282381c069283b81c06a284b81c06b286381c06c287b81c06d288b81c06f289b81c07128ab81c07328bb81c07528cb81c07828d381c07a28e381c07d28f381c07f28fb81c082290381c086290b81c089290b81c08d29140602e070244e450180b81c09539140602e070264e430080381c09e39040200e07028ce3afe7f381c0a838d45a2d128942e16fd7eb81c0ae689c1a0cff7fbf1f8f97cb81c0b5678b81c0bc275b81c0c4273b81c0cf20000007e3d0600eb1803a05fee517f3905f8e317cb8c5eae51773a4400000000000000000000000000000000000001c8e0703709d2e472381c0d8375b95cae07036db6d96cb595d8e974b99cce070369b4d45763a5d2e673381c0d96cb495d8e070361b0cf376381c0d56ab24dd8e070365b2d168b051d6e07035daecd66ae91d6e0702d09d4e0702bc9d0e0702a89cee0702949cce0702849d0e0702709d4e0702609dae0702549dee0702449e0e0702389e0e0702289e2e07021c9e4e0702109e4e0702049e4e0701f89e4e0701f09e4e0701e49e4e0701dc9e2e0701d49e2e0701cc9e0e0701c49dee0701c09dce0701b89dae0701b49d6e0701ac9d4e0701a89d0e0701a49cce07019c9cae0701989c6e0701949c06516f1905b66316c18c5a8621681885966116298457e6115c984566611569845cae070375506237ab81c0d45118cdfee07033d3c64383b81c0ca4d194e1ce0703192c6638ab81c0c24a1a0e36e0702f92269390b81c0bb481ace4ee0702dd1e6c396b81c0b3469bce64e0702bd147339bb81c0ac439e0e78e0702a0a82e070294a8ce070284a94e070278a9ce070270aa4e070268aace070264ab4e070264abae070260ac2e070260ac8e070260acee070260ad6e070264adce070268ae0e07026cae6e070274aeae070278af0e070280af4e070288af8e070290afce070298b00e0702a0b02e0702a8b06e0702b4b08e0702bcb0ce0702c8b0ee0702d0b10e0702dcb12e0702e4b12e0702f0b14e0702fcb16e070308b16e070314b16e070324b16e070330b16e070340b17359ab81c0d53c5cd66b0a85381c0db4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨0,16,128,160,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26592 :=
  Segment.checked (readColumns 256 0x6f0d85bc37174381c037276b81c038278b81c03927a381c03b27bb81c03c27cb81c03d27d381c03f27e381c04127eb81c04227eb81c04427f381c04627f381c04927f381c04b27f381c04d27f381c05027f381c05227f381c05527f381c05827fb81c05b280381c05f280b81c062281381c066282381c06a282b81c06e283b81c074284381c07d284381c08a284381c09c284381c0a6284381c0ab284381c0c8642bce10e07032592b1383b81c0ca652cce0efd7ebcde6e07032d96b5583bf5faf379b81c0cc662dd60ef379b81c0cc662e120ef379b81c0cd66ae520ef379b81c0ce672ed20ef379b81c0ce672f120cf379b81c0cf67b1d8ebe5833cde6e070341a0c8642fd60af279381c0d168b2592c1582381c0d26932d96c3481381c0d369b3198c547fb81c0d46a3399cc847e381c0d66b345a2cb47cb81c0d76bb4da6ce47a381c0d2276b81c0d7200000052a445648815e2085887e1651ec5a27816b1d85b6741701cc5c8e0701c89d0e0701c49d8e0701c09e0e0701bc9e6e0701bc9eee0701bc9f4e0701bc9fae0701bca00e0701bca06e0701c0a0ce0701c4a12e0701c8a18e0701cca1ce0701d4a22e0701d8a26e0701e0a2ae0701e8a2ee0701f0a32e0701fca36e070204a3ae070210a3ce07021ca40e070228a42e070234a44e070240a46e070250a490281381c09839240a04e070270e490281381c0a139240a04e070294e470180b81c0aa39140602e0702c0e43188c442210080381c0b65904422100803e1f0f078381c0bd690442210076b81c0c5490415cee07033ce3f0518f41063b0018e3e0636ec18d38c634e070378a32e07036ca30e070360a2ee070354a2ce07034ca2ae070344a28e07033ca26e070334a22e070330a20e07032ca1ce070328a18e070324a14e070320a10e07031ca0ce07031ca08e07031ca02e07031c9fee07031c9f8e0703209f2e0703209ece0703249e2e0703309d6e0703408000000000000000000000001cce0703709d8e0703649e2e07035c9e8e0703589ece0703549eeeb75b81c0d537bbadd6e070354de8ea75381c0d53763a5d2e673381c0d6474b81c0d6274381c0d7273b81c0d9273381c0da272381c0dc682d4dc4e070379aaae36d2a05baa316fa7c5c09c1702605c4e0702549c6e0702449c8e0702389cae07022c9cae0702209cce0702149cce07020c9cce0702049cce0701fc9cce0701f49cce0701ec9cae0701e49c8e0701e09c8e0701d89c6e0701d49c4e0701cc9c07216f9c45ba7016e1b85b26e16b9b45a86c1689ac59a6a1649a85886915f1a45726815a1a055c68172b81c0dd541a4de6e070355466a37e381c0d04f1a8e08e070331346b385b81c0c84b9b4e22e0703112a6e38bb81c0c0499bce3ae0702f12470391b81c0b8499c4e50e0702d12673396b81c0b04a2150a75499381c0ac4aa1d0e7849bb81c0a74a9e8e78e070285269148a391c88441f1a80e070269228d46a21107f5a2b81c0942a5381c0922a7381c0902a9381c0902ab381c08f2ad381c08f2af381c08e2b1381c08e2b2b81c08f2b4381c08f2b5b81c0902b7381c0922b8b81c0942b9b81c0962bab81c0982bc381c09a2bd381c09c2be381c09e2bf381c0a12bfb81c0a32c0b81c0a62c1381c0a82c2381c0ab2c2b81c0ae2c3381c0b12c3b81c0b42c4381c0b72c4b81c0ba2c4b81c0be2c5381c0c12c5381c0c52c5381c0c92c5b81c0ce2c5381c0d32c5381c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨0,8,128,160,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 28061 :=
  Segment.checked (readColumns 256 0x1be31173b81c031276b81c032279381c03327ab81c03427c381c03527d381c03627e381c03827f381c03927fb81c03b27fb81c03d280381c03f280381c041280b81c043280b81c045280b81c048280b81c04a281381c04d281381c050281b81c052282381c056283381c059284381c05c284b81c060285b81c064286381c068286b81c06d287381c074287381c07d287381c08a2874221102813ddeee07026161d02813ddeee07028121d02813ddeee07030d86a558740a04f77bb81c0c562aa561ef77bb81c0c6632b121ef77bb81c0c763ab921ef77bb81c0c8642c121ef77bb81c0c964ac921ef77bb81c0ca652d121ef77bb81c0cb65ad521cf77bb81c0cc662dd21cf77bb81c0cd66ae5218e0703399cbb385b81c0cf67af4e12e070341a0bf383b81c0d168b08e08e07034da6c5380381c0d46a320df8e070359accb37b381c0d86c33cddee07036db6d530000055a1c56a8015e9f0588781651d45a07316a9c05b46f16f1b45c6e0701b09cce0701ac9d4e0701a89dce0701a89e2e0701a89eae0701a49f0e0701a49f6e0701a89fce0701a8a04e0701aca0ae0701aca0ee0701b0a14e0701b8a1ae0701bca1ee0701c4a22e0701cca28e0701d4a2ce0701dca30e0701e4a34e0701eca38e0701f8a3ae070204a3ee070210a40e07021ca42e070228a44e070238a470180b81c092391c0602e070254e470180b81c09a39140602e070278e451d8ec66331188c0602e07028da43188c442210080381c0a8590442210080381c0ae48fc3e1eff7fb81c0b448fc3a1cfe7ab81c0bb48f415dae07030ce3d0474381c0ce38f40063afb18e3cc636e918d38c632e018c381c0dc28bb81c0da28b381c0d828ab81c0d6289b81c0d4289381c0d3288381c0d2287381c0d1286381c0d0285381c0cf284381c0cf283381c0cf281b81c0cf280381c0cf27eb81c0d027d381c0d127b381c0d2278b81c0d4276381c0d8200000000000000000000000000072381c0de277381c0d8279b81c0d527bb81c0d427db81c0d327f381c0d22803c1e0e874381c0d24813c5e2e874381c0d24823c9e4e974b81c0d2482bc9e4e974b81c0d3482bc9e4e974b81c0d464b0960af575b81c0d66b345a2cb65ad99d4e070369b4d76bb51a8c8642c19d0e070369b4d369b158aaa573381c0dd6eb6db6d96cb49a4c361a99dc8e070375bad96cb45a2c160a859c09d171381c099271b81c096272b81c093273381c090273381c08c273b81c089273b81c087274381c084274381c081274381c07f274381c07d274381c07b274381c079273b81c077273381c075273381c074272b81c072272381c071271b81c06f271381c06e2701b45be6b16e9a85b66a16c9a45ae6816a19c5a267167198594661629985806515d99456a651579945e6e070355506637eb81c0d05119ce0ae07032d3a68386381c0c74c1a4e26e07030d2a6b38cb81c0bf491b0e3ee0702f11e6e392b81c0b8469c0e54e0702d51672397b81c0b1441d4e6ae0702b50a7939d381c0aa29fb81c0a62a1b81c0a12a4381c09d2a6b81c0992a8b81c0962ab381c0932ad381c0912af381c0902b1381c08f2b2b81c08f2b4b81c08f2b6381c08f2b7b81c0902b9381c0912bab81c0922bbb81c0942bd381c0952be381c0972bfb81c0992c0b81c09b2c1b81c09d2c2381c0a02c3381c0a22c4381c0a42c4b81c0a72c5381c0aa2c6381c0ac2c6b81c0af2c7381c0b22c7381c0b62c7b81c0b92c7b81c0bc2c8381c0c02c8381c0c42c8381c0c82c8381c0cd2c8381c0d32c8381c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨8,16,128,160,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 28171 :=
  Segment.checked (readColumns 256 0x72b81c088440c0dbe30174b81c031277381c032279b81c03227b381c03327cb81c03527db81c03627eb81c03727f381c03927fb81c03a280381c03c280b81c03e280b81c040280b81c042281381c045281381c047281381c049281381c04c281b81c04f281b81c052282381c055283381c058283b81c05b284b81c05f285b81c063286381c067286b81c06c286b81c073286b81c07b286b81c085286b81c091286b81c09b286c0602f67b381c0a248740a04f77bb81c0c361a9961cf77bb81c0c562aa921cf77bb81c0c6632b121cf77bb81c0c8642bd21cf77bb81c0c964ac521cf77bb81c0ca652cd21cf77bb81c0cb65ad521af67b381c0cc662dd218f67b381c0cd66ae5216f57ab81c0ce672ed214e07033d9ebd384381c0d0682fce0ce070345a2c2381b81c0d369b14dfee070351a8c837db81c0d66b32cdeae070361b0d0376381c0dc6e35cc00001429215821c572811609f058e791669d85a67416c1c85ba701701bc5cae0701b89d2e0701b49d8e0701b09e0e0701b09e6e0701b09eee0701b09f4e0701b09fae0701b0a00e0701b4a06e0701b4a0ce0701b8a12e0701c0a18e0701c4a1ce0701cca22e0701d0a26e0701d8a2ae0701e0a2ee0701eca32e0701f4a36e070200a38e070208a3ce070214a3ee070224a40e070230a42e07023ca450180b81c09339140602e07025ce450180b81c09b39140602e070280e430080381c0a539046231108840200e0702a9641108840200e0702c123f0f87bfdfee0702d923f0d86bf1e8e0702f523f0376381c0c538fc09cee070340e3efe18f3e063aef18e398636e118d381c0dd28cb81c0da28c381c0d828bb81c0d628b381c0d428a381c0d2289b81c0d1288b81c0cf287b81c0ce286b81c0cd285b81c0cd284b81c0cc283b81c0cc282381c0cc281381c0cc27fb81c0cc27e381c0cd27c381c0ce27a381c0cf278381c0d1275b81c0d420000000000000000000000000073b81c0dc278381c0d727ab81c0d527cb81c0d327eb81c0d2280381c0d96cb55aad3481b81c0d1282bc9e4e974b81c0d1483bcde6e974b81c0d2484bd1e8ea75381c0d24853d5eaea75381c0d3485bd5eaea75381c0da6d35d98b96863d1d4e070359a4b1485be9d2e070371b8da6b2ad6150073b81c0dd6eb6db2d26930d86a6772b81c0dd6db65b2d168b0582a166f2745c099171381c096271b81c092272381c08f272b81c08c272b81c089273381c086273381c083273b81c080273b81c07e273b81c07c273b81c07a273381c078273381c076272b81c075272b81c073272381c071271b81c070271381c06f2701b45be6c16f1ac5b86a16d1a45b06816b19c5a66716819859a661649945886515f9945726515a1945cce0703755a6537ab81c0d453198dfce07033d4267383381c0ca4e1a0e1ae070319306938a381c0c24a1a8e34e0702fd226c38fb81c0bb471b4e4ae0702e1186f395b81c0b4459c4e60e0702c1127439ab81c0ad431e0e74e0702a5067e39fb81c0a52a2381c0a02a4381c09c2a6b81c0982a8b81c0942ab381c0922ad381c0902af381c08f2b1381c08e2b3381c08e2b4b81c08e2b6381c08e2b8381c08e2b9b81c0902bab81c0912bc381c0932bd381c0952beb81c0962bfb81c0982c0b81c09a2c1b81c09d2c2b81c09f2c3381c0a12c4381c0a42c4b81c0a62c5b81c0a92c6381c0ac2c6b81c0af2c7381c0b22c7b81c0b52c7b81c0b92c8381c0bc2c8381c0c02c8b81c0c42c8b81c0c92c8b81c0ce2c8b81c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨0,8,160,192,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27994 :=
  Segment.checked (readColumns 256 0x1be32174381c032277b81c03327a381c03427c381c03527e381c03627fb81c037280b81c038282381c03a283381c03b283b81c03d284381c03f284b81c041285381c043285381c045285b81c047285b81c049285b81c04c285b81c04f285381c051285381c054285381c057285381c05a285381c05e285381c061285381c065285b81c069285b81c06f286381c074286381c07b286381c082286381c08a285b81c092285b81c099285381c09f284b81c0a4284381c0a8283b81c0ac283381c0af2833f1f8f379b81c0b2482bedf6f279381c0ca652d1608f279381c0cc662dd206f178b81c0cd66ae5204f178b81c0ce672f1202f078381c0d0682fd1feef77b81c0d168b051faee77381c0d2693111f6ed76b81c0d46a3211eeeb75b81c0d66b32d1e6e070361b0cf376b81c0db6db54c000000015e9115d22458484164a0059e7d16a9e85b47816f9dc5c6e0701d49cee0701d09d6e0701cc9dee0701cc9e4e0701c89ece0701c89f2e0701c89f8e0701c8a00e0701cca06e0701cca0ce0701d0a10e0701d8a16e0701dca1ce0701e4a20e0701eca24e0701f0a2ae0701fca2ee070204a32e07020ca36e070218a38e070220a3ce07022ca3ee07023ca40e070248a450180b81c09539140602e070264e470180b81c09d391c0602e070284e450180b81c0a63914763b198cc46230180b81c0ab691466331188c0602e0702c1643108840200e0702d92451188c0602f078381c0bd5913fddce070314e470074381c0cf391bf0648f61923b4646e3191b81c0de291b81c0da291b81c0d6291b81c0d3291381c0d0290b81c0ce290381c0cc28fb81c0c928f381c0c728eb81c0c628e381c0c428db81c0c228cb81c0c128c381c0c028b381c0be28a381c0bd289b81c0bc288b81c0bb287b81c0bb286b81c0ba285b81c0ba284381c0b9283381c0b9281b81c0b9280381c0ba27eb81c0bb27d381c0bc27b381c0bd279b81c0bf277b81c0c0275b81c0c3273b81c0c5271381c0c926cb40400000000000001c8e0703789dee0703609eae0703549f6e0703509fee07034ca06e070348a0ee070348a14e070348a1ae070348a1ee07034ca22e07034ca26e070354a2ae070358a2ee070360a30fc7e3b9dce773b8dc6e070369a30e571b81c0dd38cba4632ed61acca30f1652b0a2af866a9ca21016828c9a49f169a6c5a89716aa505ac9116ba385b08c16c2285b28816ca185b28416ca085b28016c1fc5b07d16b9ec5ae7a16b1e45aa771699d85a4751681d059c731661c8592721629c45847015e9c05706f1599bc55a6f178b81c0d6531c0df6e0703454071381381c0cc4d9c8e12e0703212e73387b81c0c5499d0e2ae0703051e7638d381c0be469e0e40e0702ed147a392b81c0b7441f0e54e0702d0a5ee0702c0a68e0702b0a72e07029ca7ce07028918863a1381c09c2a3b81c0952a6381c0902a8381c08e2aa381c08d2ac381c08c2ae381c08c2b0381c08c2b2381c08c2b4381c08c2b5b81c08c2b7381c08d2b8b81c08e2ba381c08f2bb381c0912bcb81c0922bdb81c0932beb81c0952bfb81c0982c0b81c09a2c1b81c09c2c2b81c09f2c3381c0a22c4381c0a52c4b81c0a82c5381c0ab2c5b81c0ae2c6381c0b22c6b81c0b52c6b81c0b92c7381c0bd2c7381c0c22c7381c0c62c7b81c0cc2c7b81c0d12c7381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨8,16,160,192,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 27996 :=
  Segment.checked (readColumns 256 0x1cae0700c49be32175381c032278381c03327ab81c03427cb81c03427e381c035280381c037281381c038282381c039283381c03b284381c03d284b81c03e285381c040285b81c042285b81c044286381c047286381c049286381c04b285b81c04e285b81c051285b81c054285b81c057285381c05a285381c05d285381c060285b81c064285b81c069285b81c06e285b81c073286381c079286381c080285b81c087285b81c08f285381c096285381c09c284b81c0a1284381c0a6283b81c0aa2833f1f8f379b81c0ad482bedf6f279381c0b14823edf6f279381c0b3481bc5e2e07032d96b64813c5e2e0703359ab9480bc1e0e0703399cbb4803c1e0e07033d9ebe47f3bddee070345a2c147e3b9dce070349a4c447d3b5dae070351a8c847b3add6e070359accb4793a5d2e070361b0d0475b81c0dc6e35cc000000001669115ea2858a851662045a47e16b9f05ba7a1701e45cae0701dc9d2e0701d89dae0701d89e2e0701d49e8e0701d49f0e0701d49f6e0701d49fce0701d4a02e0701d8a08e0701dca0ee0701e0a14e0701e4a18e0701eca1ee0701f4a22e0701f8a26e070200a2ce07020ca30e070214a34e07021ca36e070228a3ae070234a3ce070240a40e070250a430080381c09739140602e07026ce450180b81c09f39140602e07028ce450180b81c0a8390c0200e0702b4e43188c442210080381c0b2590c42210080381c0b8490c422100803c1e0e0702fd644fe76b81c0c73913f9cee070344e46fa191bd0646e9191b84646e070370a46e070360a46e070354a46e070348a44e07033ca42e070330a40e070328a3ee070320a3ce070318a3ae070310a38e070308a36e070304a32e0702fca30e0702f8a2ce0702f0a28e0702eca26e0702e8a22e0702e4a1ee0702e4a1ae0702e0a16e0702dca12e0702dca0ce0702dca08e0702dca02e0702e09fce0702e09f4e0702e49eee0702e89e8e0702f09e0e0702f49d8e0702fc9d0e0703089c8e0703149bcc910000000000000073b81c0dc278b81c0d727bb81c0d527e381c0d3280b81c0d2282b81c0d1284b81c0d1286381c0d1287b81c0d1288b81c0d228a381c0d328b381c0d428c381c0d528d381c0d728db81c0d928e3f9fcef77b9dcee371b81c0dc68eb9463ae918ebb58aae28e3c994a828cbe19aa328ac019e9f268a6c5a497169a505a89116aa385ac8c16b2285ae8816ba185ae8416ba085ae8016b9fc5ac7d16b1ec5aa7a16a1e45a6771691d85a0751679d059a731651c858e711621c45807015e1c056e6f1591bc5cae070375566f379b81c0d5521c0df8e0703413e71381b81c0cc4d1c8e12e0703212a73387b81c0c4489d4e2ae0703051c7638db81c0be459e0e40e0702e9127a392b81c0b7439f4e54e0702cca5ee0702c0a68e0702b0a72e07029ca7ce07028914863a1b81c09c2a3b81c0952a6381c0902a8381c08e2aa381c08d2acb81c08c2aeb81c08c2b0381c08b2b2381c08b2b4381c08c2b5b81c08c2b7381c08d2b8b81c08e2ba381c08f2bb381c0912bcb81c0922bdb81c0932bf381c0952c0381c0972c1381c0992c1b81c09c2c2b81c09f2c3b81c0a12c4381c0a42c4b81c0a72c5381c0ab2c5b81c0ae2c6381c0b22c6b81c0b52c7381c0b92c7381c0bd2c7b81c0c22c7b81c0c72c7b81c0cc2c7b81c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨0,8,160,192,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27358 :=
  Segment.checked (readColumns 256 0x6f8b45d0e0700b49dee0700b89e8e0700bc9f0e0700c09f6e0700c49fce0700c8a02e0700cca06e0700d4a0ae0700d8a0ce0700e0a0ee0700e8a10e0700f0a12e0700f8a12e070100a12e070108a12e070110a14e07011ca14e070128a14e070130a14e07013ca14e070148a14e070158a16e070164a16e070170a18e070180a1ae070194a1ce0701a8a1ce0701c0a1ce0701d8a1ce0701f4a1ce070214a1ce070234a1ae070250a18e07026ca19068340602f67b381c0a0585c0200f57ab81c0a44853fdfef57ab81c0a84853fdfef57ab81c0ab484bf9fcf47a381c0ae4843d1e8e07032592b1483bcde6e07032994b3483bcde6e07032d96b6482bc9e4e0703359ab94823c9e4e0703399cbc4813c5e2e070341a0bf4803c1e0e070345a2c247ebb9dce07034da6c547cbb1d8e070355aac947ab81c0d76bb38ddce070369b4d430000000052a545668a15ea105887f1659f05a07916b1dc5b67516f9d05c8e0701c89cee0701c49d6e0701c49dee0701c09e4e0701c09ece0701c09f2e0701c09f8e0701c4a00e0701c4a06e0701c8a0ae0701cca10e0701d4a14e0701dca1ae0701e0a1ee0701e8a22e0701f0a28e0701f8a2ce070204a2ee07020ca32e070218a34e070224a36e070234a3afe7f381c09038ebf9fce070250e3cff7fb81c09738f3fdfee07026ce3afe7f381c0a038e3f9fce070294e34fd7eb81c0aa38c446230a853f1f8e0702bd62f0984bedf6e0702d522b0a79b81c0bc38bc2ddae070310e330874381c0ce38dc08636fc18dbcc638e918e38c638e070378a38e07036ca36e070360a36e070354a34e07034ca32e070344a30e07033ca2ee070334a2ae070330a28e070328a26e070324a22e070320a1ee07031ca1ce070318a18e070314a14e070310a10e070310a0ce07030ca06e07030ca02e07030c9fee07030c9f8e07030c9f2e0703109eae0703149e2e07031c9d8e0703289cee0703349c0d21000000000000000000072381c0de278381c0d827b381c0d527e381c0d3280b81c0d2282b81c0d1284b81c0d1286381c0d1287b81c0d1289381c0d228ab81c0d328bb81c0d428cb81c0d628db81c0d728e3f9fcef77b9dcee371b81c0da68eb95c6e070370e3ce8622c4a3ceb652a8a3cef66a94a38f468284a34fb68a74a2b0469a649a89616a24c5aa9016b2345ac8b16b2245ac8716b2145ac8316b2045ac8016a9f85aa7c16a1ec5a6791691e05a2771681d859c751669d0596731649c858c721619c45807115e1c056e701599bc55c6f1541c05e4e070355407137e381c0d04c9cce06e07032d2675385381c0c8469dce20e0703110a7c38b381c0c028e381c0bd291381c0ba293b81c0b7296381c0b4298b81c0b129b381c0ae29db81c0ab2a0381c0a82a2b81c0a52a5381c0a22a7b81c09f2a9b81c09c2ac381c0992ae381c0972b0381c0952b2381c0942b4381c0932b5b81c0922b7b81c0922b9381c0922bab81c0932bc381c0932bd381c0942beb81c0952bfb81c0962c1381c0982c2381c09a2c3381c09c2c4381c09e2c4b81c0a12c5b81c0a32c6381c0a62c7381c0a92c7b81c0ac2c8381c0af2c8b81c0b22c9381c0b62c9381c0ba2c9b81c0be2c9b81c0c22c9b81c0c62ca381c0cc2ca381c0d22c9b81c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨8,16,160,192,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 27403 :=
  Segment.checked (readColumns 256 0x72b81c02c26f8b45d4e0700b49e0e0700b89eae0700b89f2e0700bc9f8e0700c09fee0700c8a04e0700cca08e0700d0a0ae0700d8a0ee0700dca10e0700e4a12e0700eca12e0700f4a14e0700fca14e070108a14e070110a14e070118a14e070124a14e070130a14e07013ca14e070148a16e070154a16e070160a16e070170a18e07017ca1ae070190a1ce0701a4a1ce0701bca1ce0701d4a1ce0701eca1ce07020ca1ae070228a1ae070244a18e070260a16e070274a170582c0200f57ab81c0a25853fdfef57ab81c0a6484bf9fcf47a381c0aa4843f9fcf47a381c0ad4843d1e8e0702c0e0ef379b81c0ca652cd20cf379b81c0cb65ad520af279381c0cc662e1206f178b81c0ce672ed202f078381c0cf67af91feef77b81c0d168b091f8ee77381c0d369b151f0ec76381c0d56ab251e6e974b81c0d76bb391d8e07036db6d630000000005524c56e8a16021058e801669f45a67b16c1e45ba771701d85cce0701d09d2e0701d09dae0701cc9e2e0701cc9e8e0701cc9f0e0701cc9f6e0701cc9fce0701cca02e0701d0a08e0701d8a0ee0701dca12e0701e4a18e0701e8a1ce0701f0a20e0701f8a24e070200a28e07020ca2ce070214a30e070220a32e07022ca36e070238a38fe7f381c09238ebf9fce070254e3afe7f381c09938ebf9fce070274e38fe7f381c0a138dbf5fae070298e35168b44a250b85bf5fae0702ada311188c2a14fc7e381c0b158bc2612fb7db81c0b748b41de4e0702f8e2f0976381c0c638cc15cee070344e370018dbe4636f018db98636e018db81c0dd28db81c0d928db81c0d628db81c0d328d381c0d128cb81c0cf28c381c0cd28bb81c0cb28b381c0ca28a381c0c8289b81c0c7288b81c0c6288381c0c4287381c0c3286381c0c3285381c0c2284381c0c1283381c0c1282381c0c0281381c0c027fb81c0c027eb81c0c027cb81c0c127b381c0c2279381c0c4277381c0c6275381c0c8272381c0cc26e34c4000000000000000001d0e0703709e2e07035c9f0e0703509fce070348a06e070344a0ee070344a16e070340a1ce070340a22e070344a28e070344a2ee070348a32e07034ca36e070354a3ae070358a3ee070364a4100803c1e0e874391c8e07036da42e55e2d4a44e862aaca44eb65294a44f066a84a40f567a74a3cfb68264a350468a589a493169a405a88d16a2285a88816aa185aa8416aa0c5aa8116a1fc5a87e1699f05a67b1691e45a2781681dc59e761669d4596741649cc58e721629c45847115f1c05747015b1bc5626f1569bc5cce0703754c7037a381c0d44f1c4dfae07033d3073382381c0cb489d4e16e07031d1678388b81c0c328bb81c0c028e381c0bd291381c0b9293b81c0b6296381c0b4298b81c0b129b381c0ae29db81c0ab2a0381c0a82a2b81c0a52a5381c0a12a7b81c09e2a9b81c09c2ac381c0992ae381c0972b0381c0952b2381c0942b4381c0932b5b81c0922b7b81c0922b9381c0922bab81c0932bc381c0932bd381c0942beb81c0952c0381c0962c1381c0972c2381c0992c3381c09b2c4381c09e2c5381c0a02c5b81c0a32c6b81c0a62c7381c0a82c7b81c0ac2c8381c0af2c8b81c0b22c9381c0b62c9b81c0ba2c9b81c0be2c9b81c0c22ca381c0c72ca381c0cc2ca381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨0,8,192,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26659 :=
  Segment.checked (readColumns 256 0x1be2f174b81c030278381c03027b381c03127d381c03227f381c033281381c034282b81c035284381c036285381c037286381c039287381c03b288381c03c288b81c03e289381c040289b81c042289b81c04528a381c04728a381c04a28a381c04c28a381c04f289b81c052289b81c055289381c058289381c05b288b81c05e288b81c063288381c067287b81c06c287381c071287381c076286b81c07c286b81c082286381c088286381c08e285b81c094285381c099284381c09e283b81c0a3283381c0a7282381c0ab281bf9fcfa7d3c5e2e0702bd602e0702c8a00f87c3c1e0e0702d91fcf67b3bddee0702e51f8ee77381c0bd37d3b5dae070300deeeb75b81c0c437aba9d4e070320de2e874381c0d76bb351d6e572b81c0da6d3510000000000001609915e23c58a8a1662185a48316c2045ba7f1701f45cce0701f09d4e0701ec9dae0701ec9e2e0701e89eae0701e89f0e0701e89f6e0701ec9fce0701f0a02e0701f4a08e0701f8a0ee070200a12e070204a18e07020ca1ce070214a20e07021ca24e070224a28e070230a2ce07023ca2ee070248a32fc7e381c09538d3f5fae070260e34fd7eb81c09c38dbf5fae070280e34fd7eb81c0a438d3f5fae0702a0e32fc7e381c0ad38bc4e27108842612fb7db81c0b268b43e1f08843edf6e0702e162b0379b81c0be38bc21dae070318e350574381c0cf38e3fc63af918f3c063ce618fb8063ee07036ca40e070360a40e070354a40e070348a40e07033ca40e070330a40e070324a3ee07031ca3ee070310a3ee070308a3ce070300a3ae0702f8a38e0702f0a36e0702eca32e0702e4a30e0702e0a2ce0702d8a2ae0702d4a26e0702d0a24e0702cca20e0702c8a1ce0702c4a18e0702c4a12e0702c0a0ee0702c0a08e0702c0a04e0702c49fee0702c49f8e0702c49f2e0702c89eee0702cc9e8e0702d09e2e0702d49dce0702d89d4e0702dc9cee0702e49c8e0702ec9c0be16db085a8c81000000072381c0de278381c0d827c381c0d527f381c0d3281b81c0d1284381c0d0286381c0d0288381c0cf289b81c0cf28b381c0cf28cb81c0d028e381c0d028f381c0d1290381c0d2291381c0d3292381c0d4293381c0d5293b81c0d7294381c0da294381c0dd294384650e5193ba864cef1923d4642fd18c4244160aa15aa90570a015d2705769915e25c57a9415f24857c9015f23857c8c15f22c57a8915ea205788615d2145708415b20c56882158a0455c8115520054e7f1502045e2e0703592c8437cb81c0d1280381c0cd283381c0c9286381c0c6288b81c0c328bb81c0c028e381c0bd290b81c0ba293381c0b7295b81c0b5298381c0b229ab81c0af29cb81c0ac29f381c0a92a1b81c0a62a4381c0a32a6b81c0a02a8b81c09c2aab81c09a2ad381c0972af381c0952b1381c0942b2b81c0932b4b81c0922b6381c0932b7b81c0932b9381c0942bab81c0952bc381c0962bd381c0972beb81c0982bfb81c0992c0b81c09b2c1b81c09d2c2b81c09f2c3b81c0a12c4381c0a32c5381c0a62c5b81c0a92c6381c0ac2c6b81c0af2c7381c0b32c7b81c0b72c8381c0bb2c8381c0c02c8b81c0c52c8b81c0ca2c8b81c0d12c8b81c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨8,16,192,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26616 :=
  Segment.checked (readColumns 256 0x72b81c02f26f8bc5d4e0700bc9e2e0700c09ece0700c49f6e0700c49fee0700c8a06e0700cca0ce0700d0a10e0700d8a16e0700dca1ae0700e4a1ee0700e8a20e0700f0a24e0700f8a26e070100a28e070108a28e070110a2ae07011ca2ae070124a2ae070130a2ae07013ca28e070144a28e070150a26e07015ca26e07016ca24e070178a22e070188a20e07019ca1ee0701aca1ce0701c0a1ce0701d8a1ae0701eca1ae070204a18e07021ca16e070234a16e070248a14e070260a10e070274a0ee070288a0ae070298a08e0702a8a04e0702b8a02fc7e3e1f0f078381c0b257fbddeeef77b81c0b547ebd5eaee77381c0b947dbd1e8ed76b81c0bc47cbb1d8e070300deeeb75b81c0c437a3a9d4e070320de0e874381c0ce374b91c8e070354c0000000000001669915fa4458e8b1672205a88516d20c5be81171b81c07f273b81c07e275b81c07d277b81c07d279b81c07d27b381c07d27cb81c07d27eb81c07e27fb81c07f281381c080282b81c082284381c083285381c085286b81c087287b81c089288b81c08b289b81c08e28a381c09128b381c09428bbedf6e07025ce30fc7e381c09a38cbf1f8e070274e32fc7e381c0a138cbf1f8e070294e32fc7e381c0aa38c3f1f8e0702b8e2d128943e1f08843edf6e0702d1a2b0e8741e0efa7d381c0b958ac0de4e070300e2f0676381c0c838cc0dcee070348e38fd18ebdc63aec18f38c63ce070378a3ce070368a3ee07035ca3ee07034ca3ee070340a3ee070334a3ee07032ca3ee070320a3ee070318a3ce07030ca3ce070304a3ae0702f8a3ae0702f0a38e0702eca34e0702e4a32e0702dca30e0702d8a2ce0702d4a2ae0702cca26e0702c8a22e0702c4a20e0702c0a1ce0702bca16e0702bca12e0702bca0ee0702bca08e0702bca02e0702bc9fee0702bc9f8e0702c09f2e0702c09ece0702c49e8e0702c89e2e0702cc9dce0702d09d4e0702d49cee0702dc9c8e0702e49c0bb16dafc5aac41000000074381c0dc279381c0d727d381c0d4280381c0d2282b81c0d1284b81c0d0287381c0cf288b81c0ce28ab81c0ce28c381c0ce28db81c0ce28f381c0cf290381c0cf291b81c0d0292b81c0d1293381c0d2294381c0d3294b81c0d5295b81c0d7295b81c0da296381c0de296384658e6195bac654f01943dc646ff18cc3040166a315aa7c56e9b15ca605749515da4c5769115da3c5768d15da2c5768a15d2205728715c21856c8515a21056483157a085588115420454a80172b81c0dd4ea08de4e070355228837d381c0d0280b81c0cc283b81c0c9286381c0c5288b81c0c228bb81c0bf28e381c0bc290b81c0ba293381c0b7295b81c0b5297b81c0b229a381c0af29cb81c0ac29f381c0a92a1b81c0a62a4381c0a32a6381c0a02a8b81c09d2aab81c09a2ad381c0982af381c0962b1381c0942b2b81c0932b4b81c0932b6381c0932b7b81c0942b9381c0942bab81c0952bc381c0962bd381c0972be381c0982bfb81c09a2c0b81c09b2c1b81c09d2c2b81c09f2c3b81c0a12c4381c0a32c5381c0a62c5b81c0a92c6b81c0ac2c7381c0af2c7b81c0b32c7b81c0b72c8381c0bc2c8381c0c02c8b81c0c52c8b81c0cb2c8b81c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨0,8,192,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 27749 :=
  Segment.checked (readColumns 256 0x1be2a174b81c02b278381c02b27b381c02c27d381c02d27f381c02e281381c02f282b81c030284381c031285381c032286b81c034287381c036288381c037288b81c039289381c03b289b81c03d28a381c03f28ab81c04228ab81c04428ab81c04728ab81c04928ab81c04c28ab81c04f28ab81c05228ab81c05528ab81c05828ab81c05c28a381c06028a381c06528a381c06a28a381c06e28a381c074289b81c079289381c07f288b81c084288381c08a287b81c090286b81c095286381c09a285c160b00803d5eae07027d6130381bf9fcf47a381c0a35843f9fcf47a381c0a74833f1f8f379b81c0ab482bedf6f279381c0af481bc5e2e0702cce02f078381c0b737fbbddee0702ecdf8ee77381c0bf37cbb1d8e070310de8ea75381c0d56ab291dae673381c0d96cb45000000000001489d15aa3c57c89162a14596811689fc5ac7d16d9ec5c079172381c078274381c078276381c077278381c077279b81c07727b381c07727d381c07827eb81c079280381c07a281b81c07b282b81c07d284381c07e285381c080286b81c082287b81c084288b81c087289381c08928a381c08c28ab81c08f28b3edf6e070248e2efb7db81c09638c3f1f8e070264e30e070274a2ee070284a2ce070298a28e0702aca250e8742e170582be5f2e0702c1a1d088440a04f77bb81c0b6579b81c0bc289c31dae070310e310674b81c0ce38dc00638f918e3c463ae818eb8863ae070378a3ce070368a3ce07035ca3ce070350a3ce070344a3ae070338a3ae070330a3ae070324a38e07031ca38e070314a36e07030ca34e070304a32e0702fca2ee0702f8a2ce0702f0a2ae0702eca26e0702e8a22e0702e0a20e0702dca1ce0702d8a18e0702d4a14e0702d4a10e0702d0a0ae0702d0a06e0702d0a00e0702d49fae0702d49f6e0702d49f0e0702d89eae0702d89e4e0702dc9dee0702e09d8e0702e49d0e0702ec9cae0702f49c0bf16eb085aec6100000000072b81c0dd279381c0d727d381c0d4280381c0d2282b81c0d0285381c0cf287b81c0ce289381c0ce28b381c0ce28cb81c0cf28e381c0cf28fb81c0d0291381c0d1292381c0d2293381c0d3294381c0d5295381c0d6295b81c0d7296381c0da296b81c0dd296b8465ae5196ba4658ee195bcc652fa5aa94a49025c288a31125ca789769b15e26457a9615f25057e9115fa3c57e8d16022c580891602205808615fa1457e8315f20857a8015e1fc5767e15c9f456e7c15a9ec5647a1579e4558791531e45e6e070369b4d76bb513c7b57eb81c0cf4b9f4e08e070355aad0683359aca47a01a14e07034da6cd66b2994c6588381c0c328b381c0bf28e381c0bc290b81c0b8293381c0b5296381c0b2298b81c0af29b381c0ac29db81c0a92a0381c0a62a2381c0a32a4b81c0a02a7381c09c2a9381c0992abb81c0962adb81c0942afb81c0922b1b81c0902b3b81c08f2b5b81c08f2b7381c08f2b9381c08f2ba381c0902bbb81c0912bd381c0932beb81c0942bfb81c0952c1381c0972c2381c0982c3381c09a2c4381c09c2c5381c09e2c6381c0a02c6b81c0a22c7b81c0a52c8381c0a82c8b81c0ab2c9381c0af2c9b81c0b32ca381c0b72cab81c0bb2cab81c0c02cb381c0c52cb381c0ca2cb381c0d12cb381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨0,8,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27431 :=
  Segment.checked (readColumns 256 0x6f8a05d2e0700a09e0e0700a49eae0700a49f4e0700a89fce0700aca04e0700b0a0ae0700b4a10e0700bca14e0700c0a18e0700c4a1ce0700cca1ee0700d4a22e0700dca24e0700e4a26e0700eca26e0700f4a28e0700fca28e070108a28e070110a28e07011ca28e070128a28e070134a2ae070140a2ae07014ca2ae070158a2ae070168a2ae070178a2ae07018ca2ae07019ca2ae0701b0a2ae0701c8a28e0701dca26e0701f4a24e07020ca22e070220a20e070238a1f0c86426130381bddeee07024da1ae070260a190180bd9ece07027521700803d5eae070285212fe7f3d1e8e070295210fe7f3d1e8e0702a520cf379b81c0ad3823c9e4e0702c4e04f178b81c0b53803c1e0e0702e8dfaee77381c0be37d3b5dae07030cdeaea75381c0d56ab251dce773b81c0d96cb450000000000001648f15e2205868416520059e7e16a9ec5b47a16f1e05c6e0701dc9cee0701d89d4e0701d89dce0701d89e4e0701d89eae0701d89f0e0701d89f6e0701dc9fce0701e4a02e0701e8a08e0701eca0ce0701f4a12e0701fca16e070204a1ae07020ca1ee070218a22e070220a24e07022ca26e070238a28fa7d381c09138abe9f4e070254e2ae070260a2ae070270a28e070284a24e070294a1ee0702a8a12e0702bc9f2e0702d49e4e0702f09dae0703109d2e070338a2b0418bbf0630f418c3ac632e518cb80634e070374a34e070368a34e07035ca34e070350a34e070344a32e07033ca32e070330a32e070328a30e070320a2ee070318a2ce070310a2ae07030ca26e070304a24e070300a22e0702fca1ee0702f4a1ae0702f0a18e0702eca14e0702e8a10e0702e8a0ce0702e4a08e0702e4a02e0702e49fce0702e49f8e0702e49f2e0702e89ece0702e89e6e0702ec9e0e0702f09dae0702f49d2e0702fc9cce0703009c4e07030c9bac616b32c400000000001cae0703749e4e07035c9f4e070350a02e070344a0ce070340a16e07033ca1ee070338a28e070338a2ee070338a36e07033ca3ce070340a42e070340a46e070348a4ae07034ca50e070350a54e070354a56e070358a5ae070360a5ce07036ca5ce070378a5ee1197b9465ee91973b865af35aa98a56f95c280a4f015d278a3f0d5da6c9789815e25857a9415f24857c8f15f23857c8c15f22857c8815f21c57c8515ea105788215e2045748015c9fc5707e15b1f45687c1591ec55e7a1561e8552791519e85e8e070369b4d76bb51347c57eb81c0d76bb4da6ce491fd60ae070328a16e070318a22e070345a2ca653198cc258bb81c0bf28eb81c0bb291381c0b8294381c0b5296b81c0b2299381c0af29bb81c0ac29e381c0aa2a0b81c0a72a3381c0a52a5b81c0a22a8381c09f2aa381c09d2acb81c09a2aeb81c0982b0b81c0962b2b81c0942b4b81c0932b6b81c0922b8381c0922b9b81c0922bb381c0932bcb81c0942be381c0942bfb81c0952c0b81c0972c2381c0982c3381c0992c4381c09b2c5381c09d2c6381c09e2c7381c0a12c8381c0a32c8b81c0a52c9381c0a82ca381c0ac2cab81c0af2cb381c0b32cb381c0b72cbb81c0bb2cc381c0c02cc381c0c52cc381c0ca2cc381c0d12cc381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨8,16,192,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27724 :=
  Segment.checked (readColumns 256 0x72b81c02a26f8a85d4e0700a89e2e0700ac9ece0700b09f6e0700b09fee0700b4a06e0700b8a0ce0700bca12e0700c4a16e0700c8a1ae0700d0a1ee0700d4a22e0700dca24e0700e4a26e0700eca28e0700f4a2ae0700fca2ae070104a2ce070110a2ce070118a2ce070124a2ce070130a2ce07013ca2ce070148a2ce070154a2ae070160a2ae070170a2ae070180a28e070190a28e0701a4a28e0701b8a26e0701cca26e0701e0a24e0701f8a22e07020ca20e070224a1ee07023ca1ae070250a18e070264a14e070278a130381bf9fcf47a381c0a2583bf5faf379b81c0a64833f1f8f379b81c0aa4823edf6f279381c0ae4813c5e2e0702c8e00f078381c0b637f3bddee0702ecdf6ed76b81c0bf37c3b1d8e070310de6e974b81c0ca375b95cae07034cc000000000001509c15ba405808a163a1859c83169a045b07e16e9f45c4e0701f09cce0701ec9d4e0701e89dae0701e89e2e0701e49eae0701e49f0e0701e89f6e0701ec9fce0701f0a02e0701f4a08e0701fca0ce070200a12e070208a16e070210a1ae070218a20e070224a22e07022ca26e070238a28e070244a2afa7d381c09438b3edf6e07025ce2efb7db81c09b38bb81c09f28b381c0a328ab81c0a8289b81c0ac288c361b0a8541208f87c381c0b2686c1e0f0180bd9ece0702e15e4e0702f8a270a76381c0c638bc15cee070344e34fe18dbdc636ee18e398638e018e381c0dc28eb81c0d928eb81c0d628eb81c0d328eb81c0d028eb81c0cd28e381c0cb28e381c0c828e381c0c628db81c0c328d381c0c128d381c0bf28c381c0be28bb81c0bc28b381c0bb28a381c0b9289b81c0b8288b81c0b7287b81c0b6287381c0b5286381c0b4285381c0b3284381c0b3282b81c0b2281b81c0b2280381c0b327eb81c0b327db81c0b327c381c0b427ab81c0b4279381c0b5277b81c0b6276381c0b7274b81c0b8272b81c0ba271381c0bc26f2f85b2c2168b20400000001d2e07036c9e8e0703589f8e07034ca04e070344a0ee07033ca18e070338a20e070338a28e070334a30e070334a36e070338a3ce070338a42e07033ca48e070340a4ce070344a50e070348a54e07034ca58e070350a5ce070354a5ee070360a60e07036ca60e070378a62e2198b98660ea197bbc65cf5572aca56fb59a90a4d045b28096e9d15ca685749715da505789215ea4057a8e15ea3057c8a15f22057c8615ea1457a8315e2085768115d1fc5727e15b9f456a7c1599ec5627a1571e855679173381c0dc521e8deae070369b4d76bb4d387b57f381c0ce4a1f8e0ae0703291683385b81c0c6288b81c0c228b381c0bf28e381c0bc290b81c0b8293b81c0b5296381c0b2298b81c0af29b381c0ac29db81c0a929fb81c0a62a2381c0a32a4b81c0a02a7381c09c2a9381c0992abb81c0962adb81c0942afb81c0922b1b81c0902b3b81c08f2b5b81c08f2b7381c08f2b9381c0902ba381c0912bbb81c0922bd381c0932beb81c0942bfb81c0952c0b81c0972c2381c0982c3381c09a2c4381c09c2c5381c09e2c6381c0a02c6b81c0a32c7b81c0a52c8381c0a82c9381c0ab2c9b81c0af2c9b81c0b32ca381c0b72cab81c0bb2cab81c0c02cb381c0c52cb381c0cb2cb381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨8,16,192,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27425 :=
  Segment.checked (readColumns 256 0x1cae07009c9be28175381c028278b81c02927b381c02927db81c02a27fb81c02b281381c02c283381c02d284381c02e285b81c030286b81c031287b81c033288381c035288b81c036289381c038289b81c03b28a381c03d28a381c03f28ab81c04228ab81c04428ab81c04728ab81c04a28ab81c04c28ab81c04f28ab81c05328ab81c05628ab81c05a28ab81c05e28ab81c06228ab81c06728ab81c06c28a381c07128a381c076289b81c07c289381c082288b81c087288381c08d287381c092286b81c097285b81c09c2853fdfef57ab81c0a0484bf9fcf47a381c0a5483bf5faf379b81c0a94833cde6e0702b4e08f279381c0b13813c5e2e0702d4dfeef77b81c0ba37e3b9dce0702f8df2ec76381c0c337a3a9d4e070328dd8e673381c0d3300000000000005aa4057c8a162a1459882168a005ae7d16e1f05c07a172381c079274381c079276381c078278381c078279b81c07827bb81c07927d381c07a27eb81c07b280381c07c281381c07e282b81c07f283b81c081285381c083286381c085287381c087288381c08a288b81c08d289381c090289be5f2e07024ce28fa7d381c09638a381c09a28a381c09e289b81c0a2288b81c0a7287381c0ac284381c0b127bb81c0b7278b81c0be276381c0c6273b81c0d028ac0862cfa18bbc8630e918c38c630e018cb81c0db28cb81c0d828cb81c0d528cb81c0d328cb81c0d028cb81c0cd28c381c0cb28c381c0c928bb81c0c628bb81c0c428b381c0c228ab81c0c1289b81c0bf289381c0be288381c0bd287b81c0bc286b81c0ba285b81c0b9285381c0b8284381c0b8283381c0b7281b81c0b7280b81c0b727f381c0b727e381c0b727cb81c0b827b381c0b8279b81c0b9278381c0ba276b81c0bb274b81c0bc273381c0be271381c0c026f3085b2c610000000000074b81c0db27ab81c0d627e381c0d3281b81c0d1284381c0cf286b81c0ce288b81c0cd28ab81c0cd28cb81c0cd28eb81c0ce290381c0ce291b81c0cf292b81c0d0294381c0d1295381c0d2296381c0d3297381c0d4297b81c0d6298b81c0d8299381c0db299381c0de299b88666e61993a8664ef582a4a60f55aa88a5cfb5b27ca53035c270a410f5ca649749715d2505769215e2405788e15e2305788a15e2205788715e2145768415da0c5748115ca005707f15b1f85687d1591f05607b1571e85567a1541e45cce070371407a37b381c0d96cb49307d47f381c0d76bb49a4cd4720560ae070355aacf67b25218e07034da6cc6632592c5589381c0c228bb81c0be28eb81c0bb291381c0b8294381c0b4296b81c0b1299381c0af29bb81c0ac29e381c0a92a0b81c0a72a3381c0a42a5b81c0a22a7b81c09f2aa381c09d2acb81c09a2aeb81c0982b0b81c0962b2b81c0942b4b81c0932b6b81c0922b8381c0922b9b81c0922bb381c0932bcb81c0942be381c0952bfb81c0962c0b81c0972c2381c0982c3381c0992c4381c09b2c5381c09d2c6381c09f2c7381c0a12c8381c0a32c8b81c0a62c9b81c0a82ca381c0ac2cab81c0af2cb381c0b32cbb81c0b72cbb81c0bc2cc381c0c02cc381c0c52cc381c0cb2ccb81c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨0,8,224,240,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 26974 :=
  Segment.checked (readColumns 256 0x1be2d174b81c02e278b81c02e27bb81c02f27e381c02f280b81c030282b81c031284381c032286381c033287b81c034288b81c03628a381c03728b381c03928c381c03b28cb81c03d28db81c03f28e381c04128eb81c04328eb81c04628f381c04828f381c04b28f381c04e28f381c05028eb81c05328eb81c05628e381c05a28db81c05d28cb81c06128bb81c06528b381c06928a381c06e289b81c072288b81c077288381c07c287381c081286b81c086286381c08b285b81c090284b81c095284381c09a283381c09f282381c0a4281381c0a8280381c0ad27f3d9ecef77b81c0b147e3d5eaee77381c0b647d3cde6ed76b81c0bb47bbadd6e0702fcde8ea75381c0c53783a1d0e07032cdd6e572b81c0d230000000000000057a7457a9316323459a89169a185b28416f2085c4e0702049cce0701fc9d4e0701fc9dce0701f89e4e0701f89eae0701f89f0e0701fc9f8e0702009fee070204a02e070208a08e07020ca0ee070214a12e070218a16e070220a1ce07022ca1ee070234a22e070240a24e070248a28fa7d381c09538abe9f4e070264e2afa7d381c09c38abe9f4e070280e2ae070290a28e0702a0a24e0702b4a1ef77bb81c0b2383bcde6e0702e0de2e0702f89d8e070318a270974381c0cf38bc08632fb18d3c8636e718e384638e070374a3ae070364a3ae070358a3ce07034ca3ce070340a3ce070334a3ce070328a3ce070320a3ce070314a3ce07030ca3ae070300a3ae0702f8a38e0702f0a38e0702e8a36e0702dca34e0702d4a32e0702d0a30e0702c8a2ee0702c0a2ce0702bca28e0702b8a26e0702b0a22e0702b0a1ee0702aca18e0702a8a14e0702a8a10e0702a8a0ce0702a4a06e0702a4a02e0702a49fce0702a49f8e0702a49f2e0702a49ece0702a89e8e0702a89e2e0702ac9dce0702b09d6e0702b49d0e0702b89cae0702bc9c0b116eacc5b0b5167ae84001c8e0703789e4e0703609f4e070350a02e070348a0ee07033ca18e070330a22e070328a2ae070320a32e070318a3ae070310a40e07030ca46e070308a4ce070308a52e070308a56e070308a5ae07030ca5ee070310a62e070318a64e070324a68e070330a6ae07033ca6ae070348a6ce070354a6ce070364a6ce070370a6ae119a394664eb1983c4658f7193c0063b0e100000000000004f26c4000001e2e07036db6d86c3551f2e070361b0d46a341200e070334a0ce070355aacf67b3198c9586381c0c6288b81c0c328b381c0c028db81c0be290381c0bb292b81c0b9295381c0b6297b81c0b429a381c0b229cb81c0af29f381c0ad2a1b81c0aa2a3b81c0a82a6381c0a52a8381c0a22aab81c09f2acb81c09d2aeb81c09b2b0b81c0992b2381c0972b4381c0962b5b81c0962b7381c0962b8b81c0962ba381c0972bbb81c0972bcb81c0982be381c0992bf381c09b2c0381c09c2c1381c09e2c2381c0a02c3381c0a22c4381c0a42c5381c0a62c5b81c0a92c6b81c0ac2c7381c0af2c7b81c0b22c8381c0b62c8b81c0ba2c8b81c0bf2c9381c0c42c9381c0c92c9b81c0d02c9b81c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨0,8,240,256,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27000 :=
  Segment.checked (readColumns 256 0x1be2d174b81c02d278b81c02d27bb81c02e27e381c02f280b81c02f282b81c030284b81c031286b81c032288381c033289b81c03528ab81c03628c381c03828d381c03a28e381c03c28eb81c03d28fb81c040290381c042290b81c044290b81c047291381c049291381c04c291381c04f291381c052291381c055290b81c058290381c05b28f381c05f28eb81c06328db81c06728cb81c06b28bb81c07028ab81c074289b81c079288b81c07e287b81c083286b81c088286381c08d285381c091284b81c096283b81c09b282b81c0a0281b81c0a5280bfdfcfc7e3e1f0f078381c0aa67f381c0ae27e3d5eaee77381c0b347cbc9e4ec76381c0b847b3c1e0eb75b81c0be479bb9dce974b81c0c34783a1d0e070328dd4e572b81c0d23000000000000000005e25c58a91166a345a68a16ca205bc86171381c084273381c083275381c083277381c083279381c08327ab81c08427c381c08427db81c08527f381c086280381c088281b81c089283381c08b284381c08d284b81c08f285b81c092286381c094286bd9ece07025ce1cf77bb81c09a387381c09e287381c0a1286b81c0a5285b81c0a9283b81c0ae27e381c0b327ab81c0b9278381c0bf276381c0c6274381c0d02088bfc626f618abac62ee418c380632e07036ca34e070360a34e070350a36e070344a36e07033ca36e070330a38e070324a38e07031ca38e070310a38e070308a36e0702fca36e0702f4a36e0702eca34e0702e0a32e0702d8a32e0702d0a30e0702c8a2ee0702c0a2ce0702b8a2ae0702b4a28e0702aca24e0702a8a20e0702a8a1ce0702a4a18e0702a0a14e07029ca10e07029ca0ae07029ca06e070298a02e0702989fce0702989f8e0702989f2e0702989eee0702989e8e07029c9e2e07029c9dce0702a09d6e0702a09d0e0702a49cae0702a89c0ab16eab45aeaf166ac857cb81072381c0de279381c0d727db81c0d4281381c0d0284381c0cd287381c0c9289381c0c528bb81c0c128db81c0bd28fb81c0ba291381c0b9292b81c0b9294381c0b9295b81c0ba297381c0ba298381c0bc299381c0bd29a381c0bf29b381c0c229bb81c0c429c381c0c729cb81c0ca29d381c0cd29db81c0d029db81c0d429db81c0d829db81c0db29d380670e419bba8668f0198bd8658fe192c244000000000000000001e0e07036db6d537c381c0d86c340dfee070359acd168b31208e070355aacf67b25214e07034da6cd66b2994c6587b81c0c428a381c0c128cb81c0be28f381c0bc291b81c0ba294381c0b8296381c0b6298b81c0b429b381c0b229db81c0b02a0381c0ae2a2b81c0ac2a4b81c0aa2a7381c0a72a9381c0a52abb81c0a32adb81c0a02afb81c09e2b1b81c09d2b3381c09b2b5381c09b2b6b81c09a2b8381c09a2b9b81c09a2bab81c09b2bc381c09b2bdb81c09c2beb81c09d2bfb81c09e2c0b81c0a02c2381c0a12c2b81c0a32c3b81c0a52c4b81c0a72c5381c0aa2c6381c0ad2c6b81c0b02c7381c0b32c7b81c0b72c8381c0bb2c8b81c0bf2c9381c0c42c9381c0c92c9b81c0d02c9b81c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨8,16,224,240,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 27005 :=
  Segment.checked (readColumns 256 0x73381c02d26f8b45d6e0700b89e4e0700b89f0e0700b89fae0700bca02e0700c0a0ae0700c4a12e0700c8a18e0700cca1ee0700d0a24e0700d8a28e0700dca2ce0700e4a30e0700eca34e0700f4a36e0700fca38e070104a3ae07010ca3ce070114a3ee070120a3ee07012ca3ee070134a3ee070140a3ce07014ca3ae070158a3ae070164a36e070174a34e070184a30e070194a2ce0701a4a28e0701b4a26e0701c8a22e0701dca20e0701eca1ce070200a1ae070214a18e070228a14e070240a12e070254a0ee070264a0ce070278a08e07028ca04e0702a0a00fc7e3e1f0f078381c0ac57f3d9ecef77b81c0b147dbd1e8ed76b81c0b647cbc9e4ec76381c0bb47b3add6e070300de6e974b81c0c5377b9dcee070330dd2e472381c0d4300000000000000059a7457e9416423c59e8b16aa205b6861702105c8e07020c9d0e0702089d8e0702049e0e0702049e6e0702049ece0702049f4e0702089fae07020ca00e070210a04e070214a0ae07021ca0ee070224a14e070228a18e070234a1ce07023ca20e070244a22e070250a24f97cb81c097389be5f2e070268e28fa7d381c09e38a3e9f4e070288e28fa7d381c0a6389b81c0aa288b81c0af2873ddeee0702d0e0afb7dbc9e4e0702e51e0e0703009d6e070320a250773b81c0d238b400630f918cbbc634e518db80636e070370a38e070360a38e070354a3ae070348a3ae07033ca3ae070330a3ae070324a3ae07031ca3ae070310a3ae070308a3ae0702fca38e0702f4a38e0702eca36e0702e0a34e0702d8a34e0702d0a32e0702c8a30e0702c4a2ce0702bca2ae0702b8a28e0702b0a24e0702aca20e0702a8a1ce0702a8a18e0702a4a14e0702a4a0ee0702a0a0ae0702a0a06e0702a0a00e0702a09fce0702a09f6e0702a09f2e0702a09ece0702a09e6e0702a49e0e0702a49dae0702a89d6e0702ac9cee0702b09c8e0702b49c0af16e2c45aeb41672e04001d0e0703709e8e07035c9f8e07034ca06e070344a12e070338a1ce07032ca26e070324a2ee07031ca36e070314a3ee07030ca44e070308a4ae070304a50e070300a56e070300a5ae070304a5ee070308a62e07030ca66e070310a6ae07031ca6ce070328a6ee070330a70e07033ca70e07034ca72e070358a72e070368a72e070378a70e219b39c668ec1993c865cf9194c0863b11100000000000000000072b81c0dd279381c0da6d35daed447d381c0d0280381c0cc283381c0c9286381c0c6288b81c0c328b381c0c028db81c0bd290381c0bb292b81c0b8295381c0b6297b81c0b429a381c0b229cb81c0af29f381c0ad2a1381c0aa2a3b81c0a82a6381c0a52a8381c0a22aa381c0a02acb81c09d2aeb81c09b2b0381c0992b2381c0982b4381c0972b5b81c0962b7381c0962b8b81c0972ba381c0972bbb81c0982bcb81c0992be381c09a2bf381c09b2c0381c09c2c1381c09e2c2381c0a02c3381c0a22c4381c0a42c5381c0a72c5b81c0a92c6381c0ac2c7381c0af2c7b81c0b32c8381c0b72c8b81c0bb2c8b81c0bf2c9381c0c42c9381c0ca2c9b81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨8,16,240,256,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27020 :=
  Segment.checked (readColumns 256 0x73381c02d26f8b45d6e0700b49e4e0700b49f0e0700b89fae0700b8a04e0700bca0ce0700c0a14e0700c4a1ae0700c8a20e0700cca26e0700d4a2ce0700d8a30e0700e0a34e0700e8a38e0700eca3ce0700f4a3ee0700fca40e070108a42e070110a44e070118a46e070124a46e070130a46e070138a46e070144a44e070150a44e070160a42e07016ca3ee07017ca3ae07018ca36e07019ca32e0701aca2ee0701bca2ae0701d0a26e0701e4a22e0701f4a1ee070208a1ae07021ca18e070230a14e070244a10e070258a0ee07026ca0ae070280a04e070294a00e0702a49fce0702b89f6e0702cc9f2f2793b1d8e0702e51ecf0783add6e0702f91e6ee773a5d2e0703111dee773b81c0cb374391c8e070350c0000000000000000156a815f26458e9316723c5aa8c16d2285be88172381c087274381c086276381c086277b81c086279b81c08627b381c08727cb81c08827e381c08927fb81c08a280b81c08b282381c08d283381c08f284381c091284b81c094285b81c0962863d9ece070264e1af67b381c09c386b81c09f286b81c0a3286381c0a7285381c0ab283381c0b027d381c0b5279b81c0ba277b81c0c1275b81c0c8273b81c0d220883f4624f318a3a062ae218bb81c0de28c381c0da28c381c0d728cb81c0d428d381c0d128d381c0ce28d381c0cb28d381c0c828db81c0c628db81c0c328d381c0c128d381c0be28d381c0bc28cb81c0ba28cb81c0b828c381c0b528c381c0b328bb81c0b128b381c0af28ab81c0ae28a381c0ac289b81c0aa288b81c0a9287b81c0a8286b81c0a8285b81c0a7284b81c0a6283b81c0a6282b81c0a5281381c0a5280381c0a527eb81c0a527db81c0a527c381c0a527b381c0a5279b81c0a5278381c0a6276b81c0a6275381c0a7273b81c0a8272381c0a92702a85b8ac16aab8594b015e2d841d2e0703709eae07035c9fae07034ca08e070340a14e070330a1ee070320a28e070310a32e0702fca3ae0702eca40e0702e4a48e0702e0a4ee0702dca54e0702dca5ae0702e0a60e0702e4a64e0702e8a68e0702eca6ce0702f4a70e070300a74e070308a76e070314a78e070320a7ae07032ca7ce070338a7ce070344a7ce070354a7ce070364a7ae070374a78e119d398672eb19b3c4664f819740064d0c1000000000000000072b81c0dd279381c0da6d350df2e070361b0d46a33d1fee070359acd168b3120ae070324a14e070318a1ee070349a4cb65b1d8ec358a381c0c128cb81c0be28f381c0bc291381c0ba293b81c0b8296381c0b6298b81c0b429b381c0b229db81c0b02a0381c0ae2a2381c0ac2a4b81c0aa2a7381c0a82a9381c0a52ab381c0a32adb81c0a12afb81c09f2b1381c09d2b3381c09c2b5381c09b2b6b81c09b2b8381c09b2b9b81c09b2bab81c09b2bc381c09c2bd381c09c2beb81c09d2bfb81c09f2c0b81c0a02c1b81c0a22c2b81c0a32c3b81c0a62c4b81c0a82c5381c0aa2c6381c0ad2c6b81c0b02c7381c0b42c7b81c0b72c8381c0bb2c8b81c0c02c9381c0c52c9381c0ca2c9b81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨0,8,224,240,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 26395 :=
  Segment.checked (readColumns 256 0x1be29174b81c029278b81c02927bb81c02a27e381c02a280381c02b282381c02c284381c02d285b81c02e287381c030288381c031289b81c03328ab81c03428b381c03628c381c03828cb81c03a28d381c03c28db81c03f28db81c04128db81c04428db81c04628db81c04928db81c04c28d381c04f28d381c05228cb81c05628c381c05928bb81c05d28b381c06128ab81c06628a381c06a289b81c06f289381c074288b81c079288381c07e287b81c083287381c088286b81c08d285b81c092284b81c097284381c09c283381c0a1282381c0a6281be9f4f178b81c0aa4803e1f0f078381c0af47f3d9ecef77b81c0b447e3b9dce0702e0df2ec76381c0bd37b3add6e07030cde4e974b81c0c9376399cce070344c00000000000001549d15ca445848b164a1c5a08416aa045b67f1701f85c8e0701f49d0e0701f09d8e0701f09dee0701ec9e6e0701f09ece0701f09f2e0701f49f8e0701f89fee0701fca02e070204a08e070208a0ce070210a12e070218a16e070220a18e07022ca1ae070234a1ee070240a1ef77bb81c093388381c097287b81c09a287b81c09e286b81c0a2285381c0a7282381c0ab27d381c0b127a381c0b7278381c0bd276381c0c5274381c0cf20086bf4620f01893a0626e218a381c0de28ab81c0db28b381c0d828b381c0d528b381c0d228bb81c0d028bb81c0cd28b381c0cb28b381c0c928b381c0c628b381c0c428ab81c0c228ab81c0c028a381c0be289b81c0bc289381c0ba288b81c0b9288381c0b7287381c0b6286b81c0b5286381c0b3284b81c0b3283b81c0b2282b81c0b2281b81c0b2280b81c0b127f381c0b127e381c0b127cb81c0b127bb81c0b127a381c0b2279381c0b2277b81c0b3276381c0b4274b81c0b4273381c0b6271b81c0b72702e45b8bb16baf859ec410000072b81c0de279b81c0d727db81c0d4281381c0d1284381c0cf287381c0cd289b81c0cc28bb81c0ca28db81c0c928fb81c0c8291381c0c7293381c0c6294b81c0c5295b81c0c5297381c0c5298381c0c6299381c0c729a381c0c829ab81c0cb29bb81c0cd29c381c0d029c381c0d329cb81c0d729cb81c0da29cb81c0de29cb88670e719b3b0668f21983e065900192430400000000000000000001e4e070369b4d437d381c0d86c351a8cf480b81c0d66b345a2cb484381c0c8286b81c0c5289b81c0c228c381c0bf28f381c0bc291b81c0ba294381c0b7296b81c0b5299381c0b329bb81c0b129e381c0af2a0b81c0ad2a2b81c0ab2a5381c0a92a7b81c0a72a9b81c0a52ac381c0a32ae381c0a12b0381c0a02b2381c09e2b4381c09c2b6381c09b2b7b81c09b2b9381c09a2bab81c09a2bc381c09a2bdb81c09b2bf381c09b2c0381c09c2c1381c09d2c2b81c09e2c3b81c0a02c4b81c0a12c5b81c0a32c6b81c0a52c7381c0a72c8381c0aa2c8b81c0ac2c9381c0b02ca381c0b32cab81c0b62cab81c0ba2cb381c0bf2cbb81c0c42cbb81c0ca2cbb81c0d02cbb81c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨0,8,240,256,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 26436 :=
  Segment.checked (readColumns 256 0x1be28174b81c028278b81c02927bb81c02927e381c02a280b81c02b282b81c02b284b81c02c286381c02d287b81c02f289381c03028a381c03228b381c03328c381c03528d381c03728db81c03928eb81c03b28eb81c03d28f381c04028fb81c04228fb81c04528fb81c04828fb81c04a28fb81c04d28f381c05028f381c05428eb81c05728db81c05b28d381c05f28c381c06328bb81c06828b381c06c28a381c071289b81c076288b81c07b288381c080287b81c085287381c08a286381c08f285381c094284b81c099283b81c09e282c0a0500803edf6f279381c0a2681381c0a72803e1f0f078381c0ac47f3d9ecef77b81c0b147dbd1e8ed76b81c0b647c3b1d8e0702f0deaea75381c0c2378ba1d0e070320dd6e572b81c0d13000000000000000005ca505848e1652285a08716b2145b6831702085c8e0702049d0e0702009d8e0702009dee0702009e4e0702049ece0702089f2e07020c9f6e0702109fce070214a02e07021ca06e070220a0ae07022ca0ce070234a10e07023ca10e070248a12e070254a12e070260a10e070270a0ce07027ca06e07028c9fee0702a09f4e0702b49ece0702c89e6e0702dc9dee0702f89d8e0703149d0e07033c80020cf8185bb061ce6187b84622e070374a24e070368a24e07035ca26e070354a26e070348a28e07033ca28e070334a28e070328a28e070320a28e070318a26e07030ca26e070304a26e0702fca24e0702f4a22e0702eca22e0702e4a20e0702dca1ee0702d4a1ce0702d0a1ae0702c8a16e0702c4a12e0702c4a0ee0702c0a0ae0702bca06e0702bca02e0702bc9fce0702b89f8e0702b89f4e0702b89eee0702b89eae0702b89e4e0702b89e0e0702bc9dae0702bc9d4e0702c09d0e0702c49cae0702c89c0b316f2d05b2b7169ae840001cae0703749e6e07035c9f8e070350a06e070344a12e070338a1ee07032ca28e070324a32e070318a3ae070310a42e070308a48e070300a50e0702fca56e0702f8a5ce0702f8a60e0702f8a66e0702fca6ae070300a6ee070304a72e070310a74e07031ca76e070324a78e070330a7ae07033ca7ce070348a7ce070358a7ce070364a7ce070374a7ae219e398674ec19bbc8668f81984006530a100000000000000000078b81c0da6d350df2e07035daece380381c0d66b345a2cb483381c0d46a3399cc7486381c0d369b3198c5488b81c0d168b2994c66330962ce070341a0c86431188bf58db81c0bd290381c0ba292b81c0b8295381c0b6297b81c0b429a381c0b329cb81c0b129f381c0af2a1b81c0ae2a4381c0ac2a6b81c0ab2a8b81c0a92ab381c0a72ad381c0a52afb81c0a42b1b81c0a22b3381c0a12b5381c09f2b7381c09f2b8b81c09e2ba381c09e2bbb81c09e2bd381c09e2be381c09e2bfb81c09f2c0b81c09f2c2381c0a02c3381c0a22c4381c0a32c5381c0a52c6381c0a62c7381c0a82c7b81c0ab2c8b81c0ad2c9381c0b02c9b81c0b32ca381c0b72cab81c0bb2cb381c0bf2cbb81c0c42cbb81c0c92cc381c0d02cc381c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨8,16,224,240,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 26431 :=
  Segment.checked (readColumns 256 0x73381c02826f8a05d6e0700a49e4e0700a49f0e0700a89f8e0700a8a02e0700aca0ae0700b0a10e0700b4a18e0700b8a1ce0700c0a22e0700c4a26e0700cca2ae0700d0a2ee0700d8a30e0700e0a32e0700e8a34e0700f0a36e0700f8a38e070104a38e07010ca38e070118a38e070124a36e070130a36e07013ca34e070148a34e070154a32e070164a30e070174a2ce070184a2ae070194a28e0701a8a26e0701b8a24e0701cca22e0701e0a20e0701f4a1ee070208a1ce07021ca18e070234a16e070248a12e07025ca0ee070270a0d0180bf1f8f379b81c0a05823fdfefb7dbc9e4e070295604f97cbc5e2e0702a9200f87c3c1e0e0702bd1fcf67b3bddee0702d11f6ed76b81c0b937cbb1d8e0702f8deaea75381c0c4378ba1d0e070328dd4e572b81c0d430000000000000005727457892162230598891692185ae8316ea085c080172b81c07f274b81c07f276b81c07e278b81c07e27a381c07f27bb81c08027d381c08127eb81c082280381c083281381c084282b81c086283b81c088284b81c08a285b81c08d286381c08f286b81c0922873ddeee070254e1ef77bb81c098387381c09c287381c0a0286381c0a4284b81c0a8281b81c0ad27cb81c0b2279b81c0b8277b81c0bf275b81c0c7273b81c0d120086be4620ed188b98626e118a381c0dd28a381c0da28ab81c0d728ab81c0d428ab81c0d128b381c0cf28b381c0cc28b381c0ca28ab81c0c728ab81c0c528ab81c0c328a381c0c128a381c0bf289b81c0bd289381c0bb288b81c0b9288381c0b7287b81c0b6287381c0b4286381c0b3285b81c0b2284b81c0b1283b81c0b1282b81c0b0281381c0b0280381c0b027f381c0b027db81c0b027cb81c0b027b381c0b027a381c0b0278b81c0b1277381c0b1276381c0b2274b81c0b3273381c0b4271b81c0b526fadc5b6b916b2f059cc310000074b81c0db27ab81c0d627eb81c0d3282381c0d1285381c0cf288381c0cd28a381c0cb28cb81c0c928eb81c0c8290b81c0c6292381c0c5294381c0c5295b81c0c4296b81c0c4298381c0c4299381c0c429a381c0c529b381c0c629c381c0c929cb81c0cb29d381c0ce29db81c0d129e381c0d429e381c0d829e381c0db29e380676e319d3a0670ee19b3d0664fa196c0c64b0f100000000000000000072b81c0dd279b81c0da6d34cdf6e07035daece381381c0d56ab41a0ca484381c0d46a3399cc7487381c0d26932d96c864311626e070345a2c964b158ac158c381c0bf28eb81c0bc291b81c0b9294381c0b7296381c0b5298b81c0b329b381c0b129db81c0af2a0381c0ad2a2b81c0ab2a5381c0a92a7b81c0a72a9b81c0a52ac381c0a32ae381c0a22b0381c0a02b2381c09e2b4381c09d2b6381c09b2b7b81c09b2b9381c09b2bab81c09b2bc381c09b2bdb81c09b2beb81c09c2c0381c09c2c1381c09d2c2b81c09e2c3b81c0a02c4b81c0a12c5b81c0a32c6b81c0a52c7381c0a82c8381c0aa2c8b81c0ad2c9381c0b02ca381c0b32cab81c0b72cab81c0bb2cb381c0bf2cbb81c0c52cbb81c0ca2cbb81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨8,16,240,256,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 26464 :=
  Segment.checked (readColumns 256 0x73381c02826f8a05d6e0700a09e4e0700a49f0e0700a49fae0700a8a02e0700a8a0ce0700aca12e0700b0a1ae0700b4a20e0700bca24e0700c0a2ae0700c8a2ee0700cca32e0700d4a34e0700dca38e0700e4a3ae0700eca3ce0700f4a3ee070100a3ee070108a3ee070114a40e07011ca3ee070128a3ee070134a3ee070140a3ce070150a3ae07015ca38e07016ca34e07017ca32e07018ca2ee07019ca2ce0701b0a28e0701c0a26e0701d4a22e0701e8a20e0701fca1ee070210a1ae070224a18e070238a14e07024ca10e070260a0ce070274a08e070288a04e07029ca00f87c3c1e0e0702b11faf57abb9dce0702c51f6f47a3b5dae0702dd1f0ec76381c0bc37a3a9d4e070308de0e874381c0ca374b91c8e07034cc0000000000000000152a415da5858a901662305a48916c21c5ba851702105cce07020c9d2e07020c9dae07020c9e0e0702109e8e0702109eee0702149f2e0702189f8e07021c9fee070224a02e07022ca06e070234a0ae07023ca0ce070244a0ee070250a0ee07025ca0ee070268a0ee070274a0ae070284a04e0702949fce0702a49f2e0702b89eae0702cc9e4e0702e49dce0703009d6e07031c9cee07034880020cf41853a861ae4187380620e070370a20e070364a22e070358a24e070350a24e070344a24e070338a26e070330a26e070324a26e07031ca24e070314a24e070308a24e070300a22e0702f8a22e0702f0a20e0702e8a20e0702e0a1ee0702d8a1ce0702d0a1ae0702cca18e0702c4a14e0702c0a10e0702bca0ce0702bca08e0702b8a04e0702b8a00e0702b49fce0702b49f6e0702b49f2e0702b49eee0702b49e8e0702b49e4e0702b49dee0702b49d8e0702b89d4e0702b89cee0702bc9c8e0702c09c0b116eacc5b0b5168ae440001d2e07036c9eae0703589fce07034ca0ae070340a16e070334a22e070328a2ce070320a34e070314a3ee07030ca44e070304a4ce0702fca54e0702f4a5ae0702f4a60e0702f0a64e0702f4a6ae0702f4a6ee0702f8a72e070300a76e070308a78e070314a7ce07031ca7ee070328a80e070334a82e070340a82e07034ca82e07035ca82e07036ca80e019fb8c67ce819e3b4672f319b3e86630219543440000000000000001cae0703749e6e070369b4d337d381c0d76bb38e02e070355aaca383381c0d46a3399cc7486381c0d26932d96c4488b81c0c228b381c0bf28db81c0bd290381c0ba292b81c0b8295381c0b6297381c0b4299b81c0b229c381c0b129eb81c0af2a1381c0ae2a3b81c0ac2a6381c0ab2a8b81c0a92ab381c0a72ad381c0a62af381c0a42b1381c0a22b3381c0a12b5381c0a02b7381c09f2b8b81c09f2ba381c09e2bbb81c09e2bd381c09e2be381c09f2bfb81c09f2c0b81c0a02c2381c0a12c3381c0a22c4381c0a32c5381c0a52c6381c0a72c6b81c0a92c7b81c0ab2c8381c0ae2c9381c0b12c9b81c0b42ca381c0b72cab81c0bb2cb381c0c02cbb81c0c52cbb81c0ca2cc381c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨0,16,0,256,81920,98304⟩ := (cutB 128 (cutB 64 (cutF 90112 b0_ok b1_ok) (cutF 90112 (cutB 96 b2_ok b3_ok) (cutB 96 b4_ok b5_ok))) (cutB 192 (cutB 160 (cutF 90112 b6_ok (cutA 8 b7_ok b8_ok)) (cutF 90112 (cutA 8 b9_ok b10_ok) (cutA 8 b11_ok b12_ok))) (cutB 224 (cutF 90112 (cutA 8 b13_ok b14_ok) (cutA 8 (cutF 94208 b15_ok b16_ok) (cutF 94208 b17_ok b18_ok))) (cutF 90112 (cutA 8 (cutB 240 b19_ok b20_ok) (cutB 240 b21_ok b22_ok)) (cutA 8 (cutB 240 b23_ok b24_ok) (cutB 240 b25_ok b26_ok))))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
