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
def b0 : Box := ⟨0,16,256,288,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 27298 :=
  Segment.checked (readColumns 256 0x6f9345be4d175b81c04d279381c04d27c381c04d27eb81c04e281381c04e283381c04f285381c050287381c051288b81c05228ab81c05428c381c05528d381c05728eb81c058290381c05a291381c05c292381c05e293381c060294381c062295381c064296381c067297381c069298381c06b298b81c06e299b81c07129ab81c07429b381c07729b381c07b29bb81c07f29c381c08229c381c08629cb81c08a29cb81c08f29d381c09329d381c09729db81c09b29db81c09f29e381c0a429e43a1ce0702a0e790e87381c0ac39e43a1ce0702c0e770d86b81c0b439d482411389c32190680b81c0b969c429f2e0702f4e6d0c7a381c0c1399c3de0e070318e612190c4dd8e07032925b1875381c0cf395469cee07034ce511972381c0d9393c5864d12191c4463715100000000000000000000063afc5b0b41702c05cee0702b89d8e0702b09e2e0702ac9eae0702ac9f2e0702ac9fae0702aca02e0702aca0ae0702b0a10e0702b4a16e0702b8a1ce0702bca22e0702c4a28e0702c8a2efb7db81c0b438cbf1f8e0702d8e38fe7f381c0b938f3fdfee0702ece410080381c0be39140602e070308e490281381c0c6392c0a04f178b81c0ca49340e06f178b81c0cf494462310984badcce0703556530b85bb8a56f11963b465ae070378a5ce070360a5ee07034ca60e07033ca60e07032ca62e070320a64e070310a64e070304a66e0702f4a66e0702e8a66e0702dca66e0702cca66e0702c0a66e0702b4a66e0702a8a66e07029ca66e070290a64e070288a64e07027ca62e070270a62e070268a60e07025ca5ee070254a5ce07024ca58e070244a54e07023ca52e070238a4ee070230a4ae07022ca46e070228a40e070224a3ae070220a36e070220a30e07021ca2ae07021ca24e070218a1ee070218a18e070218a10e070214a0ae070214a02e0702149fce0702149f4e0702149ece0702189e4e0702189dae0702189d0e0702189c087169a1c5a4ad56a209cce070375ac89377b81c0d66b32d96b55aa7d3e944a225dece07032d96b55aa291f6e07032d96b65b22d200e0702d96c8c382381c0b75ba38e10e0702e1708f386381c0b95ca44e1ee0702e97493389381c09528ab81c09728c381c09928d381c09c28e381c09e28f381c0a0290381c0a3291381c0a5292381c0a8292b81c0ab293381c0ae294381c0b1294b81c0b4295381c0b7295381c0ba295b81c0be296381c0c2295b81c0c6295381c0ca294b81c0ce293b81c0d2292b81c0d7291381c0dc28eb8862eec184bfc40000000000000001c4e0173b81c0db275381c0d8276b81c0d7278381c0d5279b81c0d327b381c0d227d381c0d027f381c0ce280b81c0cc282b81c0c9284b81c0c5286b81c0c1288b81c0bc28b381c0b528d381c0ac28fb81c0a3291b81c09e294381c09b296b81c099298b81c09829b381c09729d381c09629f381c0952a1381c0952a3381c0962a5381c0972a6381c0982a7b81c0992a9381c09b2aa381c09c2abb81c09d2acb81c09f2ae381c0a02af381c0a22b0381c0a42b1381c0a62b2381c0a82b3381c0aa2b3b81c0ad2b4b81c0b02b5b81c0b22b6381c0b62b6b81c0b92b7381c0bd2b7b81c0c12b8381c0c52b8b81c0cb2b9381c0d12b9b81c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨0,8,256,288,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27622 :=
  Segment.checked (readColumns 256 0x1c044174b81c044278b81c04427bb81c04427eb81c045281381c045283381c046285381c047287381c048288b81c04928ab81c04a28c381c04c28d381c04d28eb81c04f290381c050291381c052292381c054293381c056294381c058295381c05a296381c05d296b81c05f297b81c062298381c064299381c067299b81c06a29a381c06d29ab81c07129b381c07529b381c07829b381c07c29bb81c08029bb81c08529bb81c08929bb81c08d29c381c09229c43218e070258e73229143218e07026d273229143218e07027d271229145e2f0c86381c0a359bc6610e0702a0e6b1c81381c0ac398c81fae0702c4df4e0702d49ece0702e89e6e0702f89e2e0703089dce07031c9d8e0703309d2e0703449cce07035c80000000000000000000000192af16aaa05baa4171b81c0a1274381c0a0276381c0a0278381c09f27a381c09f27c381c0a027db81c0a027fb81c0a1281381c0a2282b81c0a3284381c0a4285b81c0a6286b81c0a82883e1f0e0702a8e24f97cb81c0ac38a3e9f4e0702b8e2cfb7db81c0b138c3f1f8e0702d0e34fd7eb81c0b738dbf5fae0702e8e38fe7f381c0be38ebf9fcef77b81c0c248f3fdfeef77b81c0c748fc1e0eef77381c0cd490c2a14f373381c0d4491bd064aef19338864ee070370a50e07035ca52e07034ca54e07033ca56e070330a58e070320a5ae070314a5ae070308a5ce0702fca5ce0702eca5ce0702e0a5ce0702d4a5ce0702cca5ce0702c0a5ce0702b4a5ce0702a8a5ce0702a0a5ae070294a5ae07028ca58e070280a56e070278a54e070270a52e070264a50e07025ca4ce070258a4ae070250a46e07024ca42e070244a3ee070240a3ae07023ca34e070238a30e070238a2ae070234a26e070234a20e070230a1ae070230a14e070230a0ee07022ca08e07022ca02e07022c9fce0702309f4e0702309eee0702309e6e0702309dee0702349d6e0702349cce0702389be8e16923c5c6e0703799e90377b81c0d769ac9649147b381c0cd66ae572a6532495fae0703359aba5d24d204e0702e97494383b81c0ba5d250e16e0702ed7695387b81c0bb5da58e24e0702f1789838b381c0bd5ea64e32e0702f97c9b38db81c09d28f381c09f290b81c0a2291b81c0a4292b81c0a6293b81c0a8294b81c0ab295b81c0ae296381c0b0296b81c0b3297b81c0b6298381c0b9298381c0bd298b81c0c0299381c0c4299381c0c7298b81c0cb298381c0cf297b81c0d3296b81c0d8295381c0dc293b88646e918f3cc623031000000000000000074b81c0da276b81c0d7278b81c0d427a381c0d227c381c0d027db81c0ce27fb81c0cd281b81c0cb283381c0c9285381c0c7287b81c0c5289b81c0c228bb81c0bf28e381c0bc290381c0b8292b81c0b4295381c0af297b81c0a9299b81c0a429c381c09f29eb81c09c2a0b81c09a2a2b81c0982a5381c0972a7381c0962a8b81c0972aa381c0982abb81c0982ad381c0992aeb81c09a2afb81c09b2b1381c09d2b2381c09e2b3381c09f2b4381c0a12b5381c0a32b6381c0a52b7381c0a72b8381c0a92b9381c0ac2b9b81c0af2bab81c0b12bb381c0b52bbb81c0b82bc381c0bc2bcb81c0c02bd381c0c52bd381c0ca2bdb81c0d02bdb81c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨8,16,256,288,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27655 :=
  Segment.checked (readColumns 256 0x72b81c04526f9145d6e0701109e4e0701149f0e0701149fae070114a04e070114a0ee070118a16e07011ca1ee070120a24e070124a2ae070128a30e070130a36e070134a3ce07013ca40e070140a44e070148a4ae070150a4ee070158a52e070160a56e070168a58e070174a5ce07017ca5ee070188a62e070190a66e07019ca68e0701a8a6ae0701b4a6ce0701c4a6ce0701d0a6ee0701e0a6ee0701f0a70e070200a70e070210a72e070224a72e070234a74e070244a750d86b81c09639dc92490d86b81c09a49dc92490d86b81c09f49d48e47188c4361ae07028d6731685381c0a839bc6606e0702b0e691c7f381c0b0398ca653217d381c0b547b381c0b9279b81c0be278381c0c3277381c0c7275b81c0cc274b81c0d2272b81c0d9294c6464f16191c5c400000000000000000000196b016b2a45bca6172381c0a5274381c0a3276b81c0a3278b81c0a227ab81c0a227c381c0a327e381c0a327fb81c0a4281b81c0a5283381c0a6284381c0a8285b81c0aa2873ddeee0702ace20f87c381c0ad3893e5f2e0702c0e28fa7d381c0b238b3edf6e0702d4e2efb7db81c0b838cbf1f8e0702f0e34fd7eb81c0bf38dbf5faee77381c0c448e452290d86bf9fcef77b81c0c968ec1a0cf075b81c0ce48fc2612f472b81c0d64913d0646ed19238064ce07036ca4ee070358a50e070348a52e07033ca54e07032ca54e070320a56e070310a58e070304a58e0702f8a5ae0702eca5ae0702e0a5ae0702d4a5ae0702c8a5ae0702bca5ae0702b4a5ae0702a8a5ae07029ca58e070294a56e070288a56e070280a54e070274a52e07026ca50e070264a4ee07025ca4ae070254a48e070250a44e070248a40e070244a3ce070240a38e07023ca34e070238a2ee070234a2ae070230a24e070230a1ee07022ca18e07022ca12e07022ca0ce07022ca06e07022ca00e07022c9fae07022c9f2e07022c9ece07022c9e4e07022c9dce0702309d4e0702309cae0702309b88d1682345cce0703759eaf57a391e2e070359acd469b45a2cc662e1708f77c381c0cc662e170a4522415fce0703359ab95ca954a9b4da45a06e0702e57292384381c0ba5d24ce18e0702e97494388381c0bb5da54e28e0702ed769638bb81c0bc5e260e34e0702f57a9a38eb81c09c290381c09e291381c0a0292b81c0a2293b81c0a4294b81c0a7295b81c0a9296b81c0ac297381c0af297b81c0b1298b81c0b4299381c0b7299b81c0bb29a381c0be29a381c0c129a381c0c529a381c0c9299b81c0cd299381c0d1298381c0d5297381c0d9296381c0de294b9064aeb18fbd461d0a10000000000000071b81c0de274b81c0d9276b81c0d6278381c0d427a381c0d227bb81c0d027db81c0ce27f381c0cd281381c0cb283381c0c9284b81c0c8286b81c0c6289381c0c328b381c0c028db81c0bd28fb81c0ba292381c0b5294b81c0b1297381c0ac299b81c0a729bb81c0a229e381c09f2a0b81c09c2a2b81c09a2a4b81c0982a6b81c0982a8b81c0982aa381c0992abb81c09a2acb81c09a2ae381c09b2afb81c09c2b0b81c09d2b2381c09f2b3381c0a02b4381c0a22b5381c0a42b6381c0a62b7381c0a82b8381c0aa2b8b81c0ac2b9b81c0af2ba381c0b22bab81c0b52bbb81c0b92bc381c0bd2bcb81c0c12bcb81c0c62bd381c0cb2bdb81c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨0,16,288,320,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27933 :=
  Segment.checked (readColumns 256 0x6f9405be4f175381c04f278b81c04f27bb81c04f27e381c04f280b81c050283381c050285381c051287381c051289381c05228ab81c05328cb81c05428e381c055290381c057291381c058292b81c05a293b81c05c295381c05e296381c060297381c062298381c064299381c06629a381c06829b381c06b29c381c06d29d381c07029db81c07329e381c07729eb81c07a29f381c07e29fb81c0812a0381c0852a0b81c0892a1381c08d2a1b81c0912a2381c0952a2b81c0992a3381c09d2a3b81c0a22a445228e070298e91148a381c0aa3a445228e0702bce91148a381c0b33a445228fa7d381c0b74a3c4e2706833e5f2e0702f168d2291442210783c0a0500803f9f0e07030628b3399c8a450078b81c0c65a248e470276381c0cb4a1c8e470474381c0d14a1415cae070360e83031a040067efc19ebdc676f119cbac66ee719ab90666e219838465ce1195b84650e219238c642e518e3a062eec188bc860afe1000000000000006eb145c6e0703049d0e0702f89d8e0702f49dee0702f09e4e0702f09eae0702f09eee0702f09f4e0702f49faee77381c0bf380bc1e0e070300e08f279381c0c2383bcde6e070310e14f57ab81c0c73863d9ece070328e1ef77bbc5e2ee773add6e070335a20f274b81c0d13893d1c8e07035ce2b0582bd8a32f718e3c863ae618fb81c0dc290b81c0d7291b81c0d3292381c0d0293381c0cc293b81c0c9294381c0c5294b81c0c2295381c0bf295b81c0bb296381c0b8296381c0b5296b81c0b2296b81c0af296b81c0ac296b81c0a9296b81c0a6296b81c0a3296b81c0a0296381c09e296381c09b295b81c098295381c096294b81c094294381c092293381c090292381c08f291b81c08d290b81c08c28fb81c08a28eb81c08928d381c08828c381c08728b381c086289b81c085288381c084286b81c083285381c082283b81c082281b81c082280381c08127e381c08127c381c08127a381c081277b81c081275381c081271381c08126a2045a8ab55a049cce070375ae82378381c0d56ab2592b158a095eee07032592b25920d1fae0702c96483381381c0b259210e0ee0702cd6685385b81c0b45a21ce1ee0702d16888389b81c08a28b381c08c28cb81c08e28e381c08f28fb81c091291381c093292381c095293381c098294b81c09a295b81c09c296b81c09e297381c0a1298381c0a3299381c0a6299b81c0a929a381c0ab29ab81c0af29b381c0b229bb81c0b629bb81c0b929bb81c0bd29b381c0c029b381c0c429ab81c0c7299b81c0cb299381c0cf298381c0d2297381c0d7295b81c0db294380646e818dbcc4000000000001cae07036c9cee0703649d2e07035c9d4e0703549d8e673381c0d4377381c0d3278381c0d2279381c0d127ab81c0d027bb81c0cf27db81c0ce27f381c0cd281381c0cb283381c0c9285b81c0c7288381c0c428ab81c0c028d381c0bc290381c0b8292b81c0b3295b81c0af298381c0ab29ab81c0a729d381c0a529fb81c0a42a1381c0a42a2b81c0a42a4381c0a42a5b81c0a52a7381c0a52a8b81c0a62a9b81c0a72ab381c0a82ac381c0a92adb81c0aa2aeb81c0ac2afb81c0ad2b0b81c0af2b1b81c0b12b2b81c0b32b3381c0b62b4381c0b92b4b81c0bc2b5b81c0bf2b6381c0c32b6b81c0c72b7381c0cc2b7b81c0d22b8381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨0,16,288,320,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26659 :=
  Segment.checked (readColumns 256 0x6f9205be47175381c047278b81c04727bb81c04727e381c047280b81c048282b81c048284b81c049286b81c04a288b81c04b28ab81c04c28c381c04d28e381c04e28f381c04f290b81c051291b81c053293381c055294381c057295381c059296381c05b297381c05d298381c05f298b81c062299b81c06529ab81c06729b381c06a29c381c06e29cb81c07129d381c07529d381c07829db81c07c29e381c08029eb81c08429f381c08929fb81c08d2a0b81c0912a1381c0952a1c4622e070268e891289381c09e3a2c4a24e07028ce8b1289381c0a73a244a24f97cb81c0ac4a24a2511a8d44e270f87c3206e0702c1e870f7e381c0b53a14d66b2994c45eee0702e96832a95451e6e0702fd2811777b81c0c43a045dd8e070324e7f1674b81c0cf39fc51cce07035ce7f1019f42c67b0719dc0c674ff19c3ec66cf719a3cc664f11983c065aef195bbc650f0192bc4644f318f3d4632f9189bf8400000000000001a8bf16eae85c4e0702e09cce0702d89d2e0702d89d8e0702d89dce0702d89dee0702dc9e0e0702e09e2e0702e49e4e0702ec9e4e0702f49e2e0702fc9e0e0703049dce0703109d8e0703209d4e0703309cee0703409c8e070358800210fc1873a8624e018ab81c0da28bb81c0d628cb81c0d228db81c0cf28eb81c0cb28f381c0c8290381c0c5290b81c0c2291381c0be291b81c0bb291b81c0b8292381c0b5292381c0b2292b81c0af292b81c0ad292b81c0aa292b81c0a7292b81c0a4292381c0a2292381c09f291b81c09d291381c09b290b81c09928fb81c09728f381c09628e381c09428d381c09328c381c09228bb81c09028a381c08f289381c08e288381c08d287381c08c285b81c08b284381c08b282b81c08b281381c08a27fb81c08a27db81c08a27bb81c08a27a381c08a277b81c08a275b81c08a272b81c08a26d22859c8a166a285cce070375a2ae5722d1e2e070359acd168b2d96b65b285428b77cb81c0cb65ad96c8c47fb81c0cb65ad96c8c482381c0b75ba34e12e0702dd6e8e387381c0b85c23ce24e0702e1709038b381c0b95ca44e32e0702e9749338e381c095290381c097291381c099292b81c09a294381c09c295381c09e296b81c0a0297b81c0a3298b81c0a5299381c0a829a381c0aa29b381c0ad29bb81c0af29c381c0b229d381c0b529db81c0b929db81c0bc29db81c0c029db81c0c329d381c0c629d381c0ca29cb81c0ce29bb81c0d229b381c0d629a381c0da298b81c0de297390654eb1923d46330410000000000071381c0de273b81c0d9275395cae07035cdd8e673381c0d437739dcee07034cde0e874381c0d1379b81c0cf27ab81c0ce27bb81c0cc27d381c0cb27e381c0ca27fb81c0c9281381c0c8283381c0c7285381c0c7287381c0c6289b81c0c428c381c0c228f381c0c0292381c0be295381c0bb298381c0b829b381c0b529db81c0b22a0b81c0af2a2b81c0ad2a4b81c0ac2a6b81c0ab2a8381c0aa2a9b81c0aa2ab381c0aa2ac381c0aa2adb81c0aa2af381c0ab2b0381c0ab2b1b81c0ac2b2b81c0ad2b3b81c0af2b4b81c0b02b5b81c0b22b6b81c0b42b7381c0b72b8381c0b92b8b81c0bc2b9b81c0bf2ba381c0c32bab81c0c72bb381c0cc2bbb81c0d22bc381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨0,8,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26446 :=
  Segment.checked (readColumns 256 0x700f45d2e0700f49e2e0700f49eee0700f49fae0700f4a04e0700f8a0ce0700fca14e0700fca1ce070100a22e070108a28e07010ca2ee070110a34e070118a38e07011ca3ce070124a40e07012ca44e070134a48e07013ca4ce070144a4ee070150a52e070158a54e070160a56e07016ca58e070178a5ae070184a5ce070190a5ee07019ca5ce0701aca5ce0701bca5ae0701cca56e0701dca52e0701eca4ce070200a44e070210a38e070224a2ee070238a24e070248a1ae07025ca12e070270a0ae070280a04e0702949fee0702a49f8e0702b89f4e0702c89f0e0702dc9eae0702ec9e6e0703009e2e0703149dce0703289d6e07033c9cee07035880000000000000000000000192a71692845b29d17026c5c8e0702689d0e0702689d8e0702689e0e0702689e8e0702689eee07026c9f4e0702709fae070274a00e070278a04e070280a08e070288a0ce070290a10f47a381c0a63853d5eae0702a0e16f57ab81c0ab3863d9ece0702b8e1af67b381c0b1386bd9ece0702d0e1af67b381c0b83863d9ece0702f0e14f57ab81c0c0377b81c0c5275381c0cc286c21cce07034ce2aff18c3dc634ed18e38863ae070370a3ce070360a40e070354a42e070344a44e070338a46e07032ca46e070320a48e070310a4ae070308a4ae0702fca4ae0702f0a4ce0702e4a4ce0702d8a4ce0702d0a4ce0702c4a4ae0702b8a4ae0702b0a48e0702a8a48e07029ca46e070294a46e07028ca44e070284a42e07027ca3ee070274a3ce070270a38e070268a34e070264a30e070260a2ce07025ca28e070258a22e070258a1ee070254a18e070254a14e070250a0ee070250a08e070250a02e0702509fee0702509f6e0702509f0e0702549eae0702549e4e0702549dce0702589d4e0702589cce07025c9c09716ba6059899171b81c0de64268de0e0703618e9c37c381c0d166ad56a9d47f381c0d0682fd7eaf57a79608e070301809f384b81c0c06027ce1ae070301809f388b81c0c060280e2ae07030180a038cb81c0c160a84e38e07030984a338fb81c0c261290e44e070298a48e0702a0a4ee0702a8a52e0702b0a56e0702bca5ae0702c4a5ee0702d0a60e0702d8a64e0702e4a66e0702f0a68e0702fca6ae070308a6ce070318a6ce070324a6ce070334a6ae070344a6ae070350a66e070364a62e070374a5ee21963a0650f01913e462b0a1000000000000000075381c0dc6e369b4d8477b81c0d5279b81c0d227bb81c0d027db81c0cd27f381c0cb281381c0c9283381c0c8285381c0c6287381c0c4289381c0c328b381c0c128db81c0c028fb81c0be292381c0bb294b81c0b9297381c0b6299b81c0b329c381c0b029eb81c0ad2a1381c0aa2a3b81c0a62a5b81c0a32a8381c0a12aa381c09f2ac381c09e2adb81c09e2af381c09e2b0b81c09e2b1b81c09e2b3381c09f2b4b81c0a02b5b81c0a12b7381c0a22b8381c0a32b9381c0a52ba381c0a62bb381c0a82bc381c0aa2bcb81c0ad2bdb81c0af2be381c0b22beb81c0b52bfb81c0b92c0381c0bc2c0b81c0c02c0b81c0c52c1381c0ca2c1b81c0d02c1b81c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨8,16,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26417 :=
  Segment.checked (readColumns 256 0x1cae0700f49be3d175b81c03d279381c03d27c381c03d27eb81c03d281381c03e283b81c03e285381c03f287381c040288b81c04228a381c04328bb81c04428d381c04628eb81c04728fb81c049290b81c04b291b81c04d292b81c04f293381c051294381c053294b81c056295b81c058296381c05b296b81c05e297381c061297b81c064297b81c067297b81c06b297b81c06f297381c073296b81c077295b81c07b294381c07f292381c08428fb81c08928c381c08d289b81c092287381c096285381c09b283381c0a0281381c0a427fb81c0a927e381c0ae27d381c0b227bb81c0b727ab81c0bb279b81c0c0278381c0c5276b81c0ca275381c0d0273381c0d7200000000000000000000000065aa05a8a216da805c09f172b81c09e274b81c09d276b81c09d278b81c09d27a381c09e27c381c09e27db81c09f27f381c0a0280381c0a2281381c0a4282381c0a52833cde6e0702a0e10f47a381c0aa384bd1e8e0702b0e14f57ab81c0af3853d5eae0702c8e16f57ab81c0b63853d5eae0702e4e12f47a381c0bd383be1e8e070308ddce07031c9d2e0703349cae070354a26fd18b3d8630ea18d380636e07036ca3ae070360a3ce070350a3ee070344a40e070334a42e070328a44e07031ca46e070310a46e070304a48e0702f8a48e0702eca48e0702e0a48e0702d8a48e0702cca48e0702c0a48e0702b8a48e0702aca46e0702a4a46e07029ca44e070290a42e070288a42e070280a3ee070278a3ce070274a38e07026ca36e070268a32e070260a2ee07025ca2ae070258a26e070254a22e070254a1ce070250a18e070250a12e070250a0ce07024ca08e07024ca02e07024c9fce07024c9f6e07024c9f0e0702509e8e0702509e2e0702509dae0702549d2e0702549cae0702589c096169a5c59698173b81c0dd63264de4e07035d8eb158a691f2e07033d9ecd66b2d96c763af97cad56a72200e07033d9ebe5f2b55a9c582b81c0bf5fa74e14e0702fd7e9d387b81c0bf5fa74e26e0702fd7e9e38bb81c0c06027ce34e07030180a038eb81c0c160a84e40e07030984a3391b81c0a5293381c0a7294b81c0a9295b81c0ab296b81c0ad297b81c0af298b81c0b2299b81c0b429a381c0b729ab81c0ba29b381c0bd29bb81c0c029c381c0c329cb81c0c729cb81c0ca29c381c0ce29c381c0d229bb81c0d629ab81c0da299b81c0de298b9065cea194bc8646fc100000000000000071b81c0de275b81c0d8278381c0d4279b81c0d227bb81c0cf27d381c0cd27f381c0cb281381c0c9282b81c0c7284b81c0c6286b81c0c4288b81c0c328ab81c0c128cb81c0c028f381c0be291b81c0bc294381c0b9296b81c0b7299381c0b429bb81c0b129e381c0ae2a0b81c0ab2a3381c0a82a5b81c0a52a7b81c0a22a9b81c0a02abb81c0a02ad381c09f2aeb81c09f2b0381c09f2b1b81c09f2b3381c0a02b4381c0a12b5b81c0a22b6b81c0a32b7b81c0a42b9381c0a52ba381c0a72bab81c0a92bbb81c0ab2bcb81c0ad2bd381c0b02be381c0b32beb81c0b62bf381c0b92bfb81c0bd2c0381c0c12c0b81c0c62c1381c0cb2c1381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨0,8,288,320,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 27398 :=
  Segment.checked (readColumns 256 0x700fc5d2e0700f89e0e0700f89ece0700f89f8e0700fca02e0700fca0ae0700fca12e070100a1ae070104a22e070104a2ae070108a30e07010ca36e070114a3ce070118a42e070120a46e070124a4ce07012ca50e070134a54e07013ca56e070144a5ae070150a5ee070158a60e070164a64e07016ca66e070178a6ae070184a6ce070190a6ee07019ca6ee0701aca70e0701bca70e0701cca72e0701dca74e0701eca74e0701fca76e07020ca7b0e87381c08839f49a4d0f87b81c08c4a04a2511088381c0914a04a2511088381c0954a04a2511c8e46633168b44220e070269e811e86381c09f39fcde6f2f97c820ee07028d67d309848e04e0702a127b267f381c0ad39e4a5f4e0702c8e792a7bb81c0b739e4a1e8e0702f0e7b2678b81c0c139f489dce07031ce7f1e75b81c0cd3a0461cee070354e81121a043467d0919ec146790019dbf4672fa19c3dc66cf619a3d4664f41983d065cf41963d4652f61933dc646f918fbec636fe18ac0c40000000019cb016b2b45baab1702a45cae0702a49d2e0702a49d6e0702a49dae0702a89dee0702ac9e0e0702b09e2e0702b89e4e0702bc9e6e0702c49e6e0702d09e4e0702d89e4e0702e49e0e0702f09dee0703009dae0703109d6e0703209d0e0703389cce070350800204f2184b9061ae0188381c0db289b81c0d728ab81c0d428b381c0d128c381c0ce28cb81c0ca28db81c0c728e381c0c428eb81c0c228eb81c0bf28f381c0bc28f381c0b928fb81c0b628fb81c0b428fb81c0b128fb81c0ae28fb81c0ac28fb81c0a928f381c0a728f381c0a428eb81c0a228e381c0a028db81c09f28cb81c09d28c381c09b28b381c09a28ab81c099289b81c097288b81c096287b81c095286b81c094285b81c093284b81c092283381c091281b81c091280b81c09127f381c09027db81c09027bb81c09027a381c090278381c090276381c090274381c091271b81c09126d24459e91171b81c0de65a48de2e07035d9ab0582491f2e0703359aba5d29d4e93580381c0cd66ae974a753a5160ce0702e974a753a793c94585b81c0bb5da54e20e0702ed769538a381c0bb5da54e30e0702ed769638e381c0bc5e25ce3ee0702f57a99391b81c09a293381c09c294b81c09e296381c09f297381c0a1298b81c0a3299b81c0a529ab81c0a829bb81c0aa29cb81c0ad29d381c0af29e381c0b229eb81c0b529f381c0b829fb81c0bb2a0381c0be2a0381c0c12a0381c0c52a0381c0c829fb81c0cc29f381c0cf29eb81c0d329e381c0d729d381c0db29c38066ce51993b065cf41943f86311110000000000074b91c8e070371b8d8476b99cce070369b4d44783a1d0e070365b2d66b3495e6e974b81c0d037b381c0ce27c381c0cc27db81c0ca27f381c0c9280381c0c7281b81c0c6283b81c0c5285381c0c4287381c0c2289381c0c128b381c0c128db81c0c0290b81c0bf293381c0bd296381c0bc299b81c0ba29c381c0b829f381c0b62a2381c0b42a4b81c0b12a6b81c0af2a8b81c0ad2aab81c0ac2ac381c0ab2adb81c0aa2af381c0a92b0b81c0a92b2381c0a92b3381c0a92b4b81c0a92b5b81c0aa2b7381c0ab2b8381c0ac2b9381c0ad2ba381c0af2bb381c0b12bbb81c0b32bcb81c0b52bd381c0b82be381c0bb2beb81c0be2bf381c0c22bfb81c0c62c0381c0cb2c0381c0d12c0b81c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨8,16,288,320,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 27509 :=
  Segment.checked (readColumns 256 0x1cae0700fc9be3f175381c03f278b81c03f27bb81c03f27e381c03f280b81c03f282b81c040284b81c040286b81c041288b81c04228ab81c04328c381c04428db81c04528fb81c046290b81c048292381c049293381c04b294381c04d295381c04f296381c051297381c054297b81c056298b81c059299381c05b29a381c05e29ab81c06129b381c06429bb81c06729c381c06b29c381c06f29cb81c07329d381c07729d381c07b29db81c07f29eb81c08329f43e1ee070220e81289444220e070231283289444220e070245283289444220e0702552832894472391088381c09a5a0c721ae07027ce81379bcbe5f1e83b81c0a359fcc2612181381c0a849fc91fce0702b4e7d267d381c0b239f49deee0702dce7f267a381c0bc39fc8de2e070308e812077381c0c83a0471d4e070338e831673381c0d73a0c3c6830b19fc1c67d0219ebf8678fa19d3dc672f419bbcc66cf119a3c4664f11983c465af1195bc8650f3192bd0644f618f3e4634fc18ac0040000000019eb416bac05bcae171381c0ad273381c0ac274b81c0ac275b81c0ad276b81c0ad277381c0af277b81c0b0278381c0b2278b81c0b3278b81c0b6278b81c0b8278381c0bb277b81c0be277381c0c1276381c0c5275381c0ca274381c0cf272b81c0d620007f3c460ee4185b81c0de287381c0db288381c0d7289b81c0d428a381c0d128b381c0cd28c381c0ca28cb81c0c728d381c0c428db81c0c128e381c0be28e381c0bc28eb81c0b928eb81c0b628eb81c0b328f381c0b128f381c0ae28eb81c0ab28eb81c0a928eb81c0a628e381c0a428e381c0a228d381c0a028cb81c09e28c381c09d28b381c09b28ab81c09a289b81c098289381c097288381c096287381c095286381c094285381c093283b81c092282b81c091281381c090280381c09027eb81c09027d381c09027b381c08f279b81c08f277b81c08f275b81c090273b81c090271381c09026ba4059a90173b81c0dd65244de6e0703599ab0582491f6e0703359ab95ca994c92580b81c0cd66ae974a753a4d60ee0702e974a753a753a93586381c0ba5d29d4e9d4ea613093688b81c0ba5d250e2ae0702e9749438d381c0bb5da54e3ae0702ed7696390b81c0bc5e25ce48e070264a4ee07026ca54e070270a5ae070278a60e070280a64e070288a6ae070290a6ee070298a72e0702a4a76e0702aca78e0702b8a7ce0702c0a7ee0702cca80e0702d8a82e0702e4a84e0702f0a84e070300a84e07030ca84e070318a84e070328a82e070334a80e070344a7ee070354a7ce070364a78e070374a74e219bba0666ee197bdc64f021000000000071b85bedd274b91c8e070371b8d7476b99cce070369b4d44783a1d0e070365b2d1479ba5d2e070361b0d46a33d5eaea75381c0ce37c381c0cc27d381c0ca27eb81c0c927fb81c0c7281381c0c6282b81c0c5284381c0c3286381c0c2288381c0c128a381c0c128cb81c0c028f381c0bf292381c0be295381c0bc298b81c0bb29bb81c0b929eb81c0b72a1381c0b52a4381c0b22a6b81c0b02a8b81c0af2aa381c0ad2abb81c0ac2adb81c0ab2af381c0ab2b0381c0aa2b1b81c0aa2b3381c0aa2b4381c0aa2b5b81c0ab2b6b81c0ac2b7b81c0ad2b8b81c0ae2b9b81c0b02bab81c0b22bbb81c0b42bc381c0b62bd381c0b92bdb81c0bc2be381c0bf2beb81c0c32bf381c0c72bfb81c0cc2c0381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨0,8,256,288,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27366 :=
  Segment.checked (readColumns 256 0x1be35174b81c035278b81c03527bb81c03527eb81c036281381c036283381c037285381c038287381c039288b81c03a28ab81c03b28c381c03d28d381c03e28eb81c04028fb81c041290b81c043292381c045292b81c047293b81c049294b81c04c295381c04e296381c051296b81c053297381c056298381c059298b81c05c299381c05f299381c063299381c066298b81c06a298381c06e297b81c073296b81c077294b81c07c291381c08028e381c08528bb81c08a289381c08e287b81c093285b81c098284381c09d283381c0a1281b81c0a6280b81c0ab27f381c0b027db81c0b527c381c0ba27ab81c0bf278b81c0c4276b81c0cb274381c0d32000000000000000000000061a845989b169a605b29516f2505c6e07024c9cee07024c9d6e07024c9dce07024c9e4e0702509eae0702549f0e0702589f6e07025c9fce070264a00e07026ca04e070274a06e07027ca08e070284a0ae070290a0ce070298a0ee0702a4a0ce0702b4a0ae0702c0a06e0702d09f8e0702e49e8e0702f49dee07030c9d6e0703249cee070344a210218abe062eef18c398634e018db81c0dc28e381c0d828eb81c0d428f381c0d128fb81c0ce290381c0cb290381c0c8290b81c0c5290b81c0c2291381c0bf291381c0bd291381c0ba291381c0b7291381c0b5290b81c0b2290b81c0b0290381c0ad290381c0ab28fb81c0a928f381c0a728f381c0a528eb81c0a328db81c0a128d381c09f28c381c09e28b381c09d28ab81c09c289381c09b288381c09a287381c099285b81c099284b81c098283381c098282381c098280b81c09727f381c09727db81c09727c381c09727ab81c098279381c098277b81c098275b81c099274381c099271b81c09a26f2685aa9b1662705c8e0703798c9d379381c0d76127cdf4e0703458cb45a285202e07030984b359a8d20ee07030984b359ab158a4586381c0c361a94e20e07030d86a538ab81c0c361a94e32e07030d86a538e381c0c361a98e40e07031188a7391b81c0c4622a0e4ce0703158aaa394b81c0ab295b81c0ad297381c0af298381c0b1299381c0b429a381c0b629b381c0b929bb81c0bc29c381c0be29cb81c0c129d381c0c529db81c0c829e381c0cb29e381c0cf29db81c0d329db81c0d729d381c0db29c38066ce419a3a8662f0196bdc64f0018dc404000000000000001dce07036db6d637a381c0d96cb55aad147cb81c0d76bb4da6ce47f381c0cc281381c0c9283381c0c6285381c0c4287381c0c2289b81c0bf28bb81c0bd28db81c0bb290381c0b9292b81c0b8294b81c0b6297381c0b4299b81c0b229cb81c0b029f381c0ae2a1b81c0ab2a3b81c0a92a6381c0a62a8381c0a32aab81c0a02acb81c09e2aeb81c09c2b0381c09c2b1b81c09c2b3381c09c2b4b81c09c2b6381c09d2b7381c09e2b8b81c09f2b9b81c0a02bb381c0a12bc381c0a22bd381c0a42be381c0a62bf381c0a82bfb81c0aa2c0b81c0ac2c1b81c0af2c2381c0b22c2b81c0b52c3381c0b82c3b81c0bc2c4381c0c02c4b81c0c52c5381c0ca2c5381c0d02c5b81c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨0,8,256,288,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26909 :=
  Segment.checked (readColumns 256 0x1be31174b81c031278b81c03127bb81c03227eb81c032281381c033283381c033285381c034287381c035288b81c03628a381c03828bb81c03928d381c03b28e381c03c28f381c03e290b81c040291381c042292381c044293381c046293b81c048294381c04b295381c04d295b81c050296381c053296381c056296b81c059297381c05c296b81c060296381c064295381c068294381c06c292b81c070290b81c07428f381c07928d381c07e28bb81c082289b81c087288b81c08c287381c091285b81c096284b81c09b283b81c0a0282381c0a4280b81c0a927fb81c0ae27e381c0b327cb81c0b827ab81c0bd279381c0c3277381c0ca274b81c0d220000000000000000000005aaa05869d165a605a49516c2485ba91171381c091273381c090274b81c091276b81c091278381c09227a381c09327b381c09427cb81c09527e381c09727eb81c09827fb81c09a280381c09d280381c09f280b81c0a2280381c0a5280381c0a827f381c0ab27db81c0af27c381c0b327ab81c0b7279381c0bc277381c0c2275b81c0c8273b81c0d12084c0461cf6188bb0626e418ab8062ce070370a2ee070360a32e070354a34e070348a34e07033ca36e070330a38e070324a38e070318a38e07030ca3ae070304a3ae0702f8a3ae0702eca3ae0702e4a38e0702d8a38e0702d0a38e0702c8a36e0702bca36e0702b4a34e0702aca32e0702a4a30e07029ca2ee070294a2ae070290a28e070288a24e070284a20e070280a1ce07027ca18e070278a14e070278a10e070274a0ae070274a06e070274a00e0702709fce0702709f6e0702709f0e0702709eae0702709e4e0702749dee0702749d8e0702749d0e0702789cae0702789c09f16d2805a0a11642885c8e07037982a4379381c0d75e29cdf6e07034970ab381381c0cc602f178b75bab9610e07031d8ebb5dad56aae586b81c0c763ab4e24e0702aca2ce0702a8a34e0702a8a3ce0703158aaa390b81c0c6632ace4ae0703198cac394381c0c763ab4e56e0702bca5ae0702c0a60e0702c8a64e0702d0a68e0702d8a6ce0702e4a70e0702eca72e0702f8a74e070304a78e070310a7ae07031ca7ae070328a7ce070334a7ce070344a7ce070354a7ae070364a78e070374a74e219cb9c66cec199bc865efa194c0c63b12100000000000000077b81c0db6db54deae070361b0d037db81c0d76bb49a4cd47fb81c0d56ab41a0ca482381c0c8284381c0c5286381c0c3288381c0c028ab81c0be28cb81c0bc28eb81c0ba291381c0b8293b81c0b6296381c0b5298b81c0b329b381c0b229db81c0b02a0381c0af2a2b81c0ad2a5381c0ab2a7b81c0a92a9b81c0a62ac381c0a42ae381c0a22b0381c0a02b2381c0a02b3b81c09f2b5381c09f2b6381c09f2b7b81c09f2b9381c0a02ba381c0a02bbb81c0a12bcb81c0a22bdb81c0a32beb81c0a52bfb81c0a62c0b81c0a82c1b81c0aa2c2b81c0ad2c3381c0af2c4381c0b22c4b81c0b52c5381c0b82c5b81c0bc2c6381c0c02c6b81c0c52c6b81c0ca2c7381c0d02c7381c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨8,16,256,288,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27414 :=
  Segment.checked (readColumns 256 0x72b81c03626f8d45d6e0700d49e4e0700d49f0e0700d49fae0700d8a04e0700d8a0ee0700dca16e0700e0a1ee0700e4a24e0700e8a2ae0700eca30e0700f4a36e0700f8a3ae070100a40e070104a44e07010ca48e070114a4ce07011ca50e070124a52e070130a56e070138a58e070144a5ce07014ca5ee070158a60e070164a64e070170a66e07017ca66e07018ca66e070198a64e0701a8a64e0701b8a62e0701cca5ee0701dca58e0701eca4ce070200a3ce070214a30e070224a26e070238a1ee07024ca16e070260a10e070270a0ce070284a06e070298a00e0702ac9fae0702c09f4e0702d49eee0702e89e8e0702fc9e2e0703149daeb75ba5d2e673381c0cc573b81c0d52964886591d194c7064b1d1000000000000000000062a8859a9d16a2685b49816fa5c5c8e0702589d0e0702589d8e07025c9dee07025c9e6e0702609ece0702649f2e0702689f8e07026c9fce0702749fee07027ca02e070284a04e07028ca06e070294a08e0702a0a08e0702aca08e0702b8a06e0702c8a00e0702d89eee0702e89e4e0702fc9dce0703109d4e07032c9cce070350a1d00189bdc62aed18b390630e018cb81c0db28db81c0d728e381c0d428eb81c0d028f381c0cd28f381c0ca28fb81c0c728fb81c0c4290381c0c2290381c0bf290381c0bc290381c0b9290381c0b7290381c0b4290381c0b2290381c0af28fb81c0ad28fb81c0ab28f381c0a828eb81c0a628e381c0a428db81c0a228d381c0a028c381c09f28bb81c09d28ab81c09c289b81c09b289381c09a287b81c099286b81c098285b81c098284381c097283381c097281b81c097280381c09627eb81c09627db81c09627c381c09627ab81c097278b81c097277381c097275b81c097273b81c098271381c09826e2645a49a1652685d0e070371889c37a381c0d661278df8e0703418eb45a281206e07030582b259289210e07030984b359aad56a3586b81c0c26128ce24e07030984a338b381c0c26128ce34e07030984a338f381c0c261290e42e07030d86a5392b81c0c361a98e50e07031188a8395b81c0aa296b81c0ac298381c0ae299381c0b029a381c0b229b381c0b429c381c0b729cb81c0ba29db81c0bc29e381c0bf29eb81c0c229f381c0c629fb81c0c929fb81c0cd29f381c0d029f381c0d429eb81c0d829e381c0dc29d384670e619b3b0666f21973e46510318cc5440000000000001cae0703749dee07036db6d537ab81c0d96cb55aad147d381c0ce27f381c0cb281381c0c9283381c0c6285381c0c4287381c0c1289381c0bf28b381c0bd28d381c0bb28fb81c0b9292381c0b8294381c0b6296b81c0b5299b81c0b329c381c0b129eb81c0af2a1381c0ac2a3b81c0aa2a6381c0a72a8381c0a42aa381c0a22acb81c09f2aeb81c09e2b0381c09d2b1b81c09d2b3381c09d2b4b81c09e2b5b81c09e2b7381c09f2b8b81c09f2b9b81c0a02bab81c0a22bc381c0a32bd381c0a42be381c0a62beb81c0a82bfb81c0aa2c0b81c0ad2c1381c0af2c2381c0b22c2b81c0b52c3381c0b92c3b81c0bd2c4381c0c12c4b81c0c62c5381c0cb2c5381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨8,16,256,288,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26907 :=
  Segment.checked (readColumns 256 0x72b81c03226f8c85d6e0700c49e4e0700c89f0e0700c89fae0700c8a04e0700cca0ee0700cca16e0700d0a1ce0700d4a24e0700d8a2ae0700e0a30e0700e4a34e0700e8a3ae0700f0a3ee0700f8a42e070100a46e070108a4ae070110a4ce070118a50e070120a52e07012ca54e070134a56e070140a58e07014ca5ae070158a5ce070164a5ce070170a5ce070180a5ae07018ca56e07019ca52e0701b0a4ce0701c0a44e0701d0a3ee0701e4a36e0701f4a2ee070208a28e07021ca22e070230a1ce070244a16e070258a12e070268a0ce07027ca08e070290a02e0702a49fce0702b89f6e0702cc9f0e0702e09eae0702f89e2e0703109dae07032c9d0e673391c8e070351000000000000000000000016ea9162a7c59a9a169a5c5b29516f2505c6e0702509cee0702509d4e0702509dce0702509e2e0702549e8e0702589eee07025c9f4e0702649f8e07026c9fae0702749fce07027c9fce0702849fee0702909fce07029c9fce0702a89f8e0702b49f4e0702c49eee0702d49e8e0702e49e2e0702f89dae0703109d4e0703289cce07034c820d021863d461eea188b8c626e018a381c0db28b381c0d728bb81c0d428c381c0d128cb81c0ce28cb81c0cb28d381c0c828d381c0c528db81c0c328db81c0c028db81c0bd28db81c0bb28db81c0b828db81c0b628db81c0b328d381c0b128d381c0af28cb81c0ac28cb81c0aa28c381c0a828bb81c0a628b381c0a528a381c0a3289b81c0a2288b81c0a0287b81c09f286b81c09e285b81c09e284b81c09d283b81c09c282381c09c281381c09c27fb81c09b27eb81c09b27d381c09b27bb81c09b27a381c09b278b81c09b277381c09c275b81c09c273b81c09d272381c09d26fa785b09f16727c58ca0174b81c0dc6028cdeae07035976a637eb81c0d15c2a4e06e07032986b85c2b1212e0703198cb95cacd66ac587b81c0ab289b81c0aa28c381c0a928e381c0a9290381c0a9291b81c0c562aa4e4ce0703158aaa394b81c0c6632ace58e0702b4a5ee0702bca64e0702c0a68e0702c8a6ce0702d0a70e0702dca74e0702e4a76e0702f0a7ae0702fca7ce070308a7ee070314a80e070320a82e07032ca82e07033ca82e070348a80e070358a7ee070368a7ce019e38c676e819c3b866af4198bf06570518e45c40000000000001cae0703749e0e070369b4d437b381c0d86c33cdf6e070359acd168b311fee070328a08e070351a8ce6732d96c7584381c0c5286381c0c2288381c0c028a381c0be28c381c0bc28e381c0ba290b81c0b8293381c0b6295b81c0b5298381c0b329ab81c0b229d381c0b12a0381c0af2a2b81c0ad2a5381c0ab2a7381c0a92a9b81c0a72abb81c0a52ae381c0a32b0381c0a12b1b81c0a12b3381c0a02b4b81c0a02b6381c0a02b7b81c0a02b9381c0a12ba381c0a12bbb81c0a22bcb81c0a32bdb81c0a42beb81c0a62bfb81c0a72c0b81c0a92c1b81c0ab2c2381c0ad2c3381c0b02c3b81c0b32c4b81c0b62c5381c0b92c5b81c0bd2c6381c0c12c6b81c0c62c6b81c0cb2c7381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨0,8,288,320,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26048 :=
  Segment.checked (readColumns 256 0x1be37174b81c037278381c03727b381c03727e381c037280381c037282b81c038284b81c038286b81c039288381c03a28a381c03b28bb81c03c28d381c03d28eb81c03f28fb81c041291381c042291b81c044292b81c046293b81c048294381c04b295381c04d295b81c050296381c052296b81c055297381c058297381c05b297b81c05e297b81c062297381c066296b81c069295b81c06e294b81c072293381c076291b81c07b28f381c07f28d381c08428b381c088289381c08d287381c092285381c097283b81c09c282381c0a0280b81c0a527f381c0aa27db81c0af27cb81c0b427b381c0ba279b81c0bf278381c0c5276381c0cc29bca5d0e070350e771f19e4646771519dc446750d19cc286710619bc1066b0219a400666ff198bf865efe196bf8656fe194bfc64d00191c046410318e41462f0910000000642a85a0a616ba905b8a31702885c8e0702889cee07028c9d4e07028c9d6e0702909dae0702989dce07029c9dee0702a49dee0702ac9e0e0702b49e0e0702c09e0e0702cc9e0e0702d89dee0702e49dce0702f49d8e0703089d6e07031c9d2e0703309cce0703508000001f6e9180b8860ae070378a10e070368a14e07035ca18e070350a1ce070344a20e070334a22e070328a24e070320a26e070314a28e070308a28e0702fca2ae0702f0a2ae0702e8a2ae0702dca2ae0702d4a2ae0702c8a2ae0702c0a2ae0702b4a28e0702aca26e0702a4a24e07029ca22e070298a20e070290a1ce07028ca1ae070284a16e070280a14e07027ca10e070278a0ce070274a08e070270a04e07026ca00e0702689fae0702689f4e0702689f0e0702689eae0702689e4e0702689dce0702689d6e0702689cee0702689c6e07026c9ba9b16926c5909c172381c0de61a74de4e070361809e37d381c0d262ac9649f480b81c0d06830180b05827d60ee07030180b0582a1509f586b81c0c06027ce24e070301809f38b381c0bf5fa78e36e070301809f38fb81c0c06027ce44e07030180a0393381c0c160a84e52e070288a58e070290a5ee070294a64e07029ca68e0702a4a6ee0702aca72e0702b4a76e0702c0a78e0702c8a7ce0702d4a80e0702dca82e0702e8a84e0702f4a86e070300a88e07030ca88e07031ca88e070328a88e070334a86e070344a84e070354a82e070364a80e070374a7ce119e39c672ed19abd0660fc1944204000000000001d6e572b81c0db6db591e0e874381c0d96cb491e6e974b81c0d86c33d1eeeb75b81c0d76bb351f4e070359acd168b2d1f8e070355aacf67b251fee070351a8ce6732d96c7581381c0c6282b81c0c4284381c0c2285b81c0c1287b81c0c0289381c0bf28b381c0bd28db81c0bd290381c0bc292b81c0bb295b81c0bb298b81c0ba29c381c0b929f381c0b82a2381c0b72a5381c0b52a7b81c0b42aa381c0b22ac381c0b12ae381c0b02afb81c0af2b1381c0ae2b2b81c0ae2b4381c0ad2b5b81c0ad2b7381c0ac2b8381c0ac2b9b81c0ad2bab81c0ad2bbb81c0ae2bcb81c0af2bdb81c0b12beb81c0b22bfb81c0b42c0381c0b62c1381c0b92c1b81c0bc2c2381c0bf2c3381c0c22c3b81c0c72c3b81c0cb2c4381c0d12c4b81c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨8,16,288,320,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26127 :=
  Segment.checked (readColumns 256 0x72b81c03826f8dc5d4e0700dc9e2e0700dc9eee0700dc9f8e0700dca02e0700e0a0ae0700e0a12e0700e4a1ae0700e4a20e0700e8a28e0700eca2ee0700f0a34e0700f8a3ae0700fca40e070104a44e070108a48e070110a4ce070118a4ee070120a52e07012ca54e070134a56e070140a58e070148a5ae070154a5ce070160a5ee07016ca5ee070178a5ee070188a5ce070198a5ae0701a4a58e0701b4a54e0701c8a4ee0701d8a46e0701e8a3ee0701fca34e070210a2ce070220a24e070234a1ce070248a14e07025ca0ee070270a08e070280a02e0702949fce0702a89f6e0702bc9f0e0702d49ece0702e89e6e0703009dee0703189d8e070334a752573381c0d639ec7067b1719e44c6790f19dc286750719cc0c6710119bbfc66afd19a3f0664fb198bec65efb1963ec654fb1943f064afd1913f863f0018e40862f051000000064ab85a4aa16c2a05baa61702985cae0702989cee0702989d2e07029c9d6e0702a09d8e0702a89dae0702ac9dce0702b49dce0702c09dee0702c89dee0702d49dce0702e09dce0702ec9dae0702fc9d8e07030c9d4e0703209d0e0703389cae0703588000001f0e917fb88606e070378a0ce070368a10e07035ca14e070350a18e070340a1ce070334a1ee070328a20e07031ca22e070314a24e070308a24e0702fca26e0702f0a26e0702e8a26e0702dca28e0702d0a28e0702c8a26e0702bca26e0702b4a24e0702aca24e0702a4a20e07029ca1ee070298a1ce070290a1ae07028ca16e070284a14e070280a10e07027ca0ce070278a0ae070274a06e070270a02e07026c9fce0702689f8e0702649f2e0702649eee0702649e8e0702649e2e0702649dae0702649d4e0702649cce0702689c4e0702689b69a16726c58e9b174381c0dc61270de8e07035d7e9d37e381c0d1622c5629e481b81c0d0682fd7eaf57a79612e0702fd7eaf57a9d4e9e587381c0bf5fa78e26e0702fd7e9e38c381c0bf5fa74e38e0702fd7e9d390381c0bf5fa78e48e070301809f393b81c0c060280e56e070284a5ce07028ca62e070290a66e070298a6ce0702a0a70e0702a8a76e0702b0a7ae0702b8a7ce0702c4a80e0702cca84e0702d8a86e0702e0a88e0702eca8ae0702f8a8ce070304a8ce070314a8ce070320a8ce070330a8ce07033ca8ae07034ca88e07035ca86e07036ca82e01a039067ae919d3bc66cf7198c006510c1000000000071b81c0dd275b95cae07036db6d54783a1d0e070365b2d1479ba5d2e07035daece47b3add6e070359accc47cbb1d8e070355aaca47e381c0c927fb81c0c7280b81c0c5282381c0c4283b81c0c2285381c0c1286b81c0c0288b81c0be28a381c0bd28cb81c0bc28eb81c0bc291b81c0bb294b81c0bb297b81c0ba29b381c0b929eb81c0b82a1b81c0b72a4b81c0b62a7381c0b52a9b81c0b32abb81c0b22adb81c0b12af381c0b02b1381c0af2b2b81c0af2b4381c0ae2b5b81c0ae2b6b81c0ad2b8381c0ad2b9381c0ae2bab81c0ae2bbb81c0af2bcb81c0b02bdb81c0b12beb81c0b32bf381c0b52c0381c0b72c1381c0b92c1b81c0bc2c2381c0bf2c2b81c0c32c3381c0c72c3b81c0cc2c4381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨0,16,320,352,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 28229 :=
  Segment.checked (readColumns 256 0x1be5416f94c5d4e07014c9e0e07014c9ece07014c9f6e07014c9fee07014ca08e07014ca10e07014ca18e070150a1ee070154a26e070154a2ee070158a34e07015ca3ae070160a42e070164a48e07016ca4ee070170a54e070174a5ae07017ca60e070184a64e070188a6ae070190a6ee07019ca72e0701a4a76e0701aca7ae0701b8a7ce0701c4a80e0701d0a82e0701dca86e0701e8a88e0701f8a8ae070204a8ee070214a90e070224a92e070234a94e070244a98e070254a9ae070264a9ce070274a9f178bb81c0a13a846230e070298ea1188c381c0aa3a8c6230e0702bcea3188c381c0b33a8c6230fc7e381c0b84a846230fc7e381c0bd4a84d269188c3f1f8ee77381c0c36a7be9dee070324e9f2592bedd2e07033d29d2592bf1cae07035d29cfd1a6be8698f51a5bb4692e31a4381c0de2a3b81c0db2a2b81c0d92a1b81c0d72a1381c0d52a0381c0d429f381c0d229e381c0d129d381c0d129c381c0d029ab81c0d0299b81c0d0298381c0d0297381c0d1295b81c0d2294381c0d3292b81c0d4291381c0d628fb81c0d828db81c0da28bb81c0dd289380616e6180bb440000000001c4e0703789c6e0703749c8e0703509cae0703409cae0703389cce0703349cee0703389cee07033c9cee0703409cce0703489cae0703549c6e0703648000020ee0186b81c0db288381c0d728a381c0d328b381c0d028cb81c0cc28db81c0c928eb81c0c628f381c0c3290381c0bf290b81c0bc291381c0b9291b81c0b6292381c0b3292b81c0b0292b81c0ad293381c0aa293381c0a7293381c0a4293381c0a1293381c09e292b81c09b292381c099291b81c097290b81c095290381c09328fb81c09228eb81c09028db81c08e28cb81c08d28bb81c08b28ab81c08a289b81c089288b81c087287381c086286381c085284b81c084283381c083281b81c082280381c08127e381c08027cb81c07f27a381c07e278381c07e275b81c07e271b81c07d26a1f45a8a9549f49cce070375b0ab559f51e2e070351a8c8642bd5e7e57c381c0c8642bd5e7e47fb81c0af579f8e08e0702c1607f384b81c0b058200e1ae0702c56281389381c08228b381c08428cb81c08528eb81c087290381c089291b81c08a293381c08c294b81c08e295b81c090297381c092298381c094299381c09629a381c09829b381c09a29c381c09d29d381c09f29db81c0a129eb81c0a429f381c0a729fb81c0ab2a0381c0ae2a0381c0b12a0381c0b42a0381c0b82a0381c0bb2a0381c0be29fb81c0c129fb81c0c529f381c0c829eb81c0cb29e381c0cf29d381c0d329c381c0d629ab81c0da299b8065ee5195bb864afb18c438400001c0de172b81c0da273b81c0dc6e360dd2e07035c9d4e0703589d8e0703549dae0703509dce0703489dce0703449dee0703449e0e0703409e0e07033c9e2e0703389e4e974b81c0ce379b81c0cd27ab81c0cd27c381c0cc27e381c0cc280b81c0cc283381c0cb286b81c0c928ab81c0c728eb81c0c4292b81c0c1296381c0bd299b81c0bb29c381c0b829db81c0b629fb81c0b52a1381c0b42a2b81c0b32a4381c0b22a5b81c0b22a7381c0b22a8b81c0b22a9b81c0b32ab381c0b32ac381c0b42ad381c0b52ae381c0b72af381c0b92b0381c0bb2b1381c0bd2b2381c0bf2b2b81c0c22b3b81c0c52b4381c0c92b4b81c0cd2b5381c0d32b5b81c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨0,16,320,352,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27524 :=
  Segment.checked (readColumns 256 0x1be4b16f92c5d4e07012c9e0e0701289eae0701289f4e07012c9fee07012ca06e07012ca0ee07012ca16e070130a1ee070134a24e070138a2ce070138a32e07013ca38e070144a3ee070148a44e07014ca4ae070154a50e070158a56e070160a5ce070168a60e070170a66e070178a68e070180a6ce07018ca70e070194a74e0701a0a78e0701aca7ae0701b8a7ce0701c8a80e0701d4a82e0701e4a84e0701f4a88e070200a8ae070210a8ee070220a90e070234a94e070244a97158ab81c0953a6c5a2ce070268e9d178bb81c09e3a745e2ee07028ce9f178bb81c0a73a7c5e2ee0702b0e9f41a0cce67178bc2612fb7db81c0b17a745e2f0984c0a04fb7db81c0b66a74aa55077bb81c0bb4a74ae570979381c0c14a74b2590a77381c0c74a6c2dd4e070338e9b0a73381c0d63a6c1c69b031a63f8696f81a4bc0690e91a3b9068ce11a2380686e070374a82e07036ca80e070368a7ce070364a78e070364a74e070360a70e070360a6ce070360a66e070360a62e070360a5ce070364a58e070368a52e07036ca4ce070370a48e070378a42e018eb88632e5189ba061aed181bd0400000001c4e0703789c6e0703749c8e0703709cae0703309cce0703289cee0703249cee0703289cee07032c9cee0703309cee0703389cce0703449cce0703509c8e07036080000001f2e4180b81c0dd283381c0d9285381c0d5286b81c0d1288381c0ce289381c0ca28a381c0c728b381c0c428c381c0c028cb81c0bd28d381c0ba28db81c0b728e381c0b428eb81c0b128eb81c0ae28eb81c0ab28f381c0a828f381c0a528eb81c0a328eb81c0a028e381c09e28d381c09d28cb81c09b28c381c09928b381c09828ab81c096289b81c095288b81c093287b81c092286b81c091285b81c08f284b81c08e283b81c08d282381c08c280b81c08b27f381c08a27db81c08a27c381c08927a381c088278381c087276381c087273381c08626e21859e861672185cee070375a4ac562191e4e070355aaca652cd669d4ea199f4e07032994b359a753a9249219a00e07032994b45a21d20ce0702d16887385b81c0b45a220e20e0702d1688838a381c0b55aa24e30e0702d96c8b38e381c08c290381c08e291b81c08f293381c091294b81c093296381c095297b81c096298b81c09829a381c09a29b381c09c29c381c09f29d381c0a129e381c0a329f381c0a529fb81c0a82a0b81c0ab2a1381c0ae2a1b81c0b12a1b81c0b42a2381c0b72a2381c0bb2a2381c0be2a2381c0c12a1b81c0c42a1b81c0c82a1381c0cb2a0b81c0cf2a0381c0d229f381c0d629e381c0da29d381c0de29bb90668eb197bcc652ff18ec484000001c4e0703789cee0703609d2e07036db6d5376381c0da6d34cddae070365b2d2377b81c0d1278381c0d0278b81c0cf279b81c0cd279b81c0cc27a381c0cb27ab81c0ca27bbadd6e070328df0ec76381c0c937d381c0c827e381c0c827f381c0c7281381c0c7282b81c0c6285381c0c6288b81c0c628cb81c0c5291381c0c4295b81c0c2299b81c0c129d381c0bf29fb81c0bd2a1b81c0bc2a3b81c0ba2a5381c0b92a7381c0b72a8b81c0b62aa381c0b62abb81c0b52acb81c0b52ae381c0b52af381c0b62b0b81c0b62b1b81c0b72b2b81c0b82b3b81c0ba2b4b81c0bc2b5b81c0be2b6381c0c02b7381c0c32b7b81c0c62b8b81c0c92b9381c0ce2b9b81c0d32ba381c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨0,16,352,384,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 28611 :=
  Segment.checked (readColumns 256 0x1be5a16f9645d2e0701609dee0701609e8e0701609f0e07015c9fae07015ca02e07015ca0ae070160a12e070160a18e070160a20e070164a26e070164a2ee070168a34e07016ca3ae070170a42e070174a48e070178a4ee070180a54e070184a5ae070188a60e070190a64e070198a6ae0701a0a70e0701a8a74e0701b0a7ae0701b8a7ee0701c0a82e0701cca86e0701d4a8ae0701e0a8ce0701f0a90e0701fca94e070208a96e070218a9ae070228a9ce070238aa0e070244aa2e070258aa4e070268aa8e070278aab1a8d381c0a23ab46e36e07029cead1b8db81c0ac3abc6e36e0702c0eaf1b8db81c0b53abc6e36fd7eb81c0bb4abc6e36fd7eb81c0c04abce6731b8dbf5faf57abb9dce07031deaf26933d9d6e0703352ad2793be1cae0703592acf91ab3dc6aaf11aa3946a6e070378aa4e070364aa2e070358a9ee07034ca9ce070340a9ae070338a96e070330a94e070328a90e070324a8ce07031ca88e070318a84e070314a80e070310a7ce07030ca78e07030ca74e070308a70e070308a6ae070308a66e070308a60e070308a5ce07030ca56e07030ca50e070310a48e070314a40e07031ca38e070324a2ee070330a26e07033ca1ce070348a12e070354a08e0703609fce0703709ece010071381c0de271b81c0dd271b81c0dc272381c0dc272b81c0dc272b81c0db272b81c0db272b81c0db272b81c0db272b81c0de6eb6cdc8e07036c9c6e0703708000000001e6e117e381c0da281381c0d6283381c0d2285381c0ce286b81c0ca288381c0c7289381c0c328ab81c0c028b381c0bd28c381c0b928cb81c0b628d381c0b328db81c0b028e381c0ac28eb81c0a928eb81c0a628eb81c0a328e381c0a128e381c09e28db81c09c28d381c09a28cb81c09828bb81c09628b381c09528ab81c093289b81c091288b81c090287b81c08e286b81c08d285b81c08b284b81c08a283b81c088282381c087280b81c08627f381c08527db81c08327bb81c082279b81c081277b81c080275381c07f271b81c07e26a1f45a8a9549f49cce070375b0aa551f11e2e070351a8c763ab95c7c57cb81c0c763ab95c7c480381c0ae571f0e0ae0702b95c7c385381c0af579f4e1ee0702bd5e7e389b81c07f28c381c08028db81c08128fb81c083291381c084293381c085294b81c087296381c089297b81c08a298b81c08c29a381c08e29b381c09029c381c09229db81c09429eb81c09629fb81c0982a0381c09a2a1381c09d2a2381c0a02a2b81c0a32a3381c0a62a3b81c0a92a3b81c0ac2a4381c0af2a4381c0b22a4381c0b52a4b81c0b82a4381c0bc2a4381c0bf2a4381c0c22a3b81c0c52a3b81c0c92a3381c0cc2a2381c0cf2a1b81c0d32a0b81c0d72a0381c0da29f380676e519c3bc66afa198c0c6590b10703785cce0703609d0e0703549d4e0703489d6e0703449d8e0703409dae07033c9dce07033c9dee07033c9e0e07033c9e2e070361b0d0378b81c0d0278b81c0cf279381c0cf279381c0ce279381c0ce279381c0cd279b81c0cd279b81c0cd279b81c0cd279b81c0cd279b81c0cc27ab81c0cd27c381c0cd27fb81c0cd286381c0cd290381c0cd294b81c0cb297b81c0c929a381c0c729cb81c0c529e381c0c32a0381c0c22a1b81c0c02a3b81c0bf2a4b81c0be2a6381c0be2a7b81c0be2a8b81c0be2aa381c0bf2ab381c0c02ac381c0c12ad381c0c22ae381c0c42af381c0c62b0381c0c92b0b81c0cc2b1b81c0d02b2381c0d42b2b81c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨0,16,352,384,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 28014 :=
  Segment.checked (readColumns 256 0x1be5116f9405d2e0701409dee07013c9e8e07013c9f0e07013c9f8e07013ca00e07013ca08e07013ca10e070140a16e070140a1ee070144a24e070148a2ae070148a32e07014ca38e070150a3ee070158a44e07015ca4ae070160a50e070168a56e070170a5ae070174a60e07017ca66e070184a6ae07018ca70e070194a74e0701a0a78e0701a8a7ce0701b4a80e0701c0a84e0701cca88e0701dca8ae0701e8a8ee0701f8a92e070204a96e070214a98e070224a9ce070238aa0e070248aa5198cb81c0963a9c6632e07026cea91a8d381c09f3aac6a34e070290eab1a8d381c0a93ab51e8f389c46e36fd7eb81c0ae6ab51e8f389c46e36fd7eb81c0b36ab4e2711b8dc321904823f5fae0702e5ead2b95c05eae0702fd2ad2c9640ddee0703152ad2d96c15d4e0703312ad0573381c0d53ab4086acfe1aabe46a8f11a9b9c6a4e11a8b81c0dd2a8381c0da2a7b81c0d72a7381c0d52a6b81c0d32a5b81c0d12a5381c0cf2a4381c0ce2a3b81c0cc2a2b81c0cb2a1b81c0ca2a0b81c0ca29fb81c0c929eb81c0c929db81c0c929cb81c0c829b381c0c929a381c0c9299381c0c9297b81c0ca296381c0cb294b81c0cc292b81c0cd290b81c0cf28eb81c0d128cb81c0d328ab81c0d5288381c0d8286381c0da283b81c0dd2803845ece8171381c0de271b81c0dd272381c0dc272b81c0db272b81c0db273381c0da273381c0da273b81c0da273b81c0da273381c0da273381c0dd6eb64dcae0703649c8e07036c80000000000001eae0703789f6e07035ca00e07034ca08e070338a0ee070328a12e07031ca18e07030ca1ce0702fca1ee0702f0a22e0702e4a24e0702d4a26e0702c8a28e0702bca28e0702b0a28e0702a4a26e07029ca26e070294a24e07028ca22e070284a20e07027ca1ee070274a1ce07026ca18e070268a16e070260a12e07025ca10e070254a0ce070250a08e070248a02e0702449fee0702409f8e07023c9f2e0702389ece0702309e6e07022c9dee0702289d6e0702249cce0702209b687167a1859c85173b81c0dd69ab15885479381c0d56ab2592b25926d368467db81c0c964ac96484480b81c0c964ac96484483b81c0b259210e1ae0702c96484388b81c0b359a14e2ce0702cd668638d381c0b45a21ce3ce070220a44e070224a4ce07022ca52e070230a58e070238a5ee07023ca64e070244a6ae070248a6ee070250a74e070258a78e070260a7ce070268a80e070270a84e070278a88e070284a8ce07028ca8ee070298a90e0702a4a92e0702b0a94e0702bca96e0702c8a96e0702d4a96e0702e0a98e0702eca98e0702f8a98e070308a96e070314a96e070320a94e070330a92e07033ca90e07034ca8ee070358a8ae070368a86e070378a82e419f3ac676f419c3f866708196448401c4e0703789cee0703589d4e0703489d8e0703409dce0703389e0e0703309e2e07032c9e4e0703289e8e0703289e8e0703289eae070355aaca37b381c0d56ab28dece070355aad0683291eee0703289eee0703249f0e0703249f0e0703209f0e0703209f0e07031c9f0e07031c9f2f2793b1d8e07031d1f4ed76b81c0c737e381c0c727fb81c0c7282381c0c8288b81c0c8295381c0c9299b81c0c929cb81c0c929f381c0c82a1381c0c72a3381c0c62a5381c0c42a6b81c0c32a8381c0c22a9b81c0c12ab381c0c12ac381c0c02adb81c0c02aeb81c0c02b0381c0c12b1381c0c22b2381c0c32b2b81c0c52b3b81c0c72b4b81c0c92b5381c0cc2b6381c0d02b6b81c0d42b7381c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨0,16,320,352,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 26627 :=
  Segment.checked (readColumns 256 0x6f90c5be43174b81c043278381c04227ab81c04227d381c04327f381c043281381c043283381c044285381c044287381c045288b81c04628a381c04728c381c04828db81c04928f381c04b290b81c04c291b81c04e293381c050294b81c051295b81c053296b81c055297b81c058298b81c05a299b81c05d29a381c05f29b381c06229bb81c06529c381c06929cb81c06c29d381c07029db81c07429e381c07829eb81c07c29fb81c0802a0b81c0842a1c4622e070224e8b2b95c4a24e07023528f1389b81c0923a445228e070258e93148a381c09b3a4c5228e070280e9543a1cf2792f97c5216e070295a953c9e4be5f1582381c0a95a54c261177f381c0af4a54ca651a7d381c0b44a5471ece0702e4e951c79381c0bf3a5c6ddee070314e971975b81c0cc3a5c55cee070354e99111a5c30697071a5408692fc1a43d868ef01a33b068ae91a1b98684e41a0b8c67ee119f380678e019d380670e019b380668e0199380660e0196b84656e219438c64ce4191b9863ee818dba862ced1883c4610f61000000071381c0de272381c0dd272b81c0dd6eb69b4d46a31d5cce0703149cee0703109d0e0703149d0e0703189d0e07031c9d0e0703249d0e0703309d0e07033c9cce07034c9cae07035c800000000001f2e017f381c0da281381c0d6283381c0d2284381c0ce285b81c0ca286b81c0c7287381c0c3288381c0c0288b81c0bd289381c0ba289b81c0b728a381c0b428a381c0b128a381c0ae28ab81c0ab28a381c0a9289b81c0a7289381c0a5288b81c0a3288381c0a2287b81c0a0286b81c09f286381c09d285381c09c284b81c09b283b81c099282b81c098281b81c097280b81c09627f381c09527e381c09527cb81c09427b381c093279b81c092277b81c092275b81c091273b81c0902702405a490164a4058e8f173b81c0dd652b55a90479b81c0d6672bd5e9047db81c0cc662e170a452241604e07033198b85c291489a4d241a10e0702e17090386b81c0b85c240e24e0702e5729138bb81c0b95ca44e36e0702e5729238fb81c0ba5d24ce46e070254a4ce070258a52e070260a5ae070264a5ee07026ca64e070274a6ae070278a6ee070280a74e070288a78e070294a7ce07029ca80e0702a4a82e0702aca86e0702b8a88e0702c4a8ce0702d0a8ce0702dca8ee0702e8a8ee0702f4a8ee070300a8ee070310a8ee07031ca8ee070328a8ce070338a8ae070348a88e070354a86e070364a82e070374a7ee219e3a0672ef19a3dc65f01192c4440000001c4e0703749d0e0703589d6e070365b2d2377381c0d86c340de0e07035daece379381c0d76bb34de8ef77ba9d4e070359accc57ab81c0cb27bbc5e2eb75b81c0d56ab3d9ec967c3c9e4ec76381c0c847cbb1d8e07031cdf6ed76b81c0c637e3b9dce070314dfcef77b81c0c4380381c0c4281381c0c3282381c0c2283b81c0c2285b81c0c2287b81c0c128ab81c0c128eb81c0c1293b81c0c1298b81c0c129d381c0c02a1381c0bf2a3b81c0bf2a5b81c0be2a7b81c0bd2a9381c0bc2ab381c0bb2acb81c0ba2ae381c0b92afb81c0b92b1381c0b82b2381c0b82b3b81c0b82b4b81c0b82b5b81c0b92b6b81c0ba2b7b81c0bb2b8b81c0bd2b9b81c0bf2bab81c0c12bb381c0c32bc381c0c62bcb81c0ca2bd381c0ce2bdb81c0d32be381c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨0,16,352,384,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27255 :=
  Segment.checked (readColumns 256 0x6f1205be48174381c047277381c047279b81c04727c381c04727e381c047280381c047281b81c047283b81c048285381c048287381c049288b81c04a28a381c04b28bb81c04c28d381c04d28eb81c04e290381c050291381c051292b81c053294381c055295381c057296b81c059297b81c05b298b81c05d29a381c06029b381c06229c381c06529d381c06829db81c06b29eb81c06e29fb81c0722a0381c0752a1381c0792a2381c07d2a3b81c0812a4b81c0862a5c562ae070228e9b168b381c08e3a7c5e2ee07024cea1188c381c0983a8c6230e070270ea5198cb81c0a13a9d1289369b466330a853f1f8e070299ea741a0cbe5f0c82b81c0ab5a9cc6630f7eb81c0b14aa4ca65117c381c0b74aa44de6e0702f4eab1377b81c0c33aac49d6e07032ceab0f73b81c0d43aac2c6ab061aac046a8fa1aa3c86a6eb1a93986a2e11a8381c0de2a7b81c0dc2a7381c0da2a6b81c0d82a6381c0d62a5381c0d52a4b81c0d32a3b81c0d22a2b81c0d12a2381c0d02a1381c0d02a0381c0cf29f381c0cf29e381c0cf29d381c0cf29c381c0cf29b381c0cf299b81c0cf298b81c0d0296b81c0d1295381c0d2293381c0d3291b81c0d528fb81c0d628db81c0d828bb81c0da289b81c0dc287b81c0de284b84606e517b3c1c4e070378dc6e0703709c8e07036c9cae0703689cce0703689cee0703649cee0703649d0e0703649d0e070371b8da6d3611d0e070371b8d8373b81c0dc6e35cdcce07035c9c8e070368800000000000000001dae017ab81c0d827d381c0d227f381c0cd280b81c0c9281b81c0c5282b81c0c1283b81c0bd284b81c0b9285381c0b6285381c0b3285381c0b1284b81c0af284b81c0ad284381c0aa284381c0a9283b81c0a7283381c0a5282b81c0a3282381c0a2281381c0a0280b81c09f27fb81c09d27eb81c09c27db81c09b27cb81c09a27b381c09927a381c098278b81c096277381c095275381c094272b81c09326fa485a291164a4058e8f173b81c0dd652b1588e479b81c0d667abd5e8e47e381c0cc662dd6ea251235606e07033198b75ba35212e0702dd6e8d387b81c0b65b230e28e0702dd6e8d38c381c0b75ba34e3ae0702dd6e8e390b81c0b85c23ce4ae070240a52e070244a58e07024ca5ee070250a64e070254a6ae07025ca70e070260a76e070268a7ae070270a80e070278a84e070280a88e070288a8ce070290a90e07029ca92e0702a4a96e0702b0a98e0702bca9ae0702c8a9ae0702d4a9ce0702e0a9ce0702eca9ee0702f8a9ee070304a9ee070310a9ce070320a9ce07032ca9ae070338a9ae070348a96e070358a94e070368a90e070378a8ee21a23a0684ef19fbe06770119b43065b18100071381c0dd274381c0d4275b81c0d0277381c0cd278381c0ca279381c0c827a381c0c727b381c0c627bb81c0c527c381c0c427cb81c0d269310df4e070349a4c437db81c0d269310df6e070349a4c437e381c0d26932d96c447e381c0c427ebedf6f97cbd5eaee77381c0c367eb81c0c327eb81c0c327f3bddee070308dfeef77b81c0c2380bc1e0e070308e06e070308a0ce070308a16e07030ca34e070310a690a85381c0c539e381c0c62a1381c0c62a3b81c0c72a5b81c0c62a7b81c0c62a9b81c0c52ab381c0c52acb81c0c42ae381c0c32afb81c0c32b1381c0c22b2381c0c22b3381c0c22b4b81c0c32b5b81c0c32b6b81c0c42b7381c0c62b8381c0c82b9381c0ca2b9b81c0cd2ba381c0d02bb381c0d42bbb81c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨0,8,320,352,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 27496 :=
  Segment.checked (readColumns 256 0x6f8e85d0e0700e89dee0700e89eae0700e49f4e0700e89fee0700e8a06e0700e8a0ee0700eca16e0700eca1ce0700f0a24e0700f4a2ae0700f8a30e0700fca36e070100a3ce070104a42e07010ca46e070110a4ce070118a50e070120a54e070128a58e070130a5ce070138a5ee070144a62e070150a64e070158a66e070164a68e070170a6ae070180a6ae07018ca6ae07019ca6ce0701aca6ce0701bca6ce0701cca6ee0701dca70e0701eca750d86b81c08039f4ca65269343e1ee070211681289444220e070225285278d381c08e3a14a226e070248e852987381c0973a1cde6f2b84b81c09c4a24b60ae070284e8d2d80b81c0a63a3cb5fce0702ace912b7d381c0b13a4ca5eee0702d8e95267a381c0bc3a5c89e0e07030ce991d76b81c0ca3a6c5dd0e07034ce9d111a742c69b061a6c00698fa1a5bd8694f21a53bc692ec1a43a868ee81a2b9c688e51a1b90682e31a038c67ce219e388674e219c38866ce219a388664e319839065ce4195b94650e7192ba0642e918ebac632ed18a3c061cf4181bf4586bf1672dc5c4e070379a8b5372381c0dc6cad4dcce07036db6d56ab2994b4574381c0b5274b81c0b6275381c0b7275b81c0b9276381c0bb276381c0bd276381c0c0276381c0c3275b81c0c6275381c0ca274b81c0cf273381c0d520000000000007a3905f2e0703749fae070364a00e070354a06e070344a0ae070334a0ee070328a10e07031ca12e070310a14e070304a16e0702f4a18e0702eca18e0702e0a1ae0702d4a1ae0702c8a18e0702c0a18e0702b8a16e0702b0a14e0702a8a12e0702a0a10e07029ca0ee070294a0ce07028ca0ae070288a06e070284a04e07027ca00e0702789fce0702749f8e0702709f4e07026c9eee0702689eae0702649e4e0702649dee0702609d8e07025c9d2e07025c9c8e07025c9be9716a25c59496172381c0de6325cde4e070361889737db81c0d065ac56297481b81c0ce672f178aa5525d612e0702f178aa5525d21ee0702f178aa55285429758a381c0bc5e25ce32e0702f1789738eb81c0bc5e25ce42e0702f17898392b81c0bc5e260e52e0702f57a99396381c09b297b81c09c299b81c09e29ab81c09f29c381c0a129db81c0a329eb81c0a529fb81c0a72a0b81c0a92a1b81c0ab2a2b81c0ae2a3b81c0b02a4381c0b32a5381c0b62a5381c0b92a5b81c0bc2a6381c0bf2a6381c0c22a6381c0c52a6381c0c92a5b81c0cc2a5b81c0d02a5381c0d32a4b81c0d72a4381c0db2a3380688e41a13a467eef19dbd866eff198428400000001d2e472381c0d437739dcee070340de2e874381c0d66b3311e8ea75381c0d56ab291eceb75b81c0d46a3211f0ec76381c0d46a31d1f4ed76b81c0d369b151f8ee77381c0d2693111fcef77b81c0d26930d200f078381c0d168b2994c25813c5e2e070308e08f279381c0c1383381c0c0284b81c0bf285b81c0be287381c0bd289381c0bc28b381c0bc28e381c0bc291b81c0bb296381c0bb29ab81c0bb29f381c0bb2a2b81c0bb2a5b81c0bb2a8381c0bb2aa381c0ba2ac381c0ba2ae381c0b92afb81c0b92b1381c0b82b2b81c0b72b4381c0b72b5b81c0b62b6b81c0b62b8381c0b62b9381c0b62ba381c0b62bbb81c0b72bcb81c0b82bd381c0b92be381c0bb2bf381c0bd2bfb81c0bf2c0b81c0c22c1381c0c52c1b81c0c92c2381c0cd2c2b81c0d22c2b81c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨8,16,320,352,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27526 :=
  Segment.checked (readColumns 256 0x72b81c03b26f8ec5d4e0700e89e0e0700e89eae0700e89f4e0700e89fee0700e8a06e0700e8a0ee0700eca14e0700f0a1ce0700f0a22e0700f4a2ae0700f8a30e0700fca36e070100a3ae070108a40e07010ca46e070114a4ae070118a50e070120a54e070128a58e070130a5ce07013ca60e070144a62e070150a64e070158a66e070164a68e070170a6ae070180a6ae07018ca6ae07019ca6ce0701aca6ce0701bca6ce0701cca6ee0701dca72e0701eca770d86b81c08039fcce672793c3e1ee070211683289444220e0702252853399cb259289449634e070239a852789b81c0923a1cf279359aca21ae07025d689379bcaa12e07027128b2c82381c0a13a34b202e070298e8f2c7eb81c0ac3a44a9f4e0702c4e95287b381c0b73a5c95e6e0702f4e992178381c0c43a6471d8e07032ce9b1673b81c0d53a743c69d091a6c1069afe1a63e0696f41a5bc0694ed1a4ba8690e81a3b9c68ce51a2390686e31a0b88680e119f380678e019d380670e019b380668e0199384660e1197388656e319439064ae5190b9c63ce818d3a862aec1883bc614f410066af45c6e070375a6ba372b81c0db6cae4dcee070371b8d76bb359ab9574b81c0b9275381c0ba275b81c0bb275b81c0bd275b81c0bf275b81c0c2275b81c0c5275b81c0c8275381c0cc274381c0d1272b81c0d7200000000000007ab805f2e0703689fae070358a00e070348a04e070338a08e07032ca0ae07031ca0ee070310a10e070304a12e0702f8a14e0702eca14e0702e0a16e0702d4a16e0702cca14e0702c0a14e0702b8a12e0702b0a10e0702a8a10e0702a4a0ee07029ca0ae070294a08e070290a06e070288a02e070284a00e07027c9fce0702789f8e0702749f4e0702709f0e07026c9ece0702689e6e0702649e2e0702649dce0702609d6e07025c9cee07025c9c6e0702589ba96168a5859096174381c0dc62258de8e070359869637eb81c0ce65ac56297482381c0ce672f178aa5525d614e0702f178aa5525d220e0702f1789738ab81c0bb5daa552a05026d369668d381c0bb5da58e3ce0702ed7696391b81c0bc5e25ce4ee0702f17897395381c0bd5ea64e5ce070268a62e07026ca68e070274a6ee070278a74e070280a78e070288a7ee070290a82e070298a86e0702a0a8ae0702a8a8ee0702b4a92e0702bca94e0702c8a98e0702d0a98e0702dca9ae0702eca9ce0702f8a9ce070304a9ce070310a9ce07031ca9ce07032ca9ce070338a9ae070348a98e070354a96e070364a94e070374a90e11a339c686ec1a03cc678fa19bc0c65f10100000071b81c0dc275395cae07034cddce773b81c0cf378ba1d0e07032cde8ea75381c0d56ab251eceb75b81c0d46a31d1f0ec76381c0d369b191f4ed76b81c0d369b151f8ee77381c0d2693111fcef77b81c0d26930d200f078381c0d168b09202f078381c0d168b2592c1581bc5e2e070341a0c86430160af279381c0c0383b81c0bf285381c0be286381c0bd287b81c0bc289b81c0bc28c381c0bb28f381c0bb293b81c0bb298b81c0bb29db81c0bb2a1b81c0bb2a5381c0bb2a7b81c0bb2a9b81c0bb2abb81c0bb2adb81c0ba2af381c0ba2b0b81c0b92b2381c0b82b3b81c0b82b5381c0b72b6b81c0b72b7b81c0b72b9381c0b72ba381c0b72bb381c0b82bc381c0b92bd381c0ba2bdb81c0bc2beb81c0be2bfb81c0c02c0381c0c22c0b81c0c62c1381c0c92c1b81c0ce2c2381c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨0,16,352,384,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 26225 :=
  Segment.checked (readColumns 256 0x1bc4016f0fc5d0e0700fc9dce0700fc9e6e0700fc9eee0700fc9f6e0700fc9fee0700fca04e0700fca0ce070100a12e070104a18e070104a1ee070108a24e07010ca2ae070114a2ee070118a34e07011ca3ae070124a3ee07012ca42e070130a48e070138a4ce070140a50e07014ca54e070154a58e07015ca5ce070168a5ee070170a62e07017ca62e070188a64e070198a66e0701a4a68e0701b4a68e0701c4a6ae0701d4a6ce0701e4a72e0701f4a7d0f87b81c0823a14a6531188b81c0864a2cae571289381c08b4a3cb65b2693482411389b81c0906a4c8626e070250e953f9fcd66b2186b81c0995a64de6f2284381c09e4a6cde6f2282381c0a44a749200e0702a4e9f257db81c0af3a8491f0e0702d4ea3237a381c0bb3a9481e0e070308ea71d76b81c0c93aa465d0e07034cea9141aa4386a9091aa40c6a6fc1a9bd86a4f01a93ac6a2e71a839069ee11a738069ae070374a98e070370a96e070368a92e070364a90e070360a8ce07035ca8ae070358a86e070354a82e070354a7ee070350a7ce070350a78e070350a74e070350a6ee070350a6ae070350a64e070354a5ee070358a56e07035ca50e070360a4ae070364a42e070368a3ce07036ca34e070374a2ce070378a22e118639060ae971381c0de372381c0dc272b81c0db273381c0d9273b81c0d9274381c0d8274b81c0d8274b81c0d7274b81c0db6db58dd2e07036db6d5374381c0db6db54dcee0703589cae07036480000000000000000000001cee0178381c0d427ab81c0ce27c381c0c927db81c0c427e381c0c127eb81c0be27eb81c0bc27eb81c0b927eb81c0b727eb81c0b527e381c0b327e381c0b127db81c0af27d381c0ad27cb81c0ab27c381c0aa27bb81c0a927ab81c0a7279b81c0a6278b81c0a5277b81c0a4276b81c0a3275381c0a2273b81c0a2271b81c0a126ea805a49f163a785829c15f26c5cee0703757c9a37a381c0d7612b95c9947eb81c0d064ac56298482b81c0ce672f178aa5525d616e0702f17897388b81c0bb5da58e2ce0702ed769538db81c0bb5da54e3ee0702ed7695392381c0bb5da58e50e0702f17897396381c098297b81c099299b81c09a29b381c09b29cb81c09d29e381c09e29f381c0a02a0b81c0a22a1b81c0a42a2b81c0a62a3b81c0a82a4b81c0aa2a5b81c0ac2a6b81c0ae2a7381c0b12a7b81c0b42a8381c0b72a8b81c0ba2a8b81c0bd2a9381c0c02a9381c0c32a9381c0c72a9381c0ca2a8b81c0ce2a8b81c0d12a8381c0d52a7b81c0d92a7381c0dd2a6384694e61a43b068af31a13e867d0419cc386611c1000071381c0dc274b81c0d3276b81c0ce278381c0ca279b81c0c727ab81c0c527bb81c0c327cb81c0c127d381c0c027e381c0bf27eb81c0d0682fcdfce070341a0bf37fb81c0d0682fcdfee070341a0bf380381c0d0682fce02f87c3c1e0e070341a0c8642fda04f97cbc5e2e0702fd204f97cbc5e2e0702fd206f178b81c0be3823c9e4e0702f8e0af279381c0be383bcde6e0702f8e12e0702f8a18e0702f8a24e0702f8a590683381c0bf39fc3e1ee070300e8d1389b81c0c13a5b81c0c32a8381c0c42aa381c0c52ac381c0c52ae381c0c52afb81c0c52b1381c0c52b2b81c0c42b4381c0c42b5381c0c42b6b81c0c42b7b81c0c42b8b81c0c42b9b81c0c52bab81c0c62bbb81c0c72bcb81c0c82bd381c0ca2be381c0cd2beb81c0d02bf381c0d52bfb81c0db2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨0,16,384,416,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 28532 :=
  Segment.checked (readColumns 256 0x6f9885be61174381c060276b81c05f278b81c05e27b381c05e27d381c05e27eb81c05d280b81c05d282b81c05d284381c05e285b81c05e287b81c05e289381c05f28ab81c05f28cb81c06028e381c06128fb81c062291381c063292b81c064294381c066295b81c067297381c069298b81c06a29a381c06c29bb81c06e29d381c07029e381c07229fb81c0752a0b81c0772a1b81c07a2a2b81c07d2a3b81c0802a4b81c0832a5b81c0862a6b81c0892a8381c08c2a9381c08f2a9b81c0932aab81c0972ab381c09c2ac47238e070280eb31c8e381c0a43ad4763ae0702a4eb71d8eb81c0ae3adc763ae0702cceb71d8ebf9fce0702e52b93d9ec7a3cff7fb81c0bf5ae4f67b1e8f3fdfeef77b81c0c56ae49e4ef376b81c0cc4ae4a250f572b81c0d54ae3d86b6f51adbbc6b4e11acb81c0db2acb81c0d62ac381c0d22abb81c0cf2ab381c0cc2aa381c0c92a9b81c0c72a9381c0c42a8b81c0c22a7b81c0c02a6b81c0bf2a5b81c0bd2a5381c0bb2a4381c0ba2a3381c0b92a2381c0b82a1381c0b72a0381c0b629eb81c0b529db81c0b529cb81c0b429b381c0b4299b81c0b4298381c0b3296b81c0b4294b81c0b5292b81c0b6291381c0b728f381c0b928d381c0ba28bb81c0bc289b81c0be287b81c0c1285b81c0c5283381c0ca281381c0cf27f381c0d427cb81c0d827a381c0db277b81c0db274381c0db272b81c0db272b81c0db272b81c0db272381c0db272381c0dc271b81c0dd2000000000000000077b81c0dc27c381c0d527eb81c0cf281381c0ca282b81c0c6284381c0c2285b81c0be286b81c0ba287b81c0b6288381c0b3288b81c0af288b81c0ac288b81c0a9288b81c0a7288b81c0a4288381c0a2287b81c0a0287b81c09e287381c09c286b81c09a285b81c098285381c096284381c094283b81c093282b81c091281b81c08f280381c08e27f381c08c27db81c08b27c381c08927ab81c088279381c087277381c085274b81c084271381c083269a045a8aa552009cce070375b080378b81c0d46a32190b0581fd5f0e07032190af579f91fee0702bd5e7e382b81c0af579f8e14e0702bd5e7e387b81c0af579f8e28e0701f8a30e0701fca38e070200a42e070204a48e070208a50e07020ca56e070210a5ce070218a62e07021ca68e070220a6ee070228a72e070230a76e070238a7ce07023ca80e070244a84e07024ca88e070254a8ce070260a90e070268a92e070274a94e070280a96e07028ca98e070298a9ae0702a4a9ce0702b0a9ee0702bca9ee0702c8a9ee0702d4aa0e0702e0aa0e0702ecaa0e0702f8a9ee070308a9ee070314a9ce070320a9ce070330a9ae07033ca98e07034ca96e07035ca92e07036ca90e01a33a8688f51a13f067f0219e421c0de29bc39cce070358e651474381c0d1394475d4e070338dd8e07032c9dce0703209dee0703189e0e0703149e2e0703109e4e07030c9e4e07030c9e4e07030c9e6e0703109e6e0703149e6e07031c9e6e0703209e6e0703289e8e0703309e8e07035daecd379b81c0cd279b81c0cd279b81c0cd279b81c0cd279b81c0cd279b81c0cd279b81c0cd279381c0ce279381c0cf278b81c0d0278b81c0d0279381c0d127bb81c0d2295c160ae07034ce650984b81c0d239bb81c0d129db81c0cf29fb81c0cd2a1381c0cc2a2b81c0cb2a4381c0ca2a5b81c0ca2a6b81c0c92a8381c0ca2a9381c0cb2aa381c0cc2ab381c0cd2ac381c0d02ad381c0d22ae381c0d62aeb81c0db2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨0,16,384,416,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 27965 :=
  Segment.checked (readColumns 256 0x6f9605be57173b81c056276b81c056278b81c05527ab81c05527cb81c05527eb81c055280381c055282381c055283b81c055285381c055286b81c056288b81c05728a381c05728bb81c05828d381c05928eb81c05a290381c05c291b81c05d293381c05f294b81c060296381c062297b81c064298b81c06629a381c06829bb81c06a29cb81c06c29e381c06f29f381c0722a0381c0752a1381c0782a2b81c07b2a3b81c07e2a4b81c0812a6381c0852a7381c0882a8381c08c2a9381c08f2aa46a34e070250ead1b8db81c0983abc6e36e070274eb11c8e381c0a23acc7238e070298eb51d8eb81c0ac3ad4763afe7f381c0b14adcf2791d8ebf9fce0702dd6b73c9e4763afe7f3d9ecef77b81c0bd7adcb65aff78b81c0c34ae4ba5d0075b81c0cb4ae405cce070350eb8ff1ae3f06b6f61adbb06b4e21acb81c0dd2acb81c0d92ac381c0d52abb81c0d22ab381c0cf2aab81c0cd2aa381c0cb2a9381c0c82a8b81c0c72a7b81c0c52a7381c0c32a6381c0c22a5381c0c02a4b81c0bf2a3b81c0be2a2b81c0bd2a1b81c0bc2a0b81c0bc29f381c0bb29e381c0bb29d381c0ba29bb81c0ba29a381c0ba298b81c0bb296b81c0bc295381c0bd293381c0be291b81c0bf28fb81c0c128e381c0c228c381c0c428a381c0c7288381c0cb286381c0d0283b81c0d4281b81c0d727f381c0d927cb81c0da279b81c0da276b81c0d9273b8dc6e070364dcce0703649cce0703689cce0703689cae07036c9c8e070370800000000000000000001dce07036c9eae0703489f4e0703309fce07031ca02e07030ca08e0702f8a0ae0702e8a0ce0702dca0ee0702d0a0ee0702c4a0ee0702bca0ee0702b0a0ee0702a8a0ee0702a0a0ce070298a0ae07028ca08e070288a06e070280a04e070278a00e0702709fee0702689fae0702649f6e07025c9f2e0702589ece0702509e8e07024c9e2e0702489dae0702409d2e07023c9c8e0702349b08c16722c59a89173381c0dd692b95c89479381c0d56ab2994b45a2793c8867d381c0ca652d16887480381c0ca652cd6686483b81c0b359a18e18e0702cd6685388b81c0b359a14e2ce0702cd668538db81c08628fb81c086291b81c087293b81c088295b81c089297381c08b298b81c08c29a381c08d29bb81c08f29d381c09029eb81c09229fb81c0942a0b81c0962a2381c0982a3381c09a2a4381c09c2a4b81c09e2a5b81c0a02a6b81c0a32a7381c0a62a7b81c0a92a8381c0ac2a8381c0af2a8b81c0b12a9381c0b52a9381c0b82a9381c0bb2a9b81c0be2a9b81c0c12a9381c0c42a9381c0c82a8b81c0cb2a8b81c0cf2a8381c0d22a7b81c0d62a6b81c0da2a6381c0de2a5390692ed1a3bdc688ff1a141867d0e19c45dc4e070374e552773b81c0d5375381c0cf276381c0cc277b81c0c8278381c0c6279381c0c4279b81c0c227ab81c0c027b381c0c027b381c0bf27bb81c0bf27c381c0c027c381c0c027c381c0c127cb81c0c227cb81c0c427cb81c0c527cb81c0d369b18df2e070351a8ce6731d1f2e0703209f2e0703209f2e0703209f0e0703209f0e0703209f0e0703209eee0703249eee0703289ece07032c9eceb75b81c0cc37c381c0cd299451f8e070338e730c86381c0cf39f43e1ee070340e871188b81c0d03a3b81c0cf2a5381c0ce2a6b81c0cd2a8381c0cc2a9b81c0cc2ab381c0cb2ac381c0cb2ad381c0cb2aeb81c0cc2afb81c0cd2b0381c0ce2b1381c0d02b2381c0d32b2b81c0d62b3b81c0db2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨0,16,416,448,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 28378 :=
  Segment.checked (readColumns 256 0x6f9b05be6b173381c069275381c068277381c067279381c06727ab81c06627cb81c06527e381c06527fb81c065281381c065283381c065284b81c065286381c065287b81c065289381c06628ab81c06728cb81c06728e381c06828fb81c069291381c06a292b81c06b294381c06d296381c06e297b81c070299381c07129ab81c07329c381c07629d381c07829eb81c07b29fb81c07d2a0b81c0802a2381c0832a3381c0852a4381c0882a5b81c08b2a6b81c08f2a7b81c0922a8b81c0952a9b81c0992ab381c09c2abc6e36e070280eb31c8e381c0a43adc763ae0702a4eb91e8f381c0ad3aec7a3ce0702c8ebd1f8fbfdfee0702dd2bd1f8fbfdfee0702f52bf3f9fc7e3eff7fb81c0c45afca250f177b81c0cb4afca652f372b81c0d54afcaa54f52afbd06beed1af3806bce070364abae070350ab8e070340ab8e070330ab6e070324ab4e070318ab2e07030cab0e070300aace0702f8aaae0702f0aa8e0702e4aa4e0702dcaa0e0702d4a9ee0702d0a9ae0702c8a96e0702c0a92e0702bca8ee0702b8a8ae0702b0a86e0702aca80e0702a8a7ce0702a4a76e0702a0a70e07029ca6ae07029ca64e07029ca5ee0702a0a56e0702a0a50e0702a0a48e0702a4a42e0702a8a3ae0702aca34e0702b0a2ce0702b8a24e0702c0a1ce0702c8a14e07032994b4383b81c0cc662e0e06e07033d9ebd37fb81c0c727db81c0d027bb81c0d5279b81c0d8277b81c0da275b81c0db273b81c0dc272381c0dd200000000000000000000000078381c0d227bb81c0cb27db81c0c527f381c0c0280381c0bc280b81c0b8281381c0b5281b81c0b2281b81c0af281b81c0ac281b81c0a9281b81c0a7281b81c0a4281381c0a2280b81c0a0280381c09e27fb81c09c27eb81c09a27e381c09827d381c09627bb81c09427ab81c092279381c090277b81c08f275b81c08d273b81c08b2702285a488169ab55a87273381c0dd6ba18de0e070355aaca652cd668557bb81c0c964ac9648447eb81c0b25920ce06e0702c56282384381c0b158a08e1ae0702c56282389381c08228b381c08228db81c08328fb81c083291b81c084293b81c084295381c085297381c086298b81c08729ab81c08829c381c08929db81c08a29eb81c08b2a0381c08d2a1381c08f2a2381c0912a3b81c0922a4b81c0942a5381c0972a6381c0992a6b81c09c2a7b81c09e2a8381c0a12a8b81c0a42a9381c0a72a9b81c0aa2aa381c0ad2aa381c0b02aab81c0b32aab81c0b62ab381c0ba2ab381c0bd2ab381c0c02ab381c0c42aab81c0c72aab81c0cb2aa381c0ce2aa381c0d22a9b81c0d62a9381c0db2a8b846a0ee1a73d869afc1a5bfdc0de2a4492490173381c0d44a3492490275381c0ce4a1c8e470376b81c0ca4a0415e0e070318e7b067a381c0c239d425ece0702fce6f0c7cb81c0bd399c41f6e0702e8e59167e381c0b837eb81c0b727eb81c0b527eb81c0b427eb81c0b427e381c0b327db81c0b327d381c0b327cb81c0b327c381c0b427bb81c0b627ab81c0b827a381c0ba27a381c0be279b81c0c3279b81c0c7279381c0cb279381c0d76bb49a4cd478b81c0ce278b81c0cf278381c0d0277b81c0d0277b81c0d1277381c0d2276b81c0d3276381c0d4276381c0d5275b81c0d6294c3dd4e07035ce630475b81c0d839b3e1e0e070364e750d86b81c0d839f381c0d72a0b81c0d52a2381c0d52a3b81c0d42a5381c0d42a6381c0d52a7381c0d62a8381c0d92a9381c0dc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨0,16,416,448,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 27533 :=
  Segment.checked (readColumns 256 0x1bc6116f9805cce07017c9d4e0701789dce0701749e2e0701749eae0701709f0e0701709f6e0701709fce070170a02e070170a08e070170a0ee070170a14e070170a1ae070174a20e070178a26e070178a2ce07017ca32e070180a38e070188a3ee07018ca44e070190a4ae070198a50e07019ca56e0701a4a5ce0701aca62e0701b4a68e0701c0a6ce0701c8a72e0701d4a76e0701e0a7ce0701eca80e0701f8a86e070204a8ce070210a90e07021ca96e07022ca9ce070238aa0e070248aa7198cb81c0953aac6a34e070264eaf1b8db81c09d3acc7238e070284eb51d8eb81c0a63adc763ae0702a8ebb3d9ec7a3cff7fb81c0b05aec7a3cff7fb81c0b54af4fa7d1f8fbfdfee0702f16bf2d96bf1e4e0703092bf2e973f9d6e0703292beff73381c0d43b03f86c0fb1afbd06bee91afb806bce070368abce070358abae070348ab8e07033cab6e070330ab4e070324ab2e070318ab0e070310aaee070304aace0702fcaa8e0702f4aa6e0702ecaa2e0702e8a9ee0702e0a9ce0702d8a98e0702d4a94e0702d0a90e0702cca8ce0702c8a88e0702c4a84e0702c0a7ee0702bca78e0702b8a72e0702b8a6ce0702b8a66e0702b8a5ee0702bca58e0702bca52e0702c0a4ae0702c4a44e0702c8a3ce0702cca34e0702d4a2ce0702dca24e0702e8a1ce0702fca14e070314a0ce070330a04e0703409fce0703509f4e07035c9eae0703609e2e0703649dae0703689d2e07036c9cae07037080000000000000000000000000001d6e0703449e0e0703289e6e0703149ece0703049eee0702f49f0e0702e49f2e0702d89f4e0702cc9f4e0702c09f4e0702b89f2e0702ac9f0e0702a49f0e07029c9ece0702949eae07028c9e6e0702849e4e07027c9dee0702749dae07026c9d4e0702689cce0702609c09616a25059892165a445cce0703759eaf57a3d1e2e070359acd168b3198b75ba8d468e77cb81c0cc662dd6e8d47fb81c0cb65ad96c8c482b81c0b55aa28e14e0702d56a8a388381c0b55aa24e28e0702d56a8938cb81c0b55aa24e3ae070224a44e070228a4ce070228a54e07022ca5ae07022ca62e070230a6ae070234a70e070238a76e07023ca7ce070240a82e070244a86e07024ca8ce070254a90e07025ca94e070260a98e070268a9ce070274a9ee07027caa2e070288aa4e070290aa6e07029caa8e0702a8aaae0702b4aace0702c0aaee0702ccaaee0702d8ab0e0702e4ab0e0702f0ab0e0702fcab0e07030cab0e070318ab0e070324aaee070334aaee070344aace070354aaae070364aa8e070374aa6e31a93b46a0f71a7bf869b051a5429c4e070374e8f1073b81c0d33a1c51d4e070334e7f1976b81c0c839cc79e0e070310e612679381c0c037a381c0bd27b381c0ba27c381c0b827cb81c0b627d381c0b427db81c0b327db81c0b127db81c0b027db81c0b027db81c0b027db81c0b027db81c0b027d381c0b127d381c0b227d381c0b427cb81c0b627cb81c0b927cb81c0bd27c381c0c027c381c0c427bb81c0d46a31cdece0703249eae0703289eae07032c9e8e0703309e6e0703349e4e0703389e2e07033c9e0e0703449dee070348a6b1677381c0d339dc35dae070350e810577381c0d53a23ede4e07035ce91148a3e9f4e07035d297158ab81c0d73a745e2ee070358ea2e070354aa6e070354aaae070354ab0e070358ab4e07035cab6e070364abb1e8f381c0dc3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨0,16,384,416,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 27322 :=
  Segment.checked (readColumns 256 0x1bc4f16f9385cee0701349d8e0701349e2e0701309eae0701309f0e0701309f8e0701309fee070130a06e070130a0ce070134a12e070134a18e070138a1ee07013ca24e070140a2ae070144a2ee070148a34e07014ca3ae070150a40e070158a44e070160a4ae070164a50e07016ca54e070174a5ae07017ca5ee070184a64e070190a68e07019ca6ce0701a8a70e0701b4a74e0701c0a78e0701cca7ee0701d8a84e0701e4a8ae0701f4a90e070200a96e070210a9ce070220aa1188c381c08c3a946632e070240ea91a8d381c0953aac6a34e070268ead1b8db81c09f3abc6e36fd7eb81c0a44ac4ea751c8e4361afe7f381c0a96accc2610881381c0af4accca650b7d381c0b54ad4ce670d7ab81c0bb4adc39e0e070308eb70d75b81c0ca3adc2dcee07034ceb9071ae40c6b6fd1adbd46b6ec1ad3946b2e01acb81c0dc2ac381c0d92abb81c0d62ab381c0d32aab81c0d12aa381c0cf2a9b81c0cd2a9381c0cb2a8381c0c92a7b81c0c82a6b81c0c72a5b81c0c52a4b81c0c42a4381c0c32a3381c0c22a2381c0c22a1381c0c12a0381c0c129f381c0c029db81c0c029c381c0c029ab81c0c1299381c0c1297381c0c2295b81c0c3294381c0c4292381c0c6290b81c0c728eb81c0c928cb81c0cc28ab81c0cf288b81c0d3286b81c0d6284381c0d8281b81c0da27f381c0d927cb81c0d8279b81c0d8276399cce070360dd0e472381c0d8373b81c0d8273b81c0d9273381c0da272381c0dc2000000000000000000000000077b81c0d227a381c0cb27bb81c0c627cb81c0c327d381c0bf27db81c0bc27e381c0b927e381c0b627e381c0b427e381c0b127e381c0af27db81c0ad27db81c0ab27d381c0a927cb81c0a727bb81c0a527b381c0a427a381c0a2279381c0a1278381c09f277381c09e275b81c09d273b81c09b271b81c09a26e26059c9716425458a94173b81c0dd642b95c93479b81c0d766ac1609247db81c0cd66ae572a552a45604e07033198b85c241210e0702e1708f387381c0b75ba38e28e0702dd6e8d38cb81c0b75ba34e3ae0702dd6e8d391381c0b75ba34e4ce070238a54e07023ca5ce070240a62e070244a6ae070248a70e07024ca76e070254a7ae070258a80e070260a84e070268a8ae070270a8ee070274a92e07027ca96e070284a9ae070290a9ee070298aa0e0702a4aa2e0702b0aa4e0702b8aa6e0702c4aa8e0702d0aa8e0702dcaaae0702e8aaae0702f4aaae070304aaae070310aaae07031caaae070328aa8e070338aa6e070348aa6e070354aa2e070364aa0e070374a9ee21a6ba0696ef1a4be068d011a1c246811119d46c5c4e0703749d0e07034c9d8e0703389dee0703249e2e0703189e6e07030c9eae0703009eee0702f89f0e0702f49f2e0702f09f4e0702ec9f6e0702ec9f8e0702ec9f8e0702ec9fae0702f09fae0702f09fce0702f49fce0702fc9fce070341a0c037f381c0d168b04dfce070345a2ca653091fce070345a2ca653091fce07030c9fae07030c9fae07030c9fae07030c9f8e0703109f8f57abb9dce0703151f8ee77381c0c637e3b9dce07031ce6f217f381c0c93a044e04e070328e8b1289381c0cb3a54562ae070334e9d178bb81c0ce3a946632e070338eab1a8d381c0ce3ac381c0ce2adb81c0cd2aeb81c0cd2b0381c0cc2b1381c0cc2b2381c0cc2b3381c0cd2b4381c0cd2b5381c0cf2b6381c0d02b6b81c0d32b7b81c0d62b8381c0db2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)

def b29 : Box := ⟨0,16,416,448,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b29c0 : Segment b29 0 256 26819 :=
  Segment.checked (readColumns 256 0x1bc5716f1585cce0701549d4e0701509dae0701509e2e07014c9e8e07014c9eee07014c9f4e07014c9fae07014ca00e07014ca04e07014ca0ae07014ca10e070150a16e070154a1ae070158a20e07015ca26e070160a2ae070164a30e070168a36e070170a3ae070174a40e07017ca46e070184a4ae07018ca50e070194a56e07019ca5ae0701a8a5ee0701b4a62e0701c0a66e0701cca6ce0701d8a72e0701e4a78e0701f0a80e070200a86e07020ca8ee07021ca97158ab81c08a3a745e2ee070238ea1188c381c0923a9c6632e070258eab1a8d381c09a3abd2291399cc6e36e0702796b11c8e3f9fce07028d2b53b9dc763afe7f381c0a85adcf2791d8ec361afe7f381c0ad6ae4ca65087e381c0b34aecce670a7b381c0ba4af42de0e070304ebf0b76381c0c93afc25cee07034cec1051b04046c0fb1afbc86bee81afb846bce070370abce070364abae070354abae070348ab8e07033cab6e070330ab4e070328ab2e070320ab0e070314aace07030caaae070304aa6e070300aa4e0702f8aa0e0702f0a9ee0702eca9ae0702e8a96e0702e4a92e0702e0a8ee0702dca8ae0702d8a84e0702d4a80e0702d0a7ae0702d0a74e0702d0a6ce0702d4a66e0702d4a60e0702d4a5ae0702d8a52e0702dca4ce0702e0a44e0702e4a3ce0702eca34e0702f8a2ce07030ca24e070320a1ce070330a14e070340a0ce07034ca02e0703549fae07035c9f0e07035c9e6e0703609dee0703649d6e0703689cee0703708000000000000000000000000000000001c4e0703489cee07032c9d4e0703149d8e0703049dae0702f49dce0702e89dce0702dc9dce0702d49dae0702cc9d8e0702c09d6e0702b89d4e0702b49d0e0702ac9cce0702a49c6e07029c9bca516a28c592a116227c5829d173b81c0dd61a70de4e07036192b2592691f4e0703399cbc5e2a95498580b81c0ce672ed7696483b81c0ba5d250e1ae0702e97493389381c0b95ca44e2ee0702e5729138e381c0b85c240e40e0702e17090392b81c090294b81c091296b81c091298b81c09229a381c09229c381c09329db81c09429f381c0952a0b81c0962a2381c0972a3b81c0992a4b81c09b2a5b81c09c2a6b81c09e2a7b81c0a02a8b81c0a22a9b81c0a52aa381c0a82aab81c0aa2ab381c0ad2abb81c0b02ac381c0b32acb81c0b52acb81c0b82ad381c0bc2ad381c0bf2adb81c0c22adb81c0c52ad381c0c82ad381c0cc2ad381c0d02acb81c0d32ac381c0d72abb81c0db2ab3806aae61aa3b86a4f71a8c0069f071a64386911571381c0dd3a2475d0e070348e7b2676381c0cb377b81c0c6279381c0c227a381c0be27b381c0bb27c381c0b827d381c0b527db81c0b327e381c0b127eb81c0af27eb81c0ae27f381c0ad27f381c0ac27fb81c0ac27fb81c0ac27fb81c0ac27fb81c0ac27fb81c0ad27fb81c0af27f381c0b127f381c0b327f381c0b627eb81c0ba27eb81c0bd27e381c0d068300df6e070349a4c337d381c0d369b3198c964b155f2e07031c9f0e0703209eee0703249ece0703289eae070330a672b7a381c0cd39fc75e4e07033ce8b1578b81c0d03a5435e0e070348e9d0678b81c0d33a8bf5e8e070354ea91a8d3f5fae0703592af1b8dbf5fae0703592b51d8eb81c0d63ae47a3ce070358ebd1f8fb81c0d63b0c8240e070358ec52190b81c0d63b248a44e07035cecd2391b81c0d93b3c8e470180b81c0dd4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b29_ok : Covered b29 := finish b29c0 (by decide)

def b30 : Box := ⟨0,16,384,416,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b30c0 : Segment b30 0 256 26402 :=
  Segment.checked (readColumns 256 0x6f1185bc45173b81c044276381c044278381c04427a381c04427c381c04427db81c04427f381c044280b81c044282381c045283b81c045285381c046286b81c047287b81c048289381c04928a381c04b28bb81c04c28cb81c04d28e381c04f28f381c051290381c053291381c055292381c057293381c059294b81c05c295381c05e296381c061296b81c064297381c067297b81c06b298381c06e299381c07229a381c07529bb81c07929e43a1ce0701f0e851188b81c0803a3cb65b1389b81c0844a5cc261158ab81c0884a6cc6632391c5a2ce07023569f48a4506833399c964b178bb81c0927a8d0a85349a49a4d1f8fc6230fc7e381c0978a94d66b1986b81c09c4aa4de6f1a83b81c0a14aace2711b81381c0a74ab475fae0702b0eaf1e7cb81c0b33ac475eae0702e4eb31b78b81c0c03ad461dae070320eb51474381c0d23adc3c6b70a1adc106b6fe1adbd86b4ee1ad3a06b2e41acb806b0e070374ab0e070368aaee070360aace070354aaae07034caa6e070348aa4e070340aa2e070338a9ee070334a9ce07032ca98e070328a96e070324a92e070320a8ee07031ca8ae07031ca86e070318a82e070318a7ee070318a78e070318a72e070318a6ce070318a66e07031ca60e070320a58e070320a52e070324a4ae07032ca44e070330a3ce07033ca34e070348a2ce070354a24e07035ca1ae070364a10e070364a06e0703609fce07035c9f0e07035c9e2e874381c0d7376399cce07035cdd4e572b81c0d7374381c0d8273b81c0d9272b81c0db2000000000000000000000000000000703605cee07033c9d4e0703289d8e0703189dae0703089dce0702fc9dee0702f09dee0702e49dee0702dc9dce0702d49dae0702cc9d8e0702c49d6e0702c09d4e0702b89d0e0702b49cae0702b09c6e0702ac9beaa16c2a4596a8160a9857aa415d28c5cee07037572a137a381c0d85ea80df8e0703458cb259279208e07033d9ebe5f2b55aa45226da14e0702f57aab55a894499588381c0bc5e25ce2ce0702ed769638db81c0bb5da54e40e0702e97494392b81c0ba5d250e52e0702e97494396b81c095298b81c09629a381c09729c381c09829db81c09929f381c09a2a0b81c09c2a1b81c09d2a3381c09f2a4381c0a12a5381c0a32a6381c0a52a7381c0a72a8381c0a92a9381c0ac2a9b81c0ae2aa381c0b12aab81c0b42ab381c0b72abb81c0ba2abb81c0bd2ac381c0c02ac381c0c32ac381c0c62ac381c0ca2ac381c0cd2abb81c0d12ab381c0d42ab381c0d82aa381c0dc2a9b806a4e51a83ac69cf21a5be8693031a2c306831419e47841c4e0703709d2e0703489dae0703309e0e07031c9e6e07030c9eae0703009f0e0702f49f4e0702ec9f6e0702e49fae0702e09fce0702dc9fee0702d8a00e0702d8a00e0702d8a02e0702d8a02e0702dca04e0702e0a04e0702e0a04e0703359aba381381c0ce672ece04e0703399cbc381381c0cf67b198cbd481381c0be281381c0be281381c0be280b81c0bf280be1f0f078381c0c0480be1f0f078381c0c1480bc1e0e070308e732e813c5e2e07031128b1e82381c0c53a644216e070318ea1188c381c0c83aac6a34e070328eb11c8e381c0cb3ae47a3ce070330ebf1f8fb81c0cd3b148642e070334ecae070334acee070334ad4e070334ad8e070334adce070334ae0e070338ae4e070338ae6e07033caeae070344aeee07034caf0e07035caf32c96381c0db3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b30_ok : Covered b30 := finish b30c0 (by decide)

def b31 : Box := ⟨0,16,416,448,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b31c0 : Segment b31 0 256 28394 :=
  Segment.checked (readColumns 256 0x1bc4d16f1305cce0701309d4e07012c9dae0701289e2e0701289e8e0701289eee0701289f4e0701289fae0701289fee070128a04e070128a0ae07012ca10e07012ca14e070130a1ae070134a20e070138a26e07013ca2ae070140a30e070148a36e07014ca3ae070154a40e07015ca46e070160a4ce070168a52e070170a58e07017ca5ee070188a62e070194a68e0701a0a6ee0701aca74e0701b8a7ae0701c4a82e0701d4a8ae0701e0a93148a381c07c3a645a2ce0701fce9f178bb81c0833a8c6230e07021cea91a8d381c08b3ab51e8f389c46e36e07023d6b149a4cea751c8e381c0935ad4ee771d8eb81c0984ae4f67b1e8f3fdfee0702756bb3d9ec7a3cff7fb81c0a25afc7e3eff7fb81c0a84b04d66b0a80381c0ae4b0c39f2e0702d4ec30e7a381c0bc3b1435dce070314ec50a74b81c0d03b1c186c7011b1bec6c6f31b1bac6c4e51b13806c2e070370ac2e070360ac0e070354abee070348abee070340abce070334abae07032cab6e070320ab4e070318ab2e070310aaee07030caace070304aa8e0702fcaa6e0702f8aa2e0702f4a9ee0702eca9ae0702e8a96e0702e4a92e0702e4a8ee0702e0a88e0702dca82e0702dca7ce0702dca76e0702dca70e0702e0a6ae0702e0a64e0702e4a5ce0702e4a56e0702e8a4ee0702f0a46e0702f8a3ee070308a36e070318a2ee070328a26e070338a1ee070344a14e070350a0ce070354a02e0703549f8e0703589eee0703589e4e07035c9dce0703609d2e07036c8000000000000000000000000000000000001b8d1171381c0c9272381c0c4273381c0c0273381c0bc273b81c0b9273381c0b6273381c0b4272381c0b2271b81c0b02702b85baac16c2a859ea8163298584a315ea885d0e07037178a137a381c0d76027cdf8e07034194b45a279206e07033d9ebe5f2b55aa45226da14e0702f57aab55a894499588381c0bc5e260e2ae0702ed769638d381c0bb5da54e3ee0702e97494392381c0ba5d250e50e070250a5ae070250a62e070250a6ae070254a70e070254a78e070258a7ee07025ca84e070260a8ae070264a90e070268a96e070270a9ae070274a9ee07027caa2e070284aa6e07028caaae070294aaee0702a0ab0e0702a8ab2e0702b4ab4e0702c0ab6e0702c8ab8e0702d4abae0702e0abae0702ecabce0702f8abce070308abce070314abce070320abce07032cabce07033cabce07034cabae070358ab8e070368ab8e01adb906b4e91ac3c06aef71aabf86a9051a8c3069d1471b81c0dc3a546dd4e070338e8b2377b81c0c739ecb5e6e070304dece0702f09f2e0702e09f8e0702d09fce0702c0a00e0702b4a04e0702aca06e0702a0a08e070298a0ae070294a0ce07028ca0ce070288a0ee070280a0ee07027ca0ee070278a0ee070274a0ee070270a0ee070270a0ee07026ca0ee070264a0ce070254a0ce0702dd6e8e382b81c0b359a18e08e07032592b25929d4e9b4da0da04e07032d96b64ea0d202e0703399cbb4c20d200e07033d9ec763af92a8357fb81c0c149a10dfae07030924843a0ca5f8e07031120854a4481f6e0703191e874a6c69f2e070320ea3137c381c0ca3aac35eef178badd6e0703316b1077bbadd6e0703392b6fd7d381c0d03af47e3eff7fb81c0d24b0c82410080381c0d44b1c86430080381c0d54b2c8a450180b81c0d54b3c8e46e070358ed32492381c0d63b5c964ae070358edb2693381c0d63b7c9e4ee07035cee12894381c0d93b8ca2510482381c0dd4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b31_ok : Covered b31 := finish b31c0 (by decide)

def b32 : Box := ⟨0,16,416,448,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b32c0 : Segment b32 0 256 28253 :=
  Segment.checked (readColumns 256 0x1ba4916f1205cce07011c9d4e0701189dae0701189e0e0701149e6e0701149ece0701149f2e0701149f8e0701149fee070118a02e070118a08e07011ca0ee07011ca12e070120a18e070124a1ce070128a22e07012ca28e070134a2ce070138a32e070140a36e070144a3ce07014ca40e070154a46e07015ca4ae070164a50e070170a54e07017ca58e070188a5ce070194a60e0701a0a64e0701aca6ae0701bca74e0701c8a7f0f87b81c0763a2c4a24e0701e4e93148a381c07d3a645a2ce070204e9f178bb81c0853a950e87359ac6632e0702256a945a2cde6f1a8d381c08d5abce6731b8db81c0924accea751c8e381c0964adcf2791d8ebf9fce07026d6bb1e8f43a1cff7fb81c0a15af4e2711282381c0a64afc55fce0702b4ec1157cb81c0b43b0c4de8e0702f0ec51177b81c0c43b1439d2e070340ec7091b1c106c6fe1b1bdc6c6ef1b1ba46c4e41b13806c2e070370ac2e070360ac0e070354abee07034cabee070340abce070338ab8e07032cab6e070324ab4e07031cab2e070318aaee070310aace070308aa8e070304aa6e0702fcaa2e0702f8a9ee0702f4a9ae0702f0a96e0702eca92e0702e8a8ce0702e8a86e0702e8a80e0702e8a7ae0702e8a74e0702e8a6ee0702e8a68e0702eca60e0702f0a5ae0702f0a52e0702f8a4ae070304a42e070310a3ae070324a32e070330a2ae070340a22e070348a18e070350a0ee070354a06e0703549fce0703549f2e0703589e8e07035c9dee0703609d2e07036880000000000000000000000000000000000000001b0cc16e3185bac216eafc5babc16dae85b0b816a2dc598b6160ad4572b415b2c441d0e0703709e8e07035c9fae0703497ab359aa1208e070345a2ca6530984b359aad56a3785b81c0c0602c160a854281622e0702fd7e9d38b381c0be5f26ce38e0702f57a99390381c0bc5e260e4ae0702f17897395381c0bc5e25ce5ce07025ca64e070260a6ce070260a74e070260a7ae070264a82e070264a88e070268a8ee07026ca94e070274a98e070278a9ee070280aa2e070288aa6e070290aaae070298aaee0702a0ab0e0702a8ab4e0702b4ab6e0702c0ab8e0702c8abae0702d4abce0702e0abce0702ecabee0702f8abee070304ac0e070310ac0e070320ac0e07032cabee070338abee070348abee070358abce070368abae070378ab8e21adba06b4ed1acbd06aefb1ab4086a9091a8c4069d1871b81c0db3a4c85d6e070338e852a78381c0c6379b81c0c027bb81c0bb27d381c0b627eb81c0b227fb81c0af280b81c0ac281b81c0a9282b81c0a7283381c0a4283b81c0a2283b81c0a1284381c09f284b81c09e284b81c09d284b81c09b284b81c09a284b81c099284b81c098284b81c096284b81c094284381c08f284381c0b45a21ce0ee0702c16080383381c0c8642bd5e7d482381c0c964ac5407d481b81c0cc662e1367c481381c0ce673158abc4c1ed602e0702fd2c7b3a04c5fee0703052a7b4a4c9dfce07030d2a7b4a7c81f8e0703152a7b4a9c65f6e07031d2a7b4abc4df2e0703252a7b4adc35f0f2793b1d8e07032d2a7c6af41df0ec76381c0cd4b1f56c3209040200f87c3c1e0e07033d2c7e7b1c86430080381c0d14aa016cd2391c0602e07034d26825b4492490281381c0d44821d6d52592c0a04e0703552d92693381c0d63b749e4ee070358ee12894381c0d63b94a652e07035cee72994b81c0d83bacaa54e070364eed2b95c160af279381c0dd5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b32_ok : Covered b32 := finish b32c0 (by decide)

def b33 : Box := ⟨0,16,448,480,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b33c0 : Segment b33 0 256 28510 :=
  Segment.checked (readColumns 256 0x1bc7b16f1e45c8e0701dc9cee0701d49d4e0701d09d8e0701c89dee0701c49e4e0701c09eae0701bc9f0e0701bc9f6e0701b89fae0701b8a00e0701b8a06e0701b4a0ce0701b4a12e0701b8a18e0701b8a1ee0701b8a26e0701bca2ce0701c0a32e0701c0a38e0701c4a40e0701c8a46e0701cca4ee0701d4a54e0701d8a5ce0701e0a62e0701e8a68e0701f4a6ce0701fca72e070208a76e070210a7ce07021ca82e070228a86e070230a8ce07023ca90e070248a96e070254a9ae070260aa0e070270aa4e07027caa91a8d381c0a33ab46e36e07029ceb11c8e381c0ab3acc7238e0702bceb71d8eb81c0b43ae47a3cff7fb81c0b94aec7a3cff7fb81c0be4af4fa7d1f8fbfdfee0703116bf289443218fe7f3ddeef47a3c5dce0703322bf2994bcdcce0703552c12a953d4ac2f41b0bb46c2e070378ac0e070360ac0e07034cabee07033cabee07032cabce07031cabae070310ab8e070304ab6e0702f8ab4e0702ecab2e0702e0ab0e0702d8aace0702ccaaae0702c4aa6e0702bcaa4e0702b4aa0e0702aca9ce0702a4a98e07029ca94e070298a90e070290a8ce07028ca88e070284a82e070280a7ee07027ca78e070278a70e070278a6ae070278a64e070274a5ee070274a58e070274a50e070274a4ae070278a42e070278a3ae07027ca34e070280a2ce070284a24e070288a1ce07028ca14e07030d86a5383381c0c46229ce04e0703158aa937f381c0c763ab4df4e07032592b237b381c0cd66ae4de2e0703589d8e0703689cee070374800000000000000000000000000000001d0e0703409dae0703209e2e0703089e6e0702f89e8e0702e89eae0702d89ece0702cc9ece0702bc9eae0702b49eae0702a89e8e07029c9e6e0702949e4e0702889e0e0702809dce0702749d6e07026c9d0e0702649c8e0702589b4941682485a0b0582409cae070379a88f377b81c0d66b33198b75ba355ece07032d96b65b22d1f8e07032d96b55aa29202e0702d56a89383381c0b45a220e16e0702d16888388381c0b45a21ce28e07021ca30e07021ca38e070220a40e070220a48e070220a50e070224a56e070224a5ee070228a64e070228a6ce07022ca72e070230a78e070234a7ee070238a82e070240a88e070244a8ee070248a92e070250a96e070254a9ae07025ca9ee070264aa2e070270aa4e07027caa6e070284aaae070290aace07029caaee0702a8ab0e0702b4ab2e0702c0ab2e0702ccab4e0702d8ab4e0702e4ab4e0702f4ab6e070300ab6e070310ab4e07031cab4e07032cab4e07033cab4e07034cab2e070360ab0e070374ab0e91abbcc6acf81aa49a4cf970378ea726933e9cee07034d2a32592be9d8e07033129f399cc9248fa79381c0c75a6c5a2cfb7db81c0c24a5c562afa7d381c0be4a4c5228fa7d381c0ba4a3c4e26e0702dce8b1289381c0b43a144622e0702c4e7f0f87b81c0ae39dc361ae0702b0e6f0b85b81c0aa3994763b0984b81c0a84954160ae070298e3ee070290a2ce07028ca22e070284a1ce070280a16e070278a12e070274a0ee07026ca08e070268a04e070260a00e0702589fae0702509f4e07024c9eee07024c9eae0702509e4e0702549e0e07025c9dce0702f57a99376b81c0ca58270dd8e0703409d8e07034c9d6e0703509d4e0703549d2e0703589d0e07035c9d0e0703609cee0703649cce0703689cae07036ca530772381c0dc3983f9c8e070374e6af771b81c0de39cbc1c4e070378e7ae873381c0de3a044220f87c3b1d8e0703756871188be1f0ec76381c0de5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b33_ok : Covered b33 := finish b33c0 (by decide)

def b34 : Box := ⟨0,16,448,480,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b34c0 : Segment b34 0 256 27610 :=
  Segment.checked (readColumns 256 0x1ba6e16f1b05c6e0701a89cce0701a49d2e0701a09d8e07019c9dce0701989e2e0701949e8e0701949ece0701909f2e0701909f8e0701909fce070190a02e070190a08e070190a0ee070194a12e070194a18e070198a1ee07019ca24e0701a0a2ae0701a4a30e0701a8a36e0701aca3ce0701b0a42e0701b8a4ae0701bca50e0701c8a56e0701d0a5ce0701dca60e0701e8a66e0701f0a6ce0701fca72e070208a78e070214a7ee070220a86e07022ca8ce070238a92e070244a98e070254a9f178bb81c0983a8c6230e070270ea7198cb81c0a03aac6a34e070290eaf1b8db81c0a83ac47238e0702b0eb53b9dc763afe7f381c0b15adcf2791d8ebf9fce0702dd6b93d9ec7a3cff7fbbddee0702f1abd2d96bf5e4e07030d2bf2e973f9d6e0703292c0ff73381c0d43b03f46c2fa1b0bcc6c2e71b0b81c0de2b0b81c0d92b0381c0d42b0381c0d02afb81c0cd2afb81c0c92af381c0c62aeb81c0c32ae381c0c12adb81c0be2ad381c0bc2acb81c0b92abb81c0b72ab381c0b52aa381c0b32a9b81c0b12a8b81c0af2a7b81c0ae2a6b81c0ac2a5b81c0aa2a4b81c0a92a3b81c0a82a2b81c0a72a1381c0a629fb81c0a529e381c0a529cb81c0a429b381c0a4299b81c0a4297b81c0a4296381c0a4294381c0a5292b81c0a5290b81c0a628eb81c0a728d381c0a828b381c0aa289381c0c6632b0e1ce07031d8eae384b81c0c964ac8e0ae07033198b7380b81c0c627e381c0d027c381c0d5279b81c0d8277381c0da274381c0dc2000000000000000000000000000000000000072381c0cb273b81c0c5274b81c0c0275b81c0bd275b81c0b9275b81c0b6275b81c0b3275381c0b1274381c0ae273b81c0ab272381c0a92702985b2a41672845929e1632705cce07037996b359a691e0e07035d9eb45a2994c9857bb81c0ce672ed769647eb81c0cd66ae97494481b81c0b95ca48e10e0702e57291386b81c0b85c240e24e0702e1708f38bb81c0b85c23ce36e070238a3ee07023ca46e07023ca4ee07023ca56e07023ca5ee070240a64e070240a6ce070244a72e070248a78e070248a7ee07024ca84e070250a8ae070258a90e07025ca94e070260a98e070268a9ee07026caa2e070274aa4e07027caa8e070288aaae070290aace07029cab0e0702a8ab2e0702b4ab4e0702bcab4e0702c8ab6e0702d4ab8e0702e4ab8e0702f0ab8e0702fcabae070308abae070318ab8e070324ab8e070334ab8e070344ab6e070354ab6e070364ab4e070378ab2e61ac3c86aefa1ab4006a90471381c0dd3a9421cee070348ea10a75b81c0cb3a74b2590a77b81c0c54a5cae570b79b81c0c04a44aa550d7b381c0bc4a34e2712a95439f4e0702e1687107eb81c0b43a044a00e0702c4e791681b81c0ae39b4720ae0702b0e592783381c0a9383b81c0a7283b81c0a5283b81c0a3283b81c0a1283b81c09f283381c09d282b81c09c282381c09a281b81c098281381c096280b81c09427fb81c09227f381c08f27e381c08c27d381c08b27c381c08a27b381c08a27a381c08a279b81c0b55aa28de4e0702d56a8a378b81c0c558a28de0e07032d588b377b81c0cf54234ddce0703454a8f376b81c0d251248dd8e07034d3899375b81c0d5275381c0d6274b81c0d729944dd0e070360e730a73b81c0da39f40dcce07036ce84fd72b81c0dc3a33ddc8e070374e92f171b81c0de3a5badc8e070378e9d178bbedf6ed76b99cce070379aa1188c3f1f8ee7739dcee05) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b34_ok : Covered b34 := finish b34c0 (by decide)

def b35 : Box := ⟨0,16,480,512,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b35c0 : Segment b35 0 256 28553 :=
  Segment.checked (readColumns 256 0x61a5c598911682345a68916aa185c6e07032592b2592111cae0702c56282373b81c080275381c07e276381c07d277b81c07b279381c07a27a381c07a27bb81c07927d381c07927eb81c078280381c078281b81c078283381c078284b81c079286381c079287b81c07a289b81c07a28b381c07b28d381c07c28f381c07d291381c07f293381c081294b81c083296381c086297b81c088299381c08a29ab81c08d29c381c08f29db81c09229f381c0942a0b81c0972a2381c09a2a3b81c09d2a5381c0a02a6c5a2ce07028ce9f178bb81c0a63a8c6230e0702a8ea7198cb81c0ad3aac6a34e0702c4ead1b8db81c0b63ac47238fe7f381c0bb4acc7238fe7f381c0c04ad4763afe7f3d9ecef77b81c0c66adc9e4ef376381c0cc4ae4a250f472b81c0d54aebd86bcf51af3b86bee01afb81c0d82afb81c0d32afb81c0cf2afb81c0cb2afb81c0c72afb81c0c32af381c0bf2af381c0bc2aeb81c0b92ae381c0b62ad381c0b32acb81c0b12ac381c0ae2ab381c0ac2aab81c0a92a9b81c0a72a9381c0a52a8381c0a32a7381c0a12a6381c09f2a5381c09e2a4381c09c2a3381c09a2a1b81c0992a0381c09829eb81c09729d381c09729bb81c09629a381c095298b81c095297381c095295381c094293b81c094291b81c09428fb81c09528e381c09528c381c09528a381c096288381c097286381c0bc5e25ce10e0702f17898381b81c0bd5ea68dfee0702f97c9c37d381c0c06027cdeae070345a2c160a891e0e070365b2d66b349a4c361a959d2e07036d9caa363aed76af2612d0584ba10000000000000000000000000000000000000071381c0cb272b81c0c5273381c0c0273b81c0bb273381c0b8273381c0b4272381c0b0271381c0ac26e2a45a0a51662885969f172b81c0de682dd6e9d476b81c0d769a68de8e0703399cbc5e2611f2e0703399cbb5da551fce0702e97493381b81c0b95ca48e10e0702e17090386381c0b85c240e22e07023ca2ae07023ca32e07023ca3ae070238a42e070238a48e070238a50e07023ca58e07023ca5ee07023ca64e070240a6ce070240a72e070244a78e070248a7ee07024ca84e070250a8ae070254a8ee070258a94e070260a98e070268a9ce07026caa0e070274aa2e07027caa6e070284aaae070290aace070298ab0e0702a0ab2e0702acab4e0702b8ab6e0702c4ab8e0702d0abae0702dcabae0702e8abce0702f8abce070304abce070314abce070324abce070334abce070344abce070358abae07036cabae51ae3c86b8f61adca250f670378eb528943d9cee0703492b126933d5dce07032d2af399cc6e36fd7eb81c0c45aac6a34fd7eb81c0bf4aa46a34fd7eb81c0bb4a946632e0702d8ea1188c381c0b23a7c5e2ee0702bce99168b381c0ab3a54562ae0702a0e8f1389b81c0a53a2381c0a32a0b81c0a029eb81c09e29cb81c09b29b381c099299381c097297381c094295381c092293381c090291381c08e28fb81c08c28e381c08a28c381c08728a381c085288381c084286381c083284b81c083282b81c082281381c08227fb81c08227e381c08227cb81c08227b381c082279b81c083278b81c084277381c085275b81c0b359a18dd2e0702d16887373b81c0d065a24dcae070365888b372b81c0da60a38dc8e07036d7ea8542451c6e0703717896371381c0dd5ba70dc4e070378802410a1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b35_ok : Covered b35 := finish b35c0 (by decide)

def b36 : Box := ⟨0,16,480,512,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b36c0 : Segment b36 0 256 27946 :=
  Segment.checked (readColumns 256 0x196811689f85a67b1699e45aa77171b81c0d369b198cab559d55cae0702a95473373b81c0a9549c8dd2e0701c49d6e0701c09dce0701bc9e0e0701bc9e6e0701b89eae0701b89f0e0701b89f4e0701b89fae0701b8a00e0701bca04e0701bca0ae0701c0a10e0701c0a14e0701c4a1ae0701c8a20e0701cca26e0701d4a2ce0701d8a32e0701e0a38e0701eca3ee0701f4a42e070200a48e07020ca4ee070214a54e070220a5ce07022ca66e070238a70e070240a7ae07024ca82e070258a8b1289381c0993a445228e070270e97158ab81c0a03a6c5a2ce07028ce9f178bb81c0a73a8c6230e0702acea7198cbf1f8e0702bd2ab1a8d3f5fae0702cd2af399cc6e36fd7eb81c0b85ac4ae56ff7bb81c0be4ad4b65b0078381c0c44adcba5d0175b81c0cb4ae405cce070350ebcff1af3ec6bef41afba46c0e01b0381c0d92b0381c0d42b0381c0d02b0381c0cc2b0381c0c92b0381c0c52afb81c0c22afb81c0bf2af381c0bc2aeb81c0b92adb81c0b62ad381c0b42acb81c0b22abb81c0af2ab381c0ad2aa381c0ab2a9b81c0a92a8b81c0a72a7b81c0a62a6b81c0a42a5b81c0a22a4b81c0a12a3381c09f2a1b81c09f2a0b81c09e29f381c09d29db81c09c29c381c09c29a381c09c298b81c09b297381c09b295381c09b293381c09b291b81c09c28fb81c09c28db81c09d28bb81c09d289b81c0bf5fa78e1ee07030180a0385381c0c160a88e0ce07030d86a5380b81c0c4622a0df8e07031d8ead37bb81c0d264ad0de2e0703609d4e070370800000000000000000000000000000000000000000000000000001cae0703789dce0703658ab95cacd66ac57ab81c0d366298df6e070345a2c160a89200e0702fd7e9e383381c0be5f270e14e0702f57a9a387b81c0bc5e260e26e0702f1789738c381c0bb5da58e38e070258a40e070258a48e070254a50e070254a58e070254a5ee070254a66e070258a6ce070258a72e07025ca78e07025ca80e070260a84e070264a8ae070268a90e07026ca96e070270a9ae070278a9ee070280aa2e070284aa6e07028caaae070294aace07029cab0e0702a8ab2e0702b0ab6e0702b8ab8e0702c4abae0702ccabce0702d8abee0702e8abee0702f4abee070300ac0e07030cac0e07031cac0e07032cac0e070338ac0e070348abee07035cabee070370abee31af3bc6baf81ae3f86b70171381c0dd3ad40dd0e070344eb12d96c0dd8e0703252ad2c9640de2e07030d2ab2b95c09eee0702f52a7369b466330a8540e06ff7fbf1f8e0702e62a342a14d269188c42a14fc7e381c0b47a7c5e2f0984bedf6e0702c169b168b381c0ac3a54562ae0702a4e8f1389b81c0a53a244a24e070288e831088381c09f39e4964b0e87381c09d49b42e16e070268e5d0783b81c097392381c09528f381c09228db81c09028c381c08d28b381c08b28a381c089289381c086288b81c083287b81c081286381c07e284b81c07c283b81c07b282381c07a280b81c07a27fb81c07927e381c07827d381c07827bb81c07827ab81c077279b81c077278381c078277381c0ac561e0dd8e0702b55a79375381c0c763ab55a79474381c0d0639e8dcee07035d867c373381c0d9609f4dcae070369807f372381c0db60204dc6e0703757e84391c6dc4e0703797a87498c31768a29bc0d6e8e29dbed62942) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b36_ok : Covered b36 := finish b36c0 (by decide)

def b37 : Box := ⟨0,16,448,480,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b37c0 : Segment b37 0 256 26821 :=
  Segment.checked (readColumns 256 0x6e1885bc60171b81c05f273381c05e274b81c05d275b81c05c277381c05c278381c05b279b81c05b27ab81c05a27c381c05a27d381c05a27eb81c05b27fb81c05b281381c05b282381c05c283b81c05d284b81c05e285b81c05f287381c060288381c061289b81c06228ab81c06428c381c06528d381c06728eb81c069290381c06c291381c06e292381c071292b81c074293b81c077294b81c07a296381c07d297b81c08029a381c08429d381c08729fc3e1ee070228e892b95c4a24e070239291148a381c0913a5c562ae070254e9d178bb81c0993a846230e070274ea5198cb81c0a13aad1a8d379bc6a350b85bf5fae070295eaf399cc6e370c863f5fae0702a9ab1309842602e0702bd2b53299429f4e0702d12b93399c2deae0702e92bb0c78381c0c13af42dd8e070324ebf0973b81c0d33b0c146c3001b13e86c4f11b13986c4e01b0b81c0db2b0b81c0d72b0b81c0d32b0381c0cf2b0381c0cc2afb81c0c92af381c0c72aeb81c0c42ae381c0c12adb81c0bf2acb81c0bd2ac381c0bb2abb81c0b92aab81c0b72aa381c0b52a9381c0b32a8381c0b22a7381c0b02a6381c0af2a5381c0ae2a4381c0ad2a2b81c0ac2a1381c0ab2a0381c0ab29eb81c0aa29cb81c0aa29b381c0aa299b81c0aa298381c0aa296381c0ab294b81c0ac292b81c0ad290b81c0ae28eb81c0b028cb81c0c964ac8e2ae07032d96b5388b81c0cd66ae8e1ae070310a10e07032ca06e0703409fee07034c9f4e0703589eae0703609dee0703649d2e07036c80000000000000000000000000000000000000000001aece16d3205b2c516c3105a4c410000073381c0dd278b81c0d95e2acdf0e07034d8eb65b2b95ca557fb81c0d168b2592c160a8560ae0702fd7e9e385b81c0be5f26ce20e0702f57a9938ab81c0bc5e25ce32e0702ed769638f381c0bb5da58e44e070254a4ce070254a54e070258a5ce070258a64e070258a6ce070258a72e07025ca7ae07025ca80e070260a86e070264a8ce070268a90e07026ca96e070274a9ae070278aa0e07027caa4e070284aa8e07028caaae070294aaee0702a0ab0e0702a8ab2e0702b4ab6e0702bcab6e0702c8ab8e0702d4abae0702e0abce0702ecabce0702f8abee070304abee070314abee070320abee070330abce07033cabce07034cabae07035cabae07036cab8e01adb9c6b4f11acbe86b1011ab4206a90d71381c0dd3a8c4dd2e070344e9d1876381c0c93a5c71e0e07030ce8f2079b81c0be3a1495ece0702e8e772c7c381c0b637db81c0b227eb81c0ae27fb81c0ab280381c0a9281381c0a6281b81c0a4281b81c0a2282381c0a0282381c09e282381c09c282381c09a282381c098281b81c096281381c094281381c091280b81c08f280381c08c27fb81c08827eb81c08527e381c08227db81c08127cb81c08027c381c0b0581fcdeee0702bd5e7e37b381c0af579f8deae0702fd627d37a381c0c6561f4de4e070359accb551f51e2e070335507d378381c0cf539f8ddee0703454e7f376b81c0d253200e731f76381c0d4532092832b95c59d6e0703554c845a34aa550f75381c0d752a196950874381c0d85222529d0373b81c0da50a352a2fd73381c0db3aa3e1c8e070370eacf271b81c0dd3ac3b5c8e070378eb6e772b81c0de3ae395c6e02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b37_ok : Covered b37 := finish b37c0 (by decide)

def b38 : Box := ⟨0,16,480,512,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b38c0 : Segment b38 0 256 27547 :=
  Segment.checked (readColumns 256 0xa14159e7029f425a66e29cc41a86c298c69a66b270379a869271b81c0d96cb45a2c2612914868672381c0c2612914867473b81c0a351998dd2e0701949d6e0701949dae0701909dee0701909e4e0701909e8e0701909ece0701909f2e0701909f6e0701949fae070194a00e070198a04e07019ca08e0701a0a0ce0701a4a12e0701aca16e0701b0a1ae0701b4a1ee0701bca24e0701c8a26e0701d0a2ae0701dca2ce0701e8a2ee0701f4a30e070200a30e07020ca32e070218a34e070224a34e070230a36e07023ca38e07024ca7724924361ae070259283289444220e07026528b2b95c7a3d1289381c09d5a44ba5d2190c6a35148a381c0a06a5c562b0e8741e0efa7d381c0a46a74fa7d2f97c7e3f178bc4e271083b81c0a88a84c2611081381c0ac4a9cc663107eb81c0b14aacca65107c381c0b64abcce67107a381c0bc4acc41e0e070308eb50e75b81c0ca3ae42dcee07034cebb071afc086befb1b03c86c0e71b0b806c2e07036cac2e070358ac2e070348ac2e07033cac2e07032cac2e070320ac0e070314ac0e070308abee0702fcabae0702f0ab8e0702e8ab6e0702dcab4e0702d4ab0e0702ccaaee0702c4aaae0702bcaa8e0702b4aa4e0702acaa0e0702a8a9ce0702a0a98e07029ca92e070294a8ee070294a88e070290a82e07028ca7ce07028ca76e070288a70e070288a6ae070284a62e070284a5ce070284a54e070288a4ce070288a44e07028ca3ce070290a34e07030d86a538b381c0c46229ce22e0703158aaa386b81c0c763ab4e10e07032994b3381b81c0c927f381c0d127c381c0d5279381c0d8275b81c0db20000000000000000000000000000000000000000000000000000073381c0dd277b81c0da27b381c0d627eb81c0d1281381c0c8642bce10e0703158aa9386b81c0c361a94e24e07030582a238b381c0c060280e36e0702fd7e9e38fb81c0bf5fa74e46e070274a4ee070270a56e070270a5ee070270a66e070270a6ce070270a74e070270a7ae070274a80e070274a86e070278a8ce07027ca92e070280a96e070284a9ce070288aa0e070290aa4e070294aa8e07029caace0702a4ab0e0702acab2e0702b4ab6e0702bcab8e0702c4abae0702d0abee0702d8ac0e0702e4ac0e0702f0ac2e0702fcac2e070308ac4e070318ac4e070324ac4e070334ac4e070340ac2e070350ac2e070364ac2e070374ac0e31b03b06bef71af3fc6bb051adc25c4e070374eb30e74b81c0d03abc45dae070320eab1378b81c0c13a9c55e8e0702f0ea13299455f0e0702d929d3299459f8e0702c92973198c6200e0702b928f1981b81c0aa3a24720ce070298e7f2184b81c0a339cc9e16e07027ce1ae070270a1ce070264a1ee07025ca1ee070250a1ee070244a1ee070238a1ee070230a1ce070224a1ce070218a1ae07020ca18e070200a16e0701f4a14e0701e8a10e0701dca0ce0701d4a08e0701d0a04e0701c8a00e0701c49fce0701c09f6e0701bc9f2e0701b89eee0701b89eae0701b49e6e07029d4e6d378b81c0a7539b4ddee07029d4e6d376b81c0a7539b4dd6e07031188a7539b51d4e07033d8a6d374b81c0d5609b8dd0e07035d806f373381c0d9601c0e6d1b72b81c0da60265327159f445c8e07037182734a1c29c6e07037582754a3c0dc4e07037982774a53f580792a6bdd7c7b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b38_ok : Covered b38 := finish b38c0 (by decide)

def b39 : Box := ⟨0,16,448,480,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b39c0 : Segment b39 0 256 26791 :=
  Segment.checked (readColumns 256 0x9b48db85726e9545c6e0702693454373381c053274381c053275b81c052276b81c052277b81c051279381c05127a381c05127b381c05127cb81c05127db81c05227eb81c05227fb81c053281381c054282381c055283381c056284381c057285b81c058286b81c05a287b81c05b288b81c05d289b81c05f28ab81c06128b381c06328c381c06528cb81c06828d381c06c28db81c06f28db81c07228e381c07528e381c07928db81c07c28db81c07f28d381c08328cb81c08728c381c08a28b381c08e29fcb226e070248e8b2688381c0963a4cfe7f369b48e1ae07026969b369b48212e0702792a1379bc7e0ae07028d2a7389c47a02e07029d2ad1e7eb81c0ad3ac475f2e0702c8eb51b7ab81c0b93ae465e2e070300ebb1576b81c0c83afc45d0e070348ec10c1b0c1c6c5011b13e46c4ef1b139c6c4e11b1381c0dd2b1381c0d92b0b81c0d62b0b81c0d32b0381c0cf2b0381c0cd2afb81c0ca2af381c0c72aeb81c0c52ae381c0c32ad381c0c12acb81c0bf2ac381c0bd2ab381c0bb2aab81c0b92a9b81c0b82a8b81c0b62a7b81c0b52a6b81c0b32a5b81c0b22a4381c0b12a3381c0b12a1b81c0b02a0381c0b029eb81c0b029d381c0b029bb81c0b0299b81c0b0298381c0b0296381c0b1294b81c0b2292b81c0b4290b81c0b728eb81c0bb28c381c0c128a381c0c7288381c0cb285b81c0cf283381c0d2280b81c0d427e381c0d627b381c0d7278381c0d9275381c0db20000000000000000000000000000000000000000000000000000073b81c0dd279381c0d927d381c0d5280b81c0d0283b81c0c6622c0e1ae0703158aa9389381c0c261290e2ee07030582a138e381c0c06027ce42e0702fd7e9d392b81c0bf5fa74e54e070270a5ce070270a64e070270a6ae070270a72e070270a7ae070270a80e070274a86e070278a8ce07027ca92e070280a98e070284a9ce070288aa2e07028caa6e070294aaae07029caaee0702a0ab2e0702acab4e0702b4ab6e0702c0ab8e0702c8abae0702d4abce0702e0abee0702ecac0e0702f8ac0e070304ac2e070310ac2e07031cac2e07032cac2e070338ac0e070348ac0e070354ac0e070364abee070378abce21aeba46b8f11adbe86b3021ac4246ad101a9c5dc4e070370e9f1e75381c0d03a5c95dce070320e8b2d78b81c0c237a381c0bc27bb81c0b827d381c0b327e381c0af27f381c0ac280381c0a9280b81c0a6281381c0a3281b81c0a1282381c09e282b81c09c282b81c09a282b81c098282b81c096282b81c094282b81c091282381c08f282381c08c281b81c089281b81c085281381c081280b81c07d280381c07a27f381c07827eb81c0ab559d8df8e0702ad567537db81c0aa551d0df2e0702a5527237c381c0c562add6eb45a2c160a9549c5deee070309587137ab81c0d46a31d547047a381c0d56ab41a0ca541c15e6e070331507039f4b1e2e07033950704a3c85e0e07034150704a6469dce07034952714a8c51dae07035154724aac39d6e070355568f479c96b10875381c0d7559d12b70374381c0d9561d52bcfe73381c0da561d92c0f872b81c0dc559e12c4f372381c0dd551e92c8ee72381c0de549f52ccea72381c0de53a012d0e67138146843) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b39_ok : Covered b39 := finish b39c0 (by decide)

def b40 : Box := ⟨0,16,480,512,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b40c0 : Segment b40 0 256 27306 :=
  Segment.checked (readColumns 256 0xaa3f9a2632a9401aa612a7c15a85f2a5c29a65e2a3c45c0de69974e851871b81c0d86c341a0bf5fa793c5c79dc85cae0702fd7e9e4f16d5cce0702fd7e9e4f16d1d2e0702753a5a375b81c05a276b81c05a277b81c05a278b81c05a279b81c05a27b381c05b27c381c05b27d381c05c27e381c05d27f381c05e280381c05f281381c060282381c062283381c063284381c065285381c066286381c068286b81c06b287381c06e287b81c071288381c075288381c078288b81c07b288b81c07f288b81c082288b81c085288381c088287b81c08c287381c08f286b81c092285b81c096284b81c09a283b81c09d282381c0a12a2cb604e070298e95297fb81c0aa3a7499f6e0702bcea3237c381c0b43aa481e8e0702e8eaf1c78b81c0c13acc61dae070324eb71474381c0d23aec386bd091afc086c0fa1b0bc46c2e81b13886c4e070374ac6e070364ac6e070354ac6e070344ac4e070338ac4e07032cac2e070320ac0e070314ac0e070308abee070300abae0702f4ab8e0702ecab6e0702e4ab4e0702dcab0e0702d4aace0702ccaaae0702c4aa6e0702bcaa2e0702b8a9ee0702b0a98e0702aca94e0702a8a8ee0702a4a88e0702a4a82e0702a0a7ce0702a0a76e07029ca70e07029ca6ae07029ca62e07029ca5ae0702a0a52e0702a4a4ae0702a8a42e0703198cab38eb81c0c763ab8e32e07032592b138a381c0cc662dce1ee070308a14e070328a0ae07033ca00e07034c9f4e0703589e6e0703609d6e07036c800000000000000000000000000000000000000000000000000001cce0703749e0e0703649f0e0703589fce07034ca08e07033ca14e070324a1ee07033198c2612e1228e07032190af38cb81c0c562aa8e3ce07031188a7391381c0c361a94e4ce07030984a4395b81c0a3297b81c0a2299381c0a229b381c0a229d381c0a129eb81c0a22a0381c0a22a2381c0a32a3b81c0a42a4b81c0a42a6381c0a52a7b81c0a62a8b81c0a82a9b81c0a92aab81c0ab2abb81c0ad2acb81c0af2adb81c0b02ae381c0b32af381c0b52afb81c0b72b0381c0b92b0b81c0bc2b1381c0bf2b1b81c0c22b1b81c0c52b1b81c0c82b2381c0cc2b2381c0cf2b1b81c0d32b1b81c0d72b1b81c0db2b13806c4e51b0bb06c0f51afbf86bd051aec306b71171381c0dc3acc5dd4e07033cead1c77381c0c63a9c85e4e070300ea1257ab81c0ba3a5ca9f0e0702d0e8d307db81c0b037f381c0ab280b81c0a7281b81c0a3282b81c0a0283b81c09c284381c099284b81c096285381c093285b81c090285b81c08d286381c08a286381c087285b81c084285b81c081285b81c07e285381c07b284b81c077284381c074283b81c071282b81c06e281b81c06c280b81c06b280381c06927f381c06827e381c06727d381c06527c381c06427b381c0a251190de8e0702894463379381c0a150988de0e0702854262377b81c0c160a854262476b81c0c160a854262476381c0cd61988e6f2d75381c0d3601892852074b81c0d65f98d2911873b81c0d85f98d29b1173381c0da601912a10b72b81c0db609952a90571b81c0dd611992acff71381c0de61a552a675acbe988692adbd5866b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b40_ok : Covered b40 := finish b40c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨0,16,256,512,32768,81920⟩ := (cutB 384 (cutB 320 (cutF 57344 (cutB 288 (cutF 45056 b0_ok (cutA 8 b1_ok b2_ok)) (cutF 45056 b3_ok b4_ok)) (cutF 69632 (cutB 288 (cutA 8 b5_ok b6_ok) (cutA 8 b7_ok b8_ok)) (cutB 288 (cutA 8 (cutF 75776 b9_ok b10_ok) (cutF 75776 b11_ok b12_ok)) (cutA 8 b13_ok b14_ok)))) (cutF 57344 (cutB 352 (cutF 45056 b15_ok b16_ok) (cutF 45056 b17_ok b18_ok)) (cutF 69632 (cutB 352 b19_ok b20_ok) (cutB 352 (cutA 8 b21_ok b22_ok) b23_ok)))) (cutB 448 (cutF 57344 (cutB 416 (cutF 45056 b24_ok b25_ok) (cutF 45056 b26_ok b27_ok)) (cutF 69632 (cutB 416 b28_ok b29_ok) (cutB 416 b30_ok (cutF 75776 b31_ok b32_ok)))) (cutF 57344 (cutB 480 (cutF 45056 b33_ok b34_ok) (cutF 45056 b35_ok b36_ok)) (cutF 69632 (cutB 480 b37_ok b38_ok) (cutB 480 b39_ok b40_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
