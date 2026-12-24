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
def b0 : Box := ⟨0,8,256,272,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26997 :=
  Segment.checked (readColumns 256 0x6f8b45d2e0700b49e2e0700b49eee0700b89fae0700b8a04e0700bca0ce0700c0a14e0700c4a1ae0700c8a22e0700cca28e0700d0a2ce0700d4a32e0700dca36e0700e4a3ae0700e8a3ee0700f0a42e0700f8a44e070104a46e07010ca48e070114a4ae070120a4ce070128a4ce070134a4ce070140a4ce07014ca4ce070158a4ae070168a48e070174a44e070184a40e070194a3ce0701a4a36e0701b4a32e0701c8a2ee0701d8a28e0701eca24e070200a20e070214a1ce070224a18e070238a14e07024ca10e070260a0ce070274a08e070288a02e07029c9fee0702b09f8e0702c49f2e0702dc9ece0702f09e6ee773a5d2e0703091deeb75b9dcee0703251d4e572b81c0d2300000000000000000005ca74588951662445a48e16c2305ba8a171381c089273381c088275381c088276b81c088278b81c08827a381c08927bb81c08a27d381c08b27e381c08c27fb81c08e280b81c090281b81c092282381c094282b81c097282b81c099283381c09c282b81c09f282381c0a3281381c0a727f381c0ab27d381c0af27b381c0b4279381c0ba277b81c0c0275b81c0c7274381c0d020083c0061af018839c624e2189b81c0de28a381c0da28b381c0d728b381c0d428bb81c0d128c381c0ce28c381c0cb28c381c0c928cb81c0c628cb81c0c428cb81c0c128cb81c0bf28c381c0bc28c381c0ba28c381c0b828bb81c0b628bb81c0b328b381c0b128ab81c0af28a381c0ad289b81c0ac289381c0aa288381c0a9287b81c0a8286b81c0a7285b81c0a6284b81c0a6283b81c0a5282381c0a4281381c0a4280381c0a427f381c0a327db81c0a327cb81c0a327b381c0a3279b81c0a3278381c0a4277381c0a4275b81c0a5273b81c0a5272381c0a627029c5b6a8169aa8590ab15fab45c8e0703789e6e07035c9f8e07034ca06e07033ca12e070328a1ee070304a28e0702dca30e0702cca38e0702c8a40e0702c4a48e0702c0a4ee0702c4a56e07032592b1396b81c0b2298381c0b4299b81c0b529ab81c0b729bb81c0b929cb81c0bb29db81c0be29e381c0c029eb81c0c329f381c0c629fb81c0c92a0381c0cc2a0381c0d02a0381c0d32a0381c0d729fb81c0db29f380678e419d3a4670ef19abd4660fd19541c40000000000000001e0e070369b4d437bb81c0d86c33cdfae070359accc381b81c0d56ab3d9ec9484381c0d369b359ac6486b81c0c4288b81c0c228b381c0bf28db81c0bd28fb81c0bb292381c0b9294b81c0b7297381c0b5299b81c0b429c381c0b329eb81c0b12a1381c0af2a3b81c0ad2a5b81c0ac2a8381c0aa2aa381c0a82acb81c0a62aeb81c0a42b0b81c0a22b2b81c0a12b4381c0a02b5b81c09f2b7381c09f2b8b81c09e2ba381c09e2bbb81c09f2bcb81c09f2be381c0a02bf381c0a12c0381c0a22c1381c0a32c2381c0a52c3381c0a72c4381c0a92c5381c0ab2c5b81c0ae2c6381c0b12c7381c0b42c7b81c0b72c8381c0bb2c8b81c0c02c8b81c0c42c9381c0ca2c9381c0d02c9b81c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨0,8,272,288,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 27064 :=
  Segment.checked (readColumns 256 0x6f8b85d2e0700b49e2e0700b89eee0700b89fae0700b8a04e0700bca0ce0700bca14e0700c0a1ce0700c4a22e0700c8a2ae0700cca2ee0700d4a34e0700d8a3ae0700e0a3ee0700e8a42e0700f0a46e0700f8a48e070100a4ce070108a4ee070110a50e07011ca52e070124a54e070130a54e07013ca54e070148a56e070154a54e070160a52e070170a50e07017ca4ce07018ca46e07019ca42e0701aca3ce0701c0a36e0701d0a32e0701e4a2ce0701f4a26e070208a20e07021ca1ce070230a18e070244a12e070258a0ee070268a0ae07027ca04e0702949fee0702a89f8e0702bc9f2e0702d49ece0702ec9e6ee773a5d2e0703051deeb75b9dcee0703211d2e0703448025b2619748865d1f196c706591a1954646511819346064719100000000005aa905849a1652545a29216ba405b88e1702385cae0702349d0e0702349d8e0702389dee0702389e4e07023c9eae0702409f0e0702449f4e07024c9f6e0702549f8e07025c9f8e0702649f8e0702709f8e0702789f6e0702889f4e0702949f2e0702a09eee0702b09eae0702c49e6e0702d49e0e0702ec9dce0703009d6e07031c9cee0703408000208ef184b9c618e2187381c0de287b81c0da288b81c0d7289381c0d4289b81c0d128a381c0ce28a381c0cc28ab81c0c928ab81c0c628ab81c0c428b381c0c128b381c0bf28b381c0bc28ab81c0ba28ab81c0b728ab81c0b528a381c0b328a381c0b1289b81c0af289381c0ad288b81c0ab288381c0aa287381c0a8286b81c0a7285b81c0a6284b81c0a5283b81c0a4282b81c0a3281b81c0a3280b81c0a227fb81c0a227e381c0a127d381c0a127bb81c0a127ab81c0a1279381c0a1277b81c0a1276381c0a1274b81c0a2273381c0a2271381c0a326ea8c5aca4165a94586a6172381c0de5eaa0de6e07035d6aad37e381c0d3282381c0ce285381c0cc662e0e20e07032190b038ab81c0ad28cb81c0ab28f381c0aa291381c0aa293381c0c562aa8e52e0703158aaa396381c0c6632ace5ee0702b0a64e0702b8a6ae0702bca6ee0702c4a74e0702cca78e0702d4a7ae0702e0a7ee0702e8a80e0702f4a84e070300a86e07030ca88e070318a88e070324a8ae070330a8ae070340a88e07034ca88e07035ca86e07036ca84e01a039067ce919e3bc670f519a3f465f06191c5440000000000001dee070369b4d437b381c0d86c33cdf8e070359accb380b81c0d46a320e0ae07034da6cd66b19214e070349a4cb65b1121ce070345a2c964b05226e070341a0c86431188bf58bb81c0be28e381c0bc290381c0ba292b81c0b8295381c0b7297b81c0b529a381c0b429cb81c0b329f381c0b22a1b81c0b12a4381c0af2a6b81c0ae2a9381c0ac2ab381c0ab2ad381c0a92afb81c0a72b1381c0a62b3381c0a52b4b81c0a42b6381c0a32b7b81c0a32b9381c0a32bab81c0a32bc381c0a32bd381c0a32be381c0a42bfb81c0a52c0b81c0a62c1b81c0a72c2b81c0a92c3b81c0ab2c4381c0ad2c5381c0af2c5b81c0b22c6b81c0b52c7381c0b82c7b81c0bc2c8381c0c02c8b81c0c52c8b81c0ca2c9381c0d02c9381c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨8,16,256,272,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27006 :=
  Segment.checked (readColumns 256 0x1cce0700b49be2d175b81c02d279381c02d27c381c02e27eb81c02e281381c02f283381c030285381c030287381c032288b81c03328a381c03428bb81c03528cb81c03728e381c03928f381c03a290381c03c290b81c03e291b81c040292381c043292b81c045293381c048293381c04a293b81c04d293b81c050293b81c053293b81c056293381c059292381c05d291b81c061290381c06528f381c06928e381c06d28cb81c07228bb81c07628a381c07b289381c07f288381c084287381c089286381c08e285381c093284381c098283381c09d281b81c0a2280b81c0a727f381c0ac27db81c0b127cbd5eaf2793b1d8e0702dd5ecf0783add6e0702f51e4ed76ba5d2e07030d1dcea7539dcee0703291d0e472381c0d43000000000000000000005e27858c9716724c5a89016d2385be8c171b81c08b273b81c08b275b81c08b277381c08b278b81c08c27ab81c08c27c381c08d27d381c08f27eb81c09027fb81c092280b81c094281381c096281b81c099282381c09b282381c09e282381c0a1281381c0a5280381c0a827e381c0ac27c381c0b127ab81c0b6278b81c0bb277381c0c1275381c0c9273381c0d2200833f4616ee187398620e1189381c0dd289b81c0d928a381c0d628ab81c0d328b381c0d028b381c0cd28bb81c0cb28bb81c0c828bb81c0c528bb81c0c328c381c0c028bb81c0be28bb81c0bc28bb81c0b928bb81c0b728b381c0b528b381c0b328ab81c0b128a381c0af289b81c0ad289381c0ab288b81c0a9287b81c0a8287381c0a7286381c0a6285381c0a5284381c0a5283381c0a4282381c0a3280b81c0a327fb81c0a327eb81c0a227d381c0a227c381c0a227ab81c0a2279381c0a2278381c0a3276b81c0a3275381c0a4273381c0a4271b81c0a526fa985b2a71682a058aaa15eab05d2e0703709eae0703589fce070348a0ae070338a16e070324a20e0702fca2ae0702d4a34e0702c8a3ce0702c0a44e0702bca4ce0702bca52e0702bca58e07032190b0397b81c0b1299381c0b229ab81c0b429bb81c0b529cb81c0b729db81c0b929eb81c0bc29f381c0be29fb81c0c12a0b81c0c42a1381c0c72a1381c0ca2a1b81c0cd2a1b81c0d12a1b81c0d52a1381c0d82a0b81c0dc2a038467ce619e3ac674f119b3e0664ff195c28400000000000001cae0703749e2e070369b4d337c381c0d86c33cdfce070359accb381b81c0d46a3399cc8484381c0d369b359ac6486381c0d26932d96c3488b81c0c128b381c0bf28d381c0bd28fb81c0bb292381c0b9294381c0b7296b81c0b5299381c0b429bb81c0b229e381c0b12a0b81c0af2a3381c0ae2a5b81c0ac2a8381c0aa2aa381c0a82ac381c0a62aeb81c0a52b0381c0a32b2381c0a12b4381c0a02b5b81c0a02b7381c09f2b8b81c09f2ba381c09f2bb381c09f2bcb81c0a02bdb81c0a02bf381c0a12c0381c0a22c1381c0a42c2381c0a52c3381c0a72c4381c0a92c4b81c0ac2c5b81c0ae2c6381c0b12c6b81c0b42c7b81c0b82c8381c0bc2c8381c0c02c8b81c0c52c9381c0cb2c9381c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨8,16,272,288,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 27158 :=
  Segment.checked (readColumns 256 0x1cae0700b89be2e175b81c02e279381c02e27c381c02e27eb81c02e281381c02f283381c030285b81c030287381c031289381c03228ab81c03428c381c03528d381c03628eb81c03828fb81c03a290b81c03c291b81c03e292381c040293381c042293b81c044294381c047294b81c049295381c04c295381c04f295b81c052295b81c055295b81c058294b81c05c294381c05f293381c063292381c067290b81c06b28fb81c07028e381c07428cb81c07928b381c07d289b81c082288381c087287381c08c285b81c091284b81c095283b81c09a282381c0a0281381c0a527fb81c0aa27e381c0b027cb81c0b527b3cde6f0783add6e0702ed5e4e0703089dcea7539dcee0703251d0e673391c8e070351026325198c846631d19846865f1819745865b1419644c6551319444864b13191450639191000000005c2945889c16625c5a69416c2485ba91171381c091273381c090274b81c091276b81c091278381c092279b81c09227ab81c09427c381c09527cb81c09727d381c09927db81c09b27db81c09e27db81c0a027d381c0a327cb81c0a727c381c0aa27b381c0ae27a381c0b2279381c0b7277b81c0bc276b81c0c2275381c0c9273381c0d32000081bb460ee6185384618e070374a1ce070368a1ee07035ca20e070350a22e070344a24e070338a26e07032ca26e070320a28e070318a28e07030ca28e070304a28e0702f8a28e0702f0a28e0702e4a28e0702dca26e0702d4a26e0702c8a24e0702c0a24e0702b8a22e0702b0a20e0702aca1ce0702a4a1ae0702a0a16e07029ca14e070294a10e070290a0ce07028ca08e070288a04e070288a00e0702849fce0702849f6e0702809f2e0702809ece0702809e8e0702809e2e0702809dce0702809d6e0702809d0e0702849cae0702849c0a216da885a6a3164a90582a5174b81c0dc5d2a0deae07035964ad37f381c0d2282b81c0cc286381c0cb65ad8e22e07031d8ebb5dad56ab2592b9a2ce0702b0a36e0702a8a3ee0702a4a46e0702a0a4ee07031188a8395b81c0c562aa4e5ce0703158aaa398b81c0ab29a381c0ac29bb81c0ae29cb81c0b029db81c0b129f381c0b429fb81c0b62a0b81c0b92a1b81c0bb2a2381c0be2a2b81c0c12a3381c0c42a3b81c0c72a3b81c0ca2a3b81c0ce2a3b81c0d12a3b81c0d52a3381c0d92a2b81c0dd2a2384684e61a03ac67af119d3e066cff197c244000000000001cae070379bcdc378b81c0d96cb48deee07035daece37e381c0d56ab28e02e070351a8c8382b81c0d369b14e14e070349a4cb65b0d21ce070345a2c964b05224e070341a0c86431188bf58bb81c0bd28db81c0ce673158ac0602f97cbb68fb81c0ba292381c0b8294b81c0b6297381c0b5299b81c0b429c381c0b329eb81c0b22a1b81c0b12a4381c0af2a6b81c0ae2a8b81c0ad2ab381c0ab2ad381c0aa2af381c0a82b1381c0a72b3381c0a62b4b81c0a52b6381c0a42b7b81c0a42b9381c0a32bab81c0a32bbb81c0a32bd381c0a42be381c0a42bf381c0a52c0b81c0a62c1b81c0a82c2b81c0a92c3381c0ab2c4381c0ad2c5381c0b02c5b81c0b22c6381c0b52c7381c0b92c7b81c0bd2c8381c0c12c8381c0c62c8b81c0cb2c9381c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨0,8,256,272,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26427 :=
  Segment.checked (readColumns 256 0x1be28174b81c028278b81c02827bb81c02927eb81c029280b81c02a283381c02b284b81c02c286b81c02d288381c02e289b81c02f28b381c03128c381c03228d381c03428e381c03628eb81c03828fb81c03a290381c03c290b81c03e291381c041291381c043291b81c046291b81c049291b81c04c291381c04f291381c052290b81c056290381c05928f381c05d28e381c06128db81c06628cb81c06a28bb81c06e28ab81c07328a381c078289381c07d288381c082287b81c087286b81c08c285b81c091285381c096283b81c09b282b81c0a0281b81c0a5280381c0aa27f3e9f4f67b3bddee0702bd5f6f47a3b5dae0702d51f0f2793b1d8e0702e91eaef77ba9d4e0703051e2e874381c0c8375b95cae070344c000000000000000000170991612485948e16822c5ac8816da1c5c086172381c085274381c085275b81c085277b81c086279381c08627ab81c08727c381c08827d381c08a27eb81c08b27fb81c08d280381c08f280b81c092280b81c094280b81c097280381c09a27fb81c09d27eb81c0a127db81c0a527cb81c0a927b381c0ae27a381c0b3278b81c0b8277381c0bf275b81c0c6274381c0cf20000082bac610e5185384618e070378a1ae07036ca1ce070360a1ee070354a20e070348a20e07033ca20e070334a22e070328a22e070320a22e070314a22e07030ca20e070304a20e0702fca20e0702f0a1ee0702e8a1ee0702e0a1ce0702d8a1ae0702d0a18e0702cca16e0702c4a14e0702c0a10e0702bca0ce0702b8a08e0702b4a04e0702b4a00e0702b09fce0702b09f8e0702b09f2e0702ac9eee0702ac9eae0702ac9e4e0702ac9e0e0702ac9dae0702b09d4e0702b09d0e0702b49cae0702b49c0ae16f2c05b2b11692d0588ba10072b81c0dd279b81c0d727eb81c0d3282381c0d0285381c0cc288381c0c928ab81c0c528d381c0c028f381c0bc291381c0b9293381c0b7294b81c0b6296b81c0b6298381c0b6299b81c0b729ab81c0b829bb81c0ba29d381c0bb29db81c0be29eb81c0c029fb81c0c32a0381c0c62a0b81c0c82a1381c0cb2a1381c0cf2a1b81c0d22a1b81c0d62a1381c0d92a1381c0dd2a0b8867ee719ebb0676f219c3e066700196c2840000000000000001e2e070369b4d337cb81c0d76bb38dfee070355aaca382381c0d46a31ce14e070349a4cb65b1121ee070345a2ca65309228e070341a0c8642fd230e07033d9ec66330984bd58eb81c0bb291381c0b9293b81c0b7296381c0b5298b81c0b429b381c0b229db81c0b12a0381c0b02a2b81c0af2a5381c0ad2a7b81c0ac2aa381c0ab2ac381c0a92ae381c0a82b0b81c0a62b2b81c0a52b4b81c0a42b6381c0a32b7b81c0a22b9381c0a22bab81c0a22bc381c0a12bdb81c0a12bf381c0a22c0381c0a22c1b81c0a32c2b81c0a42c3b81c0a52c4b81c0a62c5b81c0a82c6b81c0aa2c7381c0ac2c8381c0af2c8b81c0b12c9381c0b42ca381c0b82cab81c0bc2cab81c0c02cb381c0c42cbb81c0ca2cbb81c0d02cc381c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨0,8,272,288,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26356 :=
  Segment.checked (readColumns 256 0x1be29174b81c029278b81c02927bb81c02927eb81c029280b81c02a283381c02b285381c02b287381c02c288b81c02e28a381c02f28bb81c03028cb81c03228db81c03328eb81c03528fb81c037290b81c039291381c03b291b81c03d292381c040292b81c042293381c045293381c048293381c04b293381c04e293381c051292b81c054292381c058291381c05c290b81c06028fb81c06428eb81c06828db81c06c28cb81c07128bb81c07628a381c07a289381c07f288381c084287381c089286b81c08e285b81c093284381c098283381c09d281b81c0a2280b81c0a827f381c0ad27dbddeef47a3b5dae0702cd5f0f2793b1d8e0702e51e8ef77ba9d4e0703011e0ec763a1d0e07031d1d4e572b81c0d030000000000000000000005ba7858496164a485a08f16b2305b68b16fa285c6e0702289cee0702289d4e0702289dae07022c9e0e0702309e6e0702349ece0702389f0e0702409f2e0702489f2e0702509f2e07025c9f2e0702649f2e0702709f0e07027c9eee07028c9ece07029c9eae0702ac9e6e0702bc9e4e0702d09e0e0702e49dce0702fc9d6e07031c9d0e0703408000001f4f01803a0606e318338060ee070370a12e070364a14e070358a16e07034ca18e070340a18e070338a1ae07032ca1ae070320a1ae070318a1ae070310a1ae070304a1ae0702fca1ae0702f0a1ae0702e8a18e0702e0a18e0702d8a16e0702d0a14e0702c8a12e0702c4a0ee0702c0a0ce0702b8a08e0702b4a06e0702b0a02e0702ac9fee0702ac9fae0702a89f6e0702a89f2e0702a49ece0702a49e8e0702a49e4e0702a49dee0702a49d8e0702a49d4e0702a49cee0702a49c8e0702a89c0ab16e2b05acad166abc580b21072b81c0dd27a381c0d727eb81c0d3282b81c0cf285b81c0cb288b81c0c528b381c0bb28db81c0b528fb81c0b2292381c0b0293b81c0af295b81c0af297381c0c8642c0e64e0702c0a68e0702c4a6ee0702cca74e0702d0a78e0702d8a7ce0702e0a80e0702e8a84e0702f4a86e070300a88e070308a8ae070314a8ce070320a8ee07032ca8ee07033ca8ee070348a8ee070358a8ce070368a8ae070378a88e21a1b9c682ed19f3c8676f919bc006610a190c7040000000000001e0e070369b4d337c381c0d76bb34dfce070355aac9381b81c0d369b18e10e070349a4c3386381c0d168b2592c1488b81c0d06832190bf48ab81c0cf67b198cbd48d381c0ce673158abb48f381c0ba291b81c0b8294381c0b6296b81c0b5299381c0b329bb81c0b229e381c0b12a1381c0b02a3b81c0af2a6381c0ae2a8b81c0ad2aab81c0ac2ad381c0ab2af381c0aa2b1b81c0a92b3381c0a82b5381c0a72b6b81c0a72b8b81c0a62ba381c0a62bbb81c0a52bcb81c0a52be381c0a52bfb81c0a62c0b81c0a62c1b81c0a72c3381c0a82c4381c0a92c5381c0aa2c5b81c0ac2c6b81c0ae2c7b81c0b02c8381c0b32c8b81c0b52c9b81c0b92ca381c0bc2cab81c0c02cab81c0c52cb381c0ca2cbb81c0d02cbb81c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨8,16,256,272,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26416 :=
  Segment.checked (readColumns 256 0x73381c02926f8a05d6e0700a09e4e0700a49f0e0700a49fae0700a4a04e0700a8a0ce0700aca14e0700b0a1ae0700b4a20e0700b8a26e0700bca2ce0700c4a30e0700c8a34e0700d0a38e0700d8a3ce0700e0a3ee0700e8a40e0700f0a42e0700f8a44e070104a46e07010ca46e070118a46e070124a46e070130a46e07013ca44e070148a42e070158a40e070164a3ce070174a3ae070184a36e070194a32e0701a8a2ee0701b8a2ae0701cca28e0701e0a24e0701f0a20e070204a1ee070218a1ae07022ca16e070244a12e070258a0ee07026ca0ae070280a04e070294a00e0702a89fae0702bc9f4e0702d49eef178badd6e0702ed1e8ef77ba9d4e0703051e0e874381c0c9374b91c8e07034cc00000000000000000001769a162250598901692345b08b16ea245c088172b81c088274b81c088276381c088278381c089279b81c08a27ab81c08b27c381c08c27db81c08e27eb81c08f27f381c09127fb81c094280381c09627fb81c09927fb81c09c27f381c09f27e381c0a327d381c0a727c381c0ab27ab81c0af279b81c0b4278381c0ba276b81c0c0275b81c0c8273b81c0d2200007dbd4608ea183b90612e0185b81c0dd286381c0da286b81c0d7287381c0d4287381c0d1287b81c0cf287b81c0cc287b81c0ca287b81c0c7287b81c0c5287b81c0c2287b81c0c0287b81c0be287381c0bc287381c0ba286b81c0b7286b81c0b5286381c0b4285b81c0b2285381c0b0284381c0af283b81c0ae282b81c0ad281b81c0ac280b81c0ac27fb81c0ab27eb81c0ab27db81c0aa27c381c0aa27b381c0aa27a381c0aa278b81c0aa277b81c0aa276381c0aa274b81c0ab273b81c0ac272381c0ac2702b45b8af16bac059eb315f2ec401d2e07036c9ece0703589fee070348a0ce07033ca18e070330a24e070320a2ee070310a38e0702fca40e0702eca48e0702e0a50e0702d8a56e0702d4a5ee0702d4a64e0702d4a68e0702d8a6ee0702dca72e0702e0a78e0702e8a7ce0702f0a7ee0702f8a82e070304a84e070310a86e070318a88e070324a8ae070334a8ce070340a8ce07034ca8ae07035ca8ae07036ca88e01a1b8c682e819fbb867af419cbe866b02197430400000000000001cae070379bcdc379381c0d96cb48df4e07035daecd37fb81c0d56ab24e0ae07034da6c6385381c0d26932d96c4487b81c0d168b2592c1489b81c0d06832190bf48c381c0bd28eb81c0bb290b81c0b9293381c0b7295b81c0b5298381c0b329ab81c0b229d381c0b129fb81c0b02a2381c0ae2a4b81c0ad2a7381c0ac2a9b81c0ab2ac381c0a92ae381c0a82b0381c0a72b2381c0a52b4381c0a42b6381c0a32b7b81c0a32b9381c0a22bab81c0a22bc381c0a22bdb81c0a22beb81c0a22c0381c0a32c1381c0a32c2b81c0a42c3b81c0a62c4b81c0a72c5b81c0a92c6381c0aa2c7381c0ad2c8381c0af2c8b81c0b22c9381c0b52c9b81c0b82ca381c0bc2cab81c0c02cb381c0c52cbb81c0cb2cbb81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨8,16,272,288,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26316 :=
  Segment.checked (readColumns 256 0x1cae0700a49be29175b81c029279381c02927c381c02927eb81c02a281381c02a283381c02b285381c02c287381c02c288b81c02e28a381c02f28bb81c03028cb81c03228e381c03328f381c03528fb81c037290b81c039291381c03b291b81c03d292381c040292b81c042293381c045293381c048293381c04b293381c04e293381c051292b81c054292381c058291381c05c290b81c06028fb81c06428eb81c06828db81c06c28cb81c07128b381c07528a381c07a289381c07f288381c084287381c089286381c08e285381c093284381c098283381c09d281b81c0a3280381c0a827eb81c0ae27d381c0b427bbc5e2eb75b81c0ba47a3bddeea75381c0c0477badd6e773b81c0c8474b91c8e07034cc0000000000000000000001729f162260596941692445ae8f16e2385c08d172381c08d274381c08d275b81c08e277381c08f278b81c09027a381c09127b381c09227bb81c09427c381c09627c381c09927c381c09b27c381c09e27bb81c0a127b381c0a527ab81c0a827a381c0ac279b81c0b1278b81c0b6277b81c0bb276b81c0c1275381c0c9273b81c0d220000007c3c05fee718138c608e0183381c0dc283b81c0d8284381c0d5284b81c0d3285381c0d0285b81c0cd285b81c0cb285b81c0c8286381c0c5286381c0c3286381c0c1286381c0be285b81c0bc285b81c0ba285b81c0b7285381c0b5285381c0b3284381c0b2283b81c0b0283381c0af282381c0ae281b81c0ad280b81c0ac280381c0ab27f381c0aa27e381c0a927d381c0a927c381c0a827ab81c0a8279b81c0a8278381c0a8277381c0a8275b81c0a8274b81c0a8273381c0a9271381c0a926faa85b4ab16a2b0592ae15eac841d2e07036c9ece0703589fee070348a0ce070338a1ae070328a26e070310a30e0702e8a3ae0702d0a42e0702c4a4ae0702bca52e0702b8a5ae0702b8a60e07031d8eae399b81c0af29b381c0b029cb81c0b129e381c0b329f381c0b42a0381c0b72a1381c0b92a2381c0bb2a2b81c0be2a3b81c0c12a4381c0c32a4b81c0c62a4b81c0c92a5381c0cd2a5381c0d02a5381c0d42a4b81c0d82a4b81c0db2a438068ce41a2ba4684ef1a03d4678fb19c40c6630d100000000000072b81c0de6f370de4e070365b2d137cb81c0d66b330dfce070351a8c8381b81c0d369b14e10e070349a4c3386381c0d168b04e20e070341a0c8642fd22ae07033d9ec6632f5232e0703399cc562aed23ce0703359ac361af97cb9591381c0b8293b81c0b6296381c0b4298b81c0b329b381c0b229db81c0b12a0b81c0b02a3381c0af2a5b81c0ae2a8381c0ad2aab81c0ac2ad381c0ab2af381c0aa2b1381c0a92b3381c0a82b5381c0a82b6b81c0a72b8381c0a72b9b81c0a62bb381c0a62bcb81c0a62be381c0a62bf381c0a62c0b81c0a72c1b81c0a72c2b81c0a82c3b81c0a92c4b81c0ab2c5b81c0ac2c6b81c0ae2c7381c0b12c8381c0b32c8b81c0b62c9381c0b92c9b81c0bd2ca381c0c12cab81c0c62cb381c0cb2cb381c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨0,8,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26697 :=
  Segment.checked (readColumns 256 0x6f8bc5d2e0700bc9e0e0700bc9ece0700bc9f8e0700c0a00e0700c0a0ae0700c0a12e0700c4a1ae0700c8a22e0700cca28e0700d0a2ee0700d4a34e0700d8a3ae0700e0a3ee0700e4a44e0700eca46e0700f4a4ae0700fca4ee070104a50e07010ca52e070118a56e070120a58e07012ca58e070138a5ae070144a5ce070150a5ce07015ca5ae07016ca58e070178a56e070188a52e070198a4ee0701aca48e0701bca42e0701cca3ae0701e0a34e0701f4a2ee070208a28e070218a20e07022ca1ce070240a16e070254a10e070268a0ce07027ca06e070290a00e0702a89fae0702bc9f4e0702d49ece0702e89e6e0703049dce070320a7d2774b81c0d13a0c78683181a0c506811019fc3467d0a19ec206790519dc106750219cc046710019b400668ff199bfc662ff197c006590019540465101192c0c6450418fc186370818b4304172aa1622885989f1692745b09c16e26c5c09b172381c09c273b81c09c274b81c09d275381c09f275b81c0a0276b81c0a2277381c0a4277b81c0a6277b81c0a9278381c0ac278381c0af278381c0b2277b81c0b6277b81c0ba277381c0bf276381c0c4275381c0ca273b81c0d220000000007db985fee1181381c0dd282381c0d9283381c0d6284381c0d2284b81c0cf285381c0cc285b81c0c9286381c0c7286b81c0c4286b81c0c1286b81c0be287381c0bc287381c0b9287381c0b7287381c0b4286b81c0b2286381c0b0285b81c0ae285381c0ac284b81c0ab284381c0a9283b81c0a8282b81c0a6282381c0a5281381c0a4280b81c0a327fb81c0a227eb81c0a127db81c0a027c381c0a027b381c0a0279b81c09f278381c09f276b81c09f275381c09f273b81c0a0271b81c0a026fa805b0a1166a8458aa2172b81c0de5fa8cde6e07035d74a637e381c0d25baa0e08e0703317ab95cad168aa585381c0c562add6eb0582a5620e07031188b65b2bd5eac562a1a2ae07031188a738d381c0c361a94e3ce07030d86a5391381c0c261290e4ce07030d86a5394b81c0c361a94e5ae07030d86a6398381c0a8299b81c0a929b381c0ab29c381c0ac29db81c0ae29eb81c0b029fb81c0b32a0b81c0b52a1b81c0b82a2381c0ba2a2b81c0bd2a3b81c0c02a4381c0c32a4381c0c62a4381c0ca2a4381c0cd2a4381c0d12a4381c0d42a3b81c0d82a3381c0dc2a2b80686e51a0ba867ef019dbd866efe198c1c64d1510000000000076b99cce070369b4d3479ba5d2e07035daece47c3b1d8e070359accb47e3b9dce070351a8c8480381c0d369b18e06e070349a4c4383381c0d168b2994c2485381c0d06832190c0486b81c0cf67b1d8ebe488381c0bd28a381c0bc28c381c0ba28e381c0b9290381c0b7292b81c0b6295381c0b5298381c0b429b381c0b429eb81c0b32a1b81c0b32a4b81c0b22a7381c0b22a9b81c0b12ac381c0b12aeb81c0b02b0b81c0af2b2381c0af2b4381c0ae2b5b81c0ae2b7381c0ad2b8b81c0ad2b9b81c0ad2bb381c0ad2bc381c0ad2bdb81c0ad2beb81c0ae2bfb81c0af2c0b81c0b02c1b81c0b12c2b81c0b22c3b81c0b42c4381c0b62c5381c0b92c5b81c0bc2c6381c0bf2c6b81c0c22c7381c0c72c7b81c0cb2c8381c0d12c8381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨8,16,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 26761 :=
  Segment.checked (readColumns 256 0x72b81c03026f8c05d4e0700c09e2e0700c09eee0700c09f8e0700c0a02e0700c0a0ae0700c4a12e0700c4a1ae0700c8a20e0700cca28e0700d0a2ee0700d4a34e0700d8a3ae0700e0a40e0700e4a44e0700eca48e0700f4a4ae0700fca4ee070104a50e070110a54e070118a56e070120a58e07012ca5ae070138a5ae070144a5ce070150a5ce07015ca5ae07016ca5ae070178a56e070188a52e070198a4ee0701a8a48e0701bca42e0701cca3ae0701e0a34e0701f4a2ee070204a26e070218a20e07022ca1ae070240a16e070254a10e070268a0ae07027ca06e070290a00e0702a89f8e0702bc9f2e0702d49ece0702ec9e4e070308a772d773b1d8ea7539dcee070325a7f2374381c0d43a146c685161a0c486810e1a042c67f0819f41467b0319e4046770019cbfc670fe19bbf466afd199bf4662fd197bf465afd195bf8652fe1933fc64900190c0863d0318d41862b09105c2bc58aa6166a8c5a6a116ca7c5ba9f17027c5c8e07027c9cee0702809d0e0702849d4e07028c9d6e0702909d8e0702989dae0702a49dce0702ac9dee0702b89dee0702c49dee0702d09dee0702e09dce0702f09dae0703009d8e0703189d4e0703309cce0703508000000001f0e717e3845fee070374a04e070364a08e070358a0ae07034ca0ee07033ca10e070330a12e070324a14e070318a16e070310a16e070304a18e0702f8a18e0702eca18e0702e4a18e0702d8a18e0702d0a16e0702c8a16e0702c0a14e0702b8a12e0702b0a10e0702aca0ce0702a4a0ae0702a0a08e070298a04e070294a02e0702909fee07028c9fae0702889f6e0702849f2e0702809eee07027c9e8e07027c9e4e07027c9dee07027c9d8e07027c9d2e07027c9cce07027c9c4e07027c9baa016aa80596a0161a845d2e0703717aa337ab81c0d65c294dfce0703456ca8382b81c0ca5e2e170b359aa5618e07031188b65b2bd5ea8588b81c0c4622d96caf57aad56a768b381c0c361a98e36e07030984a4390381c0c261290e48e07030984a3394381c0c261290e56e07030984a4397b81c0c361a94e64e07029ca6ae0702a0a70e0702a4a74e0702aca7ae0702b4a7ee0702bca82e0702c4a86e0702d0a8ae0702d8a8ce0702e4a90e0702f0a92e0702f8a94e070304a96e070314a96e070320a96e07032ca96e07033ca96e070348a94e070358a92e070368a90e070378a8ee21a2b9c686ed1a03c867af919c4046650a19246c4000000001c8e271381c0de6f3711dce773b81c0d96cb491e8ea75381c0d76bb351f0ec76381c0d56ab291f8ee77381c0d46a31d1feef77b81c0d369b15206e070349a4c3383381c0d168b2592c1484b81c0d06832190c0486381c0cf67b1d8ebe487b81c0bd289b81c0bb28b381c0ba28d381c0b828f381c0b7291b81c0b6294381c0b5297381c0b429a381c0b329db81c0b32a0b81c0b32a4381c0b22a6b81c0b22a9b81c0b22ac381c0b12ae381c0b02b0381c0b02b2381c0af2b3b81c0af2b5381c0af2b6b81c0ae2b8381c0ae2b9b81c0ae2bab81c0ae2bc381c0ae2bd381c0ae2beb81c0af2bfb81c0af2c0b81c0b02c1b81c0b22c2b81c0b32c3381c0b52c4381c0b72c4b81c0b92c5b81c0bc2c6381c0bf2c6b81c0c32c7381c0c72c7b81c0cc2c7b81c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨0,8,288,320,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26033 :=
  Segment.checked (readColumns 256 0x1be2b174b81c02a278381c02a27b381c02b27db81c02b280381c02b282381c02c284b81c02c286381c02d288381c02e289b81c02f28b381c03028cb81c03228e381c03328f381c035290381c037291381c039291b81c03b292381c03d293381c03f293381c042293b81c044294381c047294381c04a294b81c04d294b81c050294381c053293b81c057293381c05b292381c05f291381c063290381c06728f381c06c28e381c07028cb81c07528bb81c07a28ab81c07f289381c084288381c089287381c08e286381c093284b81c098283b81c09d282381c0a2280b81c0a827f381c0ad27db81c0b327bb81c0b927a3c5e2ef77ba9d4e0702fd5e0ec763a1d0e07031d1d4e773b95cae0703412792719f48067d1c19f46067d1519ec4867b0f19e4306770a19d4206730719c41866f0519b41066904199c0c66303197c0c65b03195c0c65303193c1064b0519141863f0718e4206310b5ea8498c9d166a685a69916c2605b89717025c5c6e0702609cce0702649d0e0702689d2e07026c9d6e0702749d8e07027c9dae0702849dce0702909dee0702989dee0702a49e0e0702b49e0e0702c09e0e0702d09dee0702e09dce0702f49dae07030c9d6e0703249d0e07034480000000000001eae517cb805f8e07036c9fce07035c9fee070350a02e070340a04e070334a06e070328a08e07031ca08e070310a0ae070308a0ae0702fca0ae0702f0a0ae0702e8a0ae0702e0a08e0702d8a06e0702d0a04e0702cca02e0702c4a00e0702c09fce0702b89fae0702b49f8e0702b09f4e0702a89f2e0702a49eee0702a09eae0702a09e6e07029c9e0e07029c9dce07029c9d6e07029c9d0e07029c9cae07029c9c4e0702a09bca816caa45a0aa162aac578ad172b81c0dd27a381c0d727eb81c0d3282b81c0ce285b81c0c8288b81c0b928b381c0b128db81c0ae290381c0ac292381c0ab294381c0aa295b81c0c562aa8e5ee0703198cab399381c0ab29ab81c0ad29c381c0ae29db81c0af29eb81c0b129fb81c0b32a0b81c0b62a1b81c0b82a2b81c0bb2a3b81c0bd2a4381c0c02a4b81c0c32a5381c0c62a5b81c0c92a5b81c0cc2a5b81c0d02a5b81c0d42a5381c0d72a4b81c0db2a438068ee41a2ba4686ee1a0bd067afb19cc086650c100000000000077b9dcee070365b2d247aba9d4e070359accc47d3b5dae070355aac947f3bddee07034da6c6481381c0d26930ce0ce070345a2c1384b81c0d0682fce1ae07033d9ec6632f5220e0703399cc562af1226e0703359ac4622e922ee0703359ac361af97cb958db81c0b828fb81c0cb65b0582bc5e2e572b6691b81c0b5294381c0b4297381c0b329a381c0b229d381c0b12a0381c0b12a3b81c0b02a6b81c0b02a9381c0b02ac381c0b02aeb81c0b02b0b81c0af2b2b81c0af2b4b81c0af2b6381c0af2b7b81c0af2b9381c0af2bab81c0af2bc381c0af2bdb81c0af2beb81c0af2c0381c0af2c1381c0b02c2381c0b02c3381c0b12c4381c0b22c5381c0b32c6381c0b52c6b81c0b72c7b81c0b92c8381c0bc2c8b81c0bf2c9381c0c32c9b81c0c72ca381c0cb2cab81c0d12cab81c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨8,16,288,320,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 26058 :=
  Segment.checked (readColumns 256 0x1cae0700ac9be2b175381c02b278b81c02b27bb81c02b27e381c02b280381c02b282b81c02c284b81c02d286381c02d288381c02e289b81c02f28b381c03028cb81c03228e381c03328f381c035290381c037291381c039291b81c03b292b81c03d293381c03f293b81c042293b81c044294381c047294381c04a294b81c04d294b81c050294381c053293b81c057293381c05b292381c05f291381c063290381c06728f381c06c28e381c07028cb81c07528bb81c07a28ab81c07f289381c084288381c089286b81c08e285b81c093284b81c098283381c09d282381c0a2280b81c0a827f381c0ae27d381c0b327bb81c0ba279b81c0c0277badd6e773b81c0c8474381c0d329ec9067d1e19f46867d1619f44c67b1019ec346790a19dc206770619d4146710419bc0c66d0219a40466701198c0465f00197400659011954046510119340864703190c1063d0518d41c6250c5f29498ea01672745a89c16ca6c5ba9b17026c5c8e0702709cce0702709d0e0702789d2e07027c9d4e0702849d6e07028c9dae0702989dce0702a09dce0702ac9dee0702bc9dee0702c89dee0702d89dee0702e89dce0702fc9d8e0703149d4e07032c9cee07034c80000000000001dcea17ab845f0e0703709f6e0703609fae0703509fce070344a00e070334a02e070328a02e07031ca04e070310a06e070308a06e0702fca06e0702f0a06e0702e8a06e0702e0a04e0702d8a02e0702d0a00e0702cc9fee0702c49fce0702bc9fae0702b89f6e0702b49f4e0702ac9f2e0702a89eee0702a49eae0702a09e6e07029c9e2e07029c9dee0702989d8e0702989d4e0702989cee0702989c8e07029c9c0a716e2a05aca9166aa8584ab15cab85d2e07036c9ece0703589fee070348a0ce070334a1ae070320a26e0702e0a30e0702c0a3ae0702b4a42e0702aca4ce0702a8a54e0702a4a5ae0703158aa9398b81c0c562aa8e68e0702a8a6ee0702b0a74e0702b4a7ae0702b8a7ee0702c0a82e0702c8a88e0702d0a8ae0702dca8ee0702e4a92e0702f0a94e0702f8a98e070304a9ae070310a9ae07031ca9ce07032ca9ce070338a9ae070348a9ae070354a9ae070364a98e070374a96e11a4b9868eeb1a2bc0684f619fbf467505199c3c40000000001c8e271381c0de6f3711e0e874381c0d96cb451eceb75b81c0d66b32d1f4ed76b81c0d46a3211fcef77b81c0d369b15204f178b81c0d168b0920ae070341a0c0384b81c0d0682fce18e07033d9ec6632f521ee0703399cc562aed226e0703359ac4622e922ce0702e4a32e07033198c2612f57ab758eb81c0b6291381c0b5293381c0b4296381c0b3299381c0b229c381c0b129fb81c0b02a2b81c0b02a6381c0b02a8b81c0b02abb81c0b02ae381c0b02b0b81c0b02b2b81c0b02b4381c0b02b6381c0b02b7b81c0b02b9381c0af2bab81c0af2bc381c0af2bd381c0af2beb81c0b02bfb81c0b02c0b81c0b02c2381c0b12c3381c0b22c4381c0b32c4b81c0b42c5b81c0b62c6b81c0b82c7381c0ba2c8381c0bd2c8b81c0c02c9381c0c32c9b81c0c72ca381c0cc2ca381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨0,8,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 27987 :=
  Segment.checked (readColumns 256 0x6f8c85d0e0700c89dee0700c89eae0700c89f4e0700c89fee0700c8a06e0700cca0ee0700cca16e0700d0a1ce0700d0a24e0700d4a2ae0700d8a30e0700dca36e0700e4a3ce0700e8a40e0700eca46e0700f4a4ce0700fca50e070104a54e07010ca58e070114a5ce07011ca5ee070128a62e070130a64e07013ca66e070148a68e070154a68e070164a68e070170a68e070180a68e070190a68e0701a0a66e0701b0a64e0701c0a62e0701d0a58e0701e4a733392381c07e39dcce3ae070208e30e07021ca28e070230a20e070244a813a86381c0963a24de10e07026ce8f3482b81c0a13a4cca04e070298e952f7f381c0ac3a64b1f6e0702c8e9b287bb81c0b83a7491e6e0702fce9f1e77b81c0c73a8461d2e070344ea3111a8c2c6a3061a84086a0fd1a7be469cf61a73cc69af11a63bc696ed1a53ac692ea1a3ba468ce81a239c686e61a0b9867ee619f394678e519d394670e519b398668e619939c65ee71963a0652e9192ba8644ec18f3b4634ef5e2e0a2af2642bca1ef767ab49a6ac171381c0de6baacdcae070371b6ac373b81c0da6d351a8c763ab55d2e0702b89d6e0702bc9d8e0702c49dae0702cc9dae0702d89dce0702e09dce0702ec9dce0702fc9dae07030c9d8e07031c9d4e0703349cee07034c80000000000000001e2e217b381c0db27d381c0d627e381c0d227f381c0ce280381c0ca280b81c0c7281b81c0c3282381c0c0282381c0bd282b81c0ba282b81c0b8282381c0b6282381c0b4281b81c0b2281b81c0b0281381c0ae280b81c0ac280381c0aa27fb81c0a927eb81c0a727e381c0a627d381c0a427cb81c0a327bb81c0a227ab81c0a1279b81c0a0278381c09f277381c09e275b81c09d274381c09d272b81c09c2702705b49c1682705909c172b81c0de61270de8e07035d7e9d37eb81c0d160278e0ae070341a0bf5fabd5e9e585b81c0bf5fabd5e9e488b81c0bf5fabd5ea753a7962ee0702fd7eae572994ca251275a38e0702fd7e9d390381c0bf5fa74e48e0702fd7e9d394381c0bf5fa74e58e0702fd7e9e398381c09f299b81c0a029b381c0a129cb81c0a329e381c0a429fb81c0a62a0b81c0a82a1b81c0aa2a2b81c0ac2a3b81c0af2a4b81c0b12a5b81c0b42a6381c0b62a7381c0b92a7b81c0bc2a7b81c0bf2a8381c0c22a8381c0c52a8381c0c92a8381c0cc2a8381c0d02a7b81c0d32a7b81c0d72a7381c0db2a6380696e31a4ba068eee1a23cc682fa19ec0466f0a19745840000001d8e673381c0d1378ba1d0e07032cdeaea75381c0d46a3211f2ec76381c0d369b151f6ed76b81c0d168b091fcef77b81c0d068301202f078381c0d0682fd206f178b81c0cf67af520cf379b81c0ce672f1210f47a381c0ce672ed216f57ab81c0cd66ae921af67b381c0cd66b1188ba588381c0cd66b0d86b9489b81c0cc6630984b848b381c0b828d381c0b728f381c0b6292381c0b5295b81c0b5299b81c0b429e381c0b42a2381c0b42a5381c0b42a8381c0b52ab381c0b52adb81c0b62af381c0b62b1381c0b72b2b81c0b72b4381c0b72b5b81c0b72b7381c0b72b8b81c0b62b9b81c0b62bb381c0b62bc381c0b62bdb81c0b62beb81c0b72bfb81c0b82c0b81c0b82c1381c0ba2c2381c0bb2c3381c0bd2c3b81c0bf2c4381c0c22c5381c0c52c5b81c0c92c6381c0cd2c6381c0d22c6b81c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨8,16,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 27994 :=
  Segment.checked (readColumns 256 0x1cae0700cc9be33175381c032278381c03227ab81c03227d381c03227fb81c033281b81c033283b81c033285381c034287381c035288b81c03628a381c03728c381c03828db81c03928eb81c03a290381c03c291b81c03d292b81c03f293b81c041295381c043296381c045297381c048297b81c04a298381c04d299381c04f299b81c052299b81c05529a381c05929a381c05c29a381c06029a381c06429a381c068299b81c06c299381c070298b81c074296b81c07929d4c646e0701f8e75328eb81c08238c381c087289b81c08c287b81c0912a0ce616e070258e8b3684381c09c3a3cce08e070284e933180b81c0a73a5cb9fce0702b0e992b7d381c0b23a6c9dece0702e4e9f2279381c0c03a8475dce070320ea11774381c0d33a8c406a30a1a8c146a1001a83f069ef81a73d069af21a6bbc698ed1a5bac694ea1a43a468ee71a3398688e61a1b94682e419fb9067ce419e38c674e319c39066ce419a390664e5197b94658e6194b9c64ae81913a463ceb18d3b062cef188bc990b42853e19cb1269ac05c8e070371aeb0373381c0da6d351a8c8642c15d0e07036db6d56ab2592b1575381c0b2275b81c0b4276381c0b6276b81c0b8276b81c0bb276b81c0be276b81c0c1276381c0c5275b81c0c9274b81c0ce273381c0d520000000000000000078b81c0de27ab81c0d827cb81c0d327db81c0cf27eb81c0cb27fb81c0c8280381c0c4280b81c0c1281381c0be281381c0bb281381c0b8281381c0b6281381c0b4280b81c0b2280381c0b0280381c0ae27fb81c0ac27f381c0aa27eb81c0a927db81c0a727d381c0a627cb81c0a427bb81c0a327ab81c0a2279b81c0a1278b81c0a0277b81c09f276381c09e275381c09d273b81c09d271b81c09c26fa705b09c166a7058c9b174b81c0dc60a70dece0703597c9d37fb81c0d05fa74e0ee070341a0bf5fab95c9d586b81c0bf5fab95c9d489b81c0bf5fab95ca653275630e0702fd7e9d38eb81c0be5f270e44e0702f97c9c393381c0be5f270e54e0702f97c9c397381c0bf5fa74e62e070278a6ae07027ca70e070280a76e070288a7ce07028ca80e070294a86e07029ca8ae0702a4a8ee0702aca92e0702b8a96e0702c0a9ae0702c8a9ce0702d4aa0e0702e0aa2e0702ecaa2e0702f8aa4e070304aa4e070310aa6e07031caa6e07032caa4e070338aa4e070348aa2e070354aa2e070364a9ee070374a9ce11a6398694eb1a43c068af61a13f467b0519c43865b1c10000071b81c0db276b99cce070340de4e974b81c0ca37aba9d4e070318df2ec76381c0d2693111f6ed76b81c0d168b051fcef77b81c0d0682fd202f078381c0cf67af9206f178b81c0ce672f120af279381c0ce672ed210f47a381c0cd66ae9214f57ab81c0cd66ae9218f67b381c0cd66b0d86b95873ddeee07033198c2612e1622e07033198c2612e1228e07033198c2612f57ab758bb81c0b728db81c0b6290381c0b5293b81c0b4297b81c0b429cb81c0b42a1381c0b42a4b81c0b42a7b81c0b42aab81c0b52ad381c0b62aeb81c0b72b0b81c0b72b2381c0b72b3b81c0b72b5381c0b72b6b81c0b72b8381c0b72b9b81c0b72bab81c0b72bc381c0b72bd381c0b72be381c0b82bf381c0b82c0381c0b92c1381c0ba2c2381c0bc2c2b81c0be2c3b81c0c02c4381c0c32c4b81c0c62c5381c0c92c5b81c0ce2c6381c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨0,8,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 27290 :=
  Segment.checked (readColumns 256 0x1be2d174381c02d277b81c02d27ab81c02d27d381c02d27f381c02d281381c02e283381c02e285381c02f286b81c030288b81c03028a381c03228bb81c03328d381c03428e381c03528fb81c037290b81c039292381c03b293381c03c294381c03f294b81c041295b81c043296381c046296b81c048296b81c04b297381c04e297381c052296b81c055296b81c059296381c05c295381c060294381c064293381c069292381c06d290b81c07128f381c07628db81c07b28bb81c08028a381c085288b81c08a287381c08f286381c094284b81c099283381c09f281381c0a427fb81c0aa2a2ce1f8e0702c0e93327c381c0b73a5cade8e0702f8e9b2577b81c0c63a7c79d4e873b95cae0703416a1171a84446a10c1a841c6a1031a7bfc69efc1a73e469af61a6bd0698f21a5bc0694ef1a4bb468eec1a33ac68aea1a1ba8684e91a03a467ce819eba0676e819cba066ee819aba0666e91983a465aea1953a864ceb191bb176b128fbb98caa28dbc198a828bbcda2a6288bddaaa6283c05c4e070379b0a6472b81c0dd6eb6db6d96cb49a4c46229ddd0e070365b2d26931188a8575381c0aa275b81c0ac276381c0ae276b81c0b0277381c0b3277381c0b6277381c0b9277381c0bd276b81c0c1276381c0c6275381c0cb273b81c0d3200000000000000000000076b81c0dc279381c0d627ab81c0d127bb81c0cc27cb81c0c827d381c0c527d381c0c227db81c0c027db81c0bd27d381c0bb27d381c0b927d381c0b727cb81c0b527c381c0b327bb81c0b127b381c0af27ab81c0ae27a381c0ac279381c0ab278b81c0aa277b81c0a8276b81c0a7275b81c0a6274b81c0a6273381c0a5272381c0a42702905b6a416a290594a41612945cae07037578a537a381c0d75b2a0dfce07034964aa383381c0cc59ab0e1ae0703158ab75baa5226e07031188b65b2bd5ea758c381c0c361ad168ad56aa552a568eb81c0c261290e44e07030984a3393381c0c160a88e54e07030582a2397381c0c160a88e64e07030984a339ab81c0a429c381c0a529db81c0a629f381c0a82a0b81c0a92a1b81c0ab2a3381c0ad2a4381c0b02a5381c0b22a6381c0b42a6b81c0b72a7b81c0b92a8381c0bc2a8b81c0bf2a9381c0c22a9381c0c52a9381c0c92a9381c0cc2a9381c0cf2a9381c0d32a8b81c0d72a8b81c0db2a838069ce31a6ba0696ed1a43c868af81a13fc67b0719bc44400000001dae673381c0d0379ba5d2e070328deeeb75b81c0c637dbb5dae070345a2c247f3bddee070341a0c0480bc1e0e07033d9ebd4823c9e4e0703399cbc483bcde6e0703359aba484bd1e8e0703359ab94863d9ece07033198b84873ddeee07033198b7488be1f0e07032d96b648a381c0cb65b0582b648bb81c0cb65b0180b548d381c0b528f381c0b4291381c0b3294381c0b3298381c0b229c381c0b22a0b81c0b12a4381c0b12a7b81c0b12aab81c0b22adb81c0b32afb81c0b42b1b81c0b52b3381c0b62b5381c0b62b6b81c0b72b8381c0b72b9b81c0b72bb381c0b72bc381c0b72bdb81c0b72beb81c0b72c0381c0b82c1381c0b82c2381c0b92c3381c0ba2c4381c0bb2c4b81c0bc2c5b81c0be2c6381c0c02c7381c0c22c7b81c0c52c8381c0c92c8b81c0cd2c8b81c0d22c9381c0d92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨8,16,320,352,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 27248 :=
  Segment.checked (readColumns 256 0x1cae07021d0e2e36f8b85d2e0700b49e0e0700b49eae0700b49f4e0700b49fce0700b8a04e0700b8a0ce0700bca14e0700bca1ae0700c0a20e0700c4a26e0700c8a2ce0700cca32e0700d0a38e0700d8a3ce0700dca42e0700e4a46e0700eca4ae0700f4a4ee0700fca52e070104a54e07010ca58e070118a58e070124a5ae07012ca5ae070138a5ce070148a5ae070154a58e070164a56e070170a54e070180a50e070190a4ce0701a4a46e0701b4a40e0701c8a3ae0701d8a34e0701eca2ee070200a28e070214a22e070228a1ce07023ca16e070250a10e070268a0ae07027ca04e0702949fee0702aca8d367db81c0b13a4cc1eee0702dce992a79b81c0bf3a6c91deed76badd6e773b81c0c76a7c75d0e070348ea1151a84406a10b1a841869f021a7bf869cfa1a73dc69af51a63cc696f11a5bbc694ee1a43b068eeb1a33a8688e91a1ba0682e81a039c67ce719e398676e619cb9866ee619ab98664e7197b9c658e8194ba064ce9191ba863eeb18e3b58caf28bbbd98ac289bcda2aa2863e5aaaa272381c0dc6c2acdcee070369b4d369b198cac574b81c0da6d351a8c763ab55d4e0702b89d8e0702c09dae0702cc9dae0702d49dce0702e09dce0702ec9dce0702fc9dae07030c9d8e0703209d4e0703349cce07035480000000000000000000001dae0703649e2e07034c9e8e0703389ece0703289eee0703189eee07030c9f0e0703009f0e0702f89f0e0702f09eee0702e49eee0702dc9eee0702d49ece0702cc9eae0702c49e8e0702c09e6e0702b89e4e0702b49e2e0702ac9dee0702a89dae0702a49d6e0702a09d2e07029c9cee0702989cae0702949c4e0702949bca416ca905a2a416329057ea4174b81c0db5ca98deee07035966a8380381c0d1284381c0cb287381c0c562ae170b158aa9628e07031188b65b2bd5ea758d381c0a528fb81c0a3291b81c0c160a88e50e07030582a1396381c0c160a84e60e07030582a1399b81c0c160a88e6ee07028ca74e070290a7ae070294a80e07029ca86e0702a0a8ae0702a8a90e0702b0a94e0702b8a98e0702c4a9ce0702cca9ee0702d4aa2e0702e0aa4e0702ecaa6e0702f8aa8e070304aa8e070310aaae07031caaae070328aaae070338aaae070344aa8e070354aa8e070364aa6e070374aa4e11a839469cea1a63bc694f51a3bec6870219f42866f15100000072389c4e07036cddce773b81c0cf379ba5d2e070324deeeb75b81c0c537dbb5dae070345a2c147f3bddee070341a0bf480bc1e0e07033d9ebd4823c9e4e0703399cbb4833cde6e0703359ab9484bd1e8e07033198b8485bd5eae07033198b7486bd9ece07032d96b64883e1f0e07032d96b64893e5f2e07032d96b548ab81c0cb65b0180b548c381c0ca652fd7eb448db81c0b4290381c0b3292b81c0b2296381c0b229a381c0b129f381c0b12a3381c0b12a7381c0b12aa381c0b22ad381c0b22af381c0b42b1381c0b52b3381c0b62b4b81c0b62b6381c0b72b7b81c0b72b9381c0b82bab81c0b82bc381c0b82bd381c0b82beb81c0b82bfb81c0b92c0b81c0b92c1b81c0ba2c2b81c0ba2c3b81c0bb2c4b81c0bd2c5381c0be2c6381c0c02c6b81c0c32c7381c0c62c7b81c0ca2c8381c0ce2c8b81c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨0,16,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 26494 :=
  Segment.checked (readColumns 256 0x6f0e05bc37174381c037277381c037279b81c03727bb81c03727db81c03727fb81c037281381c038282b81c038284381c039286381c03a287381c03b288b81c03c28a381c03d28bb81c03e28cb81c04028e381c04128f381c043290381c045291381c047292381c049293381c04b294381c04e295381c050296381c053297381c055297381c058297b81c05c298381c05f298381c062298381c066297b81c06a297381c06e296b81c072295b81c077293b81c07b29f4c644e070200e852e8e381c0853a24fa7d389c4b22ee07022968f3a9d4b624e07023d2932e87381c0943a64ba14e070264e9d2d83381c09e3a84b606e070290ea32b7fb81c0aa3a94a9f6e0702c0ea7277bb81c0b73aa491e6e0702f8eab2077b81c0c63ab46dd2e070344eaf151abc406af0a1abc146acff1ab3e46aaf41aabc06a8ec1a9ba46a6e71a93906a2e21a838069ee01a6b81c0dd2a6381c0dc2a5381c0db2a4b81c0da2a3b81c0d92a3381c0d82a2381c0d82a1381c0d72a0381c0d729fb81c0d729eb81c0d729d381c0d729bb81c0d729a381c0d8298b81c0d8297381c0d9295b81c0da294381c0db292381c0dc290b81c0dd28eb80632e118a38c61ee771b81c0dd3843b1c8e07036cdf8f673381c0da373b81c0d8274381c0d8274b81c0d7275381c0d6275381c0da6d350dd4e070365b2d2375381c0d96cb44dd2e070365b2d1374381c0d3273381c0d720000000000000000000000000074381c0d7276b81c0d0277b81c0cc278b81c0c8279381c0c5279381c0c2279b81c0bf279b81c0bc279b81c0ba279b81c0b8279381c0b6278b81c0b4278b81c0b2277b81c0b1277381c0af276b81c0ae275b81c0ad274b81c0ac273b81c0ab272381c0aa2702a45b8a916aaa0592a816029c574a615ba945d0e0703716aa437b381c0d75aa8cdfee07034578af57a8520ee070341a0c86430180b058281a1ae07030180b0582a1509f589b81c0bf5fab95ca653289449d68cb81c0be5f270e3ce0702f97c9b391b81c0be5f26ce4ee0702f97c9b395b81c0be5f26ce5ee070270a66e070274a6ce070278a72e07027ca7ae070280a80e070288a84e07028ca8ae070294a8ee07029ca92e0702a4a96e0702aca9ae0702b4a9ee0702bcaa2e0702c8aa4e0702d4aa6e0702e0aa8e0702e8aaae0702f4aaae070304aace070310aace07031caace070328aace070338aaae070344aaae070354aa8e070364aa6e070374aa4e11a839869ceb1a63c4694f71a3bf86870519fc38671191000071b81c0dc275b81c0d0277b81c0ca279b81c0c527b381c0c227cbd5eaf2793b1d8e0702fd5f6e0702f49fae0702ec9fee0702e4a02f87c3c1e0e0702e1204e07033198b73823edf6f279381c0cc662dd60afb7dbc9e4e07033198b75833f1f8f379b81c0cc662dd60efd7ebcde6e07033198b75843d1e8e07033198b7484bd1e8e07033198c2612dd616f57ab81c0cc6630984b75863d9ece07033198c2612dd61cf77bb81c0cc6630984bd5eadda1ef77bb81c0b73893e5f2e0702dce2ce0702dca3ce0702dca770d86b81c0b83a445228e0702e4e9ee0702e8aa8e0702f0ab0e0702f4ab8e0702fcabee070300ac6e070308acce07030cad2e07030cad8e070310adee070310ae2e070310ae8e070310aece070310af0e070310af4e070314af8e070314afce070318b00e07031cb02e070324b06e07032cb08e070334b0ae070344b0ce070354b0f3399b81c0db3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨0,8,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27983 :=
  Segment.checked (readColumns 256 0x1be31174381c031277381c030279b81c03027c381c03027e381c030280381c031281b81c031283b81c032285381c032286b81c033288381c034289b81c03528b381c03628c381c03728db81c03928eb81c03a290381c03c291381c03e292381c040293381c042294381c044295381c046295b81c049296b81c04b297381c04e297b81c051298381c054298381c057298381c05b298381c05f297b81c062297381c066296381c06b294b81c06f293381c073291381c07828f381c07d28cb81c08228b381c0872a2cf224e070230e953887381c0913a6cd616e070258ea13383b81c09c3a94c208e070288ea72e80381c0a83aaca9f8e0702b8ead277c381c0b53abc89e8e0702f0eb11d78381c0c53acc5dd4e07033ceb5101ad4286b5041ad3fc6b4f91ad3d46b2f11acbb86b0eb1ac3a06aee61ab3906aae21aa3806a6e01a9381c0dd2a8381c0dc2a7b81c0db2a6b81c0da2a6381c0d92a5381c0d82a4381c0d82a3b81c0d72a2b81c0d72a1b81c0d72a0b81c0d629f381c0d729e381c0d729cb81c0d729b381c0d8299b81c0d8298381c0d9296b81c0da295381c0db293381c0dc291b81c0de28fb81c0dd28d3f5faee7739dcee371b81c0db68b3edf6ed76b99cce070365622f87c3b1d8e673381c0d7585bd5eaea75381c0d64823c9e4e974b81c0d5476badd6e974b99cce070365b2d56ab45a2c18773b1d8ea7539dcee070365b2d168b05ddcec763a9d4e773b81c0d96cb45a2c27773b1d8ea7539dcee070365b2d26930dddcec763a9d4e773b81c0d369b159dae07031c9d8e07032c9d4e07033c9cee070350800000000000000000000000000001cae07034c9d2e0703389d6e0703249d8e0703149dae0703089dce0702fc9dce0702f09dce0702e49dce0702dc9dce0702d49dae0702cc9d8e0702c49d6e0702bc9d4e0702b49d0e0702b09cce0702ac9c8e0702a89c0a916f2a05b4a7169a98592a51612905cae0703757aa337ab81c0d75ca8cdfee07034972a2383b81c0ca5fa88e1ce07030582b158a85228e07030180b058281232e07030180b0582a1509f58fb81c0bf5fabd5ea753a8d469e691b81c0bf5fa74e50e0702fd7e9d396381c0bf5fa74e60e0702fd7e9d39a381c09e29bb81c09f29db81c0a029f381c0a12a0b81c0a22a2381c0a42a3381c0a52a4b81c0a72a5b81c0a92a6b81c0ab2a7b81c0ae2a8b81c0b02a9b81c0b22aa381c0b52ab381c0b82abb81c0ba2abb81c0bd2ac381c0c02acb81c0c42acb81c0c72acb81c0ca2acb81c0cd2acb81c0d12ac381c0d42ac381c0d82abb81c0dc2ab3806a8e41a9ba46a2ee1a7bcc698f91a4c0068b071a04406731b1000076399cce070340de2e874381c0c837aba9d4e07030cdf2ec76381c0bf37e3b9dce0702ecdfcef77b81c0b9380bc1e0e0702d8e06f178b81c0b4382bc9e4e0702cce0ef379b81c0b1384bd1e8e07032592b14853d5eae07032190b04863d9ece07032190b0486bd9ece07032190b0487bddeee07032190b0488be1f0e07032190b0489be5f2e07032190b048abe9f4e07032592b148c3f1f8e07032592bd5eac5638fe7f381c0c964af57ab1591381c0b2297381c0b229fb81c0b22a4b81c0b22a8b81c0b22abb81c0b42adb81c0b52afb81c0b62b1b81c0b82b3381c0ba2b5381c0bc2b6b81c0bd2b8381c0be2b9381c0bf2bab81c0bf2bc381c0c02bd381c0c02be381c0c02bfb81c0c12c0b81c0c12c1b81c0c12c2381c0c22c3381c0c32c4381c0c52c4b81c0c62c5381c0c92c5b81c0cc2c6381c0cf2c6b81c0d42c7381c0da2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨8,16,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27928 :=
  Segment.checked (readColumns 256 0x1c8e0702d56a89448c91be32174b81c031277381c031279b81c03127c381c03127e381c031280381c031281b81c032283381c032285381c033286b81c033288381c034289381c03528ab81c03628c381c03828d381c03928eb81c03b28fb81c03c290b81c03e291b81c040292b81c042293b81c044294b81c047295381c049296381c04c296b81c04f297381c052297b81c055297b81c058297b81c05b297b81c05f297381c063296b81c067295b81c06b294381c06f292381c074290b81c07828eb81c07d28cb81c08228ab81c0872a24f622e070230e933986b81c0913a6cd614e07025ce9f3283b81c09c3a8cc206e070288ea72d7fb81c0a83aa4a9f8e0702bcead267c381c0b63abc85e6e0702f4eb11c77b81c0c63acc59d0e070348eb50f1ad4246b5031ad3f46b2f81acbd06b2f01ac3b46b0ea1abba06ace51aab8c6a8e11a9b806a4e070378aa2e070370aa0e07036ca9ce070368a9ae070364a96e070360a94e07035ca90e07035ca8ce070358a88e070358a84e070354a80e070354a7ce070354a76e070354a70e070358a6ae070358a64e07035ca5ee07035ca58e070360a52e070364a4ce070368a44e070370a3ce070378a34e07036ca2cfb7dbb5dae673381c0d9588be1f0ec76399cce07035d618f67b3add6e572b81c0d65833cde6e974b81c0d547ebb9dcea7539dcee0703515dcea7539dcee070351a8c85773a9d4e773b81c0da6d34da6c6676b81c0d46a31cddae070351a8c8376ba5d2e673381c0d56ab295d6e0703309d4e773b95cae0703411cce0703588000000000000000000000000000001c4e07034c9cce0703349d0e0703209d2e0703109d4e0703049d6e0702f89d6e0702ec9d6e0702e09d6e0702d89d4e0702d09d2e0702c89d0e0702c09cee0702bc9cce0702b49c8e0702b09c4e0702ac9beaa16e2a45aea8167a9c58aa615fa945d2e07036d74a537bb81c0d65b294e00e0703456ca4384381c0c95da88e1ee07030582b158a8522ae07030180b058281236e07030180b0582a1509f590381c0bf5fa78e4ae0702fd7e9d394b81c0be5f270e5ce0702f97c9c399381c0be5f270e6ae0702fd7e9d39cb81c09e29e381c09f2a0381c0a02a1b81c0a12a2b81c0a32a4381c0a52a5b81c0a62a6b81c0a82a7b81c0aa2a8b81c0ad2a9b81c0af2aab81c0b12ab381c0b42ac381c0b72acb81c0b92acb81c0bc2ad381c0bf2adb81c0c22adb81c0c62adb81c0c92adb81c0cc2adb81c0d02adb81c0d32ad381c0d72ad381c0db2ac381c0de2abb8c6ace71aa3b06a4f11a83dc69afd1a541068d0c1a04546712110071b81c0db276b99cce070338de4e974b81c0c737b3add6e070308df2f2793b1d8e0702f91f8f57abb9dce0702e91fcf67b3bddee0702e1202f87c3c1e0e0702d5206fa7d3c5e2e0702cd20afb7dbc9e4e0702c920efd7ebcde6e0702c1210f47a381c0b03853d5eae07032190af485bd5eae07032190af486bd9ece07032190af4873ddeee07032190af4883e1f0e07032190af4893e5f2e07032190b0489be5f2e07032190b048b3edf6e07032190bc5e2c1632fc7e381c0c964af57ab158ebf9fce07032592bd5eac5648e07032592bd5eadd6eb159c381c0b22a3c4e26e0702c8ea1188c381c0b23aab81c0b32ad381c0b52af381c0b62b1381c0b82b2b81c0ba2b4b81c0bc2b6381c0bd2b7b81c0be2b9381c0bf2ba381c0c02bbb81c0c02bcb81c0c12be381c0c12bf381c0c12c0381c0c22c1381c0c22c2381c0c32c2b81c0c42c3b81c0c52c4381c0c72c5381c0c92c5b81c0cc2c6381c0d02c6b81c0d52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨0,16,384,416,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 26780 :=
  Segment.checked (readColumns 256 0x1bc3d16f0f45cee0700f09d8e0700f09e0e0700ec9e8e0700ec9eee0700ec9f6e0700f09fce0700f0a02e0700f0a08e0700f4a0ce0700f4a12e0700f8a18e0700fca1ce070100a22e070104a26e07010ca2ce070110a30e070118a34e070120a3ae070124a3ee07012ca42e070134a46e070140a4ae070148a4ee070150a50e07015ca54e070168a54e070174a56e070184a58e070190a58e07019ca5ae0701aca5ae0701b8a5ce0701c8a66e0701d8a83349a4a2511088381c07a5a34b2591389b81c07e4a550e873c9e4be5f158ab81c0826a6cfe7f3198c8e47168b381c0876a7cde6f208cb81c08c4a8ce6732289381c0914aa4ee772386b81c0964aac9212e070270eaf2582381c0a23ac49200e0702a0eb3237e381c0ae3ad485f0e0702d4eb71e79b81c0bd3ae46ddee070314ebb1674b81c0d03af4446bd0c1af4186bd001af3e46baf31aebb46b8e91ae3946b6e21adb806b4e070370ab2e070368ab0e070360aaee070358aace070350aa8e070348aa6e070344aa4e07033caa0e070338a9ee070334a9ae070330a96e07032ca92e070328a90e070328a8ce070324a86e070324a80e070324a7ce070324a76e070324a70e070324a6ae070328a62e07032ca5ce070330a56e070334a4ee070338a48e070340a40e07034ca38e070358a2ee070360a26e070364a1ce070360a12e07035ca08e0703589fee0703589f0ec76399cce0703591e4e974b81c0d6376b99cce070358dd6e572b81c0d7374b91c8e070360dcce0703688000000000000000000000000000000000001bace1703205c4e0703109c6e0703049c6e0702f89c6e0702f09c4e0702e89c0b816fadc5bab616cad45a8b5164ad840001d0e0703709eae07035c9fce070348a0ce07032d86b55aab95ca7586b81c0c160ac964aa55289626e070301809f38cb81c0bf5fa74e3ce0702f97c9b391b81c0bd5ea68e50e0702f57a99396381c0bd5ea64e62e070264a68e070268a70e07026ca76e070270a7ee070274a84e070278a8ae07027ca8ee070284a94e07028ca98e070290a9ce070298aa0e0702a0aa4e0702a8aa8e0702b4aace0702bcaaee0702c8ab0e0702d4ab2e0702dcab4e0702e8ab4e0702f4ab6e070300ab6e07030cab8e07031cab8e070328ab6e070334ab6e070344ab6e070354ab4e070360ab2e070370ab0e01abb946aaea1aa3c06a4f61a7bf469b051a543468d141a0c746692f171b81c0dc275b81c0cf277b81c0c8279b81c0c327b381c0be27cb81c0bb27e381c0b727f381c0b5280381c0b2281381c0b0281b81c0af282381c0ae282b81c0ad283381c0ad283b81c0ad283b81c0ad284381c0ae284381c0ae284b81c0c8642c0e12e07032592b1384b81c0c964ac8e12e07032994b4384b81c0cb65ad4e12fe7f3d1e8e07032d96c160ad9a12fe7f3d1e8e07033198c2612dda14ff7fbd5eae0702e1214f57ab81c0ba39ecd216f57ab81c0bb4a4c9618f67b381c0bc4a845626f97cb81c0be4aac6a34e070300eb31c8e381c0c13aec7a3ce07030cec12090381c0c53b248a44e07031cecf2391b81c0c93b4c9248e07032ced92693381c0cc3b7c9e4ee070330ee2e070334ae6e070334aeae070334aeee070338af2e070338af6e07033cafae070340afce070344afee070350b033098381c0d73c14c6630884381c0db4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨0,16,416,448,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27319 :=
  Segment.checked (readColumns 256 0x6e9105bc43172b81c042274b81c042276b81c041278381c041279b81c04127ab81c04127c381c04127db81c04127eb81c042280381c042281381c043282b81c044283b81c045285381c046286381c047287381c048288b81c04a289b81c04b28ab81c04d28bb81c04f28cb81c05128db81c05328eb81c05528fb81c057290b81c05a291381c05d291b81c060291b81c063292381c067292381c06a292381c06d292381c071291b81c075291b81c079290b81c07c29d4da40e070200e872b8eb81c0843a4d0281389c49e34e07022569b389c4922ce0702352a33a9d48e24e0702452a93b9dc8a1ce0702592af2284b81c09b3acc8a0ae070280eb72180381c0a63aec7df8e0702b4ebd1e7c381c0b43afc6de8e0702f0ec11877b81c0c53b0c51d2e070340ec50f1b14286c5041b13f46c4f51b13bc6c4e91b13906c2e01b0b81c0dd2b0381c0da2b0381c0d72afb81c0d42af381c0d22aeb81c0d02ae381c0cd2adb81c0cb2acb81c0c92ac381c0c82abb81c0c62aab81c0c52a9b81c0c32a9381c0c22a8381c0c12a7381c0c02a6381c0bf2a5381c0be2a3b81c0bd2a2381c0bd2a1381c0bd29fb81c0bd29e381c0bd29cb81c0bd29ab81c0be299381c0be297b81c0bf295b81c0c1293b81c0c4291b81c0c828fb81c0cb28db81c0cf28bb81c0d1289381c0d3286b81c0d5284b81c0d5282381c0d527fb81c0d527cb81c0d627a381c0d6277b81c0d8275381c0da20000000000000000000000000000000000000000000000000000074381c0dc27a381c0d827eb81c0d3282b81c0ce285b81c0c763b1188c160aed76ae688b81c0c46229ce2ee07030984a338e381c0c060280e44e0702fd7e9e393381c0bf5fa74e56e0702f97c9c397b81c09c299b81c09c29bb81c09c29db81c09c29fb81c09c2a1381c09d2a3381c09e2a4b81c09f2a5b81c0a02a7381c0a22a8381c0a42a9381c0a52aa381c0a72ab381c0a92ac381c0ab2acb81c0ae2adb81c0b02ae381c0b32aeb81c0b62af381c0b92afb81c0bc2afb81c0bf2b0381c0c22b0381c0c52b0381c0c82b0381c0cb2b0381c0cf2b0381c0d22b0381c0d62afb81c0da2af381c0de2aeb8c6b8e81adbb46b4f41ac3ec6ad021aa4286a5101a74646932271b81c0db3a04bdd6e070338de0e0703189e8e0703009eee0702ec9f4e0702d89fae0702c89fee0702bca02e0702b0a06e0702a4a08e07029ca0ce070290a0ee07028ca10e070284a10e070280a12e070278a12e070274a14e070270a14e070270a14e07026ca14e070268a12e070268a12e070264a12e07025ca10e0702e1708f383b81c0b158a693482483381c0c562aa53c7d482b81c0c964ac92e7c482381c0cc662dd287a481381c0ce673158abb491e5602e0702f924783a24d200e07030124774a6ca9fce07030924764a9c8dfae07031124754ac471f6e07031926754ae459f4f379bb5dae07032128756afc41f2ec76381c0ca4a9d56c50a7cbb1d8e0703312c755b2c09f4e0703392e754b44924902813c5e2e07034130766b5c964b0281381c0d24c9d96db269340e06e07035132775b7c9e4f0381b81c0d54c9e56e3289441208e070359307b5b9ca652e0703592e7d4bacaa54e0703592a814bbcae56e07035d20864bc4b258e070360ef52d96c1a0ce0703692f72d96c1a0cf379b81c0dd5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨0,8,384,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 26151 :=
  Segment.checked (readColumns 256 0x6f8f45cae0700f09d2e0700ec9d8e0700ec9dee0700ec9e4e0700e89eae0700e89f0e0700e89f4e0700ec9fae0700eca00e0700eca04e0700f0a0ae0700f4a0ee0700f8a12e0700fca18e070100a1ce070104a20e070108a26e070110a2ae070118a2ee07011ca32e070124a36e07012ca3ae070138a3ee070140a42e070148a44e070154a46e070164a48e070170a48e07017ca48e07018ca48e070198a48e0701a8a46e0701b8a44e0701c8a42e0701d8a3ee0701e4a3ae0701f4a34e070208a8f378bb81c0863a74ca28e070228ea33088381c08f3aa4ba18e070254ead2d84381c09a3abcae0ae070280eb32980b81c0a63ad499fae0702b4eb7237cb81c0b43ae47de8e0702ecebd1a78381c0c43afc51d4e07033cebf0d1b04186c1001b03e86c0f41b03bc6beeb1afba06bee51af3886bce01aeb81c0dd2ae381c0db2adb81c0d92ad381c0d72acb81c0d52ac381c0d42ab381c0d22aab81c0d12a9b81c0d02a9381c0ce2a8381c0cd2a7381c0cd2a6381c0cc2a5b81c0cb2a4381c0cb2a3381c0ca2a1b81c0ca2a0381c0ca29eb81c0ca29cb81c0cb29b381c0cb299381c0cc297b81c0cd295b81c0ce293b81c0d0291b81c0d228fb81c0d528db81c0d728b381c0d6289381c0d4286b81c0d4284381c0d3281b81c0d327ebb9dce773b81c0d247c3b1d8e07034cde8ea75381c0d3378ba1d0e070350ddce773b81c0d5376399cce070358dd0e472381c0d93000000000000000000000000000000000000000000000000000072b81c0dd279b81c0d727e381c0d3282381c0ce285b81c0c7288b81c0c8642c0e2ee0702a4a38e07030984a4391381c0c160a88e4ee070301809f395b81c0bf5fa78e60e0702fd7e9d39a381c09d29c381c09d29e381c09e29fb81c09e2a1381c09f2a2b81c0a12a4381c0a22a5381c0a42a6b81c0a62a7b81c0a82a8b81c0aa2a9b81c0ac2aab81c0ae2abb81c0b02acb81c0b32ad381c0b62adb81c0b82ae381c0bb2ae381c0be2aeb81c0c12aeb81c0c42af381c0c72af381c0cb2af381c0ce2af381c0d12aeb81c0d52aeb81c0d92ae381c0dc2adb806b4e51ac3a46aeee1aabd06a4fa1a840069b071a4c3c68b1819f48441d6e07033c9e0e0703209e8e0703089eee0702f89f4e0702e89fae0702dc9fee0702d0a02e0702c8a06e0702c0a0ae0702b8a0ce0702b4a10e0702b0a12e0702aca14e0702a8a16e0702a8a16e0702a8a18e0702a8a18e0703198cab386b81c0c6632ace1ae0703198cac386b81c0c763ab4e1ae07031d8eae386b81c0c8642bce1ae07032190b0386b81c0c964af57ab1486b81c0c964af97cb2486381c0b4285b81c0b62a04f6150783c1208ff7fbd5eae0702dde9d2e84381c0b93aa49a110381bf9fcf47a381c0bb6acc7e0efd7ebcde6e0702f56bb19833f1f8f379b81c0bf5b0c460ef379b81c0c14b248a451188c0602e07030d6cf2391c0602f078381c0c65b54964b02813c5e2e0703216db269340e06e0703292df2793c0e06e0703312e52994c1208e07033d2e92a954160ae0703452ed2b95b81c0d23bc4b258e07034cef52d96b81c0d43be4ba5ce070354efb2e97381c0d53bfb81c0d62c04c260e07035cf033098381c0d93c1381c0dc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨8,16,384,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 26119 :=
  Segment.checked (readColumns 256 0x71b81c0cc662e17090480fd5bc3e172b81c03d274b81c03c276381c03c277b81c03b279381c03b27a381c03b27bb81c03b27d381c03b27e381c03c27fb81c03c280b81c03d282381c03d283381c03e284381c03f285b81c040286b81c042287b81c043288b81c04528a381c04628b381c04828c381c04a28d381c04c28e381c04e28f381c05028fb81c053290b81c056290b81c059291381c05d291381c060291381c064291381c067290b81c06b290b81c06f290381c07328f381c07628eb81c07a28d381c07e28c381c08328ab81c0872a54da24e07022cea13287b81c0903a9cbe16e070254eab2d84381c09b3abcae08e070284eb12980381c0a73acc99f8e0702b8eb7227c381c0b53ae479e8e0702f4ebb1977b81c0c63af44dd0e070348ebf0c1afc146beff1afbe46bef31afbbc6beeb1af39c6bce41aeb846bae01ae381c0dc2adb81c0da2ad381c0d82acb81c0d62ac381c0d42abb81c0d32aab81c0d12aa381c0d02a9b81c0cf2a8b81c0ce2a7b81c0cc2a7381c0cc2a6381c0cb2a5381c0ca2a4381c0ca2a2b81c0c92a1381c0c929fb81c0c929e381c0c929cb81c0c929ab81c0ca299381c0ca297381c0cb295b81c0cc293b81c0ce291b81c0d028fb81c0d328db81c0d528b381c0d6289381c0d5286b81c0d4284381c0d3281b81c0d327f381c0d327cbb1d8e07034cde8ea75381c0d3378ba1d0e070350ddce773b81c0d5375b95cae07035cdcee371b81c0da3000000000000000000000000000000000000000000000000000074b81c0db27ab81c0d627f381c0d2282b81c0ce286381c0c8289381c0b428c381c0ab28f381c0a6291b81c0a3294381c0c060280e58e070301809f398b81c0bf5fa78e6ae070278a72e070278a7ae070278a82e070278a88e07027ca8ee070280a94e070288a98e07028ca9ee070294aa2e07029caa6e0702a4aaae0702acaaee0702b4ab2e0702c0ab4e0702c8ab8e0702d4abae0702e0abce0702ecabce0702f4abee070300ac0e07030cac0e07031cac0e070328ac0e070334ac0e070344ac0e070350abee070360abce07036cabae01ae38c6b6e81acbb46b0f21ab3e06a6fe1a841469b0d1a545468b1d171b81c0db276381c0cd278b81c0c627a381c0c127c381c0bd27db81c0b927eb81c0b6280381c0b3281381c0b1282381c0af283381c0ad283b81c0ac284381c0ab284b81c0aa285381c0a9285b81c0a9286381c0a9286381c0a9286b81c0a9286b81c0c562aa8e1ce0703158aaa387381c0c6632ace1ce0703198cac387381c0c763ab4e1ce07031d8eae387381c0c8642f178b0486b81c0c964af97cb2486381c0b4285b81c0b5284b81c0b72a44da10e0702e0ea32c83b81c0ba3ab4960d0180bf1f8f379b81c0bc6adc7e08e0702fcebf1981b81c0c13b144e06fa7d3c5e2e07030d6cd0c81bc5e2e0703152d3249240a04f178b81c0c85b649a4d0381bc5e2e0703296dd2793c0e06e0703312e3289441208e0703392e72994c1208e0703412eb2a954160ae0703492ef2b95c160ae0703512f32c96381c0d53bdcb65ae070354ef92e97381c0d63bf4be5ee07035ceff2f97b81c0d83c04c2610884381c0da4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨0,16,448,480,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 26074 :=
  Segment.checked (readColumns 256 0xa9441b64c2a7c4db84b2a5c61c6e0702ed76954a92968d1f72b81c0954a92927f2974381c0954a9251d4e0701249d8e0701209dce0701209e0e0701209e4e0701209e8e0701249eee0701249f2e0701289f6e0701289fae07012c9fee070130a02e070134a06e07013ca0ae070140a0ce070148a10e070150a14e070158a16e070160a1ae070168a1ce070170a1ee070178a22e070188a22e070194a24e0701a0a24e0701b0a24e0701c0a24e0701cca22e0701dca22e0701eca20e0701f8a1ee070208a1ce070218a1ae070228a16e070238a12e070248a10e070258a0ae070268a06e070278a02e07028c9fce0702a09f6e0702b4a913b7c381c0b33a7cc9eae0702e4ea92c78b81c0c03abc99dae070320eb52074381c0d23ae4686bb141af4386bf061b03f86c0f51b03b46c2e71b0b886c2e070378ac0e07036cac0e070360ac0e070354abee070348abce07033cabce070334abae070328ab8e070320ab4e070318ab2e070310ab0e070308aace070300aaae0702fcaa6e0702f4aa2e0702f0aa0e0702e8a9ae0702e4a96e0702e0a90e0702dca8ce0702dca86e0702dca80e0702d8a7ae0702d8a74e0702d8a6ce0702d8a66e0702d8a5ee0702e0a58e0702e4a50e0702f0a48e070300a3ee070314a36e070324a2ee070330a24e07033ca1ae070348a10e070350a04e0703549fae0703589eee07035c9e2e0703609d4e07036c800000000000000000000000000000000000000000000000000001cce0703749e4e0703649f4e070358a02e07034ca10e07033ca1ce070328a28e070310a32e07033198c2612dd23ce07031d8eae391b81c0c562aa8e50e07031188a7396381c0c361a94e60e070290a68e070290a70e07028ca78e07028ca7ee07028ca86e070290a8ce070294a92e070298a98e07029ca9ce0702a0aa2e0702a4aa6e0702a8aace0702b0ab0e0702b4ab2e0702bcab6e0702c8ab8e0702d0abae0702dcabee0702e4abee0702f0ac0e0702fcac2e070308ac2e070314ac4e070320ac4e07032cac4e07033cac4e070348ac2e070358ac2e070368ac0e070378abee21af3a06baef1adbdc6b5001ac4246ab111a9c6469f211a4cadc6e070370dd4e07033c9dce0703209e4e0703089eae0702f09f0e0702e09f4e0702cc9f8e0702bc9fce0702b0a00e0702a4a02e070298a04e070290a06e070284a08e07027ca0ae070274a0ae07026ca0ae070264a0ce07025ca0ce070258a0ce070250a0ae070248a0ae07023ca0ae070230a08e070220a08e070208a06e0701f4a04e0702b15878380381c0ab559d4dfee0702a9547337f381c0a8541c0dfae07029d4e6e37db81c0af569b0df4e0702ed4c6a37cb81c0c1521a4deee07034da6c55199d1ece07032546673a24dde8e07032d46664a74a9e4e07033548654aa489e2e07033d4a654acc71dee0703454e654aec59dce07034d50654b0c41d8e07035154654b2429d4e0703595889449956cd0574b81c0d8569992d30073b81c0da57a2d16793c999ad6fb72b81c0db5819d2daf572381c0dd589a12def171b81c0de589a92e2ec71b81c0de589ad2e4e871381626d3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨0,16,480,512,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 26782 :=
  Segment.checked (readColumns 256 0x2c4fa68958ac0fb6a954abd006a150ab9056914cab30a71381c0de691492ad1071b81c0d9691452a51672b81c0cf67af57a994c945a9d1d73381c0bd5ea6532515a4495d0e0702f178984c14167b3175381c0984c1411d8e0702613050377381c0994c944de0e0701449e6e0701489eae0701489eee07014c9f2e0701509f4e0701549f8e07015c9fce070160a00e070168a04e070170a06e070178a0ae070180a0ce070188a10e070190a12e0701a0a14e0701aca16e0701bca16e0701cca16e0701d8a18e0701e8a18e0701f8a16e070204a16e070214a16e070220a14e070230a12e07023ca10e070248a0ce070258a0ae070268a06e070274a02e0702849fee0702989fae0702a89f4e0702bc9eee0702d49e8e0702e8a953478b81c0c13a84b1dae070324eab2474381c0d23ac4746b5161ae4406bb081af3fc6bef61b03b86c2e71b13886c4e070374ac4e070364ac4e070358ac4e07034cac4e070340ac2e070334ac0e070328ac0e07031cabee070314abce070308ab8e070300ab6e0702f8ab4e0702f0ab0e0702e8aaee0702e0aaae0702d8aa6e0702d4aa2e0702cca9ee0702c8a98e0702c4a94e0702c0a8ee0702bca88e0702bca82e0702b8a7ce0702b8a76e0702b8a6ee0702b8a68e0702b8a60e0702bca58e0702c4a50e0702cca48e0702d8a3ee0702eca36e070308a2ce07031ca22e07032ca18e07033ca0ee070348a02e0703509f4e0703589e6e0703609d8e070368800000000000000000000000000000000000000000000000000001cce0703749e0e0703649f0e07035c9fee070350a0ce070348a16e070338a22e07032ca2ce070318a36e070300a40e0702e0a4ae0702c8a52e0702b8a5ae0702b0a62e0702a8a6ae0702a4a72e0702a4a7ae0702a0a80e0702a0a86e0702a4a8ce0702a8a92e0702a8a98e0702aca9ee0702b0aa2e0702b4aa8e0702b8aace0702c0ab0e0702c8ab4e0702ccab6e0702d4abae0702dcabce0702e8ac0e0702f0ac2e0702f8ac4e070304ac6e07030cac8e070318ac8e070324ac8e070334ac8e070340ac8e07034cac8e07035cac8e07036cac6e01b13906c4ea1b0bc46befa1af4106b90c1adc4c6b11a1aac85c6e070370ea32975381c0cf3a5ccddee070318de4e0703009eae0702e89f0e0702d49f6e0702c09fae0702ac9fee07029ca02e07028ca06e070280a08e070274a0ae070268a0ce07025ca0ee070250a10e070244a10e070238a12e07022ca12e070220a12e070214a12e070204a10e0701f8a10e0701e8a0ee0701d8a0ce0701c8a0ae0701b8a08e0701aca04e0701a0a02e0701989fee0701909fce0701889f8e0701809f4e070281405f37cb81c09f4f974deee0702793c5c37ab81c09e4f16cde6e0702753a5a379381c0bf5fa753a59478381c0bf5fa753a59477381c0c461160e912c76b81c0ce5e96129f2375b81c0d25e1612a91b75381c0d55e1612b11574381c0d75e9612b9359ac3dcce0703657c595afc25cae07036d80594b0c11c6e070371845a4b23f9c4e070379885b4b33e58a5c2b43d18c5d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨0,16,256,512,81920,98304⟩ := (cutB 384 (cutB 320 (cutB 288 (cutF 90112 (cutA 8 (cutB 272 b0_ok b1_ok) (cutB 272 b2_ok b3_ok)) (cutA 8 (cutB 272 b4_ok b5_ok) (cutB 272 b6_ok b7_ok))) (cutF 90112 (cutA 8 b8_ok b9_ok) (cutA 8 b10_ok b11_ok))) (cutB 352 (cutF 90112 (cutA 8 b12_ok b13_ok) (cutA 8 b14_ok b15_ok)) (cutF 90112 b16_ok (cutA 8 b17_ok b18_ok)))) (cutB 448 (cutF 90112 (cutB 416 b19_ok b20_ok) (cutA 8 b21_ok b22_ok)) (cutB 480 b23_ok b24_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
