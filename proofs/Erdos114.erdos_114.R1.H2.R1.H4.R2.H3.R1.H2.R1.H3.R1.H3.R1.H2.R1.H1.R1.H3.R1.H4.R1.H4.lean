import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
def b0 : Box := ⟨176,184,256,288,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 256 26049 :=
  Segment.checked (readColumns 256 0x218e0702954a6a386381c0a351998e16e0702854261385b81c09f4f978e14e0702753a5a384b81c0be5f2713857484b81c0bd5ea693454484381c0bd5ea653252483b81c0bc5e261304f482b81c0bc5e25d2e4d481b81c0bb5da592c4b480b81c0bb5da552a4947fb81c0ba5d251284747e381c0cd66ae97493499155f0e07032d90c46230180b85c29d4e864310e1e8e0703499085429091dce0703619285429051c6e070379983f3698f85bc3d172b81c03d275381c03c277381c03c279381c03b27b381c03b27d381c03b27eb81c03b280b81c03b282381c03c283b81c03c285381c03d286b81c03d288381c03e289b81c03f28ab81c04128c381c04228d381c04428eb81c04528fb81c047290b81c049291b81c04b292b81c04d293381c04f294381c052294b81c054295381c057295b81c05a295b81c05d296381c060296381c064295b81c068295381c06b294381c070292b81c074290381c07828db81c07d28ab81c082288b81c087286b81c08c284b81c091282b81c097281381c09c27fb81c0a227e381c0a927cb81c0af27ab81c0b7278b81c0bf276b81c0c829947dcce070358e6b1619ac4066b0a19ac1466900199bec664f81993d4662f31983c465cef196bb4658ec195bac652ea1943a464ce9192ba0646e8190ba063ee718eb9c636e818cba062ee818aba4624ea1873ac616ec183bb8606f017f3cc40000000000000001c4e0703789c6e07036c9c4e0703748000000000000001bcd4171381c0cf272381c0cb273381c0c7274381c0c4274b81c0c1275381c0be275b81c0bb276381c0b8276b81c0b5276b81c0b3277381c0b0276b81c0ae276b81c0ac276b81c0aa276b81c0a8276381c0a6276381c0a5275b81c0a3275381c0a1275381c0a0274b81c09e273b81c09d273381c09c272b81c09b271b81c09a2702645be9816ea605b49716ba5c5a69716725858e9615fa5857096158a5c5dce070365549937d381c0d3282381c0cf286381c0cb289b81c0c728d381c0c3290381c0bf292b81c0b9295b81c0ad298381c0a129a381c09d29cb81c09a29eb81c0992a0b81c0982a2b81c0982a4b81c0992a6381c0992a8381c09a2a9b81c09b2ab381c09c2acb81c09d2ae381c09f2af381c0a02b0b81c0a22b1b81c0a32b2b81c0a62b3b81c0a82b4b81c0ab2b5381c0ad2b5b81c0b02b6381c0b32b6b81c0b62b7381c0b82b7b81c0bb2b7b81c0be2b8381c0c12b8381c0c42b8381c0c82b8381c0cb2b8381c0ce2b7b81c0d22b7b81c0d52b7381c0d92b6b81c0dd2b63846d6e61b53ac6d0f11b33e06c8ff1b14146bf0e72b81c0d93ae45dd6e070340eb11f77381c0cb3a9c9de4e070320e99317ab81c0c537bb81c0c227d381c0c027e381c0bf27f381c0bd280381c0bc281381c0bb282381c0ba282b81c0b9283b81c0cc662e0e10e07033198b7385381c0cb65ad8e16e07032d96b5386381c0b4286b81c0b3287381c0b2287b81c0b02883e1f0e0702c0e22f87c381c0af389381c0af289b81c0af28a381c0af28ab81c0b028ab81c0b128b381c0b228bb81c0b228c381c0b32a34da32e0702ccea1288e381c0b43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish b0c0 (by decide)

def b1 : Box := ⟨184,192,256,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 256 28460 :=
  Segment.checked (readColumns 256 0x87b81c0a6531ace1ce0702914867387381c0a25118ce1ae0702814060386381c09e4f170e18e0702753a59385b81c09c4e15ce14e0702f57a9a4d151212e0702f57a994c949210e0702f178984c13d20ce0702f178974b935208e0702ed76964b12d204e0702ed76954a9251fee0702e974944a11d1f8e0703359aba5d24d264657c381c0cd66b2190c361ae5729249111de6e07034d92864310d1dae07036194413671005aa3f16f8f85cae0700f89d4e0700f49dce0700f09e4e0700f09ece0700f09f4e0700f09fae0700f0a02e0700f0a08e0700f4a10e0700f4a16e0700f8a1ce0700f8a22e0700fca28e070100a2ce070108a32e07010ca38e070110a3ce070118a42e070120a46e070124a4ae07012ca4ee070134a54e070140a56e070148a5ae070154a5ce070160a60e070168a62e070174a64e070184a68e070190a6ae07019ca6ce0701aca6f0b85b81c06f39bc2e16e0701cce6f0b85b81c07839b4c2612b95c82410b85b81c07c69acaa551f8fc2a14e07020566b2a9547e3f0a85381c08659a4a653249247e3f0a85381c08b699ca622e070240e672c85b81c09639acae0ce07026ce6f2981381c0a139c49dfce0702a0e75237d381c0af39dc81ece0702d8e791b79381c0be39ec55d8e070324e7d0f71b81c0da39f42067d0319ebf867af919e3d4676f219d3bc672ed19c3ac66ce919aba0668e6199394662e4197b8c65ce2196388654e119438464ce1192384644e119038463ce118e384632e218b38c626e418839461ae618539c60ce91813ac5fced17c3c840000000000001c4e0171381c0de270378400000000000001c0d2171b81c0ce273381c0ca274381c0c6274b81c0c3275b81c0c0276381c0bd276b81c0ba277381c0b7277b81c0b4277b81c0b1278381c0ae278381c0ac278381c0aa278381c0a8278381c0a5277b81c0a3277b81c0a2277381c0a0277381c09e276b81c09c276381c09b275b81c099275381c097274b81c096273b81c095272b81c094271b81c0932702485be9116ea405b48f16b23c5a48e166a3858c8d1602345748c179381c0d75a234dfce0703455e8d383b81c0cc56238e1ee070321548e38b381c0c354a3ce3ae0702f5568f391b81c0b85c291488f494381c0b95ca954a91496b81c0b95ca954a91499381c0b95ca994c9c4e24966ee0702e572a653271389259db81c0b95ca994c9c4e25d2e9269fb81c0922a1b81c0922a3b81c0932a5b81c0942a7381c0952a8b81c0962aa381c0972ac381c0992ad381c09a2aeb81c09c2b0381c09d2b1381c09f2b2381c0a12b3b81c0a32b4381c0a62b5381c0a82b5b81c0ab2b6b81c0ae2b7381c0b12b7b81c0b32b8381c0b62b8381c0b92b8b81c0bc2b8b81c0bf2b9381c0c22b9381c0c62b9381c0c92b9381c0cc2b8b81c0d02b8b81c0d32b8381c0d72b8381c0db2b7b806dce31b6ba06d6ed1b53cc6d0fa1b34046c90973b81c0d53b0c45d8e070338ebd1778381c0c93ad475e6e070314ead247bb81c0c23a8cadf2e0702fce97337e381c0bd37fb81c0bc280b81c0ba281b81c0b9282b81c0b8283b81c0b7284b81c0b6285381c0b5286381c0ca652d0e1ae07032994b3387381c0c964ac8e20e07032190bc5e2c1222e0702bca24e0702b8a290783be9f4e0702b122b0783be9f4e0702ad22cfb7db81c0aa38bbedf6e0702a4e30e0702a4a32e0702a8a34e0702aca36e0702b4a38e0702b8a81378f381c0af3a5cc26122914562ae0702c16a3188c381c0b03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish b1c0 (by decide)

def b2 : Box := ⟨184,192,256,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 256 27650 :=
  Segment.checked (readColumns 256 0x88381c0a5529a4e1ee0702894464387b81c0a150984e1ce07027d3e5d386b81c09d4e968e18e0702713857385b81c0bd5ea693454485381c0bd5ea653252484b81c0bc5e261304f484381c0bc5e25d2e4d483381c0bb5da592c4b482381c0bb5da552a49481381c0ba5d2512847480381c0cd66ae97493499155f8e0703359ac361ae572924910d9f2e0703358e85429091e8e07034d8e84421011dae070361903f3668f85aa3d16f0f05cae0700ec9d2e0700ec9dce0700e89e4e0700e89ece0700e89f2e0700e89fae0700e8a00e0700e8a08e0700e8a0ee0700eca14e0700eca1ae0700f0a20e0700f4a26e0700f8a2ae0700fca30e070104a36e070108a3ae070110a3ee070114a44e07011ca48e070124a4ce07012ca50e070138a52e070140a56e07014ca58e070158a5ae070164a5ce070170a5ee07017ca60e070188a60e070198a62e0701a4a630884381c06d398c2210e0701c8e5f0783b81c07639641a0ce0701ece48e0701fca32e070210a24e070224a1ae07023ca12e070250a0ae070268a04e0702809fce07029c9f4e0702b8a6b277b381c0b539c485e4e0702f8e731a76b81c0c839dc4dc8e070368e790c19dc1c6770219d3f4672f919c3d866ef319b3c466aef19a3b4666ec198bac660e9197ba065ae719639c654e619439864ce5192b94646e5190b9463ee518e394634e518c39862ae718939c61ee8185ba8610eb1823b4600ef17dbc8400000000000001c4e0171381c0de27037840000000000000001bad11703305c6e0703209cae0703109cce0703049cee0702f89d2e0702ec9d2e0702e09d4e0702d49d6e0702c89d6e0702bc9d6e0702b49d6e0702ac9d6e0702a49d6e07029c9d4e0702949d4e07028c9d2e0702849d2e0702809d0e0702789cee0702709cce07026c9c8e0702649c6e0702609c0971702585bc9516da505b29416b24c5a492167248590911612445789115b2445e4e07035d609137f381c0d15524ce10e0703314c94388381c0c851254e2ee070311409738f381c0bf4f260e48e0702e8a52e0702c0a5ce0702f97cad56a954a9c599b81c0bd5eab158a351a69670e0702f57aab55a89449e4f265a78e070260a82e07025ca8ae070258a90e07025ca98e07025caa0e070260aa6e070264aace070268ab2e07026cab8e070270abee070278ac2e07027cac8e070284acce070288ad0e070294ad4e07029cad8e0702a8adae0702b0adee0702bcae0e0702c8ae2e0702d4ae4e0702dcae4e0702e8ae6e0702f4ae6e070300ae8e07030cae8e07031cae8e070328ae8e070334ae6e070344ae6e070350ae4e070360ae4e070370ae2e01b83946dee91b6bbc6d8f51b53ec6d1021b3429cee070354ec71276381c0cd3b0465e0e070320eb91f7a381c0c43ac499eee070304ea72d7d381c0bf3a64d5fae0702f0dfee0702eca04e0702e4a08e0702e0a0ce0702d8a10e0702d4a14e0702d0a16e0702cca1ae07032592b2387c36190984c0e06f77bb81c0c964ac5e20e07032190b0388b81c0c8642bce270c8641a0cf97cb81c0c763ae974ad78a381c0ac28ab81c0aa28b381c0a928bbedf6e0702a0e32fc7e381c0a838d381c0a728db81c0a828e381c0a928e381c0ab28eb81c0ac2a0cee3ee0702b4e9b2b91381c0ae3a9cda6d198cb81c0af4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish b2c0 (by decide)

def b3 : Box := ⟨176,184,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 256 26953 :=
  Segment.checked (readColumns 256 0x88b81c0a050180e20e07027d3e5d387b81c09d4e964e1ce07026d3656386b81c09a4d14ce1ae0702f178984c141218e0702f178974b939214e0702ed76964b12d212e0702ed76954a92520ee0702e974944a11d20ae0702e9749349915206e0702e572924910d202e0702e57291489051fae07033198b85c241204057d381c0cc6631d8ec2612e1708f478f9deae0703458e82410f51dee07035d903b372381c0de660e8da63916e8e05c8e0700e09d2e0700dc9dae0700dc9e4e0700d89eae0700d89f2e0700d89fae0700d8a00e0700dca08e0700dca0ee0700dca14e0700e0a1ae0700e4a20e0700e8a24e0700eca2ae0700f0a30e0700f8a34e0700fca38e070104a3ee070108a42e070110a46e070118a4ae070124a4ce07012ca50e070134a52e070140a54e07014ca54e070158a56e070164a56e070170a56e07017ca54e07018ca52e07019ca4ee0701aca48e0701bca40e0701d0a38e0701e0a2ee0701f4a26e070208a1ee07021ca18e070234a12e070248a0ce070260a04e0702789fee0702949f6e0702b09f0e0702cc9e6e0702eca672377381c0c539b469cee070350e711219c4346710819bc1066f0019b3f466afa19a3e0666f6198bd0660f2197bc465cf01963bc656ee194bb4650ed1933b0648ec1913b0640eb18f3ac638eb18d3b0630ec18b3b0626ed187bb8618ef1843c4608f317fbd840000000000000001c4e0703789c6e0703689c4e0703708000000000000000001bace1703245c4e0703189c8e0703089cae0702fc9cce0702f09cee0702e49d0e0702d89d0e0702cc9d0e0702c49d0e0702bc9d0e0702b49d0e0702ac9cee0702a49cee07029c9cce0702949cce07028c9cae0702889c8e0702809c6e07027c9c4e0702749c09c16fa6c5ba9a16da645b09916b2605a697167a5c596961632585809615ca5856696177b81c0d85625cdfae070349489b383b81c0cd287b81c0c928b381c0c528eb81c0c1291b81c0bd294b81c0b9297381c0b3299b81c0ab29c381c0a429e381c0a02a0b81c09e2a2b81c09d2a4381c09c2a6381c09c2a8381c09c2a9b81c09d2ab381c09e2acb81c09e2ae381c09f2afb81c0a02b1381c0a22b2381c0a32b3b81c0a52b4b81c0a72b5b81c0a92b6381c0ac2b7381c0ae2b7b81c0b12b8381c0b42b8b81c0b72b9381c0b92b9b81c0bc2b9b81c0bf2ba381c0c22ba381c0c52ba381c0c92ba381c0cc2ba381c0cf2ba381c0d32b9b81c0d72b9b81c0da2b9381c0de2b8b886e0e71b7bb06daf11b63dc6d4fd1b440c6cb0c72b81c0d73b1451d8e070338ebf1c78381c0c93adc8de8e070310ead2a7bb81c0c13a84cdf4e0702f8dfae0702f09fee0702e8a04e0702e4a08e0702dca0ce0702d8a10e0702d0a14e0702cca18e07032592b2387381c0c964ac4e1ee07032190b0388b81c0c8642bce2706833e5f2e07031d8eba5d2b5a290783be9f4e0702b122cfb7db81c0aa38bbedf6e0702a4e30fc7e381c0a838d3f5fae07029ce36e070298a3ae070298a3ee070298a40e0702a0a42e0702a4a48e0702aca993198c8e47168b381c0ac5a9cda6d198cb81c0ad4ac47238e0702b8eb91e8f381c0af3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish b3c0 (by decide)

def b4 : Box := ⟨176,184,256,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 256 26306 :=
  Segment.checked (readColumns 256 0x224e07027d3e5e388b81c09d4e968e20e0702713857387b81c09a4d150e1ce0702653251386b81c0bc5e25d2e4e486381c0bb5da592c4b485b81c0bb5da552a49484b81c0ba5d2512847484381c0ba5d24d2645483381c0b95ca492443481b81c0b95ca452241480b81c0cc662e17090480fd5fce07033198c2612e1708f478f59f4e07032d8a81408f11eae0703458c80400e91dee07035d8e39372381c0de658e0da63716e0d85c6e0700d49d0e0700d49dae0700d09e2e0700d09eae0700d09f2e0700d09f8e0700d0a00e0700d0a06e0700d4a0ce0700d4a12e0700d8a18e0700dca1ee0700e0a24e0700e4a28e0700e8a2ee0700eca32e0700f4a36e0700fca3ae070100a3ee070108a42e070110a46e070118a48e070124a4ae07012ca4ce070138a4ee070144a4ee070150a4ee07015ca4ee070168a4ce070178a4ae070184a46e070194a40e0701a8a3ae0701b8a34e0701c8a2ee0701dca28e0701f0a22e070204a1ce070218a16e07022ca12e070244a0ce07025ca04e0702749fee0702909f8e0702ac9f0e0702c89e8e0702ec9deeb75b9dcee07031525f2273b81c0d4399c606691219a43866909199c1466502198bfc660fd197bec65cf9196bdc658f6195bd4652f41943cc64cf2192bc8646f1190bc4640f018f3c0638f018d3c0630f018b3c4626f11883c861af3184bd060af617f3ec400000000000000001c4e070379bcdc371b81c0d9271381c0dc20000000000000000000006d3285bac616f3085c0be1702ec5c4e0702e09c4e0702d89c4e0702d09c4e0702c89c4e0702bc9c4e0702b49c0ab1702a85c0a81702985bea416f28c5baa216da845b4a016c27c5ac9e169a745a29d1672705949c162a705809c15ca705669d155a785e0e0703609fae070348a0ee070334a20e070324a2ee070314a3ce070308a48e0702f8a54e0702eca5ee0702dca68e0702cca72e0702b8a7ce0702a8a84e070298a8ce07028ca94e070288a9ce070284aa2e070284aaae070280ab0e070284ab6e070284abce070288ac2e07028cac8e070290acce070294ad0e070298ad6e0702a0adae0702acadce0702b4ae0e0702bcae2e0702c8ae4e0702d4ae6e0702e0ae8e0702e8aeae0702f4aeae070300aece07030caece07031caece070328aece070334aece070340aece070350aeae070360aeae070370ae8e01b9b906e4e81b8bb46def31b6be06d8fe1b54146cf0d73391c6e07035d2c91676381c0ce3b0c75e2ec763a1d0e0703216bb247a381c0c43ac4b1f0e070300ea5347db81c0be37f3e9f4f67b3bddee0702ed600e0702e4a06e0702e0a0ae0702d8a0ee0702d0a12e0702cca16e0702c8a1ae07032592b1387b81c0c8642bce2304823e1f0e07031d8eae589c1a0cf97cb81c0c763ab56290783be9f4e0703198cac58b42210fb7db81c0c562ae170aa68bbedf6e0702a4e32fc7e381c0a738d3f5fae070298e36fd7eb81c0a538eb81c0a428f381c0a4290381c0a5291381c0a6291b81c0a8292b81c0a92a74ca652b95c9249178bb81c0aa6aacde6f1a8d381c0ac4ad4763ae0702b4ebd1f8fb81c0ae3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish b4c0 (by decide)

def b5 : Box := ⟨184,192,256,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 256 26928 :=
  Segment.checked (readColumns 256 0x222e07028d4666388381c0a150988e1ee07027d3e5e387b81c09e4f16ce1ce0702713858386b81c09b4d954e18e0702f57a994c949216e0702f178984c13d214e0702f178974b935210e0702ed76964b12d20ee0702e974944a1b8dc5b2d921a0ae0702e97493499b4da46581381c0b95ca49246b35911600e0703359ab95ca49244357eb81c0cd66b0d86b95ca45224167cb81c0cd62209043f47a381c0d362a09043e476b81c0d8638f4d983b16a0e85ba39172381c039274b81c038276b81c038278b81c03727ab81c03727cb81c03727e381c037280381c038281b81c038283381c038284b81c039286381c03a287b81c03b289381c03c28a381c03d28bb81c03e28cb81c04028e381c04228f381c043290381c045291381c047292381c049293381c04c293b81c04e294381c051294b81c054295381c057295381c05a295b81c05d295b81c060295381c064294b81c068294381c06c292b81c070290381c07528e381c07928bb81c07e289b81c083287b81c088286381c08d284381c093282b81c099281381c09f27f381c0a627db81c0ad27bb81c0b4279381c0bd29a481dae070320e6f1872381c0d939c4406710b19bc1866f0219b3f866afb19abe0668f61993d0662f21983c465eef1973b8658ed195bb0652eb1943ac64cea1923a8644e91903a463ee918eba4634e918c3a462cea189bac620eb186bb0612ee1833bc604f117e3d04000000000000001c4e0171381c0de271381c0de200000000000000000006e32c5bec717030c5c4e0702fc9c6e0702f09c8e0702e49cae0702d89cce0702d09cce0702c49cce0702bc9cce0702b49cce0702ac9cae0702a49cae07029c9c8e0702949c8e07028c9c6e0702889c4e0702809c09f1702745be9c16ea6c5b69a16ca645ae9816a2605a297166a5c59296161a5857a9615ba5856296179b81c0d754a60dfee070344a10e070330a22e070320a30e070310a3ee070304a4ae0702f0a54e0702e0a60e0702c8a68e0702a8a72e07028ca7ce07027ca84e070274a8ce070270a94e07026ca9ce07026caa2e070270aaae070270ab0e070274ab6e070278abce07027cac2e070280ac6e070284acce070288ad0e070290ad4e070298ad8e0702a0adce0702acadee0702b4ae2e0702c0ae4e0702ccae6e0702d8ae8e0702e0ae8e0702ecaeae0702f8aeae070304aece070314aece070320aece07032caece070338aece070348aeae070354aeae070364ae8e070374ae6e11b93986e2eb1b7bc06dcf61b63f06d5031b4431cee070354ecb1376b81c0cd3b1469e2e070320ebd217a381c0c43ad49df0e070300eab2f7db81c0be3a74e1fae0702f0e00e0702e8a04e0702e0a0ae0702dca0ee0702d4a12e0702d0a16e0702cca1ae0702c8a1ce07032592b1388381c0c8642bce22e07031d8eae389b81c0c763ab4e28e0702b0a2d08843edf6e0702a922f0984bedf6e0702a5230fc7e381c0a738cbf1f8e07029ce34fd7eb81c0a638e381c0a628eb81c0a628eb81c0a828f381c0a928fb81c0ab2a1cfe40e0702b0e9f2f91381c0ad3aacde6f1a8d381c0ae4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish b5c0 (by decide)

def b6 : Box := ⟨184,192,256,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 256 26270 :=
  Segment.checked (readColumns 256 0x89381c0a251190e22e0702814060388381c09e4f170e1ee0702753a59387381c09b4d958e1ae0702693453386381c0bc5e2613050485b81c0bc5e25d2e4d485381c0bb5da592c4b484b81c0ba5d2512848483b81c0ba5d24d2646482b81c0b95ca492444481b81c0cd66ae57291489a8d442680381c0cc6630984b85c241204067eb81c0c761205023f47cb81c0ce61201003d47a381c0d3618f0ddae0703618c3a3658e45a63816e8dc5c6e0700d89d0e0700d89dae0700d49e2e0700d49e8e0700d49f0e0700d49f8e0700d49fee0700d4a04e0700d8a0ce0700d8a12e0700dca18e0700e0a1ce0700e4a22e0700e8a28e0700eca2ce0700f0a30e0700f8a36e0700fca3ae070104a3ee07010ca40e070114a44e07011ca48e070128a4ae070130a4ce07013ca4ce070148a4ce070154a4ce070160a4ce07016ca4ce07017ca4ae070188a46e070198a40e0701a8a3ae0701bca34e0701cca2ee0701e0a28e0701f4a22e070208a1ce07021ca16e070230a10e070248a0ae070260a04e0702789fee0702949f6e0702b09eee0702d09e6e0702f09dcea7539dcee07031d2611f72381c0d9399c5866911199c3066707199c0c66500198bf4660fb197be465cf7196bd8658f4195bcc652f21943c464cf0192bbc646ef1913b8640ee18f3b8638ee18d3b8630ee18b3b8628ee188bbc61af01853c460ef21813d05f8f910000000000000000713805c4e06fb749c4e0703788000000000000000000001a4d016c3205b6c316eafc5bcbc16fae45beb61702d05c0b21702c05beae16fab05beaa16f2a05bca616ea945b8a316da885b2a016c27c5ac9f16a2785a49d167a745989c1642705869c15ea7056e9c15827454ea0179b81c0d627fb81c0d0284b81c0cc288b81c0c828cb81c0c4290381c0c1293381c0be295b81c0ba298b81c0b629b381c0b229d381c0ae29fb81c0a92a1b81c0a52a3b81c0a32a5b81c0a12a7b81c0a02a9b81c0a02ab381c0a02acb81c0a02aeb81c0a02afb81c0a12b1381c0a22b2b81c0a32b3b81c0a42b5381c0a52b6381c0a82b7381c0aa2b8381c0ac2b8b81c0af2b9381c0b12ba381c0b42bab81c0b72bb381c0ba2bb381c0bc2bbb81c0bf2bbb81c0c22bc381c0c62bc381c0c92bc381c0cc2bc381c0cf2bc381c0d32bbb81c0d72bbb81c0da2bb381c0de2bab8c6e8e71b9bb06e2f21b83dc6dcfd1b64106d50d73b81c0d53b3c55dae070330ec91c78b81c0c73b0489eae07030ceb9297c381c0c03abcc1f6e0702f4ea13a7f381c0bb380b81c0b9281b81c0b7283381c0b5284381c0b4285381c0b3286381c0b1287381c0b028842a1504823e1f0e07032190af688b81c0c763ab8e26e07031d8ead38a381c0c6632ace2d08843edf6e0703158ab85c2a9a2ee0702a4a330a853f1f8e07029d234fd7eb81c0a638dbf5fae070294e38fe7f381c0a438eb81c0a428fb81c0a528fb81c0a628fb81c0a8290381c0a9290b81c0aa2a8cca46e0702b0eaf399ccaa551b8db81c0ad5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish b6c0 (by decide)

def b7 : Box := ⟨176,184,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 256 26150 :=
  Segment.checked (readColumns 256 0x210e0702d4a0ce0702d8a0ae0702dd1871382381c0b84a201006b481b81c0b94d2351a8040199604e0702e93e62380b81c0bc52271389349a05025e680381c0bd5416ce00e0702fd585837f381c0c158154dfae070311665337e381c0c75b944df4e0703297484421391f0e0703357a85429311eae0703457e85429291e2e0703518486431251d8e0703618a47371b81c0de65114da24416d10c5c4e0701089cee0701049d6e0701049dee0701009e4e0701009ece0700fc9f2e0700fc9fae0700fca00e0700fca06e070100a0ce070100a10e070104a16e070108a1ce07010ca20e070110a26e070114a2ae070118a30e070120a34e070124a38e07012ca3ce070134a40e07013ca44e070144a48e07014ca4ae070158a4ce070164a4ce070170a4ee07017ca4ee070188a50e070194a50e0701a0a4ee0701b0a4ee0701c0a4ce0701d0a4ae0701e0a42e0701f0a36e070200a2ae070214a20e070228a16e07023ca0ee070254a08e07026ca00e0702849fae07029ca6d2d7cb81c0ae39d49dece0702d4e792279381c0be39f471dae070320e7f1573381c0d53a0438681081a0408680fb19fbd867ef119f3b867cea19eba0678e519e38c676e119d380672e070378a70e070370a6ce07036ca6ae070368a68e070360a64e07035ca62e070358a60e070358a5ce070354a58e070350a56e070350a52e07034ca4ee07034ca4ae07034ca44e07034ca40e07034ca3ae07034ca36e07034ca30e07034ca2ce070350a26e070350a22e070354a1ce070358a16e070358a10e07035ca0ce070360a06e070364a00e0703689fae0703689f4e07036c9eee0703749e8e0703789e0e0176b8041c4e0703789c4e0703789c4e0703788000000000000000000000000000001a2c416aafc5aebb16c2dc5b2b416d2c45b4af16d2b45b4ab16caa45b0a816ba985aaa5169a905a2a316728c594a2162a8857aa215aa8c556a61076b81c0d927d381c0d3281b81c0cf285b81c0cb289381c0c828cb81c0c428fb81c0c0292b81c0ba295381c0b0298381c0a029ab81c09a29d381c09729f381c0952a1b81c0942a3b81c0942a5381c0942a7381c0952a8b81c0962aab81c0972ac381c0982adb81c0992af381c09a2b0381c09b2b1b81c09d2b2b81c09f2b4381c0a12b5381c0a32b5b81c0a52b6b81c0a82b7381c0aa2b8381c0ad2b8b81c0b02b9381c0b32b9b81c0b62ba381c0b92ba381c0bc2bab81c0bf2bab81c0c22bab81c0c52bab81c0c92bab81c0cc2bab81c0d02ba381c0d32ba381c0d72b9b81c0db2b93806e2e41b83a86def11b6be06d8ff1b5421cae070360ecf0f75b81c0cf3b2455dee070324ec31b79381c0c43af485ece070304eb5277cb81c0be3aacb5f6e0702ece9f357f381c0b9380381c0b7281381c0b6282381c0b4283381c0b3283b81c0b3284b81c0b2285381c0b1286381c0b1286b81c0b0287381c0b0287b81c0b0288381c0b0288381c0af288b81c0c8642bce22e07032190af388b81c0af288b81c0af288b81c0af288b81c0af288381c0b0287b81c0b1287b81c0b3287381c0b4286b81c0b5286381c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish b7c0 (by decide)

def b8 : Box := ⟨184,192,288,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 256 26041 :=
  Segment.checked (readColumns 256 0x212e0702d0a10e0702d4a0ce0702dca0ae0702e10878382381c0b9479bce06e0702e92a69381381c0bc4d994e02e0702f54061380381c0bf52174dfee070305525a37f381c0c356160df8e070319605537db81c0c85a20d065247cb81c0cb5ba11085047bb81c0ce5d211084e47a381c0d25ea150a4c478381c0d560128dd6e070365884836511c5a44616d1105c043173381c043275381c042277381c041279381c04127ab81c04127cb81c04027e381c04027fb81c041281381c041282b81c041284381c042285381c043286b81c044288381c045289381c04628a381c04728bb81c04828cb81c04a28db81c04c28eb81c04e28fb81c050290b81c052291b81c054292381c057292b81c05a292b81c05c293381c060293381c063293b81c066293b81c069293381c06d293381c071292b81c075291b81c07928fb81c07d28cb81c08128a381c086287b81c08b285b81c090283b81c096281b81c09c27fb81c0a227e381c0a829b4b1f2e0702bce73267ab81c0b739e481e2e0702fce7b1a76381c0ca39fc4dc6e070368e7f0d19fc1c67f0019fbe867ef419f3c067cec19eba467ae619e390676e219d380672e070378a70e070370a6ee07036ca6ce070368a6ae070360a66e07035ca64e070358a62e070354a5ee070350a5ce07034ca58e07034ca54e070348a52e070348a4ee070344a48e070344a44e070344a40e070344a3ae070344a36e070344a30e070348a2ce070348a26e07034ca20e07034ca1ce070350a16e070350a10e070354a0ae070358a06e07035ca00e0703609fae0703649f4e0703689eee07036c9e8e0703709e2e0703749dae0703789d2e01071381c0de200000000000000000000000000000000663145a2be16a2e85aab616b2cc5aeb116bab85aeac16b2a85aaa916a2a05a6a6168a9459ca5165a9058ca4160290570a515729c401e0e07035c9f8e070348a0ae070338a18e07032ca26e07031ca34e070310a40e0702fca4ce0702e8a58e0702cca62e07030582a139b381c09b29db81c09729fb81c0952a2381c0942a4381c0932a6381c0942a7b81c0942a9b81c0952ab381c0962acb81c0972ae381c0982afb81c09a2b1381c09b2b2381c09c2b3b81c09e2b4b81c0a02b5b81c0a22b6b81c0a52b7381c0a72b8381c0aa2b8b81c0ad2b9381c0af2b9b81c0b22ba381c0b52bab81c0b82bb381c0bb2bb381c0be2bb381c0c12bbb81c0c52bbb81c0c82bbb81c0cb2bb381c0cf2bb381c0d22bb381c0d62bab81c0da2ba3806e6e31b93a46e2f01b7be06dd001b6421cce070358ed30f76381c0cd3b3c55e0e070320ec91a79b81c0c33b0c7dece070300ebb247cb81c0bd3acca9f8e0702e8ea9307f381c0b83a6ce202e0702d8e06e0702d4a0ae0702d0a0ce0702cca10e0702c8a12e0702c4a16e0702c0a18e0702c0a1ae0702c0a1ce0702bca1ee0702bca20e0702bca22e0702bca22e0702bca22e07032190af388b81c0af288b81c0af288b81c0af288b81c0af288381c0b0287b81c0b1287381c0b2287381c0b4286b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish b8c0 (by decide)

def b9 : Box := ⟨176,184,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 256 27243 :=
  Segment.checked (readColumns 256 0x86b81c0ad459b8e16e0702b92469385381c0af4b990e12e0702c13860383b81c0b250974e0ce0702cd4a59382b81c0b554958e08e0702dd5a54381381c0b958aad56a552a65328140945e02e0702f1664f380381c0bf5b134dfce07030d7081409291f8e07031d7682411211f2e07032d7a82411191ece07033d7e82411151e6e07034d8243376b81c0d762104dc8e07037994403688fc5b43e1700f45cce0700f09d4e0700ec9dce0700ec9e4e0700ec9eae0700e89f2e0700e89f8e0700e89fee0700eca04e0700eca0ae0700eca10e0700f0a16e0700f4a1ae0700f8a20e0700fca24e070100a2ae070104a2ee07010ca32e070114a36e070118a3ce070120a3ee070128a42e070130a46e07013ca48e070144a4ae070150a4ce07015ca4ce070168a4ee070174a4ee070184a4ee070190a4ee0701a0a4ce0701aca4ae0701bca48e0701cca42e0701dca38e0701f0a2ee070204a26e070218a1ce07022ca16e070244a0ee070258a06e070274a6f2e80381c0a339dca1f8e0702a8e7b247c381c0b239fc7de8e0702e8e811977381c0c53a0c4dcee070350e850c1a1418685011a13f0682f71a0bcc680f019fbb467eeb19f3a467ae619e390676e319d384672e019c381c0de29b381c0dd29ab81c0dc29a381c0db299381c0da298b81c0d9297b81c0d8297381c0d7296381c0d7295381c0d6294381c0d6293381c0d5292381c0d5290b81c0d528fb81c0d528e381c0d628d381c0d628bb81c0d628a381c0d6289381c0d7287b81c0d7286381c0d8285381c0d8283b81c0d9282381c0da280b81c0da27f381c0db27db81c0dc27c381c0dd27ab81c0de2793805dce01743905c4e0703789c4e0703749c4e070378800000000000000000000000000000000196c1167aec5a2b71692cc5a6b0169ab85a4ac1692a85a2a816829c59ca6166290594a3163288584a215ea8456ea1158a8841dee0703609f8e070348a0ce070334a1ce070324a2ae070318a38e070308a44e0702f8a50e0702e8a5ce0702d0a66e0702a4a70e070284a7ae070270a84e070264a8ce070260a94e07025ca9ce07025caa2e07025caaae070260ab0e070264ab6e070268abce07026cac2e070270ac8e070274acce070278ad2e070280ad6e070288adae070290adee070298ae2e0702a4ae4e0702acae8e0702b8aeae0702c4aece0702d0aeee0702dcaeee0702e8af0e0702f4af2e070300af2e07030caf2e070318af2e070328af2e070334af2e070344af2e070350af0e070360af0e070370aeee01bb3946eaeb1ba3c46e4f71b8bf86df0672b81c0d73b6439d8e070334ed51478b81c0c63b3c69eae070304ec91f7c381c0bd3b0c91f6e0702e8ebd297f381c0b73accbe02e0702d4ea93582381c0b33a5cfe0ee0702c4e12e0702bca16e0702b8a1ae0702b4a1ee0702b0a20e0702aca24e0702a8a26e0702a4a2ae0702a4a2ce0702a0a2ee0702a0a30e07029ca32e07031188a738cb81c0c46229ce32e07029ca34e07030d86b55aa99234e070298a32e07029ca32e0702a0a30e0702a4a2ee0702aca2ce0702b4a2ae0702bca933e8a381c0b13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish b9c0 (by decide)

def b10 : Box := ⟨176,184,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 256 26671 :=
  Segment.checked (readColumns 256 0x21ce0702ad146b386b81c0ad48198e16e0702b92a61385381c0af4d178e10e0702c53e5a383b81c0b35195ce0ce0702d54e54382381c0b755a994ca0502552a7e3f145e06e0702e55c4f380b81c0bc58930e00e070301684a37f381c0c35b120df8e07031d724637d381c0cb5da01004447bb81c0cf5ea010042479b81c0d360100ddae07035d863f372381c0de648f4da23c16c8ec5c03a172b81c03a275381c039277381c039278b81c03827ab81c03827c381c03827db81c03827fb81c038281381c039282b81c039283b81c03a285381c03b286b81c03c287b81c03d288b81c03e28a381c03f28b381c04128c381c04228d381c04428e381c04628f381c04828fb81c04a290b81c04d291381c04f291381c052291b81c055291b81c058291b81c05c291381c05f291381c062290b81c066290381c06a28f381c06e28e381c07228cb81c07628bb81c07a289b81c07f288381c084286b81c08a285381c08f283b81c095281b81c09c280381c0a227e381c0a929acb1f0e0702c4e75247a381c0ba39e479dee070310e7d1773b81c0d439fc4067f0a19fc1467f0019fbec67cf719f3d067af119ebbc678ec19dba8674e819cb98670e519bb8c66ce219ab80668e0199381c0de298b81c0dd298381c0dc297381c0db296381c0da295b81c0da294b81c0d9293b81c0d9292b81c0d8291b81c0d8290b81c0d828f381c0d828e381c0d828cb81c0d828bb81c0d828a381c0d8289381c0d9287b81c0d9286381c0d9285381c0da283b81c0da282381c0db280b81c0db27fb81c0dc27e381c0dd27cb81c0dd27b381c0de2793805dee0174b8c5c4e0703789c6e0703749c4e0703788000000000000000000000000000000000000018cba163ad858eb4163ac858cb0162abc584ae15fab4576ad10000078381c0d827eb81c0d2283381c0cd287b81c0c928b381c0c628eb81c0c2291b81c0bf294b81c0bc297b81c0b729a381c0b229d381c0ac29f381c0a52a1b81c0a02a3b81c09d2a5b81c09c2a7b81c09b2a9b81c09b2ab381c09b2ad381c09b2aeb81c09c2b0381c09d2b1b81c09e2b3381c09f2b4381c0a02b5b81c0a12b6b81c0a32b7b81c0a52b8b81c0a82b9381c0aa2ba381c0ad2bab81c0af2bbb81c0b22bc381c0b52bcb81c0b82bcb81c0bb2bd381c0be2bdb81c0c12bdb81c0c42bdb81c0c72bdb81c0cb2bdb81c0ce2bdb81c0d22bdb81c0d62bd381c0d92bcb81c0dd2bcb886f0e71bbbb06eaf21ba3e46e4ff1b8421cce07035cedd0f76381c0cc3b6459e2e070318ed31b7ab81c0c13b3485f2e0702f4ec7267e381c0b93afcadfee0702d8eb73181381c0b43aace20ae0702c8e934583b81c0b0385381c0ae286381c0ad287381c0ac288381c0aa289381c0aa289b81c0a928ab81c0a828b381c0a728bb81c0a728cb81c0a628d381c0a528d381c0c361a94e36e07030d86a538db81c0c361a94e36e070294a38e070290a36e070294a34e070298a32e0702a0a32e0702a8a30e0702aca2ee0702b8a993f8b381c0b03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish b10c0 (by decide)

def b11 : Box := ⟨184,192,288,320,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 256 27115 :=
  Segment.checked (readColumns 256 0x87b81c0ad286b81c0ae429cce16e0702bd1a6c385381c0b14999ce10e0702c93063383b81c0b44e17ce0ce0702d9425c382381c0b852964e06e0702e95056381381c0bc5614ce00e0702fd5e5137fb81c0c259201004e47eb81c0c55aa05024c47db81c0c95ba05024a47cb81c0cc5d205024847b381c0d05e118de4e0703517e44376381c0d86210cd94411691005b43f1700f85cae0700f49d4e0700f49dce0700f09e2e0700f09eae0700f09f0e0700f09f6e0700f09fee0700f0a04e0700f0a0ae0700f4a0ee0700f4a14e0700f8a1ae0700fca1ee070100a24e070104a28e070108a2ce070110a30e070118a36e07011ca3ae070124a3ee07012ca42e070134a44e070140a46e070148a48e070154a4ae070160a4ae07016ca4ce070178a4ce070188a4ce070194a4ae0701a4a4ae0701b0a48e0701c0a44e0701d0a3ce0701e4a34e0701f4a2ce070208a24e070218a1ce070230a14e070244a0ce07025ca06e070278a712c7fb81c0a439d49df6e0702ace7b227bb81c0b339f475e6e0702f0e7f1776b81c0c73a0c45c8e070364e830b1a0c14682ff1a0be8680f61a03c867eef19fbb067cea19eb9c678e519db8c674e119cb80670e070378a6ee070374a6ce070370a6ae070368a66e070364a64e070360a60e07035ca5ee07035ca5ae070358a56e070354a54e070354a50e070350a4ae070350a46e070350a42e070350a3ce070350a38e070350a32e070350a2ee070350a28e070354a22e070354a1ee070358a18e070358a12e07035ca0ee07035ca08e070360a02e0703649fce0703649f6e0703689f0e07036c9eae0703709e4e0703749dee0703789d6e01703785c4e0703788000000000000000000000000000000000018cc2165ae859cb6167ac859eaf167ab459eab1672a859aa8165a9c592a5163290586a415fa8c572a3159a8c556a51079381c0d727f381c0d1284381c0cc288381c0c928bb81c0c528eb81c0c2292381c0be294b81c0b9297b81c0b429a381c0ab29cb81c0a229f381c09d2a1b81c09a2a3b81c0982a5b81c0972a7b81c0972a9b81c0972ab381c0982acb81c0982aeb81c0992b0381c09a2b1381c09b2b2b81c09c2b4381c09e2b5381c09f2b6381c0a12b7381c0a32b8381c0a62b9381c0a82b9b81c0ab2bab81c0ad2bb381c0b02bbb81c0b32bc381c0b62bcb81c0b92bd381c0bc2bd381c0bf2bd381c0c22bdb81c0c62bdb81c0c92bdb81c0cc2bdb81c0d02bd381c0d42bd381c0d82bcb81c0dc2bc3806f0e51bbba86eaf01ba3dc6e6fe1b8c1dcee070350edf0d76b81c0cb3b644de2e070314ed5187ab81c0c03b3c75f2e0702f0ec9227e381c0b93b0c9dfee0702d8ebb2b81381c0b43ac4c60ae0702c8ea73783b81c0b0385381c0ae286381c0ad287381c0ac288381c0ab288b81c0aa289b81c0a928a381c0a928ab81c0a828bb81c0a828c381c0a728cb81c0a728cb81c0a628d381c0c361a98e34e07030d86a638d381c0a628d381c0a628cb81c0a728c381c0a828bb81c0a928bb81c0ab28b381c0ad28a381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish b11c0 (by decide)

def b12 : Box := ⟨184,192,288,320,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 256 26548 :=
  Segment.checked (readColumns 256 0x88b81c0ab287381c0ad421c0e1ae0702b91669385b81c0b048990e12e0702c52c60384381c0b34d174e0ee0702d53e59382b81c0b751958e08e0702e54c53381381c0bc55144e02e0702fd5a4e37fb81c0c258130dfce070315664a37db81c0c85a9f8fc4747cb81c0cc5c1fcfe4547b381c0d05d910de4e0703517c42376381c0d861900d923f1688f85b23d1700f05cae0700ec9d2e0700e89dae0700e89e2e0700e49e8e0700e49f0e0700e49f6e0700e49fce0700e4a02e0700e8a08e0700e8a0ee0700eca12e0700f0a18e0700f4a1ce0700f8a22e0700fca26e070100a2ae070108a2ee07010ca32e070114a36e07011ca3ae070124a3ce07012ca40e070138a42e070140a42e07014ca44e070158a44e070164a44e070174a42e070180a42e07018ca40e07019ca3ce0701aca3ae0701bca36e0701cca30e0701dca2ae0701f0a26e070200a1ee070214a18e07022ca12e070240a0ce070258a06e0702749fee07028c9f6e0702aca6b2a7c3d5eaf2793b1d8e0702cda732379b81c0bc39e471dcea7539dcee07031d67b1572381c0d939f43867d0919f40c67cfe19f3e867cf619ebcc67af019e3b4676eb19d3a4674e719cb94670e319bb8866ce019a380666e070378a64e070374a60e070370a5ee07036ca5ae070368a58e070364a54e070360a52e070360a4ee07035ca4ae07035ca44e07035ca40e070358a3ce070358a36e070358a32e070358a2ce07035ca28e07035ca22e07035ca1ee07035ca18e070360a12e070360a0ee070364a08e070364a02e0703689fce0703689f6e07036c9f2e0703709ece0703749e4e0703749dee0703789d6e01703785c4e0703789c0de10000000000000000000000000000000000000000602e4582b61602d057eb215eac4570b2100000079b81c0d627fb81c0d1284381c0cc288381c0c828c381c0c528f381c0c2292b81c0bf295b81c0bb298381c0b729b381c0b329db81c0ad29fb81c0a62a2381c0a12a4b81c09d2a6b81c09b2a8b81c09b2aa381c09b2ac381c09b2adb81c09b2af381c09c2b0b81c09c2b2381c09d2b3b81c09e2b4b81c09f2b6381c0a12b7381c0a32b8381c0a52b9381c0a72ba381c0a92bab81c0ac2bbb81c0af2bc381c0b12bcb81c0b42bd381c0b72bdb81c0ba2bdb81c0bd2be381c0c02be381c0c32beb81c0c72beb81c0ca2beb81c0cd2beb81c0d12be381c0d52be381c0d92bdb81c0dd2bd3846f2e61bc3ac6eef21bb3e06e9001b9c21cee070350ee10f76b81c0cb3b7455e4e070314ed91a7b381c0c03b4c7df2e0702f0ecd247eb81c0b93b14a600e0702d8ebd2e81b81c0b33ad4d20ce0702c4ea93b84381c0af385381c0ae286b81c0ac287b81c0ab288b81c0aa289381c0a928a381c0a828ab81c0a728bb81c0a728c381c0a628cb81c0a528d381c0a528db81c0a528db81c0c361a94e38e07030984a438e381c0c2612cd66a448e381c0a428db81c0a528d381c0a628cb81c0a828c381c0a928bb81c0ab28b381c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish b12c0 (by decide)

def b13 : Box := ⟨176,184,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 256 26209 :=
  Segment.checked (readColumns 256 0x212e0702dca0ee0702e4a0ae0702e8a06e0702f0a02e0702f49fee0702fd0c7837f381c0c0481bcdf8e0703092c6937d381c0c44e194df2e0703194281409851f0e0703214c5e37b381c0cb5520d065b47ab81c0cd57160de6e07033d6456378b81c0d25b14cddce0703557651375381c0d96013cdc6e0703798c4d3671305ac4a16e9245c4e0701209cce07011c9d4e0701189dce0701189e2e0701149e8e0701149eee0701149f4e0701149fae070114a00e070114a04e070114a0ae070118a0ee07011ca14e07011ca18e070120a1ce070128a20e07012ca26e070130a2ae070138a2ee070140a32e070144a34e07014ca38e070158a3ae070160a3ce07016ca3ee070178a3ee070184a3ee070190a3ee07019ca3ee0701aca3ce0701b8a3ae0701c8a38e0701d4a34e0701e4a30e0701f8a2ae070208a22e070218a1ce07022ca16e070240a0ee070254a08e070268a00e070280a772a7eb81c0a639fc95f4e0702b4e83217b381c0b53a1c71e4e0702f4e891776b81c0c73a2c45cce070354e8b0b1a341468cfe1a33dc68cf11a2bb068ae81a2b94688e21a2380686e070374a86e070368a84e070360a82e070358a80e070350a7ee07034ca7ce070344a7ae07033ca78e070338a74e070330a72e07032ca70e070328a6ce070324a6ae070320a66e07031ca62e070318a5ee070314a5ae070314a56e070310a50e070310a4ce070310a46e070310a42e070310a3ce070310a36e070310a32e070310a2ce070314a26e070314a20e070318a1ae07031ca14e070320a0ee070320a08e070324a02e07032c9fae0703309f4e0703349eee07035daece379b81c0d96cb48ddce0703649d4e0703749c8e07037880000000000000000000000000000000000000000000000000001dae0703649f2e07034ca04e07033ca14e070330a22e070324a2ee070318a3ae070308a46e0702f8a52e0702e4a5ce0702c8a66e070294a70e070278a7ae070268a82e070260a8ce070258a94e070254a9ce070254aa4e070254aaae070258ab2e070258ab8e07025cabee070260ac4e070264ac8e070268acee070270ad2e070278ad6e070280adae070288adee070290ae2e07029cae4e0702a4ae6e0702b0aeae0702bcaece0702c8aeee0702d4aeee0702e0af0e0702ecaf2e0702f8af2e070304af2e070310af2e070320af2e07032caf2e07033caf2e07034caf0e07035caf0e07036caeee01bb3946eaec1ba3d06e6fc1b8c11cae070360edf0a75b81c0ce3b6c41dee07031ced71479b81c0c23b4c61eee0702f4ecd1c7d381c0b93b1c81fae0702d8ec12380381c0b33ae49e04e0702c4eb12c82b81c0af3a9cc60ee0702b4e973884b81c0ab385b81c0aa286381c0a9286b81c0a8287381c0a7287b81c0a6288381c0a6288b81c0a6288b81c0a6289381c0a6289381c0a7289381c0a8289381c0a9289381c0aa288b81c0ab288381c0ac287b81c0ae287381c0b0286b81c0b1286381c0b2285b81c0b4285381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish b13c0 (by decide)

def b14 : Box := ⟨184,192,320,352,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 256 26205 :=
  Segment.checked (readColumns 256 0x85b81c0b6284b81c0b8283b81c0b9282b81c0ba281b81c0bc280b81c0bd27fb81c0bf27eb81c0c1439d8df8e07030d226e37d381c0c54b9a4df2e07031d3a6437bb81c0c951184dece07032d4e5d37a381c0cd55968de6e0703416058378381c0d35a154ddce0703597253374b81c0d95f944d8c4f1671345aa4c16e12c5c049172b81c049274b81c048276b81c047278381c047279b81c04627b381c04627cb81c04627e381c04627fb81c046280b81c047282381c047283381c048284b81c049285b81c04a286b81c04b287b81c04c288b81c04d28a381c04f28b381c05128bb81c05228cb81c05428db81c05728e381c05928eb81c05c28eb81c05f28f381c06228f381c06528f381c06828f381c06c28eb81c06f28e381c07328d381c07728c381c07b28b381c07f289b81c083288381c087286b81c08c284b81c091283381c096281b81c09c280381c0a229c4adf8e0702a0e7b257cb81c0af3a0481eae0702d8e851b78b81c0bf3a1c59d8e070324e891071b81c0da3a242868b031a2bf068af51a2bbc68aeb1a239c688e41a2384686e070378a84e070370a84e070364a82e07035ca80e070354a7ee07034ca7ce070348a7ae070340a78e070338a76e070334a74e07032ca70e070328a6ee070324a6ce070320a68e070318a64e070318a60e070314a5ce070310a58e070310a54e07030ca4ee07030ca4ae07030ca46e070308a40e070308a3ae07030ca36e07030ca30e07030ca2ae07030ca26e070310a20e070310a1ae070314a14e070318a0ee07031ca06e070320a00e0703249fae0703289f4e07032c9ece070359accc379381c0d86c33cddce0703589d2e0703709c6e01000000000000000000000000000000000000000000000000000078381c0d827db81c0d2281b81c0cf285b81c0cb289381c0c828c381c0c528f381c0c2292381c0be295381c0b9297b81c0b429a381c0a929cb81c0a029f381c09b2a1381c0982a3b81c0972a5b81c0962a7b81c0962a9381c0962ab381c0962ad381c0962aeb81c0972b0381c0982b1b81c0992b2b81c09a2b4381c09c2b5381c09d2b6381c09f2b7381c0a22b8381c0a42b9381c0a62b9b81c0a92bab81c0ac2bb381c0ae2bbb81c0b12bc381c0b42bcb81c0b72bcb81c0ba2bd381c0bd2bd381c0c12bdb81c0c42bdb81c0c72bdb81c0cb2bdb81c0cf2bd381c0d22bd381c0d62bcb81c0da2bcb806f0e51bbbb06ecf41babf06e70473381c0d53b8c29d8e070330edf0f78381c0c63b6c4de8e070300ed7177c381c0bc3b4469f6e0702e0ecb1d7f381c0b53b148202e0702c8ebf41a0c8e08e0702c12b741a0c9e0ce0702b92af41a0cae10e0702b12a541a0cc614e0702a92953886381c0a9386b81c0a8287b81c0a7288381c0a6288b81c0a5288b81c0a5289381c0a5289381c0a5289b81c0a5289b81c0a6289381c0a7289381c0a8289381c0a9288b81c0aa288381c0ac287b81c0ae287381c0af286b81c0b1286381c0b2285b81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish b14c0 (by decide)

def b15 : Box := ⟨176,184,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 256 26912 :=
  Segment.checked (readColumns 256 0x86381c0b8285381c0ba284381c0bc282b81c0bd281b81c0bf280b81c0c127fb81c0c227e381c0c427d381c0c627c381c0c8439e8dece0703292470379b81c0cc4d1a8de4e974b81c0ce5019928136783a1d0e0703454c625a0cc5dce07034d585f4a14b5d8e070359645c4a14a9d2e07036572594a0c99c6e070379805749fc9d925529dca99e5326a9485b45016f93c5c6e0701389cee0701349d4e0701309dae0701309e0e07012c9e6e07012c9eae07012c9f0e07012c9f4e07012c9f8e07012c9fee070130a02e070130a06e070134a0ae070138a0ee07013ca12e070144a16e070148a1ae07014ca1ee070154a22e07015ca24e070164a26e07016ca28e070178a2ae070184a2ae070190a2ae07019ca2ae0701a8a2ae0701b4a2ae0701c4a28e0701d0a26e0701e0a24e0701f0a20e070200a1ee070210a1ae070224a14e070234a10e070248a0ae07025ca04e0702709fee0702889fae0702a09f2e0702b8a77267b381c0b539fc7de4e0702f4e851976b81c0c73a2449cce070354e8d0b1a3c10690fc1a4bd4692ee1a4ba8692e51a4b88690e01a4381c0dc2a4381c0d92a3b81c0d72a3b81c0d42a3381c0d22a2b81c0cf2a2b81c0cd2a2381c0cb2a1b81c0c92a1381c0c72a0b81c0c629fb81c0c429f381c0c229eb81c0c129db81c0bf29d381c0be29c381c0bd29b381c0bc29a381c0bb299381c0ba297b81c0ba296b81c0b9295b81c0b9294381c0b8292b81c0b8291b81c0b8290381c0b828eb81c0b828d381c0b828bb81c0b828a381c0b9288b81c0b9287381c0ba285381c0bb283b81c0bb281b81c0bc27fb81c0bd27db81c0cf67af8deee070345a2c1379381c0d269310ddae070355aac9373381c0dd2000000000000000000000000000000000000000000000000000076b81c0d927c381c0d4280381c0d0284381c0cd287b81c0ca28ab81c0c728db81c0c5290b81c0c2293b81c0be296381c0ba298b81c0b629b381c0b029db81c0a829fb81c0a12a2381c09e2a4381c09c2a6381c09a2a8381c0992aa381c0992abb81c0992adb81c0992af381c09a2b0b81c09a2b2381c09b2b3b81c09c2b4b81c09d2b6381c09f2b7381c0a12b8381c0a22b9381c0a52b9b81c0a72bab81c0aa2bb381c0ac2bc381c0af2bcb81c0b22bd381c0b52bd381c0b82bdb81c0bb2be381c0be2be381c0c12be381c0c52beb81c0c82beb81c0cc2beb81c0d02be381c0d42be381c0d82be381c0dc2bdb846f4e81bcbc46f0f91bbc05cae070360eeb0775b81c0cc3ba42de0e070314ee50f7a381c0bf3b8445f0e0702e8edd40a044df8e0702d92d940a045600e0702c92d33f9fc5a08e0702b92cf3f9fc6210e0702ad2c93f9fc6e18e0702a12c350a84fe7f1d87b81c0a65aecfa7d2f97c9e4f2391c8224e07028deb53f9fcc6632a9549228e070285aad298b381c09f3a8cbe2ee070274e95378c381c09c38cb81c09a28cb81c09928cb81c09828cb81c09728cb81c09628c381c09528bb81c09528bb81c09528b381c09528ab81c095289b81c099288b81c09e288381c0a3287381c0a7286b81c0ab285b81c0ae284b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish b15c0 (by decide)

def b16 : Box := ⟨184,192,352,384,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 256 27108 :=
  Segment.checked (readColumns 256 0x21ee0702d8a1ae0702e0a14e0702e8a10e0702eca0ce0702f4a06e0702fca02e0703049fee07030c9fae0703109f4e0703189f0e0703209ece07032918773a14e5e6e0703312c6f4a24d5e2e07033d3a694a24c5dee773b81c0d15219568b2d76b99cce07034d54625a2ca5d6e070359605e4a2c99d0e0703696e5c4a2c8d7e592a148d8e5729fc959a5529e4a1a65429b4b1b25226e9445c4e0701409cae07013c9d2e0701389d8e0701349dee0701349e4e0701309e8e0701309eee0701309f2e0701309f6e0701349fae0701349fee070138a04e07013ca08e07013ca0ce070140a10e070148a14e07014ca18e070154a1ae070158a1ee070160a22e070168a24e070174a26e07017ca26e070188a28e070194a28e0701a0a28e0701aca28e0701bca26e0701c8a26e0701d8a24e0701e4a22e0701f4a1ee070204a1ae070214a16e070228a12e070238a0ee07024ca08e070260a02e0702749fee07028c9f8e0702a49f0e0702c0a71277ab81c0b739ec81e2e0702fce811876381c0ca3a1445c6e070368e890a1a2c0c68cfb1a3bd068eed1a43a4690e51a438468ee070378a8ee07036ca8ee070360a8ce070358a8ce07034ca8ae070344a88e07033ca88e070334a86e07032ca84e070324a82e07031ca80e070314a7ce07030ca7ae070308a78e070300a74e0702fca72e0702f4a6ee0702f0a6ae0702eca66e0702e8a62e0702e4a5ce0702e4a58e0702e0a54e0702e0a4ee0702dca4ae0702dca44e0702dca3ee0702dca38e0702dca32e0702dca2ce0702dca26e0702e0a20e0702e0a1ae0702e4a12e0702e4a0ce0702e8a04e0702ec9fce0702f09f6e0702f49ece07033d9ebe378b81c0d168b04dd8e070369b4d369b151cae070379aacd3000000000000000000000000000000000000000000000000000077b81c0d827d381c0d3281381c0cf284b81c0cc288381c0c928b381c0c728e381c0c4291381c0c2293b81c0be296b81c0bb299381c0b729bb81c0b129db81c0ab2a0381c0a42a2381c0a02a4b81c09d2a6b81c09b2a8b81c09a2aa381c09a2ac381c0992adb81c09a2afb81c09a2b1381c09b2b2b81c09b2b3b81c09c2b5381c09e2b6381c09f2b7b81c0a12b8b81c0a22b9b81c0a42ba381c0a72bb381c0a92bbb81c0ac2bcb81c0af2bd381c0b12bdb81c0b42be381c0b72be381c0bb2beb81c0be2beb81c0c12bf381c0c52bf381c0c82bf381c0cc2bf381c0d02bf381c0d42beb81c0d82beb81c0dc2be3886f8e91bdbc86f4fa1bc405cee070354eef0776381c0cb3bac2de2e070310ee90e7ab81c0be3b943df2e0702e4ee140a0441fce0702d52db3f9fc4a04e0702c52d73f9fc4e0ee0702b52d33e9f45218e0702a92cd51a8cf67b289447a3d1489381c0a77b1c8643108840200e0702956c12090442210080381c0a25aecf67b2d96c7a3cff7fb81c0a06accea752b95c8e471c8e381c09e6aacfa7d329949e3ae07027169f3f9fcbe3ae07026d2893b8eb81c09938eb81c09828e381c09728e381c09528e381c09428db81c09328d381c09328cb81c09328c381c09228b381c09228a381c096289b81c09c288b81c0a1287b81c0a6286b81c0aa286381c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish b16c0 (by decide)

def b17 : Box := ⟨176,184,320,352,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 256 27483 :=
  Segment.checked (readColumns 256 0x87b81c0b1286b81c0b3285b81c0b4284381c0b6411d4e0ce0702e1166d381b81c0ba4899ce02e0702f12e6337fb81c0be4d9f4fa5f47f381c0c050170df8e07030d487f3f9651f4e070315507f3f9591f2e070321565437bb81c0ca57944deae070335664f379b81c0d15b934de0e070351764b376381c0d860124dc6e0703798c473679185ac4416e10c5c042173381c042274b81c041276b81c040278381c04027a381c04027bb81c03f27d381c03f27e381c04027fb81c040281381c040282381c041283b81c042284b81c043285b81c044287381c045288381c046289381c04828a381c04928b381c04b28c381c04d28d381c04f28e381c05128eb81c05428f381c05628f381c05928fb81c05c28fb81c05f28fb81c06328fb81c06628f381c06a28f381c06d28e381c07128db81c07528cb81c07928b381c07d28a381c082288b81c087287381c08c285381c091283b81c09629d4b608e070270e7d2780381c0a23a0c89f8e0702a4e871e7c381c0b13a2469e8e0702e8e8b1577bb5daeb75b9dcee070311a8d0f73b81c0d43a3c2468f031a3bf468ef71a3bcc68eef1a3bac68ce81a339468ae21a2b80688e070374a86e07036ca84e070364a82e07035ca80e070358a7ee070350a7ce070348a7ae070344a78e07033ca74e070338a72e070334a6ee07032ca6ce070328a68e070324a64e070320a60e070320a5ce07031ca58e07031ca52e070318a4ee070318a48e070318a44e070318a3ee070318a3ae070318a34e070318a2ee07031ca28e07031ca22e070320a1ce070320a16e070324a10e070328a0ae07032ca04e0703309fee0703349f6e0703389eee070361b0cf379b81c0da6d34cddee0703689d4e0703749cae07037880000000000000000000000000000000000000000000000000001dee0703609f6e070348a0ae070338a1ae070328a28e07031ca36e07030ca42e070300a4ee0702f4a58e0702e4a64e0702d0a6ee0702b0a78e070290a80e07027ca8ae070270a92e070268a9ae070260aa2e070260aaae070260ab2e070260ab8e070260abee070260ac4e070264acae070268ad0e070270ad4e070274adae07027cadee070284ae2e07028cae6e070294ae8e0702a0aece0702a8aeee0702b4af0e0702c0af2e0702ccaf4e0702d8af6e0702e4af8e0702f0af8e0702fcafae070308afae070314afae070324afae070330afae070340afae070350afae070360af8e070370af6e11bdb986f4ec1bcbd06eefb1bb40dcae07035cee90976381c0cc3b943de2e070310ee1137ab81c0bf3b745df2e0702e8ed71b7eb81c0b63b4c7a02e0702c8ecd2282381c0af3b1c960ee0702b0ec12885381c0aa3ae4b21ae0702a0eb13087b81c0a63a94d622e070290e953c89b81c0a338ab81c0a128b381c0a028bb81c09f28c381c09e28cb81c09e28d381c09d28db81c09d28db81c09d28db81c09d28d381c09e28d381c09f28d381c0a028c381c0a228bb81c0a428b381c0a728ab81c0a9289b81c0aa289381c0ac288381c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish b17c0 (by decide)

def b18 : Box := ⟨176,184,320,352,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 256 27365 :=
  Segment.checked (readColumns 256 0x88b81c0b0287381c0b1286381c0b3284b81c0b5411c4e0ee0702dd1469382381c0b948190e04e0702ed2a60380381c0bd4d174dfee0702fd3c7c3e1651fae070309447c3e1591f6e0703114c5337cb81c0c755144df0e0703295c4e37b381c0cd58930de6e0703416a4a378381c0d45d120dd8e0703617e46371b81c0de63114d9c4316a9085b6411701005cae0700fc9d2e0700f89d8e0700f89e0e0700f49e6e0700f49ece0700f49f2e0700f49f8e0700f49fee0700f4a02e0700f8a06e0700fca0ce0700fca10e070100a14e070104a18e07010ca1ce070110a20e070114a24e07011ca28e070124a2ce07012ca30e070134a32e07013ca34e070148a36e070150a36e07015ca38e070168a38e070174a38e070184a36e070190a36e0701a0a34e0701b0a32e0701bca2ee0701cca2ce0701e0a28e0701f0a22e070204a1ee070214a1ae070228a14e070240a0ee070254a08e07026ca00e070284a7b287eb81c0a839fc8df2e0702c0e831e7a381c0b93a1c65dee070310e891273b81c0d33a2c3068b061a2c0068afb1a2bd868af21a2bb8688eb1a23a0688e61a1b8c684e11a1381c0de2a0b81c0dc2a0381c0da29fb81c0d929f381c0d729eb81c0d529e381c0d429db81c0d229cb81c0d129c381c0cf29bb81c0ce29ab81c0cd29a381c0cc299381c0cb298381c0ca297381c0ca295b81c0c9294b81c0c9293b81c0c8292381c0c8291381c0c828fb81c0c828eb81c0c828d381c0c828bb81c0c828a381c0c9289381c0c9287b81c0ca286381c0ca284b81c0cb282b81c0cc281381c0cd27fb81c0ce27db81c0cf27c381c0d86c340de8e070369b4d4377b81c0da275b81c0dd272b81c0de2000000000000000000000000000000000000000000000000000077b81c0d827e381c0d2282b81c0cd287381c0ca28ab81c0c728e381c0c4291381c0c1294381c0be296b81c0ba299b81c0b729c381c0b229eb81c0ad2a1381c0a72a3381c0a22a5b81c09f2a7b81c09d2a9b81c09b2abb81c09b2ad381c09a2af381c09a2b0b81c09a2b2381c09b2b3b81c09c2b4b81c09d2b6381c09f2b7381c0a02b8381c0a22b9381c0a42ba381c0a62bb381c0a92bc381c0ab2bcb81c0ae2bd381c0b12bdb81c0b42be381c0b72beb81c0ba2bf381c0bd2bf381c0c02bfb81c0c32bfb81c0c72bfb81c0ca2bfb81c0ce2bfb81c0d12bfb81c0d52bf381c0d92bf381c0dd2beb886f8e71bdbb86f4f51bcbf06f10473381c0d73bb42dd8e07032cee91178b81c0c43b9455ece0702f8edf1a7d381c0b93b6c75fce0702d4ed52180b81c0b23b3c9608e0702bcec92884381c0ac3b0cb216e0702a4ebb3086b81c0a73ac4d220e070294ea53a89381c0a338a381c0a228b381c0a028bb81c09f28c381c09e28d381c09d28db81c09c28db81c09c28e381c09b28e381c09b28e381c09c28e381c09c28e381c09d28db81c09e28d381c0a028cb81c0a328bb81c0a528b381c0a728ab81c0a9289b81c0ab289381c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish b18c0 (by decide)

def b19 : Box := ⟨184,192,320,352,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 256 27486 :=
  Segment.checked (readColumns 256 0x224e0702c0a20e0702c8a1ae0702cca16e0702d4a10e0702dca0ce0702e10475381b81c0ba459b0e02e0702f1246737fb81c0bf4b98cdfce070305385f37e381c0c350170df4e070319485937c381c0c854158deee07032d585337ab81c0ce58144de4e0703456a4f377b81c0d55d134dd6e0703657e4b36312459e4716a9185b6451701105cae07010c9d2e0701089d8e0701089dee0701049e6e0701049ece0701049f2e0701049f8e0701049fce070104a02e070108a06e070108a0ce07010ca10e070110a14e070114a1ae070118a1ee07011ca22e070124a26e070128a2ae070130a2ee070138a32e070140a34e070148a38e070154a38e07015ca3ae070168a3ae070174a3ae070180a3ae070190a3ae07019ca3ae0701aca38e0701b8a36e0701c8a32e0701d8a2ee0701e8a2ae0701fca24e07020ca1ee070220a18e070234a12e070248a0ce070260a6b3081b81c09d39e4a1fee070290e7f227db81c0ab3a1479eee0702cce871979b81c0bc3a2451dae07031ce8b0e72381c0d93a342068d021a33f068cf61a33c468ced1a33a868ae71a2b90688e11a2380686e070374a84e070368a82e070360a80e070358a7ee070354a7ce07034ca7ae070344a78e070340a76e070338a72e070334a70e070330a6ee070328a6ae070324a66e070320a64e07031ca5ee07031ca5ae070318a56e070318a52e070314a4ce070314a48e070314a42e070314a3ee070314a38e070314a32e070314a2ce070314a28e070318a22e070318a1ce07031ca16e07031ca10e070320a08e070324a02e0703289fce07032c9f4e0703309eee0703349e6e070361b0d0377b81c0d8275381c0dc272381c0de2000000000000000000000000000000000000000000000000000079381c0d727eb81c0d1283381c0cd287381c0c928ab81c0c628e381c0c3291381c0c0294381c0bd296b81c0b9299b81c0b429c381c0ae29eb81c0a62a0b81c0a12a3381c09d2a5381c09a2a7381c0992a9381c0982ab381c0982ad381c0982aeb81c0982b0381c0992b1b81c0992b3381c09a2b4b81c09b2b5b81c09d2b7381c09e2b8381c0a02b9381c0a22ba381c0a52bab81c0a72bbb81c0aa2bc381c0ac2bd381c0af2bdb81c0b22be381c0b52beb81c0b82beb81c0bb2bf381c0be2bf381c0c22bfb81c0c52bfb81c0c82bfb81c0cc2bfb81c0d02bf381c0d32bf381c0d72bf381c0dc2beb806f8e61bdbb06f4f41bcbf06f10373b81c0d43bb425dae070328ee90e79381c0c33b9449ece0702f8ee1167d381c0b93b7465fce0702d4ed71c81381c0b13b447a0ae0702b8ecd2184b81c0ac3b150a852386381c0a94afd0a852687381c0a74add0a852a88b81c0a54abd0a852e89b81c0a34a94ce2ae070288e973a8b381c0a038c381c09f28cb81c09e28d381c09d28d381c09d28db81c09c28e381c09b28db81c09b28db81c09c28db81c09d28db81c09d28d381c09e28c381c0a128bb81c0a428b381c0a628a381c0a8289b81c0aa288b81c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish b19c0 (by decide)

def b20 : Box := ⟨184,192,320,352,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b20c0 : Segment b20 0 256 27352 :=
  Segment.checked (readColumns 256 0x89b81c0af288b81c0b0287381c0b2286381c0b4284b81c0b5283b81c0b7419c0e0af279381c0b9459a5204e0702f12264380381c0be4b180dfce070301345c37eb81c0c34f964df6e070315465637cb81c0c85394cdeee07032d565037ab81c0ce57938de6e070345684c377b81c0d45c928dd6e0703617c4836311859c4516a10c5b4421701045c8e0701009d0e0701009d8e0700fc9dee0700fc9e4e0700f89eae0700f89f0e0700f89f6e0700f89fce0700fca00e0700fca06e070100a0ae070104a0ee070104a12e07010ca16e070110a1ae070114a1ee070118a22e070120a26e070128a2ae070130a2ee070138a30e070140a32e07014ca34e070158a34e070160a34e07016ca34e07017ca34e070188a34e070194a32e0701a4a30e0701b4a2ee0701c4a2ce0701d4a28e0701e4a24e0701f4a20e070208a1ce07021ca16e070230a12e070244a0ce070258a06e0702709fee07028ca75297e381c0aa39f489f0e0702c8e811d79b81c0bb3a0c5ddcea7539dcee0703196871172381c0d93a1c2c689051a23fc688fa1a23d4688f11a23b4686ea1a1b9c686e51a1388682e01a0b81c0de2a0381c0dc29fb81c0da29f381c0d829eb81c0d629e381c0d429db81c0d329d381c0d129cb81c0d029bb81c0ce29b381c0cd29a381c0cc299b81c0cb298b81c0ca297b81c0c9296b81c0c9295381c0c8294381c0c8293381c0c7291b81c0c7290b81c0c728f381c0c728e381c0c728cb81c0c728b381c0c728a381c0c7288b81c0c8287381c0c8285b81c0c9284381c0c9282b81c0ca280b81c0cb27f381c0cc27db81c0cd27bb81c0ce279b81c0d96cb44ddee0703609d4e0703709c8e07037880000000000000000000000000000000000000000000000000001e4e0703589fce070344a0ee070334a1ee070324a2ce070318a3ae07030ca46e070300a52e0702f4a5ee0702e8a68e0702dca72e0702cca7ce0702b8a86e0702a4a8ee070290a98e070280aa0e070278aa8e070270ab0e07026cab6e07026cabee070268ac4e07026cacae07026cad0e070270ad6e070274adae070278adee070280ae4e070288ae8e070290aece070298aeee0702a0af2e0702acaf4e0702b8af6e0702c0afae0702ccafce0702d8afce0702e4afee0702f0b00e0702fcb00e07030cb00e070318b02e070324b02e070334b02e070344b00e070354b00e070364afee070374afee21bf39c6faee1be3d46f6fd1bcc11cee070350ef10b76b81c0ca3bb441e4e07030cee9147bb81c0bd3b8c61f6e0702e0edf1c7fb81c0b43b6c7e04e0702c4ed52283381c0ae3b3c9612e0702acec92886381c0a83b05168b2b87b81c0a64ae5168b2e88b81c0a44ac5168b3389b81c0a24a95168b388ab81c0a148bb81c0a028c381c09e28d381c09d28db81c09c28e381c09b28e381c09b28eb81c09a28eb81c09a28eb81c09b28e381c09b28e381c09c28db81c09d28d381c09f28cb81c0a228bb81c0a428b381c0a728a381c0a9289b81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b20_ok : Covered b20 := finish b20c0 (by decide)

def b21 : Box := ⟨176,184,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b21c0 : Segment b21 0 256 27197 :=
  Segment.checked (readColumns 256 0x87b81c0b6286381c0b7285381c0b9284381c0bb2a550e0ce0702f4e954281b81c0bf3a5d0602e070300e973f7f381c0c23a64f5f8e070310e9b3a7cb81c0c6451b929d387bb81c0c9491a129f357ab81c0cb4c98d29f3179ba5d2e0703353e5f5a84b9e2e874381c0d05296d6a12a77b81c0d2559612a12776381c0d5589592a12374b81c0d95b94d2a11f71b81c0de5f94529f1f6393ca9b1f66934a971f69930a93206c928a8f216f124a8b2371381c0483a1495cce07011ce7d2874b81c04739c4b5d8e070118ddee0701189e4e0701149e8e0701149eee0701149f2e0701189f6e0701189fae07011c9fee07011ca02e070120a06e070124a0ae070128a0ee070130a10e070134a14e07013ca18e070144a1ae070148a1ee070154a20e07015ca20e070168a22e070174a22e070180a22e07018ca22e070198a22e0701a8a22e0701b4a20e0701c4a20e0701d4a1ee0701e4a1ce0701f4a18e070204a16e070218a12e07022ca0ee07023ca0ae070254a04e070268a00e0702809fae0702989f4e0702b49eee0702d09e0ee773a5d2e0702f12732477381c0c639f469cce070354e81121a142c687041a23f068af61a2bc468aec1a2ba068ae51a2b8868ae01a2b81c0dc2a2381c0da2a2381c0d72a1b81c0d52a1b81c0d32a1381c0d12a0b81c0cf2a0381c0cd29fb81c0cb29f381c0c929eb81c0c829e381c0c629d381c0c529cb81c0c329bb81c0c229ab81c0c1299b81c0c0298b81c0bf297b81c0be296b81c0be295381c0bd294381c0bd292b81c0bc291b81c0bc290381c0bc28eb81c0bc28d381c0bc28c381c0bc28a381c0bc288b81c0bd287381c0bd285b81c0be283b81c0be282381c0bf280381c0c027e381c0d168b04df0e070349a4c3379b81c0d46a31cddae07035daece373b81c0dd2000000000000000000000000000000000000000000000000000076b81c0d927cb81c0d3281381c0cf284b81c0cc288b81c0c928bb81c0c728eb81c0c5291b81c0c2294b81c0c0297381c0bd29a381c0ba29cb81c0b729eb81c0b32a1381c0af2a3b81c0aa2a5b81c0a62a7b81c0a32a9b81c0a02abb81c09f2adb81c09e2af381c09d2b0b81c09d2b2381c09e2b3b81c09e2b5381c09f2b6b81c0a02b7b81c0a22b8b81c0a32b9b81c0a52bab81c0a72bbb81c0a92bc381c0ac2bd381c0ae2bdb81c0b12be381c0b42beb81c0b72bf381c0ba2bfb81c0bd2bfb81c0c02c0381c0c42c0381c0c72c0381c0cb2c0381c0ce2c0381c0d22c0381c0d62bfb81c0da2bfb806fce41bf3ac6faf41be3f06f50472b81c0d73bcc29d8e070330eef0f78b81c0c43bac4deae0702f8ee7177cb81c0b93b8c69f8e0702d4edd1c80381c0b13b647e08e0702b4ed345a2c860ee0702a92cd45a2c9214e07029d2c544a249e1ae0702952bf44a24aa20e0702892b52e89381c0a03aacd228e070278e9f3b8b381c09c38bb81c09b28c381c09928cb81c09828cb81c09728d381c09628d381c09528d381c09428cb81c09428c381c09428c381c09528bb81c09528ab81c09928a381c09d289381c0a1288b81c0a5287b81c0a9287381c0ac286381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b21_ok : Covered b21 := finish b21c0 (by decide)

def b22 : Box := ⟨184,192,352,384,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b22c0 : Segment b22 0 256 27337 :=
  Segment.checked (readColumns 256 0x89381c0b4287b81c0b5286b81c0b7285381c0b92a550a10e0702ece994083381c0bd3a64fe06e0702fce9b3f80b81c0c13a6cf5fce07030ce9d3b7e381c0c53a7ce5f2e07031d00784a84d9eee0703251c6c4a84cdeaef77ba9d4e07032d2c666a8cc1e6e974b81c0cd4e1896a32c78ba1d0e070341465e5a8ca5dce773b81c0d35496d6a52576381c0d6579612a32174b81c0d95b1552a31d5f14caa11d63144a9f1d6613ca9b1d69134a971e6b930a931e6e12ca8f2070128a892172381c0493a0c91d0e070120e7d2775b81c04839c4addce07011cde2e07011c9e6e07011c9ece07011c9f0e07011c9f4e07011c9f8e0701209fce070124a00e070128a04e07012ca06e070130a0ae070134a0ee070138a12e070140a14e070148a18e070150a1ae070158a1ce070160a1ee07016ca20e070178a20e070184a20e070190a20e07019ca20e0701aca20e0701b8a1ee0701c8a1ee0701d8a1ce0701e8a18e0701f8a16e07020ca14e07021ca10e070230a0ce070244a08e070258a04e07026c9fee0702849f8e07029c9f2e0702b89ece0702d89e4e0702f8a6b2576381c0c939dc69c6e070368e7d121a042c683031a13ec686f51a23c0688eb1a23a0688e41a2384688e070378a88e070370a86e070364a86e07035ca84e070354a84e070348a82e070340a80e070338a7ee070330a7ce070328a7ae070324a78e07031ca76e070314a72e070310a70e070308a6ce070304a68e070300a64e0702fca60e0702f8a5ce0702f4a58e0702f4a52e0702f0a4ee0702f0a48e0702eca44e0702eca3ee0702eca38e0702eca34e0702eca2ee0702eca28e0702eca20e0702f0a1ae0702f0a14e0702f4a0ce0702f4a06e0702f89fee0702fc9f6e0702fc9eee070345a2c1379381c0d269310dd8e070355aac9372b81c0de2000000000000000000000000000000000000000000000000000078381c0d727db81c0d2281b81c0ce285b81c0cb289381c0c928c381c0c628f381c0c4292381c0c2295381c0c0297b81c0bd29a381c0ba29cb81c0b729f381c0b42a1b81c0b02a3b81c0ac2a6381c0a82a8381c0a42aa381c0a12ac381c0a02adb81c09f2afb81c09e2b1381c09e2b2b81c09e2b4381c09f2b5b81c09f2b7381c0a02b8381c0a22b9381c0a32ba381c0a52bb381c0a72bc381c0a92bd381c0ab2bdb81c0ae2be381c0b12beb81c0b42bf381c0b72bfb81c0ba2c0381c0bd2c0381c0c02c0b81c0c32c0b81c0c72c0b81c0ca2c0b81c0ce2c0b81c0d22c0b81c0d62c0b81c0da2c0380700e41bfbb06fcf41bebf06f90473b81c0d43bd429dae070328ef10e78b81c0c33bbc49ece0702f4eeb157d381c0b83b9461fce0702d0ee145a2c6a02e0702c12dd44a246e0ae0702b12d744a247a12e0702a52d144a248218e0702992cb44a248e20e0702912c553a9d12892689381c0a15af4aa2ae07027ceb52f8bb81c09d3aa4d630e07026ce993d8d381c09a38db81c09828db81c09728e381c09628e381c09528e381c09328db81c09328db81c09328d381c09328cb81c09328c381c09328b381c09728ab81c09c289b81c0a0289381c0a4288381c0a8287381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b22_ok : Covered b22 := finish b22c0 (by decide)

def b23 : Box := ⟨176,192,384,416,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b23c0 : Segment b23 0 256 27313 :=
  Segment.checked (readColumns 256 0x2a32a8cb81c0b53a9cb624e0702dcea92e86b81c0ba3ab4ba12e0702f0eaf2d82b81c0be3ac4b204e070300eb32b7fb81c0c33acca9f8e070314eb3297d381c0c73acd0683297c381c0c94acca1eae07032ceb12779b81c0cd3ac499e2e070340eb12377381c0d23ac485d8e070369b4d44abc79d2e07035d26794abc69cce0703693e714abc55c4e070379506c4ab44562672aac456e642aa4417a622a9441865f2a8c41925d2a7c459c5b2a6c49a85a2a544db0582a4451ba572a2c59c0562a1461c8e070154e7f1b73b81c05539dc7dd4e070150e632876381c054376b81c054277b81c054278b81c055279b81c05527ab81c05627bb81c05727cb81c05827d381c05927e381c05a27f381c05b280381c05d281381c05f281b81c061282381c064282b81c067283381c06a283381c06d283b81c070283b81c073283b81c077283b81c07a283b81c07e283b81c082283381c085282b81c08a282381c08e281b81c092281381c096280381c09b27f381c0a027e381c0a527d381c0ab27c381c0b127ab81c0b8278b81c0bf276b81c0c8273381c0d629bc786771519f434681051a0bf4684f61a1bbc688e91a2b9468ae01a3381c0dd2a3381c0d92a3381c0d62a3381c0d32a3381c0d02a2b81c0ce2a2b81c0cb2a2381c0c92a1b81c0c62a1381c0c42a0b81c0c22a0381c0c029fb81c0be29f381c0bd29e381c0bb29db81c0b929cb81c0b829bb81c0b729ab81c0b6299b81c0b5298b81c0b4297381c0b3296381c0b3294b81c0b2293381c0b2292381c0b2290b81c0b228f381c0b128db81c0b128c381c0b228a381c0b2288b81c0b2287381c0b2285381c0b2283381c0b2281381c0b327f381c0b327d381c0ca652d0de8e07032d96b6377b81c0d76bb359ab9473b81c0dc6d2f0da6c31000000000000000000000000000000000000000000000000000077381c0d827bb81c0d427fb81c0d1283381c0ce286381c0cc289381c0ca28c381c0c928f381c0c7291b81c0c5294b81c0c3297381c0c0299b81c0be29c381c0bb29e381c0b72a0b81c0b42a2b81c0b02a5381c0ac2a7381c0a92a9381c0a72aab81c0a52acb81c0a32ae381c0a32b0381c0a22b1b81c0a22b3381c0a32b4381c0a42b5b81c0a52b6b81c0a62b7b81c0a72b8b81c0a92b9b81c0ab2bab81c0ad2bb381c0af2bc381c0b22bcb81c0b42bd381c0b72bdb81c0ba2be381c0bd2beb81c0c02beb81c0c32bf381c0c72bf381c0cb2bf381c0ce2bf381c0d32bf381c0d72bf381c0dc2bf3886faea1bebd06f8fc1bdc086f50773381c0d53bc429d8e07032ceef0d78381c0c43bad0a850f7ab81c0be4b9d0683107cb81c0b94b8d0683117f381c0b44b7d02811281b81c0b04b6cfe7f28944763b178bc4a12e0702b1ed748a44964b1c8e44e270281381c0a97b4492491389c0a04e0702956cd5daed56ab44a248e470180b81c0a27b1c8642e070280ec12090381c09d3ae4f67b1e8f381c09a4ac4ea751c8e381c0984aa46a34e070258e9d178bb81c0933a2cae571289381c091496b81c08f294b81c08c293b81c08a292381c088291381c085290381c08228f381c07f28db81c07b28cb81c07928b381c0ac561e0e28e0702ad5676388b81c0ab559d4e1ee0702a95473386b81c0a954a351a714) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b23_ok : Covered b23 := finish b23c0 (by decide)

def b24 : Box := ⟨176,192,416,448,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b24c0 : Segment b24 0 256 28787 :=
  Segment.checked (readColumns 256 0x2bd1f8fb81c0ac3b048240e0702bcec32090381c0b23b148642e0702d4ec72190c0200e0702dd2c92291446230180b81c0ba5b2cfe7f1984b81c0bd4b3502812d96c6a06e0702fd6cd1a7f381c0c23b3c65f6e070310ecf187bb81c0c73b3cfe7f177a381c0ca4b3cfa7d1679381c0cc4b3c55dee07033cecd1476381c0d23b3445d2e070354ecd0e73381c0d83b2c25c4e070378ecb041b23f93a7b2b1bf14c752b13ed5a712b0be9666d2b03e5726a2af3e57c672aebe986652adbe990632acbed9a612ac3f1a4602ab3f9ac5f2a9bfdb45e2a8c0db85d2a741dc05d2a5431c6e070170e8f1172b81c05c3a1c5dcee070174e7b1d74b81c05d39a4a1d8e070178ddce0701789e0e07017c9e4e0701809e8e0701849ece07018c9f0e0701909f4e07019c9f8e0701a89fae0701b09fce0701bc9fee0701c8a00e0701d8a02e0701e4a04e0701f0a04e070200a04e07020ca04e07021ca04e070228a04e070238a02e070248a02e070258a00e0702689fee07027c9fae07028c9f6e0702a09f2e0702b49eee0702cc9e8e0702e49e2e0703049d8e0703249cce07035882532419945866f0c19d40c678fb19ebd067eee1a03a0682e41a1380686e070370a86e070360a88e070354a88e070348a88e070338a88e07032ca88e070320a88e070318a88e07030ca86e070300a84e0702f8a82e0702eca80e0702e4a7ee0702dca7ce0702d8a78e0702d0a74e0702c8a70e0702c4a6ce0702c0a68e0702bca64e0702b8a60e0702b4a5ae0702b0a54e0702b0a50e0702aca4ae0702aca44e0702a8a3ee0702a8a38e0702a8a30e0702a4a2ae0702a4a22e0702a4a1ae0702a4a12e0702a4a0ae0702a4a02e0702a49f8e0703158aa937b381c0c562aa8de0e07034da6c6632b11d0e070369b4d46a32190af56bac85a6b516c2e45cae0702f49d2e0703009d6e0703109dae07031c9dce0703289dce0703349dce0703489d6e0703608000000000000000000000000000000000000000001dae0703609ece0703509f8e070344a06e07033ca12e070334a1ce07032ca28e070328a34e070324a3ee070320a48e07031ca54e070314a5ee070310a68e070308a70e070300a7ae0702f4a84e0702e8a8ce0702dca94e0702d0a9ce0702c4aa4e0702b8aace0702b0ab2e0702a8abae0702a4ac0e0702a0ac6e0702a0acce0702a4ad0e0702a4ad6e0702a8adae0702acadee0702b4ae2e0702bcae6e0702c0ae8e0702c8aece0702d0aeee0702dcaf2e0702e4af4e0702ecaf6e0702f8af8e070304afae070310afce07031cafce070328afee070338afee070348afee070358b00e07036cafee01bfba46fef31bf3ec6fd001bec15cce070354ef70876381c0cb3bd429e2e07030cef342a142dece0702f12ef41a0c2df6e0702dd2eb40a042e04e0702c92e94fa7caa55178bc160ae0702b5ae54da6ca653168b41208e0702a5ae14ca64a2510482381c0a55b7572b94aa549e4f0381b81c0a16b5c964ae070278ed32492381c09a3b348e46e07025cec72190b81c0943b048240e070244ebb1e8f381c08e3acc7238e07022ceab1a8d381c0883a846230e070214e97158ab81c0823a3381c07e29fb81c07c29c381c078299b81c075297381c072294b81c06f292b81c06d291381c06b28fb81c06928e381c06728cb81c0a351994e2ce07028944633) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b24_ok : Covered b24 := finish b24c0 (by decide)

def b25 : Box := ⟨176,184,384,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b25c0 : Segment b25 0 256 27629 :=
  Segment.checked (readColumns 256 0x2b73c9e4b2591d8eb81c0b45ae4a22ee0702d8ebd2a88b81c0b83afcaa1ae0702e8ec144a24da6d2984b81c0bc5b0ca60ce0702fcec32881b81c0c13b0c9e00e07030cec3267f381c0c53b0c99f6e07031cec3257c381c0ca3b0c91ece070359accc4b0c8de6e07035daece4b0c85e0e070361b0d04b0c79dae07034cec31a75b81c0d63b0455cee07036524794b0441c4e07037940704b042d526b2afc295e672af42568642aec2574622adc257e5f2ad425885d2ac429905b2ab42d9a5a2aa431a2582a9435aa572a843db0562a7441b8562a5c4dbc552a445dc4e070154e891b72381c0553a0481cee070154e732774b81c055376381c055277381c056278381c056279b81c05727ab81c05827c381c05a27d381c05b27e381c05c27fb81c05e280b81c061281381c064281b81c068282381c06b282b81c06e283381c072283381c075283b81c079283b81c07d283b81c081283b81c084283b81c088283381c08c283381c090282b81c094281b81c099281381c09d280381c0a227f381c0a727e381c0ac27cb81c0b227b381c0b8279381c0bf276b81c0c8273381c0d520964746671119bc1c672ff19e3e467af319fbb8680e91a0b94684e11a1b81c0de2a2381c0da2a2381c0d72a2b81c0d42a2b81c0d12a2b81c0ce2a2381c0cc2a1b81c0ca2a1381c0c82a0b81c0c62a0381c0c429fb81c0c229f381c0c029eb81c0be29db81c0bd29cb81c0bb29bb81c0ba29ab81c0b9299b81c0b8298b81c0b7297381c0b6296381c0b5294b81c0b5293b81c0b4292381c0b4290b81c0b328f381c0b328db81c0b328c381c0b328a381c0b3288b81c0b3286b81c0b4285381c0b4283381c0b4281381c0b527f381c0b627cb81c0cc662dcde8e0703359aba377381c0d86c33d9ebd473b81c0dc6c308d9ec716a32c5becf17034c5c0d810000000000000000000000000000000000000000000000076381c0d927ab81c0d327e381c0d0281b81c0cd284381c0cb287381c0c928a381c0c728d381c0c628fb81c0c4292381c0c3295381c0c2297b81c0c129a381c0c029cb81c0bf29f381c0bd2a1b81c0ba2a3b81c0b82a6381c0b52a8381c0b22aa381c0af2ac381c0ad2ae381c0ab2afb81c0a92b1381c0a92b3381c0a82b4b81c0a92b5b81c0aa2b7381c0ab2b8381c0ac2b9381c0ad2ba381c0af2bb381c0b12bc381c0b32bcb81c0b42bdb81c0b62be381c0b92beb81c0bb2bf381c0be2bfb81c0c02c0381c0c32c0b81c0c62c1381c0c92c1381c0cd2c1381c0d12c1381c0d52c1381c0d92c0b81c0dd2c0b88700e91c03c86fefb1bf409cae07035cef90976381c0cb3bdc35e2e070310ef3117ab81c0bd3bbc4df4e0702e0eeb44a2451fce0702cd2e744a245606e0702bd2e343a1c5a10e0702ad2df42a145a1ae0702a12d949a4c9a4d1d8ec52290381b81c0a57b4c92491389c0a04e0702896cf2391c0602e07027d2c92291381c09d3b0d0281309848240e0702696bb3d9ec7a3ce0702612b33a9d47238e0702592a7369b46632e0702512953794b81c092393b81c08f293381c08d292b81c08b292381c088291381c085290b81c082290381c07d28f381c07728db81c07428cb81c0a9549c8e2ee0702a1507038ab81c0a7539b4e26e0702994c6b388b81c0a5529a4e1ce07029148673) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b25_ok : Covered b25 := finish b25c0 (by decide)

def b26 : Box := ⟨184,192,384,448,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b26c0 : Segment b26 0 256 27771 :=
  Segment.checked (readColumns 256 0x2b31c8e381c0b03adcf2791d8eb81c0b34aeca230e0702d4ebd2989381c0b73afcaa1ae0702e4ec12984b81c0bc3b0ca20ce0702f8ec52781b81c0c03b149e00e070308ec5267f381c0c53b150e87257db81c0c74b150e87257c381c0c94b1491ece07032cec52279b81c0d76bb392c32078381c0d86c3412c31d76b81c0da6d34d2c31975381c0d63b0c51cee070375bad94b0c3938752b0c25486f2b0421566b2afc1d62682aec1d6c652ae41d78622adc1d82602acc218a5e2abc25945c2ab4299c5b2aa42da4592a9431ac582a7c39b2572a6c41b8572a544dbcdc6e361b0cf67af97c9b4d959e8f1772381c0563a1c71cce070158e7d2174381c05639b4a9d6e07015cddae07015c9e0e0701609e4e0701649eae0701689eee07016c9f4e0701709f8e0701789fce070180a00e07018ca02e070198a04e0701a4a08e0701b0a08e0701c0a0ae0701cca0ce0701dca0ce0701eca0ce0701f8a0ee070208a0ce070218a0ce070228a0ce070238a0ae070248a08e070258a06e070268a02e07027c9fee07028c9fae0702a09f6e0702b49f0e0702cc9eae0702e89e2e0703049d8e0703289c6e0703688025d13199c2066d0019cbe4676f319e3b867cea19fb94680e11a0b81c0de2a1381c0db2a1381c0d72a1b81c0d42a1b81c0d12a1b81c0ce2a1b81c0cc2a1381c0c92a0b81c0c72a0381c0c529fb81c0c329f381c0c129eb81c0bf29db81c0be29d381c0bc29c381c0bb29b381c0ba29a381c0b8299381c0b7298381c0b6296b81c0b5295b81c0b5294381c0b4293381c0b3291b81c0b3290381c0b328eb81c0b228d381c0b228bb81c0b2289b81c0b2288381c0b2286381c0b3284b81c0b3282b81c0b3280b81c0b427eb81c0b427c381c0cb65ad8de6e07033198b8376b81c0d76bb399cbb472b81c0dd6d2fcda8c216f3145c6e0703249cae0703349cce0703449cae07035880000000000000000000000000000000000000000000001dce07035c9eee070365b2d66b351a8d257eb81c0cf281b81c0cd284b81c0ca287b81c0c828a381c0c728d381c0c528fb81c0c4292b81c0c3295381c0c2297b81c0c129ab81c0c029d381c0bf29f381c0bd2a1b81c0bb2a4381c0b92a6381c0b62a8b81c0b42aab81c0b12acb81c0ae2ae381c0ac2b0381c0ab2b1b81c0aa2b3381c0a92b4b81c0aa2b6381c0ab2b7381c0ac2b8b81c0ad2b9b81c0ae2bab81c0af2bbb81c0b12bc381c0b32bd381c0b52bdb81c0b72beb81c0b92bf381c0bb2bfb81c0be2c0381c0c02c0b81c0c32c1381c0c62c1b81c0c92c1b81c0cd2c1b81c0d12c1b81c0d42c1b81c0d92c1381c0dd2c138c704ea1c0bcc700fb1bfc0dcee070350efd0876b81c0ca3be431e4e070308ef50f7b381c0bc3bcc45f6e0702dceef44a244600e0702c92eb43a1c4a0ae0702b92e742a14a6531d8ec5e2f148a44618e0702ae2e14ca64a251168b41208e07029dadd4aa549e4f158ac0e06e070291ad72592c0a04e0702852d3249240a04e0702792cd2391b81c09c3b1c8642e070264ec12090381c0973adcf2791d8eb81c0954abc6e36e07024cea1349a46230e07024528b2b95c4a24e07023925ae070230a54e070224a50e07021ca4ce070210a48e070200a46e0701eca40e0701d4a3ae0701cca36e0702a5527138cb81c0a8541bce2ce07029d4e6d38a381c0a6531ace24e0702954a693) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b26_ok : Covered b26 := finish b26c0 (by decide)

def b27 : Box := ⟨176,192,448,480,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b27c0 : Segment b27 0 256 27152 :=
  Segment.checked (readColumns 256 0xaf47e3ee0702a4ec12090381c0ab3b148642e0702b8ec92291381c0b13b348e46e0702cced12492381c0b63b4c92491389c0a04e0702e56d741a0c5e12e0702ed2d942a146604e0702f92db42a14b65b2291461fae070305adb177cb81c0c43b7455eae07031cedd1379381c0ca3b7449dce070334edf3f9fc41d8e0703412df0e74b81c0d43b7c2dcce070360edf0670378add011b73ec6daf61b6bc86d8ee1b5bac6d4e94e208ad2e7531e8acee6571d8acce65a1c8ac8e75d1bcac6e85f9b4ac2e9621acabeed629a4ab8f1631a4ab4f671b81c0dd639a12aefb72b81c0db6499d2a90073b81c0d96599d2a30574b81c0d76719d29b0b75b81c0d96cb55aad168b0984a45219e2931176b81c0d96cb45a2c26129148687a2461dee070345a2c261291486869ec81e2e0701a4de4e0701a89e8e0701b09eae0701b49eee0701c09f0e0701cc9f2e0701dc9f4e0701e89f6e0701f89f6e0702049f8e0702149fae0702249fae0702309fae0702409fae07024c9fae07025c9fae0702689f8e0702789f8e0702849f6e0702949f4e0702a49f2e0702b49f0e0702c49ece0702d49e8e0702e89e4e0703009dee0703189d6e0703349cae0703608000000024305194be465af1198ba8666e519ab8066ee070370a70e070364a72e070354a74e070348a76e070338a76e07032ca78e070320a78e070314a78e070308a76e0702fca76e0702f4a74e0702e8a74e0702e0a72e0702d8a6ee0702d0a6ce0702c8a68e0702c4a64e0702bca60e0702b8a5ce0702b4a56e0702b0a52e0702aca4ce0702a8a46e0702a4a40e0702a4a3ae0702a0a34e0702a0a2ee07029ca26e07029ca1ee070298a16e070298a0ee070294a06e0702949fae07030d86a537c381c0c361a98de2e070349a4c46229d1d0e070369b4d369b158aa956c2b05a6ae16e2c85cee0702d49d6e0702e09dee0702e89e2e0702f49e6e0702fc9eae0703089ece0703149ece0703209ece0703309eae0703409e6e0703549dee070370800000000000000000000000000000000000001d4e0703649e2e0703549ece07034c9f6e070344a00e07033ca0ae070338a14e070334a20e070330a2ce07032ca36e07032ca42e070328a4ce070328a58e070328a62e070324a6ce070320a76e070318a80e070314a8ae070308a92e070300a9ae0702f8aa2e0702ecaaae0702e4ab2e0702d8ab8e0702d0ac0e0702ccac6e0702ccacae0702ccacee0702ccad4e0702d0ad8e0702d4adce0702d8adee0702dcae2e0702e4ae6e0702ecae8e0702f4aece0702fcaeee070304af0e07030caf2e070318af4e070320af6e07032caf6e07033caf8e070348af8e070358afae070368afae070378afae51bebb86faf81bec006f9051bdc29cce070358ef50e75381c0cc3bcc45dee070314ef11379b81c0be3bb5168b147c381c0b94ba5168b167e381c0b44b9512891780b81c0af4b84660ee0702acedd43a1cba5d2391c661ae07029dad72592c4e270281381c0a35b4c92490281381c0a04b3512892391b81c09c4b1506832190b81c0994af47e3ee070258eb31c8e381c0933aa46a34e070240e99168b381c08d3a1c4622e070228e74e07021ca6ce070214a66e070208a60e0701fca5ce0701f0a58e0701e4a54e0701d8a50e0701cca4ae0701c4a46e0701b8a42e0701b0a3ce0701a4a38e07019ca34e07028944643) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b27_ok : Covered b27 := finish b27c0 (by decide)

def b28 : Box := ⟨176,192,480,512,81920,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b28c0 : Segment b28 0 256 27408 :=
  Segment.checked (readColumns 256 0x2cae070284acee07028cad32492381c0a63b5c964ae0702a4edb2693381c0ac3b7c9e4ee0702bcee12894381c0b23b94a6530482381c0b54b9ca6530482381c0b84ba4aa550582b81c0bb4bacaa55178bc3a1d0984c160ae0702f9eed41a0c9a4d198cc31f8e070309aed0b7b381c0c53bbd02810a78b81c0c94bbcfe7f0876b81c0cd4bbcfa7d0675381c0d14bbc11cce070358eef0171381c0de3bbbf46eef61bb3c06eae81bab8c6e8e01b9b81c0dd2b9381c0db2b8b81c0da2b7b81c0d92b7381c0d82b6381c0d84ea20ed6e0703614e803b4b81c0da561f4ecee07036d5c7a3b2b81c0dc581e4ec4e07036d62773b0381c0d9589d8ebb1e8f3fdfeef77b9dcee07035d62757ad4763afe7f3bddee773b81c0d5591d5eaf1b8dbf5faee77381c0d3599d5aa7198cbf1f8ee77381c0d15a1d5aa0fa793bddeed76ba5d2e07033d6a767a6409e6e07033570764a3c29e8e070359acd168b399ccb5e1dde83137b381c0d369b359ac6632b1587879cc79eee070351a8c763ab95c7b67c381c0c8642c1607f47cb81c0c964ac9648347d381c0ca652d1688847d381c08c27db81c09127db81c09527e381c09827e381c09b27e381c09e27e381c0a127e381c0a327e381c0a527e381c0a827db81c0aa27d381c0ad27d381c0b027c381c0b327bb81c0b627ab81c0ba27a381c0be278b81c0c2277b81c0c8275b81c0ce272b81c0d82000000000008fbe864cf11953a865ae5198380664e070370a68e070360a6ae070350a6ce070344a6ee070334a6ee070328a70e07031ca70e070310a70e070304a70e0702f8a6ee0702eca6ce0702e4a6ae0702d8a68e0702d0a66e0702c8a62e0702c0a60e0702b8a5ce0702b4a58e0702aca54e0702a4a50e0702a0a4ae07029ca44e070298a3ee070294a38e070290a32e07028ca2ae07028ca22e070288a1ae070284a12e070280a08e0702809fee070301809f37cb81c0c060280de4e070345a2c160a851d2e070365b2d168b0582a256c2905a8a6171381c0a9274b81c0ab277381c0ad279381c0af27ab81c0b127c381c0b327d381c0b527e381c0b827eb81c0ba27fb81c0bd27fb81c0bf280381c0c2280381c0c5280381c0c927fb81c0cd27f381c0d127db81c0d727bb81c0dd200000000000000000000000000000000074b91c8e070364ddce773b81c0d53793a5d2e070365b2d66b3495ece0703449f4e07033c9fce070338a04e070334a0ee070330a18e070330a24e07032ca30e07032ca3ce07032ca48e07032ca54e07032ca5ee070330a6ae070330a74e070330a7ee07032ca88e070328a90e070320a98e070318aa0e070310aa8e070308ab0e0702fcab6e0702f8abce0702f0ac2e0702f0ac6e0702ecacce0702ecad0e0702f0ad4e0702f4ad6e0702f8adae0702fcadee070300ae0e070308ae4e07030cae6e070314ae8e07031caeae070324aece070330aeee07033caf0e070344af2e070354af2e070360af4e070370af4e01bd39c6f4f01bd3e86f5011bd41c6f30b73381c0d73bc43dd4e070334ef11277b81c0c53bbc51e6e0702fceeb45a2c55eee0702e52e945a2c59f8e0702d12e745a2c5e04e0702bd2e344a246210e0702a92df2793c562b0381b81c0a55b7572b94aa549e4f0381b81c0a16b5c964ae070274ed32492381c0993b348e46e070258ec52190b81c0923af47e3ee07023ceb51d8eb81c08c3aac6a34e070224ea1188c381c0853a5b81c0822a3381c07f2a1381c07c29eb81c07929d381c07629bb81c07229ab81c06f299381c06c297b81c069296381c067295381c064293b81c062292381c05f291381c05d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b28_ok : Covered b28 := finish b28c0 (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨176,192,256,512,81920,98304⟩ := (cutB 384 (cutB 320 (cutB 288 (cutF 90112 (cutA 184 b0_ok (cutF 86016 b1_ok b2_ok)) (cutA 184 (cutF 94208 b3_ok b4_ok) (cutF 94208 b5_ok b6_ok))) (cutF 90112 (cutA 184 b7_ok b8_ok) (cutA 184 (cutF 94208 b9_ok b10_ok) (cutF 94208 b11_ok b12_ok)))) (cutF 90112 (cutB 352 (cutA 184 b13_ok b14_ok) (cutA 184 b15_ok b16_ok)) (cutB 352 (cutA 184 (cutF 94208 b17_ok b18_ok) (cutF 94208 b19_ok b20_ok)) (cutA 184 b21_ok b22_ok)))) (cutB 448 (cutF 90112 (cutB 416 b23_ok b24_ok) (cutA 184 b25_ok b26_ok)) (cutB 480 b27_ok b28_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
