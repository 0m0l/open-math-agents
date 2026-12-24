import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
# Counting positive samples of the quintic discriminant

I split the parameter box along phase or coefficient coordinates. Within
each subbox, I enclosed the sines by linear interpolation on the phase
grid and computed an integer lower polynomial for each signed column.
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
def valid (B : Box) (i : ℕ) (w : Band) : Bool :=
  decide (w.lo+1 < w.hi ∧ w.hi ≤ 448 ∧ (w.hi ≤ 224 ∨ 224 ≤ w.lo)) &&
    (sextic B i (224 ≤ w.lo) (ticks w (224 ≤ w.lo))).positive (ticks w (224 ≤ w.lo))

theorem valid_good {B : Box} {i j : ℕ} {w : Band} (h : valid B i w = true)
    {α β f : ℝ} (hB : B.has α β f) (hj : j ∈ Finset.Ico w.lo w.hi) : good α β f i j := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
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
def b0 : Box := ⟨48,64,192,224,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13943 :=
  Segment.checked (readColumns 128 0x99b81c099299381c097298b81c095297b81c093297381c092296381c090295381c08f294381c08e292b81c08d291b81c08c290381c08b28eb81c08b28db81c08a28c381c08a28ab81c089289381c089287b81c089286381c089284b81c089283381c089281381c08a27fb81c08a27db81c08b27c381c08b27a381c08c278381c08c276381c08d274381c08e271381c08f26a24059a911662bd5e92273b81c0dd672c56294477b81c0d768258deae0703399cbc5e25d1f4e0703399cbc5e2611fce0702f57a9a381381c0be5f26ce0ae0702fd7e9d384381c0c06027ce16e07030582a2387381c0c261290e20e07031188a7389381c0c562aa4e28e0702b0a2ce0702bca2ee0702c8a32e0702d4a34e0702e0a36e0702eca38e0702f8a3ae070308a3ae070314a3ce070324a3ce070334a3ce070348a3ce07035ca3ae070370a34e218b3b0616fb10000000000000000058a8c5669d15a2605689515824c5c8e0703755892375381c0da55a44ddce070361568f379b81c0d5572793c8d47bb81c0d258a793c944a2295f6e07033d668837fb81c0cb5aa18e06e0703156e84383b81c0c964ac96483485b81c0b158a08e1ee0702c5628138a381c0b158a04e30e0702c5628138e381c082290381c083292381c083294381c084296b81c084298b81c08529ab81c08529cb81c08629eb81c0872a0b81c0872a2b81c0882a4381c0892a6381c08a2a7b81c08c2a8b81c08e2aa381c0902ab381c0912acb81c0932adb81c0952aeb81c0972afb81c0992b0b81c09b2b1b81c09e2b2b81c0a02b3b81c0a32b4b81c0a52b5381c0a82b6381c0ab2b6b81c0af2b7381c0b22b8381c0b62b8b81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13519 :=
  Segment.checked (readColumns 128 0x202e07013c9f8e0701389ece0701349dee0701349cae0703399cbc5e25d2e4d56f1345c04d175b81c04d279381c04e27bb81c04f27e381c050280381c050282381c052283b81c053285b81c054287381c055288b81c057289b81c05828b381c05a28c381c05c28d381c05e28e381c06028f381c06228fb81c064290b81c066291b81c068292381c06b292b81c06d293381c070294381c073294b81c076295381c079295381c07d295381c081294b81c085294b81c089294381c08e293381c092292b81c097291381c09b28f381c0a028a381c0a4285381c0a9281b81c0ad27f381c0b127d381c0b627bb81c0ba27a381c0be278b81c0c2277b81c0c6276b81c0c9276381c0cd275b81c0d0274b81c0d4273b81c0d7272381c0db2000000000000000000006cac05c0aa173b81c0a5276381c0a2278b81c0a027ab81c09e27d381c09e27f381c09d280b81c09e282b81c09e284381c09e285b81c09f287b81c0a0289381c0a128a381c0a228bb81c0a328d381c0a528eb81c0a728fb81c0a9291381c0ab292381c0ad293381c0af294381c0b2295381c0b529641a0ce0702e0e5d0783b81c0bc39842210e070300e630884381c0c4399c2612f47a381c0c949a42a14f57ab81c0cf49a42a14f57aba9d4e07035966ae819b3ac66ee119bb81c0d829bb81c0d229c381c0ce29c381c0c929c381c0c529c381c0c129c381c0be29c381c0ba29c381c0b729c381c0b329c381c0b029c381c0ad29bb81c0aa29bb81c0a729b381c0a429b381c0a129ab81c09e29a381c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨48,56,192,224,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14128 :=
  Segment.checked (readColumns 128 0x25ae070274a58e07026ca54e070264a52e07025ca4ee070258a4ae070254a46e070250a42e07024ca3ce070248a38e070244a34e070240a2ee070240a28e07023ca24e07023ca1ee07023ca18e07023ca12e07023ca0ce07023ca06e07023ca00e0702409fae0702409f4e0702449eee0702449e6e0702489e0e07024c9d8e0702509d0e0702549c8e0702589bc981692645949a173381c0dd62274ddee07036184a037b381c0d4632d168a247e381c0cc65b2592c763b0984b85c2b95ca4880381c0d26930d86a5482b81c0c361a98e12e07031188a7386381c0c4622a0e1ee0703158aa9389381c0c6632ace2ae07031d8ead38bb81c0c8642bce34e07032592b138e381c0ca652cce3ce0702d8a40e0702e0a42e0702eca46e0702f4a48e070300a4ae07030ca4ce070318a4ee070324a50e070334a50e070344a50e070354a50e070364a4ee070378a48e4190bac638f4188c0c400000000000166a315b27456e9915ba5856c9315aa405668e158a305c6e070379588b375b81c0d953230de0e070359448c37ab81c0d34fa30df4e0703453c8b37f381c0ce4f228e04e07032d4088383b81c0c8522552a86485b81c0c453a592c8d46a251284687b81c0bf54a0ce28e0702e5568138c381c0b05829148984c201638e0702c160984c201240e0702c160984c20124ae0702c56281394b81c082297381c083299381c08329b381c08429db81c08529fb81c0852a1b81c0862a3b81c0862a5b81c0872a7381c0882a9381c0892aab81c08a2ac381c08c2adb81c08d2aeb81c08f2b0381c0912b1381c0922b2b81c0942b3b81c0962b4b81c0982b5b81c09a2b6b81c09d2b7b81c09f2b8b81c0a22b9381c0a42ba381c0a72bab81c0aa2bb381c0ae2bc381c0b12bcb81c0b52bcb81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13940 :=
  Segment.checked (readColumns 128 0x81381c04627eb81c04527b381c045277b81c09349914dcce0703359aba5d24d264556f1145d4e0701149e2e0701149ece0701189f6e0701189fee07011ca06e070120a0ee070124a14e070128a1ae070130a20e070134a26e070138a2ae070140a30e070148a34e07014ca38e070154a3ae07015ca3ee070164a40e070170a44e070178a46e070180a48e07018ca4ae070198a4ce0701a0a4ce0701aca4ee0701b8a4ee0701c8a4ce0701d8a4ae0701e8a46e0701f8a40e070208a3ae07021ca30e07022ca26e070240a1ce070254a12e070268a0ae070278a04e07028c9fce0702a09f8e0702b09f2e0702c49eee0702d49ece0702e49e8e0702f49e6e0703049e2e0703149dee0703249dae0703349d6e0703409d0e0703509cae070364800000000000000000194af16b2985bca1172381c09d274b81c09b276b81c099279381c09727b381c09627d381c09627eb81c096280b81c096282381c097283b81c097285381c098286b81c099288381c09a289b81c09c28b381c09d28c381c09f28db81c0a128eb81c0a328fb81c0a6290b81c0a8291b81c0ab292b81c0ae293c0e06e0702c4e530482381c0b53954160ae0702e0e570582b81c0bd39641a0ce070304e5b06833cde6e07031d25d1a8d41e0ef379b81c0cd597c1e0ef379ba5d2e472381c0d56983b0660e6198b81c0da298b81c0d5299381c0d1299381c0cc299381c0c9299b81c0c5299b81c0c1299b81c0be299b81c0bb299b81c0b7299b81c0b4299381c0b1299381c0ae299381c0ac298b81c0a9298b81c0a6298381c0a4297b81c0a1297381c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨56,64,192,224,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14082 :=
  Segment.checked (readColumns 128 0x97381c09e296381c09c295b81c09a295381c098294381c096293381c095292b81c094291381c093290381c09228f381c09128e381c09028cb81c08f28bb81c08f28a381c08e288b81c08e287b81c08e286381c08e284b81c08e283381c08e281b81c08e280381c08e27eb81c08f27d381c08f27b381c090279b81c091277b81c092276381c092274381c093271b81c09526ea585a0971642605d0e070371889b378b81c0d7622c5629d47c381c0d263ad168a047eb81c0d168b2592c160ac562a954a85e04e070345a2c26128d20ce07030984a3385381c0c261290e1ce07030d86a5388b81c0c46229ce28e07031188a838bb81c0c562aa8e32e0703198cac38e381c0c763ab8e3ce07032592b1390381c0b3291381c0b6291b81c0b8292b81c0bb293b81c0bd294381c0c0294b81c0c3295381c0c6295b81c0ca295b81c0ce295b81c0d2295b81c0d6295381c0da29438064ce5191bb063af6188c1c400000000000015ea0158a6c56297158a505609115723c5cae0703714e8f376381c0d850a40de2e070359389137ab81c0d34ca48df4e0703452e9137f381c0ce4ca3ce04e07032d388c383381c0c850a552a89485b81c0c55221ce1ee0703014c85389b81c0ba5420ce2ee0702c562a653269348258e381c0b158a693482490381c0b158a693482492381c0b158a08e52e0702c96483396b81c084298b81c08529b381c08529d381c08629f381c0862a1381c0872a3381c0872a5381c0882a7381c0882a9381c0892aab81c08b2ac381c08d2ad381c08e2aeb81c0902b0381c0912b1381c0932b2b81c0952b3b81c0972b4b81c0992b5b81c09b2b6b81c09d2b7b81c0a02b8b81c0a22b9381c0a52ba381c0a82bab81c0ab2bb381c0ae2bbb81c0b22bc381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13856 :=
  Segment.checked (readColumns 128 0x83381c047280b81c04627e381c04527ab81c045277381c09349914dc6e070371b8d76bb359ab95ca4924447701145d6e0701149e4e0701149eee0701189f8e070118a00e07011ca08e070120a10e070124a16e070128a1ce07012ca22e070134a28e070138a2ce070140a30e070144a34e07014ca38e070154a3ce07015ca40e070164a42e07016ca46e070178a48e070180a4ae07018ca4ce070194a4ee0701a0a50e0701aca50e0701b8a52e0701c8a50e0701d8a4ee0701e8a4ae0701f8a46e070208a40e070218a36e07022ca2ce07023ca20e070250a16e070264a0ce070278a06e0702889fee07029c9f8e0702b09f4e0702c09eee0702d09ece0702e49e8e0702f49e4e0703049e2e0703149dee0703249dae0703309d6e0703409d0e0703549c8e07036c800000000000000000019aaf16c29c5c0a2172b81c09f275381c09c277b81c09a279b81c09927bb81c09927db81c09827f381c099281381c099282b81c09a284381c09a285b81c09b287381c09c288b81c09e28a381c09f28b381c0a128cb81c0a328db81c0a528f381c0a7290381c0aa291381c0ac292381c0af29340e06e0702c8e4f0381b81c0b6394c1208e0702e8e550582b81c0be395c160ae07030ce5906833cde6e07032125b198cc1a0cf379b81c0cf596c2e16e972b81c0d74973b065ee1198381c0d9298381c0d4298b81c0d0298b81c0cc298b81c0c8299381c0c4299381c0c1299381c0bd299381c0ba299381c0b7299381c0b4299381c0b1298b81c0ae298b81c0ab298381c0a8298381c0a5297b81c0a3297381c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨48,56,192,224,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 12734 :=
  Segment.checked (readColumns 128 0x24ae07028ca48e070284a44e07027ca42e070278a3ee070270a3ae07026ca36e070268a32e070264a2ee070264a28e070260a24e070260a1ee07025ca1ae07025ca14e07025ca10e07025ca0ae07025ca04e07025c9fee0702609f8e0702609f2e0702649ece0702689e6e0702689e0e0702709dae0702749d2e0702789cce0702809c4e0702849b8a3168a9458aa815e2b05cee0703709e2e0703609f0e0703549fce070348a06e070338a0ee07032ca16e07031ca1ee070310a26e070308a2ce070300a32e0702f8a38e0702f8a3ce0702f8a42e0702fca46e070300a4ae070304a4ee070308a52e07030ca54e070314a58e07031ca5ae070328a5ce070334a5ce070340a5ee070350a5ee070360a5ee070370a5ce0196394654ec1933cc642fd1000000000000054a785549a15525c5529415424854c901522385c6e0703793692376b81c0d8279381c0d427bb81c0d127e381c0cf280381c0cc282b81c0ca284b81c0c8286b81c0c5289381c0c228b381c0bf28d381c0bb28fb81c0b7291b81c0b2294381c0ad296381c0a6298b81c09d29b381c09529d381c09229fb81c0902a1b81c08f2a4381c08e2a6381c08d2a8381c08d2aa381c08d2ac381c08d2adb81c08f2af381c0902b0b81c0912b2381c0922b3381c0932b4b81c0952b5b81c0962b7381c0982b8381c09a2b9381c09c2ba381c09e2bb381c0a02bc381c0a22bcb81c0a52bdb81c0a82be381c0ab2bf381c0ae2bfb81c0b12c0381c0b52c0b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13692 :=
  Segment.checked (readColumns 128 0x81381c03e27eb81c03e27bb81c03d278381c08f478f4dcce070359accc662e1708f478f59ba3d174b81c03d278381c03e27b381c03e27db81c03f27fb81c040281b81c040283381c041285381c043286b81c044287b81c045289381c04728a381c04828b381c04a28c381c04c28d381c04e28db81c05028e381c05228eb81c05428f381c05728fb81c05928fb81c05c290381c05f290381c061290381c06428fb81c06828f381c06b28e381c06f28cb81c07328b381c078289b81c07c288381c081286b81c086285381c08b283b81c090282b81c095281b81c09a280381c09f27fb81c0a427eb81c0a927e381c0ad27d381c0b227cb81c0b627bb81c0ba27b381c0be27a381c0c2279381c0c5278381c0c9276b81c0cd275381c0d2273381c0d820000000000000000005cad4598a516aa7c5ba9b171381c098273b81c096275b81c094278381c093279b81c09227bb81c09227db81c09327f381c093280b81c094282381c095283b81c096285381c097286b81c099287b81c09a289381c09c28a381c09e28bb81c0a028cb81c0a328db81c0a528eb81c0a828f3fdfee0702ace410080381c0af390c0200e0702c8e450180b81c0b6391c0602e0702ece470180b81c0c039244e2702813c5e2e0703156491389c0a04f178b81c0cc592c2a14ef73381c0d44933c464eeb194381c0de294381c0d8294b81c0d4294b81c0d0294b81c0cc295381c0c9295381c0c5295381c0c2295381c0bf295381c0bc295381c0b9295381c0b6295381c0b3294b81c0b1294b81c0ae294381c0ac294381c0a9293b81c0a7293381c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨56,64,192,224,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 12745 :=
  Segment.checked (readColumns 128 0x92b81c0a4292381c0a2291b81c0a0291381c09e290381c09d28fb81c09b28eb81c09a28db81c09928c381c09828b381c09828a381c097289381c097287b81c096286381c096285381c096283b81c096282381c096281381c09627fb81c09627e381c09727cb81c09727b381c098279b81c099278381c09a276381c09b274b81c09c272b81c09e27027c5b6a1167a8c588a615daa85d2e07036c9e4e07035c9f2e0703509fee070340a08e070334a12e070324a1ae070318a22e070308a28e0702fca30e0702f0a36e0702f0a3ae0702eca40e0702f0a46e0702f0a4ae0702f4a4ee0702f8a52e070300a56e070304a58e07030ca5ce070314a5ee07031ca60e070328a62e070338a64e070344a64e070354a66e070364a64e070374a60e119739c658ed1943d4644ff1000000000000000502745429815025453c94173381c0dc277381c0d7279b81c0d427c381c0d127e381c0ce280381c0cc282b81c0ca284b81c0c7286b81c0c5288b81c0c228ab81c0bf28d381c0bb28f381c0b7291b81c0b3293b81c0ae296381c0a8298381c0a129ab81c09929d381c09529f381c0922a1b81c0902a3b81c08f2a5b81c08e2a8381c08e2aa381c08e2abb81c08e2adb81c08f2af381c0902b0b81c0922b1b81c0932b3381c0942b4b81c0952b5b81c0972b6b81c0982b8381c09a2b9381c09c2ba381c09e2bb381c0a02bc381c0a32bcb81c0a52bdb81c0a82be381c0ab2bf381c0ae2bfb81c0b22c0381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13631 :=
  Segment.checked (readColumns 128 0x20ce0700fca02e0700f89f8e0700f89ece0700f49dce0702e1708f478f51c6e07036db6d66b33198b85c23d1e3d7700f45d6e0700f49e2e0700f89eee0700f89f6e0700fca00e0700fca06e070100a0ee070104a14e070108a1ae070110a20e070114a24e07011ca2ae070120a2ee070128a32e070130a34e070138a38e070140a3ae070148a3ce070150a3ee070158a40e070164a42e070170a42e070178a42e070184a42e070190a42e07019ca40e0701aca3ae0701bca36e0701cca30e0701dca2ae0701f0a22e070204a1ce070214a16e070228a10e07023ca0ae070250a06e070264a02e0702789fee07028c9fae0702a09f8e0702b09f4e0702c49f2e0702d49eee0702e49eae0702f49e8e0703049e4e0703149dee0703249dae0703389d2e07034c9c8e0703688000000000000000000180b2167a985aea016f2705c8e0702689d0e0702609dae0702589e2e0702589eae0702549f0e0702589f8e0702589fee070258a04e07025ca0ae070260a10e070264a16e07026ca1ce070270a20e070278a26e070280a2ae070288a2ee070290a32e07029ca36e0702a8a3afe7f381c0ad38f3fdfee0702c0e410080381c0b4390c0200e0702e0e430080381c0bc39140602e070304e450180bc1e0e07031d247128940602f078381c0ce59242612ef72381c0d7492bc064ce7193b81c0dc293b81c0d7294381c0d3294381c0cf294381c0cb294b81c0c8294b81c0c4294b81c0c1294b81c0be294b81c0bb294b81c0b8294b81c0b5294b81c0b3294b81c0b0294381c0ad294381c0ab293b81c0a8293381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨48,56,192,224,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13919 :=
  Segment.checked (readColumns 128 0x242e070298a40e070290a3ce07028ca38e070284a36e070280a32e07027ca2ee070278a2ae070274a24e070270a20e07026ca1ce07026ca16e07026ca12e070268a0ce070268a06e070268a02e0702689fce07026c9f6e07026c9f0e07026c9eae0702709e4e0702749dee0702749d8e0702789d2e0702809cae0702849c0a216ea905aea61672a0588ab15d2c05d0e0703709e6e0703589f6e07034ca02e070340a0ce070334a16e07032ca20e070320a28e070318a2ee070314a36e07030ca3ce070308a42e070308a48e070308a4ce070308a52e07030ca56e070310a5ae070314a5ee070318a62e07031ca64e070324a68e07032ca6ae07033ca6ce070348a6ce070354a6ee070364a6ee070374a6ce119ab98666eb198bc465af7194bfc6410c100000572785649815a25456c9215ba3c56e8d15ba2856e8815b21856a85159a0c56282157a005cae0703755081378381c0d650a08deee070345348337eb81c0ce4a214e04e07032ca0ee07031ca16e070310a20e070304a28e0702f8a32e0702eca3ce0702e0a44e0702d0a4ee0702c12c84396381c0aa4d204e60e0702c160a452261308059ab81c0b058261308049d381c0b058261308049fb81c0b158a08e86e0702c964833a4381c0842a6381c0852a8381c0862aab81c0862acb81c0872ae381c0872b0381c0882b1b81c08a2b3381c08c2b4b81c08d2b6381c08f2b7381c0912b8b81c0922b9b81c0942bb381c0962bc381c0982bd381c09a2be381c09c2bf381c09e2c0381c0a12c0b81c0a42c1b81c0a62c2381c0aa2c2b81c0ad2c3381c0b12c4381c0b42c4381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 14190 :=
  Segment.checked (readColumns 128 0x81b81c03727eb81c03627bb81c036278381c08b458d8dcce070359accb65ad96c8b458d59ba36174b81c036278381c03627b381c03727db81c03727fb81c038281b81c039283381c03a285381c03b286b81c03c287b81c03e289381c03f28a381c04128b381c04228c381c04428d381c04628db81c04828eb81c04a28f381c04c28fb81c04f28fb81c051290381c054290381c056290b81c059290381c05c290381c05f28fb81c06328eb81c06728db81c06b28c381c06f28ab81c073289b81c078288b81c07c287381c081286381c086285381c08b284b81c090284381c095283381c09a282b81c09f281b81c0a4280b81c0a827fb81c0ad27eb81c0b127db81c0b527cb81c0ba27b381c0be27a3bddeea75381c0c3478bb1d8e874381c0c8476ba5d2e673381c0cd474391c8e070354c00000000000000000182a31662705a69816d2505be92172381c090274b81c08f276b81c08e278b81c08d27a381c08e27c381c08e27db81c08f27f381c08f281381c090282381c092283b81c093285381c094286b81c096287b81c098289381c09a28a381c09d28b381c09f28c381c0a228cbf1f8e070294e36fd7eb81c0a838e3f9fce0702b0e3afe7f381c0b038f3fdfee0702d0e3cff7fb81c0b838fc5e2f0f87bfdfee0702f563f0f87bfdfee07030d24100803c1e0e0703292450a853cdcce07034d246f31923b0648e0192b81c0da292b81c0d6293381c0d2293381c0ce293381c0cb293381c0c8293b81c0c4293b81c0c1293381c0be293381c0bc293381c0b9293381c0b6292b81c0b4292b81c0b1292381c0af292381c0ac291b81c0aa291381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨48,56,192,224,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13452 :=
  Segment.checked (readColumns 128 0x238e0702a4a36e0702a0a34e070298a30e070294a2ce070290a28e07028ca24e070288a20e070284a1ce070280a18e070280a12e07027ca0ee07027ca08e07027ca04e07027c9fee07027c9f8e07027c9f2e0702809eee0702809e8e0702849e2e0702849dce0702889d6e07028c9cee0702949c8e0702989c0a816e2a45aeac167abc584b410074b81c0db27a381c0d627e381c0d3281381c0d0284381c0ce286b81c0cc288b81c0ca28ab81c0c828cb81c0c728eb81c0c6290381c0c5291b81c0c5293381c0c5294b81c0c5295b81c0c6296b81c0c6298381c0c7299381c0c8299b81c0c929ab81c0cb29b381c0cd29c381c0d029cb81c0d329cb81c0d629d381c0da29d381c0dd29d388670e619bbac66af11993dc65cff193c2040001549e157260562941592485668f15a2345688b15a2245668715921456284157a0855a811552005cae0703754681378b81c0d54da0cdf0e070345248637f381c0cd281b81c0ca284381c0c6286b81c0c3288b81c0c028b381c0bd28db81c0ba28fb81c0b7292381c0b4294b81c0b1297381c0ae299381c0aa29bb81c0a529e381c0a02a0b81c09a2a2b81c0942a5381c0902a7b81c08e2a9b81c08d2abb81c08c2adb81c08b2afb81c08b2b1b81c08c2b3381c08d2b4b81c08e2b6381c0902b7b81c0912b9381c0922ba381c0942bbb81c0952bcb81c0972bdb81c0992beb81c09b2bfb81c09d2c0b81c09f2c1b81c0a12c2b81c0a42c3381c0a72c4381c0aa2c4b81c0ad2c5381c0b12c5b81c0b42c6381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 14094 :=
  Segment.checked (readColumns 128 0x206e0700cc9fae0700cc9eee0702251232378381c089448c8dcce070359accb65ad56a89448c99ba32174b81c032278381c03227ab81c03327d381c03327fb81c034281b81c035283381c036284b81c037286381c038287b81c03a288b81c03b28a381c03d28ab81c03f28bb81c04028cb81c04228d381c04428db81c04728e381c04928eb81c04b28eb81c04e28eb81c05028eb81c05328eb81c05628eb81c05928e381c05c28db81c05f28cb81c06328bb81c06728ab81c06c289b81c070288b81c075287b81c079287381c07e286381c083285b81c088285381c08d284b81c093283b81c098283381c09d282381c0a1281381c0a6280381c0ab27f381c0af27e381c0b327d381c0b827c3c9e4ec76381c0bc47abbddeea75381c0c14793a5d2e070318ddee773b81c0cc374391c8e070350c0000000000000000017aa41642705a09716b24c5b89117023c5cce0702349d4e0702309dce0702309e4e0702309eae0702309f2e0702349f8e0702389fee07023ca04e070240a0ae070244a0ee07024ca14e070254a18e07025ca1ee070264a22e07026ca26e070278a2ae070284a2cfb7db81c0a438c3f1f8e07029ce32fc7e381c0ab38cbf1f8e0702bce34fd7eb81c0b338cbf1f8e0702dce35128942e16fd7eb81c0bd58d42e16fd7eb81c0c348dbf5faee77381c0ca48ebe1cce07034ce3cf518fbb8640e3190381c0dd290b81c0d8290b81c0d4290b81c0d1291381c0cd291381c0ca291381c0c7291381c0c4291381c0c1291381c0be290b81c0bc290b81c0b9290b81c0b7290381c0b4290381c0b228fb81c0b028f381c0ad28eb81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨56,64,192,224,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13901 :=
  Segment.checked (readColumns 128 0x242e07029ca40e070294a3ee07028ca3ce070284a38e070280a34e07027ca30e070274a2ce070270a28e070270a24e07026ca20e070268a1ae070268a16e070264a10e070264a0ce070264a06e070264a00e0702649fce0702649f6e0702649f0e0702689eae0702689e4e07026c9dee0702709d8e0702749d0e0702789cae07027c9c0a016e2885aca4166a98586a815cab85d6e0703689eae0703589fae070348a06e07033ca10e070330a1ae070328a22e07031ca2ae070314a32e07030ca38e070304a40e070304a46e070300a4ce070300a50e070300a56e070304a5ae070308a5ee07030ca62e070310a66e070314a6ae07031ca6ce070324a6ee070330a70e07033ca72e070348a74e070358a74e070368a72e070378a70e219bb9c66aec199bc865ef91954046410e1000005527c55e98158a505669115a23c5688c15a2285668815921856284157a0c55882174381c0db52a08de2e0703553c8437c381c0d14b218dfae070334a04e070328a0ee07031ca16e070310a20e070304a28e0702f8a32e0702eca3ae0702e0a44e0702d0a4ee0702c12686395b81c0ab4c20ce60e070291368139ab81c0b158a65328149cb81c0b158a69348249f381c0b25920ce86e0702cd66853a3b81c0862a6381c0862a8381c0872aa381c0872ac381c0872ae381c0882b0381c0892b1b81c08b2b3381c08c2b4b81c08e2b5b81c0902b7381c0912b8b81c0932b9b81c0942bab81c0962bc381c0982bd381c09a2be381c09c2bf381c09f2bfb81c0a12c0b81c0a42c1381c0a72c2381c0aa2c2b81c0ad2c3381c0b12c3b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 14115 :=
  Segment.checked (readColumns 128 0x83b81c038281381c03727e381c03627b381c08b458d8ddee0702d96c8b458d91c6e07036db6d66b32d96b65b22d163576f8d45d6e0700d89e2e0700d89ece0700dc9f6e0700dca00e0700e0a06e0700e4a0ee0700e8a14e0700eca1ae0700f0a20e0700f4a26e0700fca2ae070100a2ee070108a32e070110a36e070118a38e070120a3ce070128a3ee070130a40e07013ca40e070144a42e070150a42e070158a44e070164a44e070170a44e07017ca42e07018ca3ce070198a38e0701a8a32e0701bca2ee0701cca28e0701dca22e0701f0a1ee070204a1ae070218a16e070228a12e07023ca0ee070250a0ce070264a08e070278a06e07028ca02e0702a09fee0702b09fae0702c49f6e0702d49f0e0702e89ece0702f89e6e07030c9e0ec763a1d0e0703211d8e673381c0ce37338dc6e07035cc000000000000000000188a41672785aa9916da585c094173381c092275381c091277381c091279381c09127b381c09127cb81c09127e381c09227fb81c093281381c094282b81c095284381c097285b81c098286b81c09a288381c09c289381c09e28a381c0a128b381c0a428c3f1f8e07029ce34fd7eb81c0aa38dbf5fae0702b4e38fe7f381c0b138e3f9fce0702d4e3afe7f381c0ba38ebf9fce0702fce3d0e873fdfee07031523eff7fbbddee070331242f372b81c0d63913c4646e9191b81c0de292381c0d9292381c0d5292b81c0d1292b81c0cd292b81c0ca292b81c0c7293381c0c4293381c0c0293381c0be292b81c0bb292b81c0b8292b81c0b5292381c0b3292381c0b0291b81c0ae291b81c0ab291381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨56,64,192,224,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13458 :=
  Segment.checked (readColumns 128 0x238e0702a8a36e0702a0a34e07029ca32e070294a2ee070290a2ce070288a28e070284a24e070280a20e070280a1ce07027ca16e070278a12e070278a0ce070278a08e070278a02e0702749fee0702789f8e0702789f2e0702789ece0702789e6e07027c9e0e0702809dae0702849d4e0702849cee07028c9c8e0702909c0a516da9c5acaa1672b0584b110076381c0da27b381c0d527eb81c0d2282381c0cf284b81c0cd287381c0cb289b81c0c928bb81c0c728db81c0c628f381c0c5291381c0c4292b81c0c3294381c0c3295b81c0c3296b81c0c4298381c0c4299381c0c529a381c0c629b381c0c729bb81c0c929cb81c0cb29d381c0cd29db81c0d029e381c0d429eb81c0d729eb81c0db29eb81c0de29e38c676e719cbb066ef2199be465f00194428400014a9f155a6055c941582445608f158a305628a1582205608715721455a83155a0855081174b81c0db5020cde4e0703512e8537cb81c0d027f381c0cd281b81c0c9284381c0c6286b81c0c3288b81c0c028b381c0bd28d381c0ba28fb81c0b7292381c0b4294381c0b1296b81c0ae299381c0aa29bb81c0a629db81c0a12a0381c09c2a2b81c0962a5381c0922a7381c08f2a9b81c08e2abb81c08d2adb81c08c2afb81c08c2b1b81c08c2b3381c08e2b4b81c08f2b6381c0902b7b81c0922b8b81c0932ba381c0942bb381c0962bcb81c0972bdb81c0992beb81c09b2bfb81c09d2c0b81c09f2c1b81c0a22c2381c0a42c3381c0a72c3b81c0aa2c4b81c0ae2c5381c0b12c5b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 14031 :=
  Segment.checked (readColumns 128 0x83b81c034281381c03327e381c03327b381c089448c8ddee0702d56a89448c91c6e070379bcdb6db59accb65ad56a89448ca1be32175381c032278b81c03227b381c03327db81c03327fb81c034281b81c035283b81c036285381c037286b81c038287b81c03a289381c03b28a381c03d28b381c03e28c381c04028cb81c04228db81c04428e381c04628eb81c04928f381c04b28f381c04e28f381c05028fb81c05328f381c05628f381c05928f381c05c28e381c05f28d381c06328c381c06728b381c06b28a381c070289381c074288381c079287381c07e286b81c083285b81c088285381c08d284b81c092283b81c097283381c09c282381c0a1281381c0a6280381c0aa27f381c0af27e381c0b327d3d9ecf379bb5dae0702e15eee0702f09eaef77ba9d4e0703051e4e974b81c0c737739dcee070334dcce07035c800000000000000000017ea51652745a49816c2545bc93171b81c091273b81c090276381c08f277b81c08f279b81c08f27bb81c09027d381c09027eb81c091280381c092281b81c094283381c095284381c097285b81c099286b81c09b287b81c09d288b81c0a0289b81c0a228abe9f4e070294e2cfb7db81c0a938bbedf6e0702b0e30fc7e381c0b038c3f1f8e0702d0e30fc7e381c0b938c3f1f8e0702f8e330a853f1f8ee77381c0c458d4160af076381c0cc48e3ddcae070354e3af318f3b063ce118fb81c0db28fb81c0d7290381c0d3290381c0d0290b81c0cc290b81c0c9290b81c0c6290b81c0c3290b81c0c0290b81c0bd290b81c0bb290381c0b8290381c0b628fb81c0b328fb81c0b128f381c0af28eb81c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨48,64,192,224,32768,81920⟩ := (cutF 57344 (cutF 45056 b0_ok (cutA 56 b1_ok b2_ok)) (cutF 69632 (cutA 56 b3_ok b4_ok) (cutA 56 (cutF 75776 b5_ok b6_ok) (cutF 75776 b7_ok b8_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
