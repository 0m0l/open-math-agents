import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
def b0 : Box := ⟨96,112,352,392,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 11243 :=
  Segment.checked (readColumns 128 0x6c3145b6c016eaf05bcb916f2d85bcb316eac45b8b016d2b85aeac169aac59aaa1622a4578a815b298560a61076b81c0da27c381c0d5280381c0d1283b81c0cc5b2ad56a0486b81c0cf67b1d8ec361af97cad56a954a9c889b81c0bc5e2a954a150a753a9868cb81c0bb5da58e3ce0702e97494391b81c0b95ca48e50e0702e57291396b81c0b95ca44e62e0702e1709039ab81c09129cb81c09129eb81c0922a0b81c0922a2b81c0932a4381c0942a5b81c0952a7381c0962a8b81c0972aa381c0992ab381c09a2ac381c09c2adb81c09e2aeb81c0a12af381c0a32b0381c0a62b0b81c0a92b1381c0ac2b1b81c0ae2b2381c0b12b2b81c0b42b3381c0b72b3381c0ba2b3b81c0bd2b3b81c0c12b3b81c0c42b3b81c0c72b3b81c0cb2b3b81c0ce2b3381c0d22b3381c0d62b2b81c0da2b23806c6e41b13ac6c2f31afbec6bd021adc246b31073381c0d73ab459d6e07033cea51c77381c0c93a7489e4e070310e93287a381c0c13a04c5eee0702f4df2e0702ec9f8e0702e09fae0702d89fee0702d0a02e0702cca04e0702c8a08e0702c4a0ae0702c0a0ce0702bca0ee0702bca0ee0702c0a0ee0702c0a0ee0702c4a0ee0702c8a0ee0702cca0ee0702d0a0ee0702d8a0ee07033198b7383b81c0cc662e0e0ce0703359ab9382b81c0ba282381c0bb281b81c0bd281381c0be280b81c0bf27fb81c0c127f381c0c227eb81c0c427e381c0c627db81c0c72a14adf2e070324e95227c381c0cb3a7c71ece070330ea7177ab81c0ce3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 14775 :=
  Segment.checked (readColumns 128 0x78b81c0cc571a8de0e0703356667377b81c0cf5c28d468e471915dce0703417861376b81c0d16017cdd8e07034d865c375b81c0d563968dd2e0703619458373b81c0db6695cda05516914c5b052171381c051273b81c050275b81c04f277381c04e278b81c04e27a381c04d27bb81c04d27d381c04d27e381c04d27fb81c04d281381c04e282381c04e283b81c04f285381c050286381c051287b81c052288b81c05328a381c05428b381c05528cb81c05728db81c05928f381c05a290381c05c291b81c05e293381c061293b81c064294b81c067295381c06a296381c06d297381c070298381c073299381c07729b381c07a29d381c07e29f43e1ee070204e831088381c0853a1c4622e070224e8b1289381c08d3a3c4e26e070248e933b9dcba5d148a381c0965a5cc261158ab81c09b4a6cc663168b42210fb7db81c0a06a7cb65b0b83381c0a54a84c261107fb81c0ab4a8c4df4e0702c4ea5137ab81c0b93a9c49e2e070300ea90f76381c0ca3aa431cae07035ceab071aac086a8fc1aa3d06a6ed1a9b9c6a4e21a8b81c0de2a8381c0db2a8381c0d82a7b81c0d52a7381c0d32a6b81c0d12a6381c0ce2a5381c0cc2a4b81c0cb2a4381c0c92a3381c0c72a2b81c0c62a2381c0c52a1381c0c32a0381c0c229fb81c0c129eb81c0c129db81c0c029cb81c0bf29b381c0bf29a381c0be298b81c0bf297381c0bf295b81c0bf294381c0bf292b81c0c0291381c0c128fb81c0c128db81c0c228c381c0c328ab81c0c5288b81c0c6287381c0c7285b81c0c9283b81c0ca281b81c0ce27fb81c0d227db81c0d627bb81c0d9279b81c0db277b81c0dc275381c0dc273b81c0dc271b81c0de20000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨96,104,352,392,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 12006 :=
  Segment.checked (readColumns 128 0x1a4c716bb005b2bc16d2e05b4b516d2cc5b4b016cab85aeac16a2ac5a0a91652a0586a615e29456ca4176381c0da27bb81c0d5280381c0d1283b81c0cc287381c0c654a9ce28e07030180b0582a1509f58d381c0be5f2b55aa45226d63ee0702f178aa55285429d4ea61a4ae0702ed7696395381c0ba5d250e5ce0702e97493399b81c0b95ca48e6ee0702e5729239db81c0b95ca48e7ee070248a86e07024ca8ee07024ca94e070250a9ce070254aa0e070258aa6e070260aace070264ab0e07026cab6e070274abae07027cabee070284ac2e07028cac6e070298ac8e0702a4acce0702acacee0702b8ad0e0702c4ad2e0702d0ad2e0702dcad4e0702e8ad6e0702f4ad6e070300ad6e07030cad6e07031cad6e070328ad6e070334ad4e070344ad4e070354ad2e070360ad2e070370ad0e11b33986caec1b23cc6c4fb1b04086bd0b72b81c0d83adc49d6e070338eb11977b81c0c73aa47de6e070308ea1267b381c0be3a54b5f2e0702e8df6e0702dc9fce0702d0a00e0702c8a04e0702c0a08e0702b8a0ae0702b4a0ee0702aca10e0702a8a12e0702a8a14e0702a4a14e0702a4a16e0702a4a16e0702a8a18e0702a8a18e0702aca18e0702b0a18e0702b4a18e0702bca18e0702c0a16e07032592b1385b81c0ca652cce14e0702d4a12e0702d8a10e0702e0a0ee0702e4a0ce0702e8a0ae0702f0a08e0702f8a873381381c0c03a5ca602e070308ea32280381c0c33aac71fee070314eb3177f381c0c73aec49fae070324ec10d7e381c0ca3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 15502 :=
  Segment.checked (readColumns 128 0x1e8e070315705d379b81c0c55e96cde6e07033d9ec763b0d86be5f2713858779381c0cf67b1d8ebe5f26d3656678b81c0cf67af57a9a4d1515e0e07033d9ebd5ea653252577381c0d76bb4da6d168b399cc562af178984c1425d8e0703559e4f374381c0da68934dc4e0699309b04a171381c049273b81c048275b81c047277381c047278b81c04627ab81c04627c381c04627d381c04627eb81c046280381c046281b81c046282b81c047284381c047285b81c048286b81c049288381c04a289381c04b28ab81c04c28bb81c04e28d381c04f28e381c05128f381c053290b81c055291b81c057293381c059293b81c05c294b81c05f295381c061296381c065296b81c068297b81c06b298b81c06e29a381c07229c381c07529e43a1ce0701e4e7d0f87b81c07d3a044220e070204e873c9e4da6d2a9544622e070215a8b389c4ae571289381c08a5a3cb65b1389b81c08e4a54be5f158ab81c0934a64c663168b43e1f08843edf6e070261e9d1884b81c09d3a846a06e07028cea31a7f381c0a93a9465f4e0702c0ea7167b381c0b73a9c4de4e0702fcea90f76b81c0c83aac29cce070358eab031aabf46aaf61aabbc6a8e91aa3946a6e11a9b81c0de2a9381c0db2a8b81c0d92a8b81c0d72a8381c0d42a7b81c0d22a7381c0d02a6381c0ce2a5b81c0cd2a5381c0cb2a4b81c0c92a3b81c0c82a3381c0c72a2381c0c62a1381c0c42a0b81c0c329fb81c0c329eb81c0c229db81c0c129c381c0c129b381c0c0299b81c0c0298381c0c0297381c0c0295b81c0c1294381c0c1292b81c0c2291381c0c228fb81c0c328db81c0c428c381c0c528ab81c0c6288b81c0c7287381c0c9285381c0cb283381c0cf281381c0d327f381c0d727d381c0d927b381c0d9278b81c0d9276b81c0d9274b81c0da272b81c0dd20000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨104,112,352,392,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 11844 :=
  Segment.checked (readColumns 128 0x693085a8bd16b2e45acb616b2cc5aab1169abc5a0ae1662b058aab15eaa856ea81077b81c0d927cb81c0d4280b81c0d0284b81c0cc287b81c0c628ab81c0c160ac964aa55289636e0702fd7eae572994c9d590381c0bd5eaad56a2512793c99693381c097295b81c095297b81c0ba5d24ce68e0702e5729239c381c0b95ca48e78e0702e572923a0381c0922a2381c0932a4381c0932a5b81c0942a7b81c0952a9381c0962aab81c0972abb81c0992ad381c09b2ae381c09c2af381c09e2b0b81c0a02b1381c0a32b2381c0a52b2b81c0a82b3b81c0ab2b4381c0ae2b4b81c0b02b5381c0b32b5b81c0b62b5b81c0b92b6381c0bc2b6381c0bf2b6b81c0c32b6b81c0c62b6b81c0c92b6381c0cd2b6381c0d02b6381c0d42b5b81c0d82b5381c0dc2b4b806d0e51b3bac6ccf31b23ec6c7021b042dcee070354ebd1276381c0cc3adc61e0e070318eaf1e7a381c0c13a9c91eee0702f4e9d2a7cb81c0b93a44c9f8e0702d8dfce0702cca02e0702c4a06e0702bca08e0702b4a0ce0702b0a0ee0702a8a12e0702a4a14e0702a0a16e0702a0a16e07029ca18e0702a0a18e0702a0a18e0702a4a18e0702a4a18e0702aca18e0702b0a18e0702b4a18e0702bca18e0702c0a16e07032592b2385381c0ca652d0e12e0702d8a10e0702dca0ee0702e4a0ce0702e8a08e0702f0a06e0702f8a04e0702fca8d3080b81c0c13a6c9dfee07030cea7217f381c0c53abc6dfae07031ceb5167db81c0c93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 15426 :=
  Segment.checked (readColumns 128 0x7ab81c0c657988de8e07031d665f379b81c0c95c289448b459755e4e070329785a378b81c0cc60160de0e07033988be5f2dd6ea954a351a56777b81c0d163950ddae0703519452375b81c0d766940dcee07036d9e8f479391a44d16c9305c4e07012c9cee0701289d4e0701249dce0701209e2e07011c9e8e07011c9eee07011c9f4e07011c9fae07011c9fee07011ca04e07011ca0ae070120a0ee070120a14e070124a18e070128a1ee07012ca22e070130a28e070134a2ce07013ca30e070140a36e070148a3ae070150a40e070154a44e070160a48e070168a4ce070174a4ee07017ca52e070188a54e070194a56e0701a4a5ae0701b0a5ee0701bca64e0701cca6ce0701d8a750d86b81c07a39e43a1ce0701f8e7f0f87b81c0823a0cea75349a4a2511088381c0866a1cda6d2a9544622e07022d68d2c9644e26e07023d2912e9745228e070251295309845a1ae07026529b1a83b81c09e3a7c6a04e070290ea11a7eb81c0aa3a8c61f2e0702c4ea5167ab81c0b83a9c49e2e070300ea90e76381c0ca3aa421c6e07036cea9021aa3ec6a8f41aa3b46a8e81a9b906a6e01a9381c0dd2a8b81c0db2a8b81c0d82a8381c0d62a7b81c0d32a7381c0d12a6b81c0cf2a6381c0cd2a5b81c0cc2a4b81c0ca2a4381c0c82a3b81c0c72a2b81c0c62a2381c0c42a1381c0c32a0381c0c229f381c0c129e381c0c129d381c0c029c381c0bf29ab81c0bf299b81c0bf298381c0bf296b81c0bf295381c0bf293b81c0c0292381c0c0290b81c0c128f381c0c128db81c0c228c381c0c328a381c0c4288b81c0c6286b81c0c7285381c0c8283381c0cc281381c0d027f381c0d527d381c0d827b381c0d9278b81c0d9276b81c0da274b81c0db272381c0dd2000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨96,112,392,432,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 11747 :=
  Segment.checked (readColumns 128 0x76381c0da27b381c0d627eb81c0d3282381c0cf285381c0cb288381c0c528ab81c0c4622a0e36e07030582a2390381c0bf5fa78e48e0702f97c9b394b81c0bd5ea64e5ce0702f17898399381c0bc5e25ce6ce07025ca74e07025ca7ce07025ca84e07025ca8ce07025ca92e070260a9ae070260aa0e070264aa6e070268aace07026cab2e070270ab6e070274abce07027cac0e070284ac4e07028cac6e070294acae0702a0acce0702a8acee0702b4ad0e0702c0ad2e0702ccad4e0702d8ad6e0702e4ad6e0702f0ad6e0702fcad8e07030cad8e070318ad8e070328ad8e070334ad8e070344ad6e070354ad6e070368ad4e01b53946d2ed1b43d86cefe1b2c106c90973381c0d63b1439d6e070334ebf1177b81c0c63aec51e6e070304eb7389c459ece0702f12b1389c461f4e0702e12ab379bc69fae0702d12a3369b47200e0702c529d42a14da6d1f81b81c0ae5a548a0ce0702ace8b2684381c0a839fcb614e070298e16e070290a1ae070288a1ce070280a1ce070278a1ce070274a1ae070270a1ae070268a18e070264a18e070260a16e07025ca14e070254a12e070248a10e070238a0ce070224a0ae0702d16888381b81c0b45a220e04e0702913c87380b81c0b04a21cdfee0702d9228637f381c0bb48214dfae0702f91e8437db81c0d168b051e8347d381c0c34720cdf2e0703151c8437bb81c0c747210dece0703251a8637a381c0cb279b81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 14270 :=
  Segment.checked (readColumns 128 0x1e2e07033c9e0e0703412087377381c0d24e9f0dd8e07034d4a76375381c0d5559c8dd2e07035d626e373b81c0d85b1acdcae0703697668372381c0dc6024d266546298c5946116917c5b25d16f9705c8e0701689cee0701649d2e0701609d8e07015c9dce07015c9e0e0701589e6e0701589eae0701589eee0701589f2e0701589f8e07015c9fce07015ca00e070160a06e070160a0ae070164a0ee070168a14e07016ca18e070174a1ce070178a22e070180a26e070184a2ae07018ca30e070198a32e0701a4a34e0701b0a36e0701bca38e0701c8a3ae0701d4a3ae0701e0a3ce0701eca3ee0701fca3ee070208a42e070218a612693472390884381c08959b482410b85b81c08d49d48e47188c4361ae07024567b2592c66330e87381c09559fc9e4f1b8dc562b0f87b81c09a6a1cde6f2b95c5216e07027968d2d96c560ce07028d2912f97c5a02e0702a1297177eb81c0ad3a6c5df2e0702ccea1157ab81c0b93a944de0e070304ea70f76381c0ca3aac2dcae07035cead071abc046aefb1abbc86aeea1abb8c6aee01ab381c0db2ab381c0d72aab81c0d42aa381c0d12aa381c0ce2a9b81c0cb2a9381c0c92a8b81c0c72a8381c0c42a7b81c0c22a6b81c0c02a6381c0be2a5b81c0bd2a4b81c0bb2a4381c0b92a3381c0b82a2b81c0b62a1b81c0b52a0b81c0b429fb81c0b329e381c0b229cb81c0b229bb81c0b129a381c0b1298b81c0b1297381c0b1295b81c0b1294381c0b1292b81c0b1290b81c0b228f381c0b228db81c0b328bb81c0b428a381c0b4288381c0b5286381c0b6284381c0cc662e0e08e0703399cbb380381c0d068300df6e070351a8c737bb81c0d4279381c0d8276381c0db273381c0dd20000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨96,104,392,432,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 12798 :=
  Segment.checked (readColumns 128 0x1d6e0703689ece0703549fce070348a0ae070338a16e07032ca22e070318a2ee0702fca3ae0702a8a44e07028ca4ee07027ca56e070270a60e070268a68e0702f1789839cb81c0bc5e25ce7ae07025ca82e07025ca8ae07025ca90e070260a98e070260a9ee070264aa4e070264aaae070268ab0e07026cab6e070270abce070278ac0e07027cac4e070284ac8e07028cacce070294ad0e0702a0ad2e0702acad4e0702b4ad6e0702c0ad8e0702ccadae0702d8adce0702e4adee0702f0adee0702fcae0e070308ae0e070314ae0e070324ae0e070330ae0e070340adee070350adee070360adce070370adce01b6b986d8ed1b5bd86d4fd1b4415cae07035cecd0c75b81c0cc3b2445e0e070314ec5157a381c0bf3afc65eee0702e8eb91c7db81c0b53acc81fce0702c4ead2380b81c0ae3a949a08e0702a8e9b3b9dca60ce07029d28f3a9d4ba12e070291216e070288a18e07027ca1ce070274a1ee07026ca1ee070264a20e07025ca20e070254a20e070250a20e070248a1ee070240a1ee070238a1ce07022ca1ce070220a1ae07020ca18e0701f8a16e0702b95c7c384b81c0ad569e8e10e0702b55a79383381c0ac561dce0ae0702ad5676382381c0ab511d4e04e0702cd3a74380b81c0b84d9cce00e0702ed367237f381c0cf67af9347247eb81c0c14d9c8df6e07030d3686431c51f4e07031538723a14c5f0e07031d38724a549dece07032538734) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 15277 :=
  Segment.checked (readColumns 128 0xa6c91eae07032d40704a5c91e4e0703354c6c4a5491e0e07033d56694a4491dce07034560654a3491d8e0703496a634a2c91d4e07035174604a1c8dd2e07035d7c5e4a048dcee070365868f4796d67d2372b81c0db639652772371381985739aca5a85626d9505c053172b81c052274381c051275381c050276b81c04f277b81c04f278b81c04e27a381c04e27b381c04e27c381c04e27db81c04e27eb81c04e27fb81c04f281381c04f282381c050283381c051284b81c052285b81c053286b81c055287b81c056289381c05828a381c05928b381c05b28c381c05d28d381c06028db81c06328e381c06628e381c06928eb81c06c28f381c06f28f381c07228f381c07628f381c07928eb81c07d28eb81c08128db81c085296ca630e070224e69248ab81c08d39d4ba5d2388b81c09149fcc6632386b81c0964a1c8e12e070268e8f2282b81c09f3a548202e070294e9b1e7eb81c0aa3a7c6df4e0702c0ea3187b381c0b73a9c51e4e0702fceab0f76b81c0c83ab425cce070358eaf031ac3f06b0f31ac3b06b0e61ac3886b0e070378ab0e07036caaee070360aaee070354aace070348aaae07033caaae070334aa8e070328aa6e070320aa4e070318aa2e070310aa0e070308a9ce070300a9ae0702f8a96e0702f4a94e0702eca90e0702e8a8ee0702e0a8ae0702dca86e0702d8a80e0702d4a7ce0702d0a76e0702d0a72e0702cca6ce0702cca66e0702cca60e0702c8a5ae0702c8a54e0702c8a4ee0702cca48e0702cca42e0702cca3ae0702d0a34e0702d4a2ce0702d8a24e0702dca1ce0702e0a14e0703399cbb383381c0cf67af8e04e070349a4c337eb81c0cd27cb81c0d4279b81c0d8277381c0da273b81c0dc20000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨104,112,392,432,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 12927 :=
  Segment.checked (readColumns 128 0x77381c0d927bb81c0d427fb81c0d1283381c0ce286b81c0ca289381c0c628c381c0c028eb81c0b0291b81c0a5293b81c0a0296381c09d298b81c09b29ab81c09929cb81c0bc5e260e7ce070260a84e070260a8ae070260a92e070260a9ae070260aa0e070264aa6e070268aace070268ab2e07026cab8e070274abee070278ac2e070280ac6e070284acae07028cacee070294ad2e0702a0ad4e0702a8ad6e0702b4adae0702c0adce0702c8adee0702d4adee0702e0ae0e0702ecae0e0702fcae2e070308ae2e070314ae2e070324ae2e070330ae2e070340ae2e07034cae0e07035cae0e070370adee01b73986dcee1b6bd86d6fe1b5415cee070354ed10c76381c0cb3b3441e2e07030cec9147ab81c0be3b0c5df0e0702e4ebf1a7e381c0b43ae475fee0702c0eb33c9e47e04e0702b52ab3b9dc860ae0702a52a33a9d49210e07029929b3a9d4a214e07028d28f2d86381c0a139f4de1ce070278e20e070270a22e070268a24e070260a24e070258a24e070250a24e070248a22e070240a22e070238a20e070230a20e070224a1ee070214a1ce070204a1ae0701f0a16e0702b55a7a385381c0ad569e4e10e0702b15877383b81c0ab559d8e0ae0702ad5675382381c0aa5523d1e73481381c0b1501c8e02e0702d93a71380381c0ba4e1c4dfce0702f9387037eb81c0c04e1c0df6e070309387037cb81c0c54e9c0df0e07031d3a703) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 15190 :=
  Segment.checked (readColumns 128 0xa7c89eee070329227d4a7489eae07032d34754a6c89e6e07033542704a6489e0e07033d4e6c4a5489dce07034558684a4c89d8e07034d64654a3c85d4e0703556c624a3481d2e472381c0d75d9816891f73b81c0d9601752851e72b81c0dc6296d2811e65964a79216995ca6d276d1589be54171b81c053273b81c052274b81c051276381c050277381c050278381c04f279b81c04f27ab81c04f27bb81c04f27cb81c04f27e381c05027f381c050280381c051281b81c051282b81c052283b81c053284b81c054286381c056287381c057288381c059289381c05a28a381c05c28b381c05e28c381c06128cb81c06428d381c06728d381c06a28db81c06d28db81c07028db81c07428db81c07728db81c07b28d381c07e28cb81c08228bb81c08628ab81c08a289381c08e287b81c09229d4aa16e07025ce812783b81c09c3a249208e070284e912280381c0a63a5c7df8e0702b0e9b1c7cb81c0b23a7c61eae0702e4ea31378b81c0c13a9c39d8e07032ceab0871b81c0db3ab4086acfa1abbc86aeeb1abb986aee11abb81c0dd2abb81c0da2ab381c0d72ab381c0d42aab81c0d12aa381c0cf2aa381c0cc2a9b81c0ca2a9381c0c82a8b81c0c52a8381c0c32a7b81c0c12a6b81c0bf2a6381c0be2a5b81c0bc2a4b81c0ba2a3b81c0b92a3381c0b82a2381c0b62a1381c0b52a0381c0b429eb81c0b329db81c0b329c381c0b229ab81c0b2299b81c0b1298381c0b1296b81c0b1295381c0b1293381c0b1291b81c0b2290381c0b228eb81c0b328cb81c0b328ab81c0b4289381c0b5287381c0b7285381c0cd66ae4e0ce0703399cbb380b81c0d068300dfae07034da6c637c381c0d3279b81c0d7276b81c0da272b81c0dd2000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨96,112,432,472,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13572 :=
  Segment.checked (readColumns 128 0x1d6e0703689e8e0703589f4e070350a02e070348a0ce07033ca18e070330a22e070324a2ce070314a36e0702fca40e0702dca4ae07031d8ead394b81c0c4622a0e5ce07030d86a5399381c0a329b381c0a129d381c0a029f381c09f2a1381c09f2a3381c09f2a4b81c09f2a6b81c09f2a8381c09f2a9b81c09f2ab381c0a02acb81c0a12adb81c0a32aeb81c0a52afb81c0a62b0b81c0a82b1b81c0aa2b2b81c0ac2b3381c0ae2b4381c0b02b4b81c0b32b5b81c0b52b6381c0b82b6b81c0ba2b7381c0bd2b7381c0c02b7b81c0c42b7b81c0c72b7b81c0cb2b7b81c0ce2b7b81c0d22b7b81c0d72b7b81c0dc2b7b846dcea1b73d06dafb1b64046d70673381c0d53b4c25d6e07032ced10b78381c0c43b34e2710b7ab81c0be4b24de6f0b7cb81c0b84b14da6d0b7fb81c0b34b0502812090442210c86422110080381c0af8af4fa7d1f8fc3e1eff7fb81c0ab6adc763afe7f381c0a74acc7238e070290eaf1b8db81c0a03aa46a34e070274ea3188c381c09a3a745e2ee07025ce952f97c562ae0702512891289381c09139e43a1ce07023ce54e070230a46e070228a40e07021ca3ce070210a38e070204a34e0701f8a30e0701eca2ce0701dca26e0701d0a22e0701c8a1ce0701c4a18e0701bca12e0701b8a0ee0701b4a0ae0701b0a04e0702994c6b380381c0a5529a8dfce0702954a6937e381c0a5529a4df2e07030984a4521a11eee07030984b359a91486857ab81c0c2599a0de6e07031d62683) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13966 :=
  Segment.checked (readColumns 128 0x2b10f7ab81c0cf3ac43de4e070344eaf0e77b81c0d33ab439dae070350eab0d75b81c0d63aa435d2e07035cea70c74381c0d93a9431cce07036d2c8c4a842dc8e0703714a804a7c255c7a2a74196e752a641d78722a4c21846f2a3c298e6c2a2435986a2a0441a26829e451ac6629bc65b66526f9905c4e07018c9c8e0701889cce0701889d0e0701849d6e0701849dae0701849dee0701849e2e0701849e8e0701889ece0701889f0e07018c9f4e0701909fae0701949fee070198a02e07019ca06e0701a0a0ae0701a8a0ee0701b4a10e0701c0a12e0701cca14e0701d8a16e0701e4a18e0701f0a18e0701fca1ae070208a1ae070214a18e070224a18e070230a16e070240a14e07024ca12e07025ca0ee070268a0ae070278a06e070288a00e07029c9fae0702aca79287d381c0b03a1489eee0702d4e8d1e7a381c0bb3a4c65e0e070308e991476381c0cb3a743dcae07035cea10a1a940c6a6fd1a9bd46a8ec1aa3946aae01aab81c0db2aab81c0d72aab81c0d42aab81c0d02aab81c0cd2aab81c0c92aab81c0c62aa381c0c32a9b81c0c12a9381c0be2a8b81c0bc2a8381c0ba2a7b81c0b82a7381c0b62a6381c0b42a5b81c0b22a4b81c0b02a4381c0ae2a3381c0ad2a2381c0ab2a1381c0aa29fb81c0a929eb81c0a829d381c0a829bb81c0a729a381c0a7298b81c0a6297381c0a6295b81c0a6294381c0a6292381c0a6290b81c0a628eb81c0a628d381c0a628b381c0a6289381c0a7287381c0c46229ce14e0703158aa9382b81c0c562aa8e00e07031d8ead37db81c0c8642c0dece070355aaca652d11dee07035da0bb373b81c0dd20000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨96,112,432,472,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13408 :=
  Segment.checked (readColumns 128 0x76381c0d927ab81c0d627e381c0d3281381c0d1284381c0cf287381c0cd289b81c0cb28c381c0c828eb81c0c4291381c0c0293b81c0bb296381c0b5298381c0af29ab81c0ab29cb81c0a829eb81c0a62a0b81c0a42a2b81c0a32a4b81c0a32a6381c0a22a8381c0a22a9b81c0a22ab381c0a32acb81c0a32ae381c0a52af381c0a62b0b81c0a82b1b81c0a92b2381c0ab2b3381c0ad2b4381c0af2b4b81c0b12b5b81c0b32b6381c0b62b6b81c0b82b7b81c0bb2b8381c0bd2b8b81c0c02b8b81c0c32b9381c0c72b9381c0ca2b9381c0ce2b9381c0d22b9381c0d62b9381c0da2b8b806e2e61b8bb86e0f71b7bfc6dd051b6c29cce070354ed70e76381c0cb3b4c45e0e07030cecf147ab81c0bd3b2cf67b157cb81c0b74b1cf279167eb81c0b24b0cee771680b81c0ae4af4ea751783381c0aa4ae4ea751885381c0a64acd2693399cc6620e0702896ad379bc9e4f1f8fc622ce07027daa7369b49e4f198cb81c09c5a84d269269346230e0702616993198c8e47168b381c0955a3cb65b2693482411389b81c09268fb81c09028eb81c08d28e381c08a28db81c08828db81c08528d381c08228cb81c07f28bb81c07b28b381c07828ab81c074289381c070288381c06e287381c06d286381c06b285381c06a283b81c068282b81c0a45219ce06e07028d4666380b81c0a351994dfee070289446437eb81c0a25118cdf6e07030582a1509891f0e0702e5666237b381c0c257988de8e0703195c613) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 14247 :=
  Segment.checked (readColumns 128 0xafc49ece070338ebf1279b81c0d03af445e0e070344ebd1077381c0d33aec3dd8e070354eb90e75381c0d73adc35d0e0703612c804ad431cce07036942784ad429c8e07037154724ac421646e2abc11726b2ab4117c682aa41586662a941990642a841d9a622a7425a4602a5c2dae5e2a4439b65d2a244dbe5c29fc65c4e07016ce6f2272381c05b373381c05b274381c05a275381c05a276381c05a277b81c05b278b81c05b279b81c05b27ab81c05c27bb81c05d27cb81c05e27e381c05f27f381c060280381c062281381c063281b81c065282b81c068283381c06b283b81c06e284381c071284b81c074285381c078285381c07b285381c07e285381c082285381c085284b81c089284b81c08c284381c090283b81c094282b81c098282381c09c281381c0a0280381c0a427eb81c0a927db81c0ae27c381c0b429ecb1eae0702e8e892378b81c0c13a4471d8e070328e971672b81c0d63a744069f091a840c6a2fb1a93cc6a6ec1a9b986a8e11aa381c0dd2aa381c0d92aab81c0d52aab81c0d22aab81c0ce2aa381c0cb2aa381c0c82a9b81c0c62a9381c0c32a8b81c0c12a8381c0be2a7b81c0bc2a7381c0ba2a6b81c0b82a5b81c0b62a5381c0b42a4381c0b32a3b81c0b12a2b81c0b02a1381c0af2a0381c0ae29eb81c0ad29db81c0ac29c381c0ab29ab81c0ab299381c0aa297b81c0aa296381c0aa294b81c0aa293381c0aa291381c0aa28fb81c0aa28db81c0aa28bb81c0aa289b81c0aa287b81c0c6632ace16e07031d8ead383381c0c8642bce02e07032592b237e381c0cb65ad8dece07033d9ebd378381c0d9274381c0dd20000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨96,112,472,512,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 14053 :=
  Segment.checked (readColumns 128 0x75381c0da278b81c0d727b381c0d427e381c0d3280b81c0d1283381c0d0285b81c0cf288381c0ce28ab81c0cb28d381c0c928f381c0c6291b81c0c2293b81c0be296381c0b9298381c0b429a381c0b029c381c0ad29e381c0ab2a0381c0aa2a2381c0a92a3b81c0a82a5b81c0a82a7381c0a72a8b81c0a82aa381c0a92abb81c0aa2acb81c0ab2ae381c0ad2af381c0ae2b0381c0b02b0b81c0b12b1b81c0b32b2b81c0b52b3381c0b72b4381c0b92b4b81c0bb2b5381c0bd2b5b81c0c02b6381c0c22b6b81c0c52b7381c0c82b7b81c0cb2b7b81c0cf2b8381c0d22b8381c0d62b8381c0db2b8b806e2e81b8bc86e0fa1b83fc6df0373381c0d53b7419d8e070328ed9399cc19e2e0703092d7389c415eee0702ed2d5369b40dfee0702d92d146a3492490281381c0b05b3512892391c0602e0702ad6cb43a1c8a450180b81c0a75b1c8642e070288ec32090381c09e3afc7e3ee070268ebb1e8f381c0973ad4763ae07024ceb11c8e381c0903aac6a34e070230ea2e070224a9ae070218a92e07020ca8ae070200a80e0701f4a76e0701e8a6ee0701dca66e0701d0a5ee0701c4a56e0701b8a4ee0701aca46e0701a4a3ee07019ca38e070194a32e070190a2ce070188a26e070184a20e070180a1ae07017ca14e070178a10e070174a0ae070170a04e0702793c5b380381c09e4f16cdfae0702753a5a3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 14286 :=
  Segment.checked (readColumns 128 0xb348e46e070318ecd2391c0602e0703212cd2391c0602e07032d2cd2391c0602e0703392cb229140602f87c3c1e0e070341acafb77381c0d33b23e9d4e070354ec949a4cba5cf973b81c0d85b1cb65af872381c0db4b14b258f72b0bd46c0ee1af3ac6baea1adba9408d2ad3ad56852ac3b5647f2ab3bd707c2a9bd176792a83e57a772a73f9c6e0703757e754a5411c8e0703717e734a3c29cce07036980724a1441d0e070361827149ec5dd2e070359867049b481d6e0703518c6f476381c0d26931188a8541bd5dce070349a4c46229d4e6e578381c06e278b81c06e279b81c06f27a381c06f27b381c07027c381c07127cb81c07227db81c07427e381c07727eb81c07a27f381c07d27fb81c080280381c083280b81c087280b81c08a281381c08d281381c090281381c093281381c095281381c098281381c09b280b81c09e280381c0a127fb81c0a527f381c0a827e381c0ac27d381c0b027c381c0b427b381c0b9279b81c0be278381c0c429ec81d6e070330e851772b81c0d73a3440691081a5408696fa1a63c869aeb1a739469ee01a8381c0db2a8381c0d72a8b81c0d42a8b81c0d02a8b81c0cd2a8b81c0c92a8b81c0c62a8b81c0c32a8b81c0c02a8b81c0bd2a8381c0ba2a7b81c0b72a7b81c0b52a7381c0b22a6b81c0af2a6381c0ad2a5381c0ab2a4b81c0a92a3b81c0a72a2b81c0a62a1b81c0a42a0381c0a329f381c0a229db81c0a129c381c0a029b381c09f299b81c09f298381c09e296381c09e294b81c09d293381c09d291381c09c28f381c09c28d381c09c28b381c09c289381c09c286b81c0be5f270e12e0702fd7e9d382381c0bf5fa78dfce07030180a037c381c0d168b0582a2479381c0d26930d86a5474b81c0dc69af97cb359aa159abc5e2a8998ac1682c05b8b3171b81c0b6273381c0ba274381c0bd274b81c0c0275381c0c3274b81c0c6274381c0cb273381c0d120000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨96,112,472,512,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 14047 :=
  Segment.checked (readColumns 128 0x75b81c0da279381c0d627c381c0d427eb81c0d2281b81c0d0284381c0cf286b81c0ce289381c0ce28bb81c0cc28e381c0ca290b81c0c8293381c0c5295381c0c2297b81c0bf299b81c0bb29c381c0b729e381c0b32a0381c0b02a2381c0ae2a3b81c0ad2a5b81c0ac2a7381c0ab2a9381c0ab2aab81c0ab2ac381c0ac2adb81c0ad2aeb81c0ae2afb81c0b02b0b81c0b12b1b81c0b32b2381c0b42b3381c0b62b4381c0b82b4b81c0ba2b5b81c0bc2b6381c0be2b6b81c0c02b7381c0c32b7b81c0c52b8381c0c82b8b81c0cb2b8b81c0ce2b9381c0d22b9381c0d62b9b81c0da2b9b81c0de2b9b906e6ec1b9bd86e4fd1b940c6e30773381c0d53b7c2dd8e070324edd0d78b81c0c13b6c39ece0702e8ed73c9e439f6e0702d12d33b9dc3602e0702bd2d146a3492491389c3a1d0a8540a04e0702aa2cd44a248e47128940602e070295ac943a1c8a450180b81c0a15b0c8240e070274ebf1f8fb81c0993aec7a3ce070254eb71d8eb81c0913ac47238e070238eab1a8d381c08a3a8c6230e07021ce99168b381c0843a344e26e070204e7ee0701f8a70e0701e8a64e0701dca5ce0701d0a56e0701c4a50e0701b8a4ce0701a8a44e07019ca3ee070194a38e07018ca32e070184a2ee070180a28e070178a22e070174a1ee07016ca18e070168a14e070164a0ee0702713858382b81c09c4e15ce04e07026d3656380381c09b4d954dfae07026d36553) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 14423 :=
  Segment.checked (readColumns 128 0x2d72592b81c0c63b649a4d0381b81c0c84b649a4d0381b81c0cb4b649a4d0381bc5e2e0703356d9359ac6632fe79b81c0d05b5bf9dae07034ced6fd75381c0d53b53f1cee070360ed532993e9c8e07036d2d2f91b43d86ceef1b33b13a852b2ba94e7e2b1ba95a792b13ad66752b03b172722af3b97a702ae3c980974b9b8eb4f7609b0aaefc71b81c0dd609ad2a90172b81c0db609a92a30773381c0d9611a529d0c74381c0d7619a12951275381c0d5629a128b1876381c0d36499d2811f77381c0d168b0984a45219da6b2b77b81c0d168b0984a45219d9e2e07019c9e6e0701a09eae0701a09ece0701a49f0e0701a89f4e0701ac9f6e0701b09fae0701b89fce0701c49fee0701d0a00e0701e0a02e0701eca04e0701f8a04e070208a06e070214a06e070220a06e070230a08e07023ca06e070248a06e070254a06e070260a04e07026ca02e07027ca00e0702889fee0702989fae0702a89f8e0702b89f2e0702c89eee0702dc9e8e0702f49e0e07030c9d8e07032ca772172b81c0d73a0c6068b0f1a3c24693021a53e8696f21a6bac69ce61a738469ee070374aa0e070364aa0e070354aa2e070348aa2e070338aa2e07032caa2e070320aa2e070314aa2e070308aa0e0702fcaa0e0702f0a9ee0702e4a9ce0702d8a9ae0702d0a98e0702c4a96e0702bca92e0702b4a90e0702aca8ce0702a8a86e0702a4a82e0702a0a7ee070298a78e070294a72e070290a6ee070290a68e07028ca62e070288a5ce070288a54e070284a4ee070284a46e070280a3ee070280a38e070280a2ee070280a26e070280a1ee07030582a1385381c0c160a88e0ae07030984a337fb81c0c361a94df2e070349a4c4622a11e4e07034da6c6632b11d2e0703719cbf5fae170b0562ad058ab71632f059ac116db105c0c61703205c4e0703309c0d010000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨96,112,352,512,65536,81920⟩ := (cutB 432 (cutB 392 (cutF 73728 b0_ok (cutA 104 b1_ok b2_ok)) (cutF 73728 b3_ok (cutA 104 b4_ok b5_ok))) (cutB 472 (cutF 73728 b6_ok b7_ok) (cutF 73728 b8_ok b9_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
