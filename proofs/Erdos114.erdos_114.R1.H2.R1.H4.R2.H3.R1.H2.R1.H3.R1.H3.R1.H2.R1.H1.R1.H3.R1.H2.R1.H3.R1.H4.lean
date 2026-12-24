import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
def b0 : Box := ⟨144,152,352,392,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 12287 :=
  Segment.checked (readColumns 128 0x66af459eb8167ad459ab2165ac058eae160ab0574aa15aaa041dce0703649f0e0703509fee070344a0ce070334a1ae070320a26e0702fd76af57aa552a258c381c0be5f2b55aa45226d63ce0702f178aa55285429c4e25da46e0702e974a753a793c994ca5d2c94794381c0b95ca48e58e0702e17090398b81c0b85c23ce6ae0702e1708f39d381c0b85c23ce7ce07023ca84e07023ca8ce070240a92e070240a9ae070244aa0e070248aa6e07024caace070250ab2e070254ab8e070258abee070260ac2e070268ac6e070270acae070278acce070284ad0e07028cad2e070298ad6e0702a4ad8e0702b0adae0702b8adce0702c4adee0702d0adee0702e0ae0e0702ecae0e0702f8ae0e070304ae2e070314ae2e070320ae0e070330ae0e07033cae0e07034cadee07035cadee070370adce11b6ba06d8f11b5be86d30173381c0d63b3c19d6e070334ecb0a77b81c0c63b1c31e6e070304ec3379bc39eee0702f52bf379bc3df6e0702e52b9369b445fce0702d52b3369b44e04e0702c92ad369b45a0ae0702bd2a71983b81c0ad3a7c7214e0702ace972185b81c0a93a3c9a1ae07029ce812e87381c0a6387381c0a4287b81c0a3287b81c0a2287b81c0a1287b81c0a1287381c0a1287381c0a1286b81c0a1286381c0a2286381c0a3285b81c0a4285381c0a6284381c0aa283b81c0af283381c0b2282b81c0b5282381c0b8281b81c0ba281381c0bc280381c0bd27fb81c0bf27f381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 15103 :=
  Segment.checked (readColumns 128 0x1fae07030c9f8e0703149f4e0703189f0e0703209ece0703251c8637a381c0cb4d9ecde4e0703314475378381c0ce541c4ddee0703415a6d377381c0d2591a8dd8e0703516e67375b81c0d65da412064474b81c0d85f984dcee07036d885f3651745a65b16d1685c058172381c057274381c056275b81c055277381c054278b81c05327a381c05327b381c05327cb81c05227e381c05227f381c052280b81c053282381c053283381c054284b81c054285b81c055287381c056288381c057289b81c05828b381c05a28c381c05b28db81c05d28f381c05f290b81c061291b81c063292b81c066293381c069294381c06c295381c06f296381c072297b81c075299381c07829ab81c07c29c43218e0701fce770d86b81c08339ec3a1ce07021ce7f0f87b81c08b3a044220e07023ce85359aca6531188b81c0935a24ae571289381c0984a34b2591389b81c09c4a44ba5d148a3e9f4e0702856952b95c3208e07029d299117f381c0ac3a6c45f2e0702cce9f107a381c0ba3a8435e0e070304ea30975b81c0cb3a940dc6e07036cea6fd1a9bd86a4ed1a93986a4e11a8b81c0de2a8b81c0da2a8381c0d72a8381c0d42a7b81c0d22a7381c0cf2a7381c0cd2a6b81c0ca2a6381c0c82a5b81c0c62a4b81c0c42a4381c0c22a3b81c0c02a2b81c0bf2a2381c0bd2a1381c0bc2a0b81c0bb29fb81c0b929eb81c0b829db81c0b729cb81c0b629bb81c0b629a381c0b5299381c0b5297b81c0b4296b81c0b4295381c0b4293b81c0b4292381c0b5290b81c0b528f381c0b528db81c0b628c381c0b728a381c0b7288b81c0b8287381c0b9285381c0bb283b81c0bc281b81c0bd27fb81c0d0682fcdf8e070345a2c237c381c0d369b14de6e070359accb377b81c0d7275381c0dc272381c0de200000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨152,160,352,392,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 12300 :=
  Segment.checked (readColumns 128 0x622fc588ba160ae0400001e0e0703609f2e07034ca02e070340a0ee070330a1ce070320a26e070304a32e0702fd7eaf57a9d4ea351a79a3ce0702f57a99391b81c0bb5da58e50e0702e97493396b81c091299381c0b85c240e6ce0702e1708f39d381c0b85c23ce7ee07023ca86e070240a8ce070240a94e070244a9ce070244aa2e070248aa8e07024caaee070250ab4e070254abae070258ac0e070260ac4e070268ac8e070270acce070278ad0e070280ad2e07028cad6e070298ad8e0702a0adae0702acadce0702b8adee0702c4ae0e0702d0ae0e0702dcae2e0702e8ae2e0702f8ae4e070304ae4e070310ae4e070320ae4e070330ae4e07033cae2e07034cae2e07035cae0e070370adee11b73a46daf21b63e86d70173b81c0d33b4c15d8e07032cecf0878381c0c53b2cde6f0a7a381c0c04b1cde6f0b7c381c0bb4b0cda6d0c7eb81c0b84af4da6d0e80b81c0b44adc3e0ae0702c4eb347a3cd66b2391c6a35158ac4612e0702ba2ad1486381c0ac3a94d2692592c7a3d1787381c0aa6a7cd66b2894486431b88381c0a86a5cd66b2a954964b2088b81c0a66a349e22e070290e7b3089381c0a3389381c0a2289381c0a1288b81c0a0288b81c09f288381c09f288381c09f287b81c09f287381c09f286b81c09f286381c0a0285381c0a2284b81c0a8284381c0ad283381c0b1282b81c0b4282381c0b7281381c0b9280b81c0bb280381c0bd27fb81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 14962 :=
  Segment.checked (readColumns 128 0x1fee0703089fce0703109f8e0703149f4e0703189f0e0703209ece0703249e8e07032d2084379381c0cd4e1e8de0e0703394675377b9dcee070341528d469c15dae0703495c6d376381c0d4599a4dd4e0703597066374b81c0d95e990dcce070371866136517c5a45d16c96c5be5a171b81c059273b81c057275381c056276b81c056278381c055279b81c05427ab81c05427c381c05427db81c05427eb81c054280381c054281381c054282b81c055283b81c055285381c056286b81c057287b81c058289381c05928a381c05b28bb81c05c28d381c05e28e381c06028fb81c062290b81c064291b81c067292b81c06a293381c06d294381c070295381c073296b81c076298381c07929a42a14e0701f4e6f0b85b81c08039cc3218e070210e770d86b81c08839ec3a1ce070230e7f399ccce672793c3e1ee070241a81349a4a2511088381c0945a14a6531188b81c0994a2cae571289381c09e4a3cb65b1389c1a0cf97cb81c0a36a4cb2590f81381c0a84a5449f8e0702b8e99127c381c0b43a7441e6e0702ece9f0d77b81c0c33a8421d4e070338ea3021a93f06a4f41a93b06a2e51a8b806a2e070374aa0e070364aa0e070358a9ee07034ca9ce070344a9ce070338a9ae070330a98e070324a96e07031ca94e070314a92e07030ca90e070304a8ce070300a8ae0702f8a86e0702f0a84e0702eca80e0702e8a7ee0702e0a7ae0702dca76e0702d8a72e0702d4a6ce0702d0a68e0702d0a62e0702cca5ee0702cca58e0702cca52e0702cca4ce0702cca46e0702cca40e0702cca3ae0702d0a34e0702d0a2ee0702d4a28e0702d8a22e0702dca1ae0702e0a14e0702e4a0ce0702e8a06e0702ec9fee0702f49f6e070341a0bf37bb81c0d168b08de6e070351a8c7377381c0d86c33cdd2e0703709c4e010000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨144,152,352,392,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 11969 :=
  Segment.checked (readColumns 128 0x77381c0d827cb81c0d4280b81c0d0284381c0cd287381c0c928a381c0c528d381c0c0290381c0b3292b81c0c160a88e54e0702fd7e9d397b81c09929a381c09729c381c09529eb81c0942a0b81c0942a2b81c0942a4b81c0942a6381c0942a8381c0952a9b81c0952abb81c0962ad381c0972aeb81c0982afb81c0992b1381c09b2b2381c09c2b3381c09f2b4381c0a12b5381c0a32b5b81c0a62b6b81c0a92b7381c0ab2b7b81c0ae2b8381c0b12b8b81c0b42b9381c0b72b9b81c0ba2b9b81c0bd2ba381c0c12ba381c0c42ba381c0c72ba381c0cb2ba381c0ce2b9b81c0d22b9b81c0d62b9381c0da2b93806e2e41b83b06def41b73f06d90473381c0d53b5429d8e070330ed10f78381c0c53b3449e8e070300ec7167bb81c0bb3b0c61f6e0702dcebd3c9e46dfce0702d12b73c9e47602e0702c52af3b9dc8208e0702b92a73b9dc920ce0702b129f45a2cee772884381c0a95a4cba14e0702a0e813786381c0a6386b81c0a4287381c0a3287b81c0a2287b81c0a1288381c0a0288381c09f288381c09f288381c09f287b81c0a0287b81c0a0287381c0a1287381c0a2286b81c0a4286381c0a8285381c0ac284b81c0af284381c0b2283b81c0b5283381c0b7282b81c0b9281b81c0ba281381c0bc280b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 14719 :=
  Segment.checked (readColumns 128 0x200e0703049fce0703089f8e0703109f4e0703149f0e07031d247837b381c0c94d1c8de8e07032d426d379381c0cc531a4de0e0703395688441951dee0703416089449891dae07034d6860376381c0d55c974dd4e0703617a5b373b81c0db61164d92561689545b05316f9485c6e0701449cee0701409d4e07013c9dae0701389e0e0701349e6e0701349ece0701349f0e0701349f6e0701349fae0701349fee070134a04e070138a08e070138a0ee07013ca12e070140a16e070144a1ce070148a20e07014ca24e070154a28e070158a2ee070160a32e070168a36e070170a3ae07017ca3ce070188a3ee070194a40e0701a0a40e0701aca42e0701b8a44e0701c4a44e0701d4a44e0701e0a46e0701f0a4ce070200a5b198cc1a0ce07021125f1b8dc1e0ee0702212631c8e46633178bc4a250884381c08c79aca6531e89381c09049ccb65b2286b81c09549f48e10e070268e832282381c09f3a248200e070294e8f1e7e381c0ab3a4c6df2e0702c4e97187ab81c0b83a6c4de0e070300e9d0e75b81c0ca3a7c21c6e07036cea1021a83ec6a0f31a83b46a0e71a7b8c69ee01a7b81c0dc2a7381c0d92a7381c0d72a6b81c0d42a6381c0d22a5b81c0cf2a5381c0cd2a4b81c0cb2a4381c0c92a3b81c0c72a3381c0c62a2b81c0c42a1b81c0c22a1381c0c12a0381c0c029fb81c0be29eb81c0bd29db81c0bc29cb81c0bb29bb81c0ba29ab81c0ba299381c0b9298381c0b9296b81c0b9295381c0b9293b81c0b9292b81c0b9291381c0b928fb81c0b928e381c0ba28cb81c0ba28ab81c0bb289381c0bc287b81c0bd285b81c0be284381c0bf282381c0c0280381c0d168b08dfae07034da6c537c381c0d56ab24de8e070365b2d1377b81c0d9275381c0dc272381c0de200000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨152,160,352,392,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 12122 :=
  Segment.checked (readColumns 128 0x78b81c0d727d381c0d3281381c0cf284b81c0cc287b81c0c928ab81c0c528db81c0c0290b81c0b9293381c0a6295b81c0bf5fa78e60e0702f57a9a39a381c09829cb81c09629eb81c0952a1381c0942a3381c0942a4b81c0942a6b81c0952a8b81c0952aa381c0962ac381c0962adb81c0972af381c0982b0381c0992b1b81c09b2b2b81c09c2b3b81c09e2b4b81c0a12b5b81c0a32b6b81c0a62b7381c0a82b7b81c0ab2b8b81c0ae2b9381c0b12b9381c0b42b9b81c0b72ba381c0ba2ba381c0bd2bab81c0c02bab81c0c32bab81c0c72bab81c0ca2bab81c0ce2bab81c0d22ba381c0d62ba381c0da2b9b806e4e41b93b06e0f51b7bf46dd0474381c0d33b6429dae070328ed50e78b81c0c43b4445eae0702fcecb147c381c0ba3b1cf279167e381c0b64b04f279187fb81c0b34aecee771a81b81c0b04ad4ee771c82b81c0ad4abcee772084381c0ab4a9c8e14e0702a0e9d2886381c0a63a4cba1ce070294e7f3987b81c0a3388381c0a2288b81c0a0288b81c09f289381c09e289381c09e288b81c09d288b81c09d288381c09d288381c09e287b81c09f287b81c0a0286b81c0a1286381c0a6285b81c0aa284b81c0ae284381c0b1283b81c0b4283381c0b6282381c0b8281b81c0ba281381c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 14452 :=
  Segment.checked (readColumns 128 0x204e070300a00e0703049fce07030c9f8e0703109f4e0703189f0e07031c9ece070325287737a381c0cb4d9c4de4e0703354487439b11e0e07033d4e68377b81c0d156194ddae07034d6262375b81c0d55b17cdd2e070361765d373381c0db60968d925816895c5ae5516e9505c4e0701489cce0701449d2e0701409d8e0701409dee07013c9e4e0701389eae0701389eee0701389f4e0701389f8e0701389fce070138a02e07013ca06e07013ca0ae070140a10e070144a14e070148a18e07014ca1ee070154a22e070158a26e070160a2ae070164a30e07016ca34e070174a36e070180a38e07018ca3ae070198a3ce0701a4a3ce0701b0a3ee0701bca3ee0701c8a3ee0701d8a3ee0701e4a3ee0701f4a3ce070204a3ae070214a32e070224a28e070234a1ee070248a6b2985b81c09639dc9a0ee07026ce7f2481b81c0a03a1485fee070298e8b1f7db81c0ac3a446df0e0702c8e95177a381c0ba3a5c4ddee070308e9b0e75381c0cd3a742069f011a7be869ef21a7bac69ee61a738869ce01a7381c0dc2a6b81c0d92a6b81c0d62a6381c0d32a5b81c0d12a5b81c0cf2a5381c0cc2a4b81c0ca2a4381c0c82a3b81c0c72a2b81c0c52a2381c0c32a1b81c0c12a0b81c0c02a0381c0bf29f381c0bd29e381c0bc29db81c0bb29cb81c0ba29b381c0b929a381c0b9298b81c0b8297b81c0b8296381c0b8295381c0b7293b81c0b7292381c0b8290b81c0b828f381c0b828db81c0b828c381c0b928ab81c0ba289381c0ba287381c0bb285b81c0bc283b81c0bd282381c0be280381c0c027e381c0d168b08df0e07034da6c637a381c0d66b32cddee0703609d2e0703709c4e010000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨144,160,392,432,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13045 :=
  Segment.checked (readColumns 128 0x77381c0d827b381c0d527eb81c0d2281b81c0d0284b81c0cd287b81c0cb28a381c0c728d381c0c328fb81c0be292381c0b8294381c0c6632b0e5ae07030d86a5399381c0c160a84e6ce07027ca74e070274a7ce070270a84e070270a8ce07026ca94e07026ca9ce07026caa2e07026caa8e07026cab0e070270ab6e070274abae070278ac0e07027cac4e070284ac8e07028cacce070294ad0e07029cad4e0702a4ad6e0702acadae0702b4adce0702c0adee0702c8ae0e0702d4ae2e0702e0ae4e0702ecae4e0702fcae6e070308ae6e070314ae6e070324ae6e070334ae6e070344ae6e070354ae6e070368ae6e01b93a46e2f31b8be86e1001b740dcee070350edb0676381c0cb3b5ce2710678381c0c44b4ce271077ab81c0be4b44de6f077db81c0ba4b34da6d1e8f44a250c8641a06e0702d5ec943a1c8a451188c0602e0702c5ac32090442210080381c0ae5afc7e3eff7fb81c0aa4aec7a3ce07029ceb51d8eb81c0a43abc6e36e070288ea91a8d381c09f3a8c6230e070274e9b168b381c09a3a445228e070260e851188b81c09639cc3218e070250e52e070248a44e070240a3ee070234a38e07022ca34e070220a30e070214a2ae070204a24e0701f8a20e0701f4a1ae0701f0a16e0702b95c7b384381c0ad569e4e0ce0702b15878382381c0ac561dce04e0702b15877380381c0b3509d8dfce0702e93e753) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13509 :=
  Segment.checked (readColumns 128 0x2992381381c0c43a648dfce070318e99237db81c0c83a6489f2e070328e99227bb81c0cc3a5c89eae070338e952279b81c0cf3a4489e2e070344e8d2377b81c0d23a2c91dae070350e872375b81c0d63a148dd2e070360e812173b81c0d94c21927f1f72381c0dc529f527d1c579dca771c5c1c8a6f205f1bca5d27621b09946a1681a05ac6616d9905c063171b81c061273381c060274b81c060275b81c05f276b81c05f277b81c05f278b81c05e279b81c05f27ab81c05f27bb81c05f27d381c06027e381c06127f381c061280381c062281381c064282381c065283b81c066284b81c068285b81c06b286381c06d286b81c070287381c073287381c076287b81c079287b81c07c287b81c080287b81c083287b81c086287381c08a286b81c08d286381c091285381c095284381c099282b81c09d281b81c0a1280381c0a627eb81c0ab29bc9df2e0702c0e7b227b381c0b63a0c75e6e0702f0e8b1977b81c0c33a3c51d4e070330e950e71b81c0dc3a5c2469b031a6bf069cf31a73ac69ee41a7b8069ee07036ca9ee07035ca9ee07034ca9ee070340a9ee070334a9ce070328a9ce07031ca9ae070314a98e070308a96e070300a94e0702f8a92e0702f0a90e0702e8a8ce0702e0a8ae0702d8a88e0702d0a84e0702cca80e0702c4a7ee0702c0a78e0702bca74e0702b8a70e0702b4a6ae0702b0a66e0702b0a60e0702aca5ae0702aca54e0702aca4ee0702aca48e0702aca42e0702aca3ce0702aca34e0702aca2ee0702aca28e0702b0a20e0702b0a18e0702b0a12e0702b4a0ae0702b4a02e07032190af37e381c0c8642c0deee07032994b3379381c0cb65ad8ddae07035daecd66ae91cae070379a6c1300000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨144,160,392,432,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 12904 :=
  Segment.checked (readColumns 128 0x1dee0703609eee0703509fce070344a0ae07033ca16e070334a22e07032ca2ce070324a38e070318a42e07030ca4ce0702fca56e0702e8a60e0702d4a68e0702c0a72e0702aca7ae070298a84e070290a8ce070288a94e070280a9ae070280aa2e07027caaae07027cab0e07027cab6e07027cabce070280ac2e070284ac6e070288acce070290ad0e070294ad4e07029cad6e0702a4adae0702acadee0702b4ae0e0702c0ae4e0702c8ae6e0702d4ae8e0702dcaeae0702ecaeae0702f8aece070304aece070314aece070320aeee070330aeee070340aeee070350aece070360aece070374aece41babb46e8f61b9bf46e5031b8c21cee07034cedf0b76381c0ca3b7439e2e07030ced93d9ec3deae0702f92d53d9ec41f2e0702e52d13c9e445fce0702d12cb3b9dc4a04e0702c12c74fa7cee771384381c0ad5b04e6732693472391387381c0a96af47e3f0f87bfdfee0702996b71d8ebf9fce07028d2b11c8e381c0a13aacde6f289446a34e0702796a3349a46230e0702712993198c5a2ce07026528b2a92381c097390b81c095290381c09228f381c09028e381c08e28db81c08c28d381c08a28c381c08728bb81c08428ab81c07f289381c07b288381c07a287381c0ad569e4e18e0702b15877385381c0ab559d8e10e0702a95474383381c0aa551cce08e0702b13c72381381c0b44d9c4e00e0702e5326f3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13680 :=
  Segment.checked (readColumns 128 0xa8c9e06e070308ea52780381c0c43a9c99fae070318ea7257db81c0c83a9c95f0e070328ea5247b381c0cc3a9491e8e070338ea32479381c0cf3a84e6732378381c0d14a7c8ddce07034ce9d2275b81c0d53a6c81d2e07035d24814a6479cee0703653e774a646dcae07036d50714a5c5d626d2a545972692a3c5d7e672a2c618a642a1469946229fc71a06029d481ac5e299c99b65d26f9705c6e0701689cce0701689d0e0701649d4e0701609d8e0701609dce0701609e0e0701609e4e0701649e8e0701649ece0701649f0e0701689f4e07016c9f8e0701709fce070174a00e070178a04e070180a08e070184a0ce07018ca0ee070198a10e0701a4a12e0701b0a14e0701bca16e0701c8a16e0701d4a16e0701e0a16e0701f0a16e0701fca16e07020ca14e070218a12e070228a10e070238a0ee070248a0ae070258a06e070268a02e07027c9fee0702909f8e0702a49f4e0702b89eee0702d09e8e0702eca7b2578381c0c23a1475d6e07032ce8b1671b81c0db3a3c3c693091a5408696fa1a5bc8698eb1a6b9469ae01a6b81c0dc2a6b81c0d92a7381c0d52a6b81c0d22a6b81c0cf2a6381c0cd2a6381c0ca2a5b81c0c82a5381c0c52a4b81c0c32a4381c0c12a3b81c0bf2a3381c0bd2a2b81c0bb2a1b81c0b92a1381c0b82a0381c0b629f381c0b529e381c0b329d381c0b329c381c0b229ab81c0b1299b81c0b0298381c0b0296b81c0b0295b81c0af294381c0af292b81c0af291381c0af28fb81c0af28db81c0af28c381c0b028a381c0b0288b81c0b0286b81c0b1285381c0b1283381c0b1280b81c0c964ac8dfae07032994b437c381c0cc662dcde6e0703399cbb376b81c0d86c359acd46a341a0c0672b81c0de200000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨144,160,432,472,65536,73728⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13603 :=
  Segment.checked (readColumns 128 0x74b81c0d620000000000000000000000000000000000000000076381c0d9279b81c0d527cb81c0d327fb81c0d1282381c0cf284b81c0ce287b81c0cd28a381c0cb28cb81c0c928f381c0c6291381c0c3293b81c0bf296381c0bb298381c0b629ab81c0b229cb81c0ad29eb81c0aa2a0b81c0a72a2b81c0a62a4b81c0a42a6b81c0a42a8381c0a32aa381c0a32abb81c0a32ad381c0a42aeb81c0a52afb81c0a72b0b81c0a82b1b81c0aa2b2b81c0ab2b3b81c0ad2b4381c0af2b5381c0b12b6381c0b32b6b81c0b52b7381c0b72b8381c0ba2b8b81c0bd2b9381c0bf2b9b81c0c22b9b81c0c52ba381c0c92bab81c0cc2bab81c0d02bb381c0d42bb381c0d92bb381c0de2bab9c6eaf11ba3e46e8fe1b9c05cee07034cee53a9d409d8e0703252e1399cc09e4e0703092df379bc01f2e0702f12dd4aa549e4f0381b81c0b65b652693269340e06e0702c96d52592c0a04e0702b52d357abd1a8d249240a04e0702a5acf2391b81c0a53b2c8a44e070284ec72190b81c09e3b048240e070268ebd1f8fb81c0973adc763ae070250eb11c8e381c0913aab81c08e2a8b81c08b2a7381c0882a5381c0852a2b81c0822a0381c08029db81c07d29bb81c07a299381c076296b81c073293b81c070291b81c06f28fb81c06d28db81c06c28c381c06a28ab81c069289381c068287b81c067286381c0a351998e12e07028d46653) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 14386 :=
  Segment.checked (readColumns 128 0xae47a3ce0702e4ebb1e8f381c0bc3aec7a3ce0702fcebd1f8fbfdfee0703092bd1f8fbfdfee0703112bd329941e02e07031d2bd349a47e3f0a7cb81c0c95af42deae070330ebd0a78b81c0ce3aec29dce070344eb90976381c0d33ae4ca650874b81c0d64adc1dcee070360eb50672381c0db3acc086b0fe1abbe86acf91aa3e5408c2a93e556832a83e9667e2a73f1727a2a63f57e772a4bfd88742a3c0992722a24159c702a0429a06e29dc41a46d29ac61c6e070375aa6c472381c0dd6eb6db6d96cb49a4c361a994c6b873381c06b274381c06a275381c06a275b81c06b276b81c06b277b81c06b278b81c06c279b81c06d27ab81c06e27bb81c06f27cb81c07127db81c07327eb81c07627f381c07927fb81c07c280381c07f280b81c082281381c085281381c088281b81c08b281b81c08e281b81c091281381c095281381c098280b81c09b280381c09f27fb81c0a227eb81c0a627e381c0aa27d381c0af27bb81c0b327ab81c0b9279381c0be277b81c0c529c47dd4e070334e7d1671b81c0dc3a0c3c689071a2c0068cf81a3bc0690e91a4b8c694e070378a96e070368a96e07035ca96e07034ca98e07033ca98e070330a98e070324a98e070318a98e07030ca96e070300a96e0702f4a94e0702e8a94e0702dca92e0702d4a90e0702c8a8ee0702c0a8ae0702b8a88e0702b4a84e0702aca80e0702a4a7ce0702a0a78e07029ca74e070298a6ee070294a6ae070290a64e07028ca5ee07028ca58e070288a52e070288a4ce070284a46e070284a40e070284a38e070280a32e070280a2ae070280a22e070280a1ae070280a12e070280a0ae070284a00e07030582a237db81c0c26128cdeae07030984a4377b81c0d26931188a7473381c0dd6d30984b65b2c160a966a30180ac2692bc5b6b2172b81c0b6274381c0b9275b81c0bc276381c0c0276b81c0c3277381c0c6277381c0ca276381c0cf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨144,160,432,472,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13600 :=
  Segment.checked (readColumns 128 0x76b81c0d827ab81c0d527db81c0d2280b81c0d0283381c0ce286381c0cd288b81c0cc28b381c0cb28db81c0c9290381c0c8292b81c0c5295381c0c3297b81c0c029a381c0bc29c381c0b929e381c0b52a0b81c0b12a2b81c0ae2a4b81c0ab2a6b81c0a92a8381c0a82aa381c0a72abb81c0a72ad381c0a62aeb81c0a72b0381c0a82b1381c0a92b2b81c0ab2b3b81c0ac2b4b81c0ae2b5381c0b02b6381c0b22b7381c0b32b7b81c0b62b8b81c0b82b9381c0ba2b9b81c0bd2ba381c0bf2bab81c0c22bb381c0c52bbb81c0c82bbb81c0cb2bc381c0cf2bc381c0d32bcb81c0d72bcb81c0dc2bc3886f0ea1bc3d06eefc1bb4046eb0573b81c0d33ba421dae070324ee73e9f425e4e0703052e33d9ec25eee0702ed2e13c9e425fae0702d92dd4aa549e4f158ac32190381b81c0b17b652693269340e06e0702b16d52592c0a04e0702a12d1249240a04e0702912cd2391b81c0a03b248a44e070274ec52190b81c0993afc7e3ee070258eb91e8f381c0933acc7238e070240eab1a8d381c08d3a8c6230e070224e9b168b381c0863a445228e07020ce84e070204a76e0701f8a6ae0701eca60e0701dca58e0701d0a50e0701c4a46e0701b8a40e0701b0a3ae0701a8a32e0701a0a2ee07019ca28e070194a22e070190a1ee0702854262386381c0a150984e12e07028140603) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 14556 :=
  Segment.checked (readColumns 128 0xb0c8240e0702e4ec52190b81c0bc3b1c86430080381c0bf4b1c86430080381c0c14b248a451188c26130180b81c0c46b24e6730e7f381c0c64b243df2e070324ec90f7ab81c0cb3b2439e4e070338ec70d77b81c0d03b1c31d8e07034cec50b75381c0d53b1429cee070360ec30772b81c0db3b0c106c0fe1afbe92a8b2af3e546802ae3e1567a2adbe164762acbe570722abbe57a6f2aabed846d2a9bf18e6b2a8bf998692a7c019e672a6411a2662a4425a6652a2c3dc6e070375ac644a0455cae070375badb6db65b2d168b0582a2511926751c73b81c064374b81c064275b81c064276381c064277381c064278381c065279381c06627a381c06727b381c06827c381c06927d381c06b27db81c06e27eb81c07127f381c07427fb81c077280381c07a280b81c07d281381c081281381c084281381c087281b81c08b281b81c08e281381c091281381c095280b81c098280381c09c27fb81c0a027f381c0a427e381c0a827db81c0ad27c381c0b227b381c0b7279b81c0bd277b81c0c4275b81c0cc29a48dc6e07036ce771719fc3c683081a1c00688f81a2bc468cea1a3b94690e01a4b81c0dc2a4b81c0d82a5381c0d52a5381c0d22a5381c0ce2a5b81c0cb2a5b81c0c82a5381c0c52a5381c0c22a5381c0bf2a4b81c0bc2a4b81c0ba2a4381c0b72a3381c0b52a2b81c0b32a2381c0b12a1381c0b02a0381c0ae29f381c0ad29e381c0ac29d381c0aa29c381c0aa29ab81c0a9299381c0a8298381c0a7296b81c0a7295381c0a6293b81c0a6292381c0a5290381c0a528eb81c0a528cb81c0a528b381c0a4289381c0a4287381c0a4285381c0a4282b81c0c361a94e02e07030d86a637db81c0c46229cdece0703158aa9377b81c0d369b198cac473381c0de6babcda2c2612cc99eb616a2e85c0be172b81c0c2273b81c0c5274b81c0c8274b81c0cc274b81c0d0273381c0d620) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨144,160,472,512,65536,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 12998 :=
  Segment.checked (readColumns 128 0x7cb81c0be27cb81c0c227c381c0c527c381c0c927b381c0ce279b81c0d4277381c0dc20000000000000000000000000000000000074b81c0da276b81c0d7278b81c0d527ab81c0d327cb81c0d227f381c0d1281381c0d0283b81c0d0286b81c0cf289381c0cf28bb81c0cf28e381c0ce291381c0cc293b81c0cb295b81c0c8298381c0c629ab81c0c329cb81c0c029f381c0bd2a1381c0b92a3381c0b62a5381c0b42a7381c0b22a8b81c0b12aab81c0b12abb81c0b22ad381c0b22ae381c0b32af381c0b42b0381c0b52b1381c0b72b2381c0b82b2b81c0ba2b3b81c0bb2b4381c0bd2b5381c0bf2b5b81c0c12b6381c0c32b6b81c0c62b7381c0c82b7b81c0cb2b8381c0ce2b8381c0d12b8b81c0d52b8b81c0d92b9381c0dd2b938c6e4ee1b93e06e4ff1b940c6e30773381c0d53b8425d6e07032cee13d9ec29dee0703112df3c9e429e8e0702f52db3c9e42df4e0702e12d93b9dc8e47178bc46230b81381c0b37b54964b1389c0a04e0702b96d1249240a04e0702a92cd2391c0602e0702992c92291381c0a23b148642e070278ebf1f8fb81c09a3ae47a3ce07025ceb11c8e381c0943aa46a34e070244ea1188c381c08d3a6381c08a2a4381c0872a1b81c08429f381c08229d381c07f29b381c07c299b81c079298b81c076297381c073295b81c070293b81c06e292381c06c291381c06a28fb81c06828e381c06628d381c06428bb81c06228a381c061289381c05f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13341 :=
  Segment.checked (readColumns 128 0x2c4e0702c4ac92291381c0b43b2c8a44e0702dcecd2391b81c0b93b3c8e46e0702f0ecf2391b81c0bf3b4492490281381c0c24b4492490281381c0c54b4c924902813f5faf97cbc5e2e070321ed3359ac6e370e87409e8e07032dad30277b81c0ce3b4401d6e070348ed0ff73b81c0d53b44ca64fd72381c0da4b3bec6cef81b33c86caec1b23986c6e31b13846c0e01afb806bae01adb806b2e21abb9542922aaba9528b2a93c1c6e0703755a874a7bd9cae0703715e844a63f5cce07036960824a440dd0e07036162804a2429d4e070359647f49fc45d6e070355667e49c469dae07034d6a7e477381c0d15b9f4de0e070341767d378b81c0d66b345a2cb611f95e4e070351a8c8642bd5e7e57a381c0d46a32190b0581fd5eae0702049ece0702149eee0702249eee0702349f0e0702449f2e0702549f2e0702609f4e07026c9f4e0702789f4e0702809f4e0702889f4e0702909f4e0702989f4e0702a09f2e0702ac9f2e0702b49f0e0702c09eee0702c89ece0702d89eae0702e49e6e0702f09e2e0703049dee0703149d8e07032c9d2e0703449c4e070374800002550b1983f0668f219bba8672e419db8067ae07036ca7ce07035ca7ee070350a80e070340a82e070334a82e070328a84e070318a84e07030ca84e070300a84e0702f4a84e0702eca82e0702e0a82e0702d4a80e0702c8a7ee0702c0a7ce0702b8a7ae0702b0a76e0702a8a72e0702a0a70e070298a6ce070294a66e070290a62e07028ca5ce070288a56e070284a50e070280a4ae07027ca44e07027ca3ee070278a36e070274a30e070274a28e070270a20e070270a18e070270a0ee070270a04e0702f97c9c37eb81c0bf5fa74deee0702fd7e9e378381c0d068301809f473381c0dd6d288daaa41692985c0a8173b81c0ab276381c0ae277b81c0b0278b81c0b227a381c0b427ab81c0b727bb81c0b927c381c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨144,160,352,512,65536,81920⟩ := (cutB 432 (cutB 392 (cutF 73728 (cutA 152 b0_ok b1_ok) (cutA 152 b2_ok b3_ok)) (cutF 73728 b4_ok b5_ok)) (cutB 472 (cutF 73728 b6_ok b7_ok) b8_ok))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
