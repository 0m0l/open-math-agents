import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
def b0 : Box := ⟨16,32,256,288,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14062 :=
  Segment.checked (readColumns 128 0x97381c097296b81c094296381c092295381c090294381c08f293b81c08d292b81c08c291b81c08a290b81c08928fb81c08828e381c08728cb81c08628bb81c08628a381c085288b81c085287381c084285381c084283b81c084282381c084280381c08327e381c08327cb81c08327a381c083278381c084275b81c084273381c08426c2105a285169ab15885275381c0da6b2b95c9a4d2195e6e07032994b45a21d1f2e07032994b45a2211fce0702d56a89381b81c0b55aa28e0ee0702d96c8b385b81c0b65b230e1ee0702dd6e8e389381c09028ab81c09228c381c09428db81c09628eb81c09928fb81c09b291381c09d292381c09f293381c0a2293b81c0a4294b81c0a7295b81c0aa296381c0ad296b81c0af297381c0b2297b81c0b6298381c0b9298b81c0bd298381c0c1298381c0c5297b81c0c9297381c0cd296381c0d1295381c0d5294381c0d9292381c0de290398632f1100000000000000072381c0dc273b81c0da275381c0d8276381c0d6277b81c0d5279381c0d327ab81c0d227c381c0d027db81c0cf27fb81c0cd281b81c0ca283b81c0c7285b81c0c4287b81c0c0289b81c0bb28c381c0b528e381c0ae290b81c0a7293381c0a2295b81c09f297b81c09c29a381c09a29cb81c09929eb81c0982a0b81c0982a2b81c0992a4381c09a2a5b81c09b2a7381c09c2a8b81c09d2a9b81c09e2ab381c09f2ac381c0a12adb81c0a22aeb81c0a42afb81c0a62b0b81c0a82b1b81c0aa2b2b81c0ac2b3b81c0ae2b4381c0b12b5381c0b42b5b81c0b72b6b81c0bb2b7381c0bf2b7b81c0c32b8381c0c72b8b81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13386 :=
  Segment.checked (readColumns 128 0x1dae07013c9c4e0701389be4d172b81c04d276b81c04d27a381c04d27d381c04e27fb81c04e281b81c04f284381c04f286381c050287b81c051289b81c05228b381c05428cb81c05528e381c05728f381c058290b81c05a291b81c05c293381c05e294381c060295381c062296381c064297381c066297b81c069298b81c06b299b81c06e29ab81c07029b381c07429bb81c07729c381c07b29cb81c07e29cb81c08229d381c08629db81c08a29db81c08e29e381c09229eb81c09629eb81c09a29f381c09f29fc3e1ee07028ce7f0f87b81c0a739fc3e1ee0702ace7f0f87b81c0b039f43e1ee0702d0e7b0e873ddeee0702e1279057d381c0bd39d421e8e070304e712c96486430a78381c0c659b486430d76381c0ca49a441d2e07033ce671173381c0d5398c41c6e070370e610d197c246590719441864b051904146350610000000000000000000006daec5c6e0702d89d0e0702d09dae0702c89e4e0702c49ece0702c49f4e0702c49fce0702c4a04e0702c4a0ae0702c8a10e0702cca16e0702d0a1ee0702d8a22f87c381c0b838a3e9f4e0702e8e2efb7db81c0bc38cbf1f8e0702f8e36fd7eb81c0c138ebf9fce070314e3eff7fbbddee07032124300803c1e0e0703352450180bc1e0ec763a1d0e070349a49168b42210ec71b81c0d9592c2a14ef293bc0650e8194b81c0db295381c0d6295b81c0d2296381c0ce296b81c0ca297381c0c7297b81c0c3297b81c0c0298381c0bc298381c0b9298b81c0b6298b81c0b3298b81c0b0298b81c0ad298b81c0aa298b81c0a7298b81c0a4298381c0a1298381c09e297b81c09c297b81c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨16,24,256,288,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14314 :=
  Segment.checked (readColumns 128 0x94381c09b293b81c099293381c097292381c095291b81c093290b81c09228fb81c09028eb81c08f28db81c08e28cb81c08d28b381c08c28a381c08c288b81c08b287381c08b286381c08a284b81c08a283381c08a281b81c08a27fb81c08a27e381c08a27cb81c08a27ab81c08a278b81c08a276b81c08a274b81c08b271b81c08b26c23059e8c174b81c0dc67ab95c8d479b81c0d66b345a2cc662dd6e8e67d381c0cc662e170a45223d600e07033198b85c24120ae0702e57291384b81c0b95ca44e1ce0702e57292388b81c0ba5d24ce2ae0702ed769538c381c0bb5da58e38e0702f1789838fb81c09a290b81c09c292381c09e293381c0a1294b81c0a3295b81c0a5296b81c0a7297381c0aa298381c0ad299381c0b0299b81c0b229a381c0b529ab81c0b829b381c0bc29bb81c0bf29bb81c0c329b381c0c729b381c0ca29ab81c0ce29a381c0d2299381c0d6298381c0db297380654e61933b463ef810000000000000072b81c0dc275381c0d8276b81c0d6278381c0d4279b81c0d227bb81c0d027d381c0ce27eb81c0cc280b81c0cb282381c0c9284381c0c8286381c0c6288381c0c428ab81c0c128cb81c0be28f381c0bb291b81c0b7294381c0b3296b81c0ae299381c0aa29bb81c0a529db81c0a12a0381c09e2a2381c09c2a4b81c09a2a6b81c09a2a8381c09a2a9b81c09a2ab381c09b2acb81c09c2ae381c09c2af381c09d2b0b81c09e2b1b81c0a02b2b81c0a12b4381c0a32b5381c0a42b6381c0a62b7381c0a82b7b81c0ab2b8b81c0ad2b9381c0b02ba381c0b32bab81c0b62bb381c0ba2bbb81c0be2bc381c0c22bcb81c0c72bd381c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13458 :=
  Segment.checked (readColumns 128 0x1dae0701189c6e0701149c4e0701149d8e0701149e6e0701149f2e0701149fce070114a06e070118a0ee070118a16e07011ca1ee070120a26e070124a2ce070128a32e070130a38e070134a3ce07013ca42e070140a46e070148a4ae070150a4ee070158a52e070160a56e070168a5ae070170a5ee07017ca60e070184a64e070190a66e07019ca6ae0701a8a6ce0701b4a6ee0701c4a6ee0701d0a70e0701e0a70e0701f0a72e070200a72e070210a74e070220a74e070234a76e070244a792592c3a1ce0702552792592c3a1ce0702692792592c3a1ce0702792792592c66330e87381c0a359dc9a4d1b8dc5a2d1186b81c0a769cc5a06e0702b0e6f197f381c0b039aca6531d7d381c0b5498c8dece0702e4de6e0702f89e0e07030c9dce0703209d6e070334a592174381c0d3397469c8e070368e5d13196444653101934386450e18ec3c400000000000000000019ab116c2b05bea9172b81c0a8274b81c0a6277381c0a6279381c0a627ab81c0a627cb81c0a627eb81c0a7280381c0a7281b81c0a9283381c0aa284381c0ab285bd5eae0702b4e1cf77bb81c0af3883e1f0e0702c4e24f97cb81c0b438a3e9f4e0702dce2afa7d381c0ba38b3edf6e0702f4e30fc7e381c0c138c3f1f8ee77381c0c548cbf1f8ee77381c0ca48dc1a0cf174b81c0d048ebd1c8e070360e40f3190bac646e0192381c0da292b81c0d5293381c0d2293b81c0ce294381c0cb294b81c0c7295381c0c4295381c0c1295b81c0be295b81c0bb296381c0b8296381c0b5296381c0b2296381c0af296381c0ac296381c0a9295b81c0a7295b81c0a4295381c0a2295381c09f294b81c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨24,32,256,288,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14404 :=
  Segment.checked (readColumns 128 0x94381c09c293b81c09a293381c098292b81c096291b81c095290b81c093290381c09228f381c09028e381c08f28d381c08e28c381c08c28b381c08b289b81c08b288b81c08a287381c08a285b81c089284381c089282b81c089281381c08927fb81c08927db81c08927c381c08927a381c089278381c089276381c089274381c08a271381c08a26aa2c59c8b176381c0da682b95c8c47a381c0d66b33198b75ba355f6e07033198b75ba8d468e580b81c0cc662e1708f483381c0b85c23ce16e0702e17090387b81c0b95ca44e26e0702e5729238bb81c0ba5d24ce34e0702ed769538eb81c097290381c099291b81c09b293381c09d294381c09f295381c0a1296381c0a3297381c0a6298381c0a8299381c0ab29a381c0ae29ab81c0b129b381c0b329bb81c0b629c381c0ba29cb81c0bd29cb81c0c129cb81c0c429cb81c0c829c381c0cc29bb81c0cf29b381c0d329a381c0d8299381c0dc297b84658e8193bc063efb1000000000000073381c0db275381c0d8276b81c0d5278381c0d3279b81c0d127b381c0d027cb81c0ce27e381c0cc280381c0cb281b81c0c9283b81c0c8285b81c0c6287b81c0c4289b81c0c228c381c0bf28e381c0bc290b81c0b9293381c0b5295b81c0b1298b81c0ac29b381c0a829d381c0a429fb81c0a02a2381c09e2a4381c09c2a6381c09b2a7b81c09b2a9381c09c2aab81c09c2ac381c09d2adb81c09e2af381c09e2b0381c09f2b1b81c0a12b2b81c0a22b3b81c0a42b4b81c0a52b5b81c0a72b6b81c0a92b7b81c0ab2b8b81c0ae2b9381c0b12ba381c0b42bab81c0b72bb381c0ba2bbb81c0be2bc381c0c32bcb81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13545 :=
  Segment.checked (readColumns 128 0x1e6e0701189d6e0701189be45172b81c045276b81c04527a381c04527d381c04527fb81c045281b81c046284381c046286381c047288381c048289b81c04928b381c04a28cb81c04c28e381c04d28fb81c04f290b81c050292381c052293381c054294381c056295381c058296381c05a296b81c05c297b81c05f298b81c061299381c06429a381c06729ab81c06a29bb81c06d29bb81c07129c381c07429cb81c07829cb81c07c29d381c08029d381c08429db81c08829e381c08c29eb81c09129ec3a1ce070254e7d0f87b81c09a39f43e1ee070278e7b2592c66330e87381c0a359ec964b198cc3a1ce07029d6771382381c0ac39cc59fce0702c0e6f2894465f4e0702d526b1e7b381c0b9399c89e6e0702f8e652378381c0c3398c89dae070320e631f75b81c0ce398c6dcee070350e651571381c0dd398c3c65f0d196c2c65509193c1c6490619041863708100000000000000000067ad45b2af1702b05cae0702ac9d4e0702a49dce0702a49e4e0702a49ece0702a49f4e0702a49fae0702a8a00e0702aca06e0702b0a0ce0702b4a12f47a381c0af385bd5eae0702c4e1af67b381c0b3387bddeee0702d8e22f87c381c0b8389be5f2e0702ece28fa7d381c0bf38abe9f4e070308e2cfb7dbb5dae07031d22f108842612fb7dbb5dae070331a330582bc5d0e070349236f571b81c0da38f3c463ee8190b81c0de291381c0d9291b81c0d5292b81c0d1293381c0cd293b81c0ca294381c0c7294381c0c3294b81c0c0295381c0bd295381c0ba295381c0b7295b81c0b4295b81c0b1295b81c0ae295b81c0ac295b81c0a9295381c0a6295381c0a4294b81c0a1294b81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨16,24,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13937 :=
  Segment.checked (readColumns 128 0x240e070288a3ee070280a3ce070278a3ae070270a36e07026ca34e070264a30e070260a2ce07025ca28e070258a24e070254a20e070250a1ae07024ca16e07024ca10e07024ca0ce070248a06e070248a00e0702489fae0702489f4e0702489eee07024c9e6e07024c9e0e07024c9d8e0702509d0e0702509c8e0702549bc95168a5859296175381c0db63260de8e07035990b158a651f6e07033d9ebd5eab1589a580b81c0cf67af97cad56a6d60ee0702f97c9c386381c0be5f270e20e0702f97c9c38a381c0bf5fa74e30e0702fd7e9d38e381c0bf5fa78e3ee07030180a0391381c0c160a84e4ae07028ca50e070294a54e07029ca5ae0702a4a5ee0702aca62e0702b4a66e0702c0a6ae0702c8a6ce0702d4a70e0702e0a72e0702eca74e0702f8a76e070304a76e070314a76e070320a76e070330a76e07033ca74e07034ca72e07035ca6ee07036ca6ae019939865eec195bd0648ff10000000000000073381c0dc276381c0d7278381c0d427a381c0d127bb81c0cf27d381c0cd27eb81c0cb280b81c0c9282381c0c7284381c0c6286381c0c4288381c0c328a381c0c228c381c0c028eb81c0be290b81c0bc293381c0ba296381c0b8298b81c0b529b381c0b229e381c0af2a0b81c0ac2a3381c0a92a5381c0a62a7b81c0a42a9b81c0a22ab381c0a12ad381c0a12aeb81c0a02b0381c0a02b1b81c0a12b2b81c0a12b4381c0a22b5381c0a22b6b81c0a32b7b81c0a52b8b81c0a62b9b81c0a82bab81c0aa2bbb81c0ac2bcb81c0ae2bd381c0b12be381c0b32beb81c0b62bf381c0ba2bfb81c0be2c0381c0c22c0b81c0c72c1381c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12470 :=
  Segment.checked (readColumns 128 0x1dae0700f89c6e0700f49c4e0700f49d8e0700f49e6e0700f49f2e0700f49fce0700f8a06e0700f8a0ee0700fca16e0700fca1ee070100a24e070108a2ae07010ca30e070110a36e070118a3ae07011ca3ee070124a42e07012ca46e070134a4ae07013ca4ee070144a50e07014ca54e070158a56e070160a58e07016ca5ce070178a5ee070180a60e070190a60e07019ca60e0701aca60e0701bca5ee0701c8a5ce0701dca5ae0701eca56e0701fca4ee070210a44e070220a34e070234a28e070244a1ee070258a14e07026ca0ce07027ca06e0702909fee0702a49f8e0702b49f4e0702c89eee0702dc9eae0702ec9e4e0703009e0e0703149dae07032c9d2e0703449c8e070364800000000000000000000000176b7166aa45aaa516e28c5c4e0702889cce0702849d4e0702809dce0702809e2e0702809eae0702849f0e0702889f6e07028c9fce070290a00e070298a04e07029ca08f279381c0a9382bc9e4e0702b0e0cf379b81c0ae383bcde6e0702c4e10f47a381c0b43843d1e8e0702dce10f47a381c0bb3833cde6e0702fce00fd79381c0c3376381c0c9274381c0cf272381c0d8288bf0628f418b39c630e018d381c0db28db81c0d728e381c0d328f381c0d028fb81c0cd290381c0ca290b81c0c6290b81c0c3291381c0c0291381c0be291b81c0bb291b81c0b8291b81c0b5291b81c0b3291b81c0b0291b81c0ad291b81c0ab291381c0a8291381c0a6290b81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨24,32,256,288,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14015 :=
  Segment.checked (readColumns 128 0x90381c0a328fb81c0a128f381c09f28eb81c09d28db81c09c28d381c09a28c381c09928bb81c09828ab81c096289b81c095288b81c094287b81c093286b81c093285381c092283b81c092282b81c092281381c09127fb81c09127e381c09127cb81c09127b381c092279b81c092277b81c092275b81c092273b81c093271b81c09326da5059c941642545d8e0703698a9637b381c0d5642c1609847eb81c0cf67af57aab55a65606e07033d9ebd5eab1589a584381c0bd5ea68e1ae0702f57a9a389381c0be5f26ce2ce0702f97c9b38d381c0be5f270e3ae0702fd7e9d390b81c0bf5fa78e48e07030180a0393b81c0a2294b81c0a4296381c0a5297381c0a8298b81c0aa299b81c0ac29ab81c0ae29bb81c0b129c381c0b329d381c0b629db81c0b929e381c0bc29eb81c0bf29f381c0c329f381c0c629f381c0ca29eb81c0cd29eb81c0d129e381c0d529d381c0d929cb81c0dd29bb88668e81983bc658f719240840000000000001cee070375bada376381c0d6278381c0d327a381c0d127bb81c0cf27d381c0cd27eb81c0cb280381c0c9281b81c0c7283b81c0c6285b81c0c4287381c0c3289381c0c228bb81c0c028db81c0bf290381c0bd292b81c0bb295381c0b8298381c0b629ab81c0b329d381c0b12a0381c0ae2a2b81c0ab2a5381c0a82a7381c0a52a9381c0a42ab381c0a32acb81c0a22ae381c0a22afb81c0a22b1381c0a22b2b81c0a22b3b81c0a32b5381c0a32b6381c0a42b7b81c0a52b8b81c0a72b9b81c0a82bab81c0aa2bbb81c0ac2bc381c0af2bd381c0b12bdb81c0b42beb81c0b72bf381c0bb2bfb81c0be2c0381c0c32c0b81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 12352 :=
  Segment.checked (readColumns 128 0x1e6e0700fc9d6e0700f89be3e172b81c03d276b81c03d27a381c03d27cb81c03e27f381c03e281b81c03e283b81c03f285b81c040287b81c040289381c04228ab81c04328c381c04428db81c04628eb81c047290381c049291381c04b292381c04d293381c04f293b81c051294b81c053295381c056296381c058296b81c05b297381c05e297b81c060298381c064298b81c067298b81c06b298b81c06e298381c072298381c076297b81c07b296b81c07f295381c083292b81c08828eb81c08c28ab81c091288381c096285b81c09a283381c09f281b81c0a427fb81c0a927e381c0ad27d381c0b227bb81c0b727ab81c0bc279381c0c1277b81c0c6276381c0cc274b81c0d2271381c0dc200000000000000000000000005fadc59cac16baa45baa6171b81c0a5273b81c0a4275b81c0a3277b81c0a3279381c0a427ab81c0a427cb81c0a527db81c0a627f381c0a8280381c0aa280b81c0ab281bc5e2e0702b8e08f279381c0b0382bc9e4e0702cce0af279381c0b6382bc9e4e0702e4e0af279381c0bc3813c5e2e070300de0e0703149d6e0703289cee0703449c6e070368a1efb1893c8628e518b381c0de28c381c0da28cb81c0d628db81c0d328e381c0cf28eb81c0cc28f381c0c928fb81c0c6290381c0c3290381c0c0290b81c0bd290b81c0ba291381c0b8291381c0b5291381c0b2291381c0b0291381c0ad290b81c0aa290b81c0a8290b81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨16,24,256,288,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14430 :=
  Segment.checked (readColumns 128 0x8e381c0a628db81c0a328d381c0a228cb81c0a028bb81c09e28b381c09d28a381c09c289381c09a288381c099287381c098286381c097285381c097283b81c096282b81c096281381c09627fb81c09527eb81c09527d381c09527bb81c09527a381c095278381c096276b81c096275381c096273381c09727025c5b49816826059099175b81c0da61a6cdece070355829d37f381c0ce642d1689f482381c0c0602c160a0485381c0c160ac562a954a8561ee07030582b158aa552a552a85a28e07030582b158aa552a552a8da30e07030582a238e381c0c160a88e40e07030984a3391b81c0c261290e4ce07030d86a5394b81c0c361a98e58e0702a0a5ee0702a8a62e0702b0a68e0702b8a6ce0702c0a70e0702c8a74e0702d4a76e0702e0a7ae0702eca7ce0702f4a7ee070300a80e070310a82e07031ca82e070328a82e070338a82e070348a80e070358a7ee070368a7ce070378a78e319d3a066eed19a3d0660fb194c1440000000000001d0e070375bada378381c0da6d350deae070361b0d037d381c0d76bb49a4cd47f381c0cb281381c0c8282b81c0c6284b81c0c3286b81c0c1288b81c0bf28ab81c0bd28cb81c0bb28f381c0b9291381c0b8293b81c0b6296381c0b5299381c0b329bb81c0b129e381c0af2a0b81c0ad2a3381c0ab2a5b81c0a82a8381c0a52aa381c0a32ac381c0a12ae381c09f2b0381c09f2b1b81c09e2b3381c09e2b4381c09f2b5b81c09f2b7381c0a02b8381c0a02b9b81c0a12bab81c0a22bbb81c0a42bcb81c0a52bdb81c0a72beb81c0a92bfb81c0ab2c0381c0ad2c1381c0b02c1b81c0b32c2b81c0b62c3381c0ba2c3b81c0bd2c4381c0c22c4b81c0c72c4b81c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13039 :=
  Segment.checked (readColumns 128 0x1dae0700d89c6e0700d89c4e0700d89d8e0700d49e6e0700d89f2e0700d89fce0700d8a06e0700dca0ee0700dca16e0700e0a1ee0700e4a24e0700e8a2ce0700eca32e0700f4a36e0700f8a3ce070100a40e070104a44e07010ca4ae070114a4ce07011ca50e070124a54e070130a56e070138a5ae070140a5ce07014ca60e070158a62e070164a66e070170a66e07017ca66e07018ca68e070198a66e0701a8a66e0701b8a64e0701c8a62e0701dca60e0701eca5ae070200a42e070210a32e070224a28e070238a1ee07024ca18e07025ca10e070270a0ae070284a06e070298a00e0702ac9fae0702c09f4e0702d49eee0702e89e8e0703009e0e0703189d8e0703349cae07035ca631b19846065b17195c586511619245c40000000000000000018ca4167a7c5ac9d16da6c5c09a172b81c09a274b81c09a276381c09a278381c09a279b81c09b27b381c09c27cb81c09d27e381c09f27eb81c0a127fb81c0a3280381c0a5280b81c0a7281381c0aa281381c0ad280b81c0b0280381c0b427e381c0b827ab81c0bc278b81c0c1276b81c0c6274b81c0cd272b81c0d62863fc622f5189bac628e318b381c0de28c381c0da28cb81c0d628d381c0d328db81c0d028e381c0cd28eb81c0ca28eb81c0c728f381c0c428f381c0c128fb81c0be28fb81c0bc28fb81c0b928fb81c0b628fb81c0b428fb81c0b128f381c0af28f381c0ac28eb81c0aa28eb81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨16,24,256,288,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14201 :=
  Segment.checked (readColumns 128 0x22ee0702a8a2ee0702a0a2ce070298a28e070290a26e07028ca22e070284a20e070280a1ce07027ca18e070274a14e070274a10e070270a0ce07026ca06e07026ca02e07026c9fce0702689f8e0702689f2e0702689ece0702689e6e0702689e0e0702689dae07026c9d4e07026c9cce07026c9c4e0702709ba9d16b2745989e162a7c5d8e0703697ca137bb81c0d55d290dfee07034170a8382b81c0d369b158ab85c2a9616e0703158ab85c2c562aa588381c0c562add6eb0582b55aa968ab81c0a828cb81c0a728eb81c0a7290b81c0a7292b81c0c4622a0e50e0703158aa9395b81c0c562aa8e5ce0702aca62e0702b4a66e0702bca6ce0702c4a70e0702cca74e0702d4a78e0702dca7ce0702e8a7ee0702f4a80e070300a84e07030ca84e070318a86e070324a86e070334a86e070340a86e070350a84e070360a82e070370a80e019f394678ea19d3c066cf61993f8659071000000000000074381c0dd6eb68de2e070369b4d337bb81c0d86c33cdf6e070359acd168b311fee070355aacf67b25206e07031ca0ee070349a4cb65b2190c4585b81c0c2287b81c0c0289b81c0be28bb81c0bb28db81c0ba290381c0b8292b81c0b6294b81c0b5297b81c0b329a381c0b229cb81c0b129fb81c0af2a2381c0ae2a4b81c0ac2a7381c0aa2a9b81c0a82abb81c0a62adb81c0a42afb81c0a32b1b81c0a22b3381c0a12b4b81c0a12b6381c0a12b7b81c0a12b8b81c0a22ba381c0a22bb381c0a32bcb81c0a42bdb81c0a52beb81c0a62bfb81c0a82c0b81c0aa2c1381c0ac2c2381c0ae2c3381c0b02c3b81c0b32c4381c0b62c5381c0ba2c5b81c0bd2c6381c0c22c6381c0c72c6b81c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12692 :=
  Segment.checked (readColumns 128 0x1dae0700c89c6e0700c89c4e0700c89d8e0700c89e6e0700c89f2e0700c89fce0700c8a06e0700cca0ee0700cca16e0700d0a1ee0700d4a24e0700d8a2ae0700e0a30e0700e4a36e0700e8a3ae0700f0a3ee0700f8a42e070100a46e070108a4ae070110a4ee070118a50e070120a54e07012ca56e070134a58e070140a5ae07014ca5ce070154a5ee070164a5ee070170a5ce070180a5ae07018ca58e07019ca54e0701aca4ee0701c0a46e0701d0a3ee0701e4a36e0701f4a30e070208a28e07021ca22e070230a1ce070240a16e070254a12e070268a0ce07027ca06e070290a02e0702a49fce0702b89f6e0702cc9f0e0702e49e8e0702f89e2e0703149d8e0703309cce07035c80000000000000000000000174aa16328059c9c16aa685b49816fa605c8e07025c9d0e07025c9d6e07025c9dee0702609e4e0702649eae0702689f0e07026c9f4e0702749f6e07027c9f8e0702849fae07028c9fae0702989fae0702a09f8e0702ac9f4e0702bc9f0e0702c89eae0702d89e4e0702ec9dee0703009d8e0703149d2e0703309cae07035880214f3186ba061ee2188b81c0de289b81c0da28a381c0d728ab81c0d428b381c0d028bb81c0cd28c381c0cb28c381c0c828cb81c0c528cb81c0c228d381c0bf28d381c0bd28d381c0ba28d381c0b828d381c0b528cb81c0b328cb81c0b028cb81c0ae28c381c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨24,32,256,288,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 14530 :=
  Segment.checked (readColumns 128 0x236e07029ca36e070294a34e07028ca32e070284a2ee07027ca2ce070278a28e070270a26e07026ca22e070268a1ee070264a1ae07025ca16e07025ca12e070258a0ce070254a08e070254a02e0702549fee0702509f8e0702509f2e0702509ece0702509e6e0702509e0e0702549d8e0702549d0e0702549c8e0702589c09616c25c59c97163a605dce070365849a37c381c0d460a6ce00e070341a0c8642fd7eae57275a0ce0702fd7eaf57a79216e07030180b0582a1509f588b81c0c060280e2ae07030180a038d381c0c060280e3ce07030180a0390b81c0c160a84e4ae07030582a2394381c0c26128ce56e07030d86a5397381c0a7298b81c0a9299b81c0aa29b381c0ac29c381c0af29d381c0b129e381c0b329eb81c0b629fb81c0b92a0381c0bc2a1381c0be2a1b81c0c22a1b81c0c52a2381c0c82a2381c0cc2a1b81c0cf2a1b81c0d32a1381c0d72a0b81c0db2a038067ce419e3a8672ef19abd8662fe19541c4000000000001d4e070371b8d8378b81c0da6d34cdece070361b0cf37d381c0cd27f381c0d56ab41a0ca480b81c0c8282b81c0c6284381c0c3286381c0c1288381c0bf28a381c0bd28c381c0bb28eb81c0b9290b81c0b8293381c0b6295b81c0b5298381c0b329b381c0b229db81c0b02a0381c0ae2a2b81c0ab2a5381c0a92a7b81c0a72aa381c0a42ac381c0a22ae381c0a12afb81c0a02b1381c0a02b2b81c0a02b4381c0a02b5b81c0a02b6b81c0a12b8381c0a12b9381c0a22bab81c0a32bbb81c0a42bcb81c0a62bdb81c0a82beb81c0aa2bf381c0ac2c0381c0ae2c1381c0b12c1b81c0b42c2381c0b72c2b81c0ba2c3b81c0be2c3b81c0c22c4381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13063 :=
  Segment.checked (readColumns 128 0x79b81c037276381c08b458d8dbe36172b81c036276b81c03627a381c03627cb81c03627f381c036281b81c037284381c037286381c038288381c039289b81c03a28b381c03b28cb81c03d28e381c03e28f381c040290b81c041291b81c043292b81c045293b81c047294b81c049295381c04c296381c04e297381c050297b81c053298381c056299381c059299b81c05c29a381c05f29a381c06329a381c06629a381c06a29a381c06e29a381c072299b81c077299b81c07b299ca2511e8f42612e0702016652793c763b0984b81c08458db81c08928a381c08e288381c092286381c097284381c09c282b81c0a1281381c0a6280381c0ab27eb81c0b027d381c0b527b381c0bb279b81c0c0277b81c0c7275b81c0ce29947dc6e07036ce69171994546611319744865911194c4064d11190c4c4000000000000000172b21642985a0a216ba805ba9e171381c09d273381c09d275381c09d276b81c09d278b81c09e27a381c09f27bb81c0a027cb81c0a127db81c0a327eb81c0a527f381c0a727fb81c0a927fb81c0ac27fb81c0af27fb81c0b227eb81c0b527c381c0b927a381c0bd277b81c0c2276381c0c8274381c0cf272381c0d9285bf461cf4188ba4626e218a381c0dd28b381c0d928bb81c0d628c381c0d228cb81c0cf28d381c0cc28db81c0c928e381c0c628e381c0c328eb81c0c128eb81c0be28eb81c0bb28f381c0b828f381c0b628eb81c0b328eb81c0b128eb81c0ae28eb81c0ac28e381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨24,32,256,288,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 14285 :=
  Segment.checked (readColumns 128 0x8bb81c0ab28b381c0a928ab81c0a728a381c0a5289b81c0a4289381c0a2288381c0a1287b81c09f286b81c09e285b81c09d284b81c09c283b81c09b282b81c09a281b81c09a280381c09a27f381c09927db81c09927c381c09927ab81c099279381c099277b81c099276381c09a274b81c09a272b81c09a27026c5b89b169a705949d161a785dee0703657aa037cb81c0d45ca8ce00e07033d70a6383b81c0c4622d96ca8486b81c0c562add6eb0582a5624e0702a0a2ee07029ca36e070298a3ee070298a46e070298a4ce07030d86a6395381c0c46229ce5ae0703158aa9398381c0aa299b81c0ac29ab81c0ad29c381c0af29d381c0b129e381c0b329f381c0b62a0381c0b82a0b81c0bb2a1b81c0be2a2381c0c12a2b81c0c42a3381c0c72a3381c0ca2a3381c0ce2a3381c0d22a2b81c0d52a2381c0d92a1b81c0dd2a1388680e719f3b0676f219c3e0667001964284000000000001d6e070371b8d8379381c0d96cb48deee07035daece37db81c0d66b345a2cb47fb81c0d56ab3d9ec9481b81c0d369b359ac6483b81c0c4285b81c0c2287381c0c0289381c0bd28b381c0bb28d381c0b928fb81c0b8291b81c0b6294381c0b5296b81c0b3299b81c0b229c381c0b129f381c0b02a1b81c0ae2a4381c0ac2a6b81c0ab2a9381c0a92abb81c0a72adb81c0a52afb81c0a42b1381c0a32b2b81c0a32b4381c0a22b5b81c0a22b7381c0a22b8b81c0a32b9b81c0a32bb381c0a42bc381c0a52bd381c0a62be381c0a72bf381c0a92c0381c0aa2c1381c0ac2c2381c0ae2c2b81c0b12c3b81c0b42c4381c0b72c4b81c0ba2c5381c0be2c5b81c0c32c6381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 12622 :=
  Segment.checked (readColumns 128 0x79b81c033276381c08a450ccdbe32172381c032276b81c03227a381c03227cb81c03227f381c033281b81c033283b81c034285b81c034287b81c035289381c03628b381c03828c381c03928db81c03b28eb81c03c290381c03e291381c040292381c042293381c044293b81c046294b81c048295381c04b295b81c04d296381c050297381c053297b81c055298381c059298381c05c297b81c060297381c063296b81c067295b81c06b294381c070292b81c074290381c07928e381c07d28c381c08228a381c087288b81c08b287381c090285b81c095284381c09a283381c09f281b81c0a4280381c0a927f381c0ae27d381c0b427bb81c0b927a381c0bf278381c0c6275b81c0cd271b81c0db296c8865720194c7864f1e19147c4000000000000000000178ab1642885a09f16b2745b89c17026c5cae07026c9d0e07026c9d8e07026c9dee0702709e4e0702749eae0702789f0e07027c9f2e0702849f4e07028c9f6e0702949f6e0702a09f6e0702a89f4e0702b49f0e0702c49ece0702d09e8e0702e09e2e0702f09dce0703049d8e07031c9d0e0703389c8e0703608020ef1185b9c61ae1187b81c0dd288b81c0d9289381c0d6289b81c0d328a381c0d028ab81c0cd28b381c0ca28bb81c0c728bb81c0c428c381c0c228c381c0bf28c381c0bc28c381c0ba28c381c0b728c381c0b528c381c0b228c381c0b028bb81c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨16,32,256,288,32768,81920⟩ := (cutF 57344 (cutF 45056 b0_ok (cutA 24 b1_ok b2_ok)) (cutF 69632 (cutA 24 b3_ok b4_ok) (cutA 24 (cutF 75776 b5_ok b6_ok) (cutF 75776 b7_ok b8_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
