import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
def b0 : Box := ⟨48,64,128,160,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14222 :=
  Segment.checked (readColumns 128 0x97381c09e296381c09d295381c09b294381c09a293381c099292381c098290b81c09728fb81c09628e381c09628cb81c09628b381c096289b81c096288381c097286b81c097285381c098283b81c099282381c09a280b81c09b27eb81c09c27d381c09e27bb81c09f279b81c0a1278381c0a3276381c0a6274b81c0a9272b81c0ac2702c45a0b81000072b81c0dd275381c0db277381c0da278b81c0d8279b81c0d827ab81c0d727b381c0d727b381c0d827b381c0d827b381c0d927a381c0d9277b81c0da272b81c0da272381c0db272381c0dc271b81c0dd271381c0de200000069adc5b4ad1702985c6e0702889cce0702789d0e07026c9d4e0702609d8e0702549dae0702489dce07023c9dee0702349e0e0702289e0e0702209e0e0702189e0e07020c9dee0702049dce0701fc9dce0701f89d8e0701f09d6e0701e89d2e0701e49cee0701dc9c8e0701d49c07416d1cc5a0721651c058a70172b81c0dd62a69346f477381c0d96326d366f47a381c0d363a6d366e47d381c0d26932d96c46229d4e6e67fb81c0c46229d4e6d482381c0c46229d4e6d484b81c0a7539b4e1ce07029d4e6d389381c0a7539b4e2ee07029d4e6d38db81c06e28fb81c06f292381c070294381c071296381c072298381c07429a381c07529bb81c07629db81c07729fb81c0792a1381c07a2a3381c07b2a4b81c07d2a6381c07e2a7b81c0802a9381c0822aa381c0842abb81c0862acb81c0882adb81c08a2aeb81c08c2afb81c08f2b0b81c0922b1b81c0952b2381c0982b2b81c09b2b3b81c09e2b4381c0a22b4b81c0a52b5381c0a92b5b81c0ac2b6381c0b02b6381c0b42b6b81c0b82b6b81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 14054 :=
  Segment.checked (readColumns 128 0x7fb81c05327cb81c05227a381c052277381c0994c948dcae07033d9ebd5ea69345356f14c5be54175381c054277b81c05527a381c05627c381c05827db81c05927fb81c05a280b81c05c282381c05d283381c05f284381c061284b81c063285b81c065286381c067286b81c069287381c06b287381c06e287b81c070287b81c073287b81c076287381c079286b81c07c286381c07f285b81c082284b81c085283b81c08b282381c090280381c09627eb81c09d27d381c0a427bb81c0ab27ab81c0b2279b81c0b9279b81c0bf279b81c0c4279381c0c8279381c0cb278b81c0ce278b81c0d86c33cde0e0703449dee0703449dee0703489dce0703489dae07034c9d8e0703509d6e0703549d4e0703589d0e0703609cee371b81c0da372381c0dc200000000602ac5a4a016da6c5c4e07025c9cce07024c9d4e0702449dce0702389e4e0702349eae07022c9f2e0702289f8e070224a00e070220a06e070220a0ce07021ca14e07021ca1ae07021ca20e07021ca26e07021ca2ee070220a34e070228a38e07022ca3ee070230a42e070238a46e070240a4ce070244a50e07024ca54e070254a58e07025ca5ce070268a60e070270a64e07027ca68e070288a6ae070290a6ee0702a0a72e0702aca74e0702bca78e0702c8a7ae0702dca7d0f87b81c0bb39fc3e1ee070300e811088381c0c63a044220f87c381c0cc4a0c4220f87c3b1d8e070355682e71a0c562aea2a0b81c0de2a0b81c0d62a0b81c0d02a0381c0cb2a0381c0c629fb81c0c229f381c0bf29eb81c0bb29e381c0b829db81c0b529d381c0b229cb81c0af29c381c0ad29bb81c0aa29b381c0a829a381c0a6299b81c0a4298b81c0a2298381c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨48,64,128,160,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13832 :=
  Segment.checked (readColumns 128 0x93381c0a4292381c0a2291381c0a1290381c0a028f381c09f28e381c09e28cb81c09e28bb81c09d28a381c09d288b81c09d287381c09e285b81c09e284381c09f282b81c0a0281381c0a127fb81c0a227e381c0a427c381c0a527ab81c0a7278b81c0a9277381c0ac275381c0af273381c0b32702e05b4c01000000073381c0dd276381c0da278381c0d9279b81c0d827b381c0d727c381c0d627cb81c0d627db81c0d627db81c0d627db81c0d727db81c0d727cb81c0d82793a5d2e472381c0d9473381c0da272b81c0db272381c0dc271b81c0dd200000682c05aca816d2885ba9d1702685c4e07025c9c8e0702509cce0702449cee0702389d0e0702309d2e0702249d2e07021c9d4e0702149d4e07020c9d4e0702049d2e0701fc9d2e0701f49d0e0701f09cee0701e89cae0701e09c8e0701dc9c4e0701d49c07416e1cc5ac721679c4590701611bc57a6e173381c0dd5d1b8ddee070361706e37ab81c0d45c24d266d47db81c0d05ca4d266d480b81c0cb5d251286d483381c0c35eae170b359aa552954a9b5e16e07031188b65b29d4e6d588381c0c46229d4e6d48ab81c0a7539b4e32e07029d4e6d38f381c0a7539b8e44e07029d4e6e393b81c070295b81c071297b81c073299b81c07429bb81c07629db81c07729fb81c0792a1b81c07a2a3b81c07c2a5381c07d2a7381c07f2a8b81c0802aa381c0822abb81c0832ad381c0852aeb81c0872afb81c0892b0b81c08c2b2381c08e2b3381c0902b4381c0932b4b81c0962b5b81c0992b6381c09c2b7381c09f2b7b81c0a22b8381c0a62b8b81c0a92b9381c0ad2b9b81c0b12ba381c0b42ba381c0b92bab81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13851 :=
  Segment.checked (readColumns 128 0x1fee07012c9f4e0701289e8e0701289dce0702552a4a372b81c0ce672ed76954a9295ba4b16f12c5d2e0701309dee0701349e8e0701389eee07013c9f6e0701409fce070148a00e07014ca06e070154a0ae070158a0ce070160a10e070168a12e070170a14e070178a16e070180a16e07018ca16e070194a16e0701a0a16e0701a8a14e0701b4a12e0701c0a10e0701cca0ce0701d8a0ae0701e8a06e0701f4a02e0702089fee0702209fae07023c9f6e0702589f4e0702789f2e0702989f0e0702b49f0e0702d09f0e0702e49f0e0702f89eee0703089eee0703149ece07031c9eae070355aac937ab81c0d66b32cde8e070359accc379b81c0d76bb49a4cd479381c0d76bb4da6ce478b81c0d86c351a8d26933d5dee0703449dce0703489dae673381c0d3375b95cae070354dd2e472381c0d837338dc6e07036cc000000000190a0169a645b6951702445cae0702389d2e0702309dae0702289e2e0702249eae07021c9f0e0702189f8e0702189fee070214a06e070214a0ce070214a12e070214a18e070214a20e070218a24e07021ca2ae070220a30e070228a34e07022ca38e070234a3ee07023ca42e070240a46e070248a4ae070254a4ee07025ca52e070264a56e070270a5ae07027ca5ce070288a60e070294a64e0702a4a66e0702b0a690a85381c0b039b42e16e0702d4e6f0b85b81c0b939bc2e16e0702fce710c863d9ece0703152710c863d9ece07032d2710c863d9eceb75b81c0d459cc4a24eb29cbb8670e619c381c0d929c381c0d329c381c0ce29bb81c0ca29bb81c0c629b381c0c229ab81c0bf29a381c0bc299b81c0b9299381c0b6298b81c0b3298381c0b1297b81c0af296b81c0ad296381c0ab295b81c0a9294b81c0a7294381c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨48,64,160,192,32768,45056⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13995 :=
  Segment.checked (readColumns 128 0x264e07026ca60e070264a5ee07025ca5ae070258a56e070250a52e07024ca4ee070248a48e070244a44e070240a3ee070240a38e07023ca32e07023ca2ce07023ca28e07023ca22e07023ca1ae07023ca14e070240a0ee070240a08e070244a02e0702449fce0702489f4e07024c9eee0702509e6e0702589e0e07025c9d8e0702609d0e0702689c6e0702709b49d166a7c58ea21612985cce07037584b65b2a91dae07036986ae379381c0d6622c0dece07034988b337d381c0ce622d8dfae07032d88ba37fb81c0c8281381c0c7282381c0c7282b81c0c8283b81c0c9284381c0ca284b81c0cc284b81c0ce285381c0d0285381c0d3285381c0d5284b81c0d8283b81c0dc282b805feea100000000000612c8598a91692905ac9f16d2705b89816f2545be9217023c5c08d16fa2c5bc8816e2185b28416a20859a801641fc5887d15f9f05c8e0703757a7b376381c0da5ea71387a479381c0d65f271387a47bb81c0d2601e4df8e0703318278380381c0c6632e572ac561dd60ae0703198cb95caad5676584b81c0ab559d8e1ce0702ad5675389381c0ab559d4e2ce0702ad567638d381c07628fb81c077291b81c078293b81c079295b81c07a297b81c07b299b81c07c29bb81c07d29db81c07e29f381c07f2a1381c0802a3381c0812a4b81c0822a6381c0832a8381c0852a9381c0872aab81c0892abb81c08b2acb81c08d2ae381c08f2af381c0912b0381c0932b1381c0962b2381c0982b3381c09b2b3b81c09d2b4b81c0a02b5b81c0a32b6381c0a62b6b81c0aa2b7381c0ae2b7b81c0b22b7b81c0b62b8381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13879 :=
  Segment.checked (readColumns 128 0x80381c05027db81c04f27ab81c04f277381c04f272b81c0ce672f178984c13d5bc4f1701405d6e0701409e2e0701449ece0701489f4e07014c9fce070150a04e070154a0ae070158a10e070160a14e070164a1ae07016ca1ee070174a22e07017ca26e070180a2ae07018ca2ce070194a2ee07019ca30e0701a4a32e0701b0a34e0701b8a36e0701c4a38e0701cca38e0701d8a38e0701e4a3ae0701f0a3ae070200a36e070214a32e070224a2ce070238a24e07024ca1ae070260a10e070274a08e07028ca00e0702a09f8e0702b49f2e0702c89ece0702d89e8e0702ec9e4e0702fc9e2e07030c9e0e07031c9e0e0703289dee0703349dce07033c9dae0703489d6e07034c9d4e07036db6d5374381c0dc6e35cdcce0703689c8e070370800000000000001a8ac16f2905c8e07027c9d2e0702709dae0702649e2e07025c9eae0702549f2e07024c9f8e070248a00e070244a08e070244a0ee070240a16e070244a1ce070248a22e07024ca28e070250a2ee070254a34e070258a38e070260a3ee070264a42e07026ca46e070274a4ce07027ca50e070284a54e07028ca58e070294a5ce0702a0a60e0702aca64e0702b8a68e0702c4a6ae0702d4a6f0b85b81c0b939c43218e0702f4e750d86b81c0c239dc361ae07031ce770d86bd9ece0703352790e873ddeeeb75b81c0d659e39c67b1389ba8a7ae019eb81c0d629eb81c0d129eb81c0cc29eb81c0c829eb81c0c329eb81c0bf29e381c0bc29e381c0b829e381c0b529db81c0b129db81c0ae29d381c0ab29d381c0a829c381c0a629bb81c0a329b381c0a129ab81c09f29a381c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨48,64,160,192,45056,57344⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13290 :=
  Segment.checked (readColumns 128 0x95381c0a0294b81c09e293b81c09d292b81c09b291b81c09a291381c09928fb81c09828eb81c09728d381c09728c381c09728ab81c096289381c096287b81c096286381c097284b81c097283381c098281b81c098280381c09927eb81c09a27d381c09b27bb81c09c279b81c09e278381c09f276381c0a1274381c0a4272381c0a626faa45a6ad1602d04001cee0703709dce0703689e8e07035c9f0e0703549f8e07034c9fee070344a04e070340a0ae07033ca0ee07033ca14e07033ca16e07033ca1ae070340a1ee070344a20e070348a22e070350a22e070354a24e070360a24e070368a24e070374a24e118839861aef1833f04000000017aac162290592a016627059e98168a545a69316a2405aa8e16aa2c5a889169a1c5a485167a1059882163a005867f15f1f45767c15b1ec5cae070375627b376b81c0d8571ecde6e0703555a7a37c381c0d2569e8dfae07033d5e944a1e5204e07032d6079383b81c0c6591e0e16e0703016677388381c0c6632b1587748a381c0ab559d8e32e0702ad567638eb81c0ac561dce42e0702b15877393381c079295381c07a297381c07b299b81c07d29bb81c07e29db81c07f29fb81c0802a1b81c0812a3b81c0822a5b81c0832a7381c0842a9381c0862aab81c0872ac381c0892adb81c08b2aeb81c08d2b0381c08f2b1381c0912b2381c0932b3b81c0952b4b81c0972b5b81c0992b6b81c09b2b7381c09e2b8381c0a12b9381c0a42b9b81c0a72ba381c0aa2bab81c0ae2bb381c0b22bbb81c0b62bc381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13624 :=
  Segment.checked (readColumns 128 0x80381c04827db81c04827ab81c047277381c0944a11cdcae0703359aba5d251284756e91c5bc48175381c048278381c04927ab81c04a27d381c04b27eb81c04c280b81c04d282381c04e283b81c050284b81c051285b81c053287381c055287b81c056288b81c058289381c05a28a381c05d28ab81c05f28ab81c06128b381c06428b381c06628b381c06928b381c06c28b381c06f28ab81c07228a381c075289b81c079288b81c07e287381c082285381c087283b81c08d282381c092281381c09827fb81c09d27eb81c0a327db81c0a927cb81c0ae27c381c0b227bb81c0b727bb81c0bb27b381c0bf27ab81c0c227a381c0c5279b81c0c8278b81c0cb278381c0cd277381c0cf276b81c0d96cb44dd6e070369b4d4374381c0dc6e35cdcae07036c80000000000000019aa716c2805be9b172381c098274b81c095276b81c093278b81c09127ab81c09027cb81c08f27eb81c08e280381c08e282381c08e283b81c08f285381c090286b81c091288381c092289381c09328ab81c09428bb81c09628d381c09828e381c09a28fb81c09c290b81c09e291b81c0a0292b81c0a3293b81c0a6294b81c0a8295b81c0ac296381c0af29741e0ee0702cce5f0783b81c0b7398c2210e0702ece630884381c0c039942612f47a381c0c6499ca2511e8f42612f47a381c0cc699c2612f47a3a9d4e572b81c0d569a44220ec29a3bc668e719a381c0da29a381c0d429a381c0cf29a381c0cb29a381c0c729a381c0c329a381c0bf29a381c0bc299b81c0b9299b81c0b5299b81c0b2299381c0af298b81c0ad298381c0aa297b81c0a8297381c0a6296b81c0a4296381c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨48,64,128,160,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13395 :=
  Segment.checked (readColumns 128 0x8eb81c0aa28db81c0a928cb81c0a828bb81c0a728ab81c0a6289b81c0a6288381c0a5287381c0a6285b81c0a6284381c0a6282b81c0a7281381c0a827f381c0a927db81c0aa27c381c0ac27a381c0ae278b81c0b0276b81c0b3274b81c0b6272381c0ba26fb005a8ca1000000000073b81c0dc276b81c0d9278b81c0d727ab81c0d627c381c0d527db81c0d527eb81c0d527fb81c0d5280381c0d5280b81c0d5281381c0d6281381c0d6280bc1e0e874381c0d747ebb5cee070360dcce0703689cae07036c9c6e0703749c4e07037880192b11682a45a8a316ba785b49916e2545bc9216fa3c5c08d171381c08a271b81c088271b81c086272381c084272381c082272381c080272381c07e272381c07c271b81c07b271381c0792701e05c07616f1d45b87416c9c85ac711691c05986f1631bc5806e15d9b456a6d173381c0dc589b4de0e07035d5a6d37bb81c0d3551b4dfae070341526d381b81c0cc549b8e10e070321548c461b921ae070311588d469b9224e0702f95a8e471f8fc6e58bb81c0b558aa552a150a41207f3f9dcee6e88e381c0c4622a1506f490381c0a8541bce4ae0702a15070394b81c0a9549c4e5ce0702a55272399381c07529bb81c07729db81c07929fb81c07b2a1b81c07d2a3b81c07e2a5b81c0802a7b81c0812a9b81c0832ab381c0842ad381c0852aeb81c0872b0381c0892b1381c08a2b2b81c08c2b3b81c08e2b5381c0902b6381c0922b7381c0952b8381c0972b9381c09a2b9b81c09d2bab81c0a02bb381c0a32bbb81c0a72bcb81c0aa2bd381c0ad2bdb81c0b12bdb81c0b52be381c0b92beb81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13662 :=
  Segment.checked (readColumns 128 0x1fce07010c9f2e07010c9e8e0702452242377381c09148908dcae07035daecd66ae572924910d9b84316e90c5d2e0701109dee0701149e6e0701189eee07011c9f4e0701209fae0701249fee07012ca02e070130a06e070138a0ae070140a0ce070148a0ee070150a0ee070158a10e070160a10e070168a10e070174a0ee07017ca0ee070188a0ce070194a0ae0701a0a08e0701aca06e0701b8a02e0701c8a00e0701d49fee0701ec9fce0702009fae07021c9fae0702389f8e0702589fae07027c9fae07029c9f8e0702b89f8e0702cc9f8e0702e09f6e0702ec9f6e0702f89f4e0703049f2e070349a4c337c381c0d369b14deee070351a8c737b381c0d46a320deae070355aaca37a381c0d66b345a2cb479bb9dce974b81c0d76bb49a4cd6793a5d2e07033cde2e874381c0d1377b9dcee07034cdd8e673381c0d6373b81c0db20000000000060a7c5989716a24c5b68f1702305cae0702289d2e0702209dae0702189e2e0702149eae0702109f0e07020c9f8e07020c9fee07020ca04e07020ca0ce07020ca12e07020ca18e070214a1ce070218a22e07021ca26e070224a2ce070228a30e070230a34e070238a38e070240a3ee070248a42e070250a46e07025ca4ae070264a4ce070270a50e070280a52e07028ca56e07029ca590683381c0aa396c1a0ce0702b8e5d0783b81c0b3397c1e0ee0702e0e5f0783b81c0bd397c1e0ef379b81c0c3497c1e0ef379b81c0ca4984361aeb73381c0d449844220f02983c865eec197b81c0dd297b81c0d6297381c0d2297381c0cd296b81c0ca296b81c0c6296381c0c3295b81c0c0295381c0bd294b81c0bb294381c0b8293b81c0b6293381c0b4292b81c0b2291b81c0b0291381c0af290381c0ad28fb81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨48,64,160,192,57344,69632⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 12648 :=
  Segment.checked (readColumns 128 0x244e070298a40e070294a3ee07028ca3ae070288a36e070284a32e070280a2ee07027ca28e07027ca24e070278a1ee070278a1ae070278a14e07027ca0ee07027ca08e070280a02e0702809fce0702849f6e0702889f0e07028c9e8e0702949e2e07029c9dce0702a49d4e0702ac9cce0702b89c4e0702c49b8b71683044000001d0e0703709e0e0703649eae07035c9f4e0703549fce070350a04e07034ca0ce070348a12e070344a16e070344a1ce070344a20e070348a24e070348a28e07034ca2ce070350a2ee070358a32e07035ca34e070364a36e07036ca38e070374a38e118e394636eb18d3c462efa187c18400016eaa15ea8c5829e16226858e9716425059492165a3c5988d16622c5988916621c59686164a1058e821622045828015e9f85727d15a9f05647b1561ec5cce0703714c7b377381c0d7511f0deae0703513c7c37d381c0d14d9f4dfee070339327d382381c0cb4c9f8e12e070321347d386b81c0c44ea351a7d489381c0c04fa391c85429f162ce0702ed407b38db81c0b6511ece40e0702b54c9c4e245227b592381c0ae572552a7b494b81c0af57a592c7d496b81c0b0581fce62e0702c5628239b381c08429d381c08529fb81c0862a1b81c0872a3b81c0882a5b81c0882a7b81c0892a9b81c0892abb81c08a2ad381c08b2aeb81c08d2b0381c08e2b1b81c0902b3381c0922b4381c0932b5b81c0952b6b81c0972b7b81c0992b8b81c09b2b9b81c09d2bab81c09f2bbb81c0a22bcb81c0a42bd381c0a82bdb81c0ab2be381c0af2beb81c0b32bf381c0b72bfb81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13412 :=
  Segment.checked (readColumns 128 0x200e0701009f6e0701009eae0701009dce070241203f372b81c0d66b33198b85c241203f66e0fc5ba40175381c040278381c04127ab81c04227cb81c04327eb81c044280381c045281b81c046283381c048284381c049285381c04b286381c04d286b81c04e287b81c050288381c052288b81c055288b81c057289381c059289381c05c289381c05f288b81c061288b81c064288381c067287b81c06a287381c06e286381c072285381c077284381c07c283381c081282381c086281381c08c280381c09227fb81c09827f381c09e27eb81c0a427eb81c0a927e381c0ae27db81c0b327d381c0b727d381c0ba27c381c0bd27bb81c0c127b381c0c327a381c0c6279b81c0c8278b81c0cb277b81c0d76bb38ddae070365b2d1375381c0db6db54dcce471b81c0dd6eb690000000000000000194a2169a705b6971702505cae0702489d4e0702409dce0702389e4e0702349ece0702309f2e07022c9fae070230a00e070230a06e070234a0ce070238a12e07023ca18e070240a1ce070248a22e07024ca26e070254a2ce07025ca30e070264a34e07026ca3ae070274a3ce070280a40e07028ca44e070298a48e0702a4a4b0281381c0ad393c0e06e0702c4e510482381c0b539441208e0702e8e530482381c0bf394c1208f279381c0c5494c1208f279381c0cb49542e16ed73381c0d44954361af1295bcc656ee195b81c0de295b81c0d8295b81c0d3295b81c0cf295b81c0cb295b81c0c7295b81c0c4295b81c0c0295381c0bd295381c0ba295381c0b7295381c0b4294b81c0b2294381c0b0293b81c0ad293381c0ab292b81c0aa291b81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨48,64,128,160,69632,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 12796 :=
  Segment.checked (readColumns 128 0x226e0702c8a22e0702c4a1ee0702c0a1ae0702c0a16e0702bca12e0702bca0ce0702bca06e0702bca00e0702c09fae0702c49f2e0702cc9eae0702d09e2e0702d89dae0702e49d2e0702f09c8e0703009bac6100000000000000074381c0db277381c0d8279b81c0d627bb81c0d527db81c0d427f381c0d3280b81c0d3281b81c0d3282b81c0d3283b81c0d4284b81c0d4285381c0d5285bd5eaea75395cae070359616f57aba9d4e572b81c0d7585bbdcee070364e14f672b81c0da383bfdc8e070370dc4e07037897eb51652a45a0a2169a745ac9916c2545b29116da345b88b16ea205bc8616f2105be8216fa005be7e16f9f05be7b16f1e45bc7816e9d85b87516d1d05b07316b1c85a8711689c059a6f1641b85866d15e9b45706c1599b055a6c173b81c0db541b0de2e070359466d37c381c0d24f9b8dfee07033d366f382381c0cb4c9bce14e0703212e70387b81c0c54b9c4e28e0703052e7238cb81c0bd4ca190c7348f381c0b84d21d0e7d3e9cd646e0702cd3674394381c0ad4ea6d36984c24d2689449d1e58e07028d40964b22d1675598b81c0ac56249247849ab81c0ae572552a7b49d381c0b058200e7ce0702cd66853a1b81c0872a3b81c0892a5b81c0892a7b81c08a2a9b81c08a2abb81c08a2adb81c08b2afb81c08b2b1381c08c2b2b81c08e2b4381c08f2b5b81c0902b6b81c0922b8381c0932b9381c0952ba381c0982bb381c09a2bc381c09d2bd381c09f2bdb81c0a22beb81c0a52bf381c0a82c0381c0ab2c0b81c0af2c1381c0b22c1b81c0b62c1b81c0b92c2381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13483 :=
  Segment.checked (readColumns 128 0x1fce0700ec9f2e0700ec9e8e0702391c3b376b81c0b75ba391c3b472b81c0d66b33198b75ba391c3b66d8ec5b83b174b81c03c277381c03d279b81c03e27b381c03f27cb81c04027e381c04127f381c043280381c044281381c046281b81c047282381c049282381c04b282b81c04d282b81c050282b81c052282b81c055282381c057282381c05a281b81c05d281381c060280b81c063280b81c066280381c06a280381c06e280381c07327fb81c079280381c07f280381c087280381c08f280b81c098280b81c0a0280381c0a8280381c0ad280381c0b227fb81c0b527fb81c0b827f381c0bb27eb81c0cf67af4df8e070341a0bf37db81c0d168b04df4e070349a4c337cbc9e4ec76381c0d369b155f2ec76381c0d46a31d1eeeb75b81c0d56ab251eceb75b81c0d66b32d1e8ea75381c0d76bb391e4e974b81c0d96cb55aad157739dcee070369b4d4474381c0da20000000000005da7458e951682405ae8c16e2245c4e07021c9cce0702149d4e0702109dce07020c9e4e0702089eae0702049f2e0702049f8e0702009fee070204a06e070204a0ce070208a10e07020ca16e070210a1ae070218a20e07021ca24e070224a28e07022ca2ce070234a32e07023ca36e070248a3ae070250a3ee07025ca40e070268a44e070274a46e070284a490281381c0a4392c0a04e0702a0e4d0381b81c0ad393c0e06e0702c4e4f0381b81c0b639340e06e0702f0e4d0381bc5e2e07030924d148a40e06f178b81c0ca59343218f272b81c0d34933dc64cf8192bcc64ae4192381c0db292381c0d6292381c0d2291b81c0ce291b81c0cb291381c0c8290b81c0c5290381c0c328fb81c0c028f381c0be28eb81c0bc28e381c0ba28db81c0b928cb81c0b728c381c0b528b381c0b428ab81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨48,64,160,192,69632,75776⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13630 :=
  Segment.checked (readColumns 128 0x8eb81c0aa28e381c0a828d381c0a728c381c0a528bb81c0a428ab81c0a3289381c0a3288381c0a2286b81c0a2285b81c0a2284381c0a2282b81c0a2281381c0a327fb81c0a327e381c0a427cb81c0a527b381c0a6279381c0a8277b81c0a9275b81c0ab274381c0ad272381c0b026facc5b2b816730040000001d4e07036c9e4e07035c9f2e0703549fce07034ca06e070348a0ee070344a14e070344a1ce070340a22e070340a28e070344a2ce070344a32e070348a36e07034ca3ae070350a3ee070358a42e070360a44e070364a48e07036ca4ae070378a4ce119339064ce91933b864af31923e463f025a2a8974a315ea7c5809b161a5c58a94163a445908e1652305968a165a2059886166210598821662005967e1659f45927b1641e858c791619dc5807615e9d45727415a9cc55e73174381c0db549ccde4e070355487437cb81c0d1501d0dfee0703353875382381c0ca4d1d4e12e0703193275387b81c0c34c9d8e26e0702fd347638c381c0bb4ea25127548eb81c0b650a2d1675491381c0af531d4e4ee0702a95474396381c0aa551d0e60e0702ad567539ab81c0ab559d8e72e0702b1587839f381c0ad569e8e86e0702b95c7c3a3b81c07e2a5b81c0802a8381c0812aa381c0832ac381c0842adb81c0852afb81c0862b1381c0882b2b81c08a2b4381c08c2b5b81c08d2b7381c08f2b8381c0912b9381c0932bab81c0952bbb81c0972bcb81c0992bdb81c09c2beb81c09e2bfb81c0a12c0381c0a32c1381c0a72c1b81c0aa2c2381c0ae2c2b81c0b22c3381c0b62c3b81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13923 :=
  Segment.checked (readColumns 128 0x200e0700e49f6e0700e09eae0702311838377b81c0b65b2311838472b81c0d66b32d96b65b231183866e0e05ba38175381c039278381c03927ab81c03a27cb81c03b27eb81c03c280381c03d281b81c03e282b81c040284381c041285381c043286381c044286b81c046287381c048287b81c04a288381c04c288b81c04f288b81c051288b81c053288b81c056288b81c059288381c05b288381c05e287b81c061287381c064286b81c068286381c06d285381c071284b81c076284381c07b283b81c081283381c086283381c08c282b81c092282b81c098282381c09d281b81c0a3281381c0a7280b81c0ac280381c0b027f381c0b427eb81c0b727db81c0ba27cb81c0bd27c3c9e4ec76381c0c147b3c1e0eb75b81c0c447a3bddeea75381c0d46a31d5e2e874381c0d66b32d1dae673381c0d86c3411cee070371b8d730000000000000005f2885909a1682545ae9116ea385c4e0702309cce07022c9d6e0702249dee0702209e6e07021c9ece07021c9f4e07021c9fae070220a00e070224a06e070228a0ce07022ca12e070230a16e070238a1ce07023ca20e070244a26e07024ca2ae070254a2ee07025ca34e070268a36e070274a3ae070280a3ee07028ca410080381c0a639140602e0702a8e470180b81c0ae39240a04e0702c8e490281381c0b739240a04e0702f4e4902813c5e2e07030d24b1389c0a04f178b81c0ca592c2a14f073381c0d34933d864ef5193bbc64ee2193b81c0da293b81c0d5293b81c0d1293b81c0cd293b81c0c9293b81c0c6293b81c0c3293381c0c0293381c0bd293381c0ba292b81c0b7292b81c0b5292381c0b3291b81c0b1290b81c0af290381c0ad28fb81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨48,64,160,192,75776,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13338 :=
  Segment.checked (readColumns 128 0x232e0702b4a2ee0702b0a2ae0702aca28e0702a4a24e0702a0a20e07029ca1ae07029ca16e07029ca10e07029ca0ce07029ca06e07029ca00e07029c9fae0702a09f4e0702a49ece0702a89e6e0702ac9e0e0702b49d8e0702bc9d0e0702c49c8e0702cc9c0b716d2ec5a0c3100000000075381c0db279b81c0d727d381c0d427fb81c0d3282381c0d2284381c0d1286381c0d0288381c0d0289b81c0d028b381c0d128cb81c0d128db81c0d228f381c0d3290381c0d5291381c0d6292381c0d8293381c0da293b81c0dc294b81c0de295384654e4195ba0654ed1953c8652f75c290a4cff5e27ca3d095f26c9809816125458892162a3c58c8d16422859088164a185928516520c594811649fc5927e1641f058e7b1631e8588781611dc57e7615e1d45727415a9cc562721559c85d0e07036d4a73379b81c0d54f9d0df4e0703413475380381c0cc4b1d8e0ae0703252677385b81c0c5481e0e20e0703091c7938ab81c0bf471e4e34e0702ed1e7938fb81c0b7491e4e48e0702cd2e88441e5252e0702b53678396b81c0a64f1e0e64e0702b1589f4fa49247859bb81c0ad56a4d267949db81c0ae572552a7b4a0381c0af579f8e8ae0702c562823a4b81c0842a7381c0862a9381c0872ab381c0882ad381c0882af381c0892b1381c0892b2b81c08b2b4381c08d2b5b81c08e2b7381c0902b8b81c0912b9b81c0932bb381c0952bc381c0962bd381c0982be381c09a2bf381c09d2c0381c09f2c1381c0a12c2381c0a42c2b81c0a72c3381c0ab2c4381c0af2c4b81c0b22c4b81c0b72c5381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13819 :=
  Segment.checked (readColumns 128 0x200e0700d49f6e0700d49eae0702291434377b81c0b55aa291434472b81c0d66b32d96b55aa29143466d8d05ba34174b81c035277b81c03527a381c03627cb81c03727e381c03827fb81c039281381c03a282b81c03c283b81c03d284b81c03f285b81c041286381c042286b81c044287381c046287b81c049287b81c04b287b81c04d287b81c050287b81c052287b81c055287381c058287381c05b286b81c05e286381c061286381c065285b81c069284b81c06e284b81c073284381c078284381c07d283b81c083283b81c089283b81c08f283381c095283381c09b282b81c0a0282381c0a5281b81c0a9280b81c0ad280381c0b127f381c0b527ebe5f2f57abb9dce0702e15f6e0702ec9f2f2793b1d8e0702f91f0f2793b1d8e0703091eaea75381c0d369b151e4e974b81c0d56ab291dce773b81c0d86c33d1d0e472381c0dc6e35d00000000000000016aa6161a6c59895169a445b28e16f2305c6e0702289cee0702209d8e07021c9e0e0702189e6e0702189eee0702189f4e07021c9fae07021ca00e070220a06e070224a0ce07022ca12e070230a16e070238a1ce070240a20e070248a24e070250a2ae070258a2ee070264a32e07026ca34e070278a38e070288a3afe7f381c0a538f3fdfee0702a4e3eff7fb81c0ad38fbfdfee0702c8e410080381c0b638fbfdfee0702f0e3eff7fbbddee07030923f0f87bfdfeef77b81c0c959042a14f572b81c0d3490be8642f8190bcc642e6190b81c0dd291381c0d8291381c0d3291381c0cf291381c0cc291381c0c9291381c0c5291381c0c2290b81c0c0290b81c0bd290b81c0ba290381c0b828fb81c0b628f381c0b428eb81c0b228db81c0b028d381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨48,64,128,192,32768,81920⟩ := (cutF 57344 (cutB 160 (cutF 45056 b0_ok b1_ok) (cutF 45056 b2_ok b3_ok)) (cutF 69632 (cutB 160 b4_ok b5_ok) (cutB 160 b6_ok (cutF 75776 b7_ok b8_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
