import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EHP
def cubicPhaseTest (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * Real.cos (2 * θ) - 4 * h ^ 6


def cubicEvenSlice (n α f θ h : ℝ) : ℝ :=
  4/27*Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))^3 +
  h^2*((f*Real.sin (2*θ))^2-4/3*(f*Real.sin ((n-2)*θ+α))^2) +
  4*h^4*f*Real.cos (2*θ)-4*h^6


end EHP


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

structure Column where
  slopeEnd : ℕ
  bands : List Band
  deriving Inhabited

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.eval (p : Cubic) (t : ℤ) : ℤ := p.a+t*(p.b+t*(p.c+t*p.d))
def Cubic.deriv (p : Cubic) (t : ℤ) : ℤ := p.b+t*(2*p.c+3*p.d*t)

/-- The four Bernstein coefficients multiplied by three. The polynomial's
argument is the square of the height in grid units. -/
def Cubic.positive (p : Cubic) (w : Band) : Bool :=
  let l : ℤ := (w.lo:ℤ)^2
  let r : ℤ := (w.hi:ℤ)^2
  let v := 3*p.eval l
  let u := 3*p.eval r
  decide (0<v ∧ 0<v+(r-l)*p.deriv l ∧ 0<u-(r-l)*p.deriv r ∧ 0<u)

structure Vertex where
  poly : Cubic
  slopeLo : ℤ

def scale : ℤ := 27*65536^4*60000

def vertex (samples : ℕ→ℤ) (i k : ℕ) : Vertex :=
  let y := QuinticSineGrid.span samples (5*k+2*i)
  let j := QuinticSineGrid.span samples (3*k+2*i)
  let z := QuinticSineGrid.span samples (2*k)
  let c := QuinticSineGrid.span samples (2*k+256)
  let j₂ := j.square
  let a₀ := 4*60000*(y.mul (j.mul j₂)).lo-12*27*65536^4
  let a₁ := 9*65536^2*60000*(3*z.square.lo-4*j₂.hi)-30*27*65536^4
  let a₂ := 4*27*65536^3*60000*c.lo-5*27*65536^4
  ⟨⟨a₀*512^6,a₁*512^4,a₂*512^2,-4*scale⟩,(y.mul j).lo⟩

def vertices (samples : ℕ→ℤ) (i k : ℕ) : List Vertex :=
  [vertex samples i k,vertex samples (i+1) k,vertex samples i (k+1),vertex samples (i+1) (k+1)]

def Vertex.slopeCheck (v : Vertex) (m : ℕ) : Bool :=
  decide (7500*65536^2*(m:ℤ)^2 < 512^2*(2500*v.slopeLo-65536^2))

def bandsCheck (vs : List Vertex) (prev : ℕ) : List Band → Bool
  | [] => true
  | w :: ws =>
    decide (prev ≤ w.lo ∧ w.lo<w.hi) && vs.all (fun v=>v.poly.positive w) && bandsCheck vs w.hi ws

def columnCheck (samples : ℕ→ℤ) (i k : ℕ) (c : Column) : Bool :=
  let vs := vertices samples i k
  (c.slopeEnd==0 || vs.all (fun v=>v.slopeCheck c.slopeEnd)) && bandsCheck vs 0 c.bands

def blockCheck (samples : ℕ→ℤ) (i k : ℕ) : List Column → Bool
  | [] => true
  | c :: cs => columnCheck samples i k c && blockCheck samples i (k+1) cs

def bandUnits (ws : List Band) := (ws.map (fun w=>w.hi-w.lo)).sum
def columnUnits (c : Column) := c.slopeEnd + bandUnits c.bands
def blockUnits (cs : List Column) := (cs.map columnUnits).sum

/-- Each leaf checks adjacent angular columns; joins concatenate contiguous
segments and add their independently certified amounts of area. -/
inductive Segment (samples : ℕ→ℤ) (i : ℕ) : ℕ→ℕ→ℕ→Prop where
  | checked (k n u : ℕ) (cs : List Column) (ok : blockCheck samples i k cs=true)
      (endpoint : k+cs.length=n) (width : blockUnits cs=u) : Segment samples i k n u
  | join {k m n u v : ℕ} : Segment samples i k m u → Segment samples i m n v →
      Segment samples i k n (u+v)

end EHP.Certificates.QuinticPaired

noncomputable section
open Set
namespace EHP.Certificates.QuinticPaired

def Cubic.value (p : Cubic) (t : ℝ) : ℝ := p.a+t*(p.b+t*(p.c+t*p.d))
def Cubic.slope (p : Cubic) (t : ℝ) : ℝ := p.b+t*(2*p.c+3*p.d*t)

private theorem cast_eval (p : Cubic) (l : ℤ) : ((p.eval l:ℤ):ℝ)=p.value l := by
  simp [Cubic.eval,Cubic.value]

private theorem cast_deriv (p : Cubic) (l : ℤ) : ((p.deriv l:ℤ):ℝ)=p.slope l := by
  simp [Cubic.deriv,Cubic.slope]

/-- A positive Bernstein expansion certifies the whole interval, including
both endpoints. -/
theorem Cubic.positive_sound (p : Cubic) (w : Band) (hw : w.lo<w.hi)
    (hp : p.positive w=true) {x : ℝ} (hx : x∈Icc ((w.lo:ℝ)^2) ((w.hi:ℝ)^2)) :
    0<p.value x := by
  let l : ℤ := (w.lo:ℤ)^2
  let r : ℤ := (w.hi:ℤ)^2
  have hv : 0<3*p.eval l ∧ 0<3*p.eval l+(r-l)*p.deriv l ∧
      0<3*p.eval r-(r-l)*p.deriv r ∧ 0<3*p.eval r := of_decide_eq_true hp
  have H : 0<3*p.value (l:ℝ) ∧ 0<3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ) ∧
      0<3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ) ∧ 0<3*p.value (r:ℝ) := by
    simp only [←cast_eval,←cast_deriv]
    exact_mod_cast hv
  have hx' : x∈Icc (l:ℝ) (r:ℝ) := by simpa only [l,r,Int.cast_pow,Int.cast_natCast] using hx
  have hrl : (l:ℝ)<r := by
    simp only [l,r,Int.cast_pow,Int.cast_natCast]
    exact pow_lt_pow_left₀ (by exact_mod_cast hw) (by positivity) (by decide)
  rcases H with ⟨v₀,v₁,v₂,v₃⟩
  rcases hx'.2.lt_or_eq with hr | rfl
  · have hu := sub_pos.mpr hr
    have ht := sub_nonneg.mpr hx'.1
    have V : 0 < 3*p.value (l:ℝ)*((r:ℝ)-x)^3 +
        3*(3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ))*((r:ℝ)-x)^2*(x-l) +
        3*(3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ))*((r:ℝ)-x)*(x-l)^2 +
        3*p.value (r:ℝ)*(x-l)^3 := by positivity
    have he : 3*((r:ℝ)-l)^3*p.value x =
        3*p.value (l:ℝ)*((r:ℝ)-x)^3 +
        3*(3*p.value (l:ℝ)+((r:ℝ)-l)*p.slope (l:ℝ))*((r:ℝ)-x)^2*(x-l) +
        3*(3*p.value (r:ℝ)-((r:ℝ)-l)*p.slope (r:ℝ))*((r:ℝ)-x)*(x-l)^2 +
        3*p.value (r:ℝ)*(x-l)^3 := by
      simp only [Cubic.slope,Cubic.value]; ring
    rw [←he] at V
    by_contra! hn
    exact V.not_ge (mul_nonpos_of_nonneg_of_nonpos (by have := sub_pos.mpr hrl; positivity) hn)
  · linarith only [v₃]

end EHP.Certificates.QuinticPaired


noncomputable section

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

theorem positive_on_interval_of_endpoint_bounds (f f₁ f₂ : ℝ → ℝ) (a b M m : ℝ)
    (hab : a < b) (hM : 0  ≤  M)
    (hc : ContinuousOn f (Set.Icc a b))
    (h₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, f₂ x  ≤  M)
    (ha : m  ≤  f a) (hb : m  ≤  f b) (hm : M * (b - a) ^ 2 / 8 < m) :
    ∀ x ∈ Set.Icc a b, 0 < f x := by
  intro x hx
  let t := (x - a) / (b - a)
  have hwidth : 0 < b - a := sub_pos.mpr hab
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hx.1) hwidth.le, ?_⟩
    exact (div_le_one hwidth).mpr (by linarith [hx.2])
  have heq : (1 - t) * a + t * b = x := by
    dsimp [t]
    field_simp
    ring
  have hlower := interpolation_lower_bound f f₁ f₂ a b M t hab.le hM ht hc h₁ h₂ hbound
  rw [heq] at hlower
  have hweights : m  ≤  (1 - t) * f a + t * f b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]
  linarith

end EHP


noncomputable section

namespace EHP

/-- Global bounds with explicit first and second derivatives. These
witnesses make the interpolation error depend on analytic proofs. -/
def HasSecondBounds (f : ℝ → ℝ) (A B C : ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ,
    (∀ x, HasDerivAt f (f₁ x) x) ∧ (∀ x, HasDerivAt f₁ (f₂ x) x) ∧
    ∀ x, |f x|  ≤  A ∧ |f₁ x|  ≤  B ∧ |f₂ x|  ≤  C

theorem HasSecondBounds.nonneg {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) : 0  ≤  A ∧ 0  ≤  B ∧ 0  ≤  C := by
  obtain ⟨f₁, f₂, _, _, hb⟩ := hf
  exact ⟨(abs_nonneg _).trans (hb 0).1,
    (abs_nonneg _).trans (hb 0).2.1, (abs_nonneg _).trans (hb 0).2.2⟩

theorem HasSecondBounds.mono {f : ℝ → ℝ} {A B C A' B' C' : ℝ}
    (hf : HasSecondBounds f A B C) (hA : A  ≤  A') (hB : B  ≤  B') (hC : C  ≤  C') :
    HasSecondBounds f A' B' C' := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact ⟨f₁, f₂, h₁, h₂, fun x => ⟨(hb x).1.trans hA, (hb x).2.1.trans hB,
    (hb x).2.2.trans hC⟩⟩

theorem HasSecondBounds.add {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : HasSecondBounds f A B C) (hg : HasSecondBounds g D E F) :
    HasSecondBounds (fun x => f x + g x) (A + D) (B + E) (C + F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x + g₁ x, fun x => f₂ x + g₂ x,
    fun x => (hf₁ x).fun_add (hg₁ x), fun x => (hf₂ x).fun_add (hg₂ x), ?_⟩
  intro x
  exact ⟨(abs_add_le _ _).trans (add_le_add (hfb x).1 (hgb x).1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.1 (hgb x).2.1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.2 (hgb x).2.2)⟩

theorem HasSecondBounds.const_mul {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (c : ℝ) :
    HasSecondBounds (fun x => c * f x) (|c| * A) (|c| * B) (|c| * C) := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  refine ⟨fun x => c * f₁ x, fun x => c * f₂ x,
    fun x => (h₁ x).const_mul c, fun x => (h₂ x).const_mul c, ?_⟩
  intro x
  simp only [abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hb x).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.2 (abs_nonneg _)⟩

theorem HasSecondBounds.mul {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : HasSecondBounds f A B C) (hg : HasSecondBounds g D E F) :
    HasSecondBounds (fun x => f x * g x) (A * D) (B * D + A * E)
      (C * D + 2 * B * E + A * F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x * g x + f x * g₁ x,
    fun x => (f₂ x * g x + f₁ x * g₁ x) + (f₁ x * g₁ x + f x * g₂ x),
    fun x => (hf₁ x).fun_mul (hg₁ x),
    fun x => ((hf₂ x).fun_mul (hg₁ x)).fun_add ((hf₁ x).fun_mul (hg₂ x)), ?_⟩
  intro x
  have hm {a b A B : ℝ} (ha : |a|  ≤  A) (hb : |b|  ≤  B) : |a * b|  ≤  A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine ⟨hm (hfb x).1 (hgb x).1, ?_, ?_⟩
  · exact (abs_add_le _ _).trans
      (add_le_add (hm (hfb x).2.1 (hgb x).1) (hm (hfb x).1 (hgb x).2.1))
  · calc
      _  ≤  (|f₂ x * g x| + |f₁ x * g₁ x|) + (|f₁ x * g₁ x| + |f x * g₂ x|) :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _  ≤  (C * D + B * E) + (B * E + A * F) :=
        add_le_add (add_le_add (hm (hfb x).2.2 (hgb x).1) (hm (hfb x).2.1 (hgb x).2.1))
          (add_le_add (hm (hfb x).2.1 (hgb x).2.1) (hm (hfb x).1 (hgb x).2.2))
      _ = _ := by ring

theorem hasSecondBounds_const (c : ℝ) : HasSecondBounds (fun _ : ℝ => c) |c| 0 0 := by
  exact ⟨fun _ => 0, fun _ => 0, fun _ => hasDerivAt_const _ _,
    fun _ => hasDerivAt_const _ _, fun _ => by simp⟩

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

theorem hasSecondBounds_cos_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.cos (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => -k * Real.sin (k * x + b), fun x => -k ^ 2 * Real.cos (k * x + b), ?_, ?_, ?_⟩
  · intro x
    convert (Real.hasDerivAt_cos (k * x + b)).comp x (ha x) using 1 <;>
      (first | rfl | (simp only [Function.comp_def, neg_mul] <;> ring) | ring)
  · intro x
    convert ((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).const_mul (-k) using 1 <;>
      (first | rfl | (simp only [Function.comp_def, neg_mul] <;> ring) | ring)
  · intro x
    refine ⟨Real.abs_cos_le_one _, ?_, ?_⟩
    · rw [abs_mul, abs_neg]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (sq_nonneg k)

/-- Products of bounded trigonometric factors have second derivative
bounded by the square of the sum of their absolute frequencies. -/
theorem HasSecondBounds.mul_frequency {f g : ℝ → ℝ} {k l : ℝ}
    (hf : HasSecondBounds f 1 k (k ^ 2)) (hg : HasSecondBounds g 1 l (l ^ 2)) :
    HasSecondBounds (fun x => f x * g x) 1 (k + l) ((k + l) ^ 2) := by
  convert hf.mul hg using 1 <;> ring

theorem hasSecondBounds_sin_sq_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.sin (k * x + b) ^ 2) 1 |k| (2 * k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.sin (2 * (k * x + b)),
    fun x => 2 * k ^ 2 * Real.cos (2 * (k * x + b)), ?_, ?_, ?_⟩
  · intro x
    convert ((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).fun_pow 2 using 1 <;>
      (first | rfl | (simp only [Function.comp_def, Real.sin_two_mul] <;> ring) | ring)
  · intro x
    convert ((Real.hasDerivAt_sin (2 * (k * x + b))).comp x ((ha x).const_mul 2)).const_mul k using 1 <;>
      (first | rfl | (simp only [Function.comp_def] <;> ring) | ring)
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.sin_sq_add_cos_sq (k * x + b), sq_nonneg (Real.cos (k * x + b))]
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * (k * x + b))) (abs_nonneg k)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0  ≤  2 * k ^ 2)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * (k * x + b)))
        (show 0  ≤  2 * k ^ 2 by positivity)

theorem HasSecondBounds.interpolation {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (a b t : ℝ) (hab : a  ≤  b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * f a + t * f b - C * (b - a) ^ 2 / 8  ≤  f ((1 - t) * a + t * b) := by
  have hC := hf.nonneg.2.2
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact interpolation_lower_bound f f₁ f₂ a b C t hab hC ht
    (continuous_iff_continuousAt.mpr (fun x => (h₁ x).continuousAt)).continuousOn
    (fun x _ => h₁ x) (fun x _ => h₂ x)
    (fun x _ => (le_abs_self _).trans (hb x).2.2)

end EHP


noncomputable section

namespace EHP

def cubicAngularError (n f g r : ℝ) : ℝ :=
  (4 * n - 6) ^ 2 * (g ^ 2 + 4 * f ^ 3 / 27) +
  2 * (2 * n - 1) ^ 2 * f * g * r +
  (8 + 8 / 3 * (n - 2) ^ 2) * f ^ 2 * r ^ 2 +
  (4 * n - 6) ^ 2 * g * r ^ 3 + 16 * f * r ^ 4

theorem cubicAngularError_nonneg (n f g r : ℝ) (hf : 0  ≤  f) (hg : 0  ≤  g) (hr : 0  ≤  r) :
    0  ≤  cubicAngularError n f g r := by unfold cubicAngularError; positivity

theorem cubicAngularError_mono (n f g r F G R : ℝ)
    (hf : 0  ≤  f) (hg : 0  ≤  g) (hr : 0  ≤  r) (hF : f  ≤  F) (hG : g  ≤  G) (hR : r  ≤  R) :
    cubicAngularError n f g r  ≤  cubicAngularError n F G R := by
  have hF0 : 0  ≤  F := hf.trans hF
  have hG0 : 0  ≤  G := hg.trans hG
  have hR0 : 0  ≤  R := hr.trans hR
  unfold cubicAngularError
  gcongr

/-- The angular second-derivative bound is proved term by term, with the
sharper bound for squared sine factors required by the certificate constants. -/
theorem cubicPhase_angular_bounds (n α β f g h : ℝ) (hn : 4  ≤  n) (hf : 0  ≤  f) (hg : 0  ≤  g) :
    ∃ A B : ℝ, HasSecondBounds (fun θ : ℝ => cubicPhaseTest n α β f g θ h)
      A B (cubicAngularError n f g |h|) := by
  have s₀ : HasSecondBounds (fun θ : ℝ => Real.sin (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n by linarith)] using hasSecondBounds_sin_affine n α
  have s₁ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 2) * θ + α)) 1 (n - 2) ((n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n - 2 by linarith)] using hasSecondBounds_sin_affine (n - 2) α
  have s₂ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 3) * θ + (α + β))) 1 (n - 3) ((n - 3) ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n - 3 by linarith)] using hasSecondBounds_sin_affine (n - 3) (α + β)
  have s : HasSecondBounds (fun θ : ℝ => Real.sin (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using hasSecondBounds_sin_affine 2 0
  have c₀ : HasSecondBounds (fun θ : ℝ => Real.cos (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n by linarith)] using hasSecondBounds_cos_affine n α
  have c : HasSecondBounds (fun θ : ℝ => Real.cos (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using hasSecondBounds_cos_affine 2 0
  have sqs : HasSecondBounds (fun θ : ℝ => Real.sin (2 * θ) ^ 2) 1 2 (2 * 2 ^ 2) := by
    simpa using hasSecondBounds_sin_sq_affine 2 0
  have sqs₁ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 2) * θ + α) ^ 2)
      1 (n - 2) (2 * (n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0  ≤  n - 2 by linarith)] using
      hasSecondBounds_sin_sq_affine (n - 2) α
  have t₀ := ((s₀.mul_frequency s₀).mul_frequency (s₂.mul_frequency s₂)).const_mul (g ^ 2)
  have t₁ := (s₀.mul_frequency (s₁.mul_frequency (s₁.mul_frequency s₁))).const_mul (4 / 27 * f ^ 3)
  have t₂ := ((s.mul_frequency s₀).mul_frequency s₂).const_mul (2 * h * f * g)
  have t₃ := sqs.const_mul (h ^ 2 * f ^ 2)
  have t₄ := sqs₁.const_mul (-4 / 3 * h ^ 2 * f ^ 2)
  have t₅ := (c₀.mul_frequency s₂).const_mul (4 * h ^ 3 * g)
  have t₆ := c.const_mul (4 * h ^ 4 * f)
  have t₇ := hasSecondBounds_const (-4 * h ^ 6)
  have H := ((((((t₀.add t₁).add t₂).add t₃).add t₄).add t₅).add t₆).add t₇
  have HC : (|g ^ 2| * (n + n + (n - 3 + (n - 3))) ^ 2 +
      |4 / 27 * f ^ 3| * (n + (n - 2 + (n - 2 + (n - 2)))) ^ 2 +
      |2 * h * f * g| * (2 + n + (n - 3)) ^ 2 + |h ^ 2 * f ^ 2| * (2 * 2 ^ 2) +
      |-4 / 3 * h ^ 2 * f ^ 2| * (2 * (n - 2) ^ 2) +
      |4 * h ^ 3 * g| * (n + (n - 3)) ^ 2 + |4 * h ^ 4 * f| * 2 ^ 2 + 0) =
      cubicAngularError n f g |h| := by
    simp only [cubicAngularError, abs_mul, abs_div, abs_pow, abs_of_nonneg hf,
      abs_of_nonneg hg, abs_neg]
    norm_num
    ring
  rw [HC] at H
  have HF : (fun x : ℝ =>
      g ^ 2 * (Real.sin (n * x + α) * Real.sin (n * x + α) *
        (Real.sin ((n - 3) * x + (α + β)) * Real.sin ((n - 3) * x + (α + β)))) +
      4 / 27 * f ^ 3 * (Real.sin (n * x + α) * (Real.sin ((n - 2) * x + α) *
        (Real.sin ((n - 2) * x + α) * Real.sin ((n - 2) * x + α)))) +
      2 * h * f * g * (Real.sin (2 * x) * Real.sin (n * x + α) * Real.sin ((n - 3) * x + (α + β))) +
      h ^ 2 * f ^ 2 * Real.sin (2 * x) ^ 2 + -4 / 3 * h ^ 2 * f ^ 2 * Real.sin ((n - 2) * x + α) ^ 2 +
      4 * h ^ 3 * g * (Real.cos (n * x + α) * Real.sin ((n - 3) * x + (α + β))) +
      4 * h ^ 4 * f * Real.cos (2 * x) + -4 * h ^ 6) =
      (fun θ : ℝ => cubicPhaseTest n α β f g θ h) := by
    funext θ
    dsimp [cubicPhaseTest]
    simp only [add_assoc]
    ring
  rw [HF] at H
  exact ⟨_, _, H⟩

theorem cubicPhase_angular_interpolation (n α β f g F G h r a b t : ℝ)
    (hn : 4  ≤  n) (hf : 0  ≤  f) (hg : 0  ≤  g) (hF : f  ≤  F) (hG : g  ≤  G)
    (hr : |h|  ≤  r) (hab : a  ≤  b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * cubicPhaseTest n α β f g a h + t * cubicPhaseTest n α β f g b h -
      cubicAngularError n F G r * (b - a) ^ 2 / 8  ≤ 
    cubicPhaseTest n α β f g ((1 - t) * a + t * b) h := by
  obtain ⟨A, B, H⟩ := cubicPhase_angular_bounds n α β f g h hn hf hg
  exact (H.mono le_rfl le_rfl
    (cubicAngularError_mono n f g |h| F G r hf hg (abs_nonneg h) hF hG hr)).interpolation a b t hab ht

end EHP


noncomputable section

namespace EHP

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

def InClosedBox {ι : Type*} (a b x : ι → ℝ) : Prop :=
  ∀ i, x i ∈ Set.Icc (a i) (b i)

def IsBoxVertex {ι : Type*} (a b x : ι → ℝ) : Prop :=
  ∀ i, x i = a i ∨ x i = b i

theorem inClosedBox_update {ι : Type*} [DecidableEq ι] (a b x : ι → ℝ)
    (hx : InClosedBox a b x) (i : ι) (t : ℝ) (ht : t ∈ Set.Icc (a i) (b i)) :
    InClosedBox a b (Function.update x i t) := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa using ht
  · simpa only [Function.update_of_ne hji] using hx j

/-- Tensor interpolation transfers a lower bound at every vertex to the
whole closed box. The accumulated error is a sum, not an unchecked sample
margin. Degenerate coordinate intervals are permitted. -/
theorem closed_box_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (a b E : ι → ℝ) (m : ℝ)
    (hab : ∀ i, a i  ≤  b i) (hE : ∀ i, 0  ≤  E i)
    (hinterp : ∀ x, InClosedBox a b x → ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * f (Function.update x i (a i)) + t * f (Function.update x i (b i)) - E i  ≤ 
        f (Function.update x i ((1 - t) * a i + t * b i)))
    (hv : ∀ x, IsBoxVertex a b x → m  ≤  f x) :
    ∀ x, InClosedBox a b x → m - ∑ i, E i  ≤  f x := by
  have hfree : ∀ s : Finset ι, ∀ x, InClosedBox a b x →
      (∀ i, i ∉ s → x i = a i ∨ x i = b i) → m - ∑ i ∈ s, E i  ≤  f x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx hfix
      simpa using hv x (fun i => hfix i (by simp))
    | @insert i s hi ih =>
      intro x hx hfix
      have hleft : m - ∑ j ∈ s, E j  ≤  f (Function.update x i (a i)) := by
        apply ih _ (inClosedBox_update a b x hx i (a i) ⟨le_rfl, hab i⟩)
        intro j hjs
        by_cases hji : j = i
        · subst j
          simp
        · simp only [Function.update_of_ne hji]
          exact hfix j (by simp [hji, hjs])
      have hright : m - ∑ j ∈ s, E j  ≤  f (Function.update x i (b i)) := by
        apply ih _ (inClosedBox_update a b x hx i (b i) ⟨hab i, le_rfl⟩)
        intro j hjs
        by_cases hji : j = i
        · subst j
          simp
        · simp only [Function.update_of_ne hji]
          exact hfix j (by simp [hji, hjs])
      have hh := interval_lower_bound_from_interpolation
        (fun t => f (Function.update x i t)) (a i) (b i) (E i)
        (m - ∑ j ∈ s, E j) (hab i) (hE i) (hinterp x hx i) hleft hright (x i) (hx i)
      simp only [Function.update_eq_self] at hh
      rw [Finset.sum_insert hi]
      linarith
  intro x hx
  exact hfree Finset.univ x hx (by simp)

/-- The vertex test and diagonal second-derivative bounds certify strict
positivity on every point of a closed finite-dimensional parameter box. -/
theorem positive_on_closed_box_of_second_derivative_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (f₁ f₂ : (ι → ℝ) → ι → ℝ → ℝ) (a b M : ι → ℝ) (m : ℝ)
    (hab : ∀ i, a i  ≤  b i) (hM : ∀ i, 0  ≤  M i)
    (hc : ∀ x, InClosedBox a b x → ∀ i,
      ContinuousOn (fun t => f (Function.update x i t)) (Set.Icc (a i) (b i)))
    (h₁ : ∀ x, InClosedBox a b x → ∀ i, ∀ t ∈ Set.Ioo (a i) (b i),
      HasDerivAt (fun t => f (Function.update x i t)) (f₁ x i t) t)
    (h₂ : ∀ x, InClosedBox a b x → ∀ i, ∀ t ∈ Set.Ioo (a i) (b i),
      HasDerivAt (f₁ x i) (f₂ x i t) t)
    (hbound : ∀ x, InClosedBox a b x → ∀ i, ∀ t ∈ Set.Ioo (a i) (b i),
      f₂ x i t  ≤  M i)
    (hv : ∀ x, IsBoxVertex a b x → m  ≤  f x)
    (hm : (∑ i, M i * (b i - a i) ^ 2 / 8) < m) :
    ∀ x, InClosedBox a b x → 0 < f x := by
  have hh := closed_box_lower_bound f a b (fun i => M i * (b i - a i) ^ 2 / 8) m hab
    (fun i => div_nonneg (mul_nonneg (hM i) (sq_nonneg _)) (by norm_num))
    (fun x hx i t ht => interpolation_lower_bound _ (f₁ x i) (f₂ x i)
      (a i) (b i) (M i) t (hab i) (hM i) ht (hc x hx i) (h₁ x hx i)
        (h₂ x hx i) (hbound x hx i)) hv
  intro x hx
  have h := hh x hx
  linarith

end EHP

noncomputable section
open Set
open EHP.Certificates.QuinticSineGrid (angle)

namespace EHP.Certificates.QuinticPaired

def thetaRange (k : ℕ) := Icc (angle k) (angle (k+1))
def alphaRange (i : ℕ) := Icc (angle (2*i)) (angle (2*(i+1)))

def Corners (P : ℕ → ℕ → Prop) (i k : ℕ) : Prop :=
  P i k ∧ P (i+1) k ∧ P i (k+1) ∧ P (i+1) (k+1)

theorem angle_step (k : ℕ) : angle (k+1)-angle k=Real.pi/512 := by
  unfold angle; push_cast; ring

theorem phase_step (i : ℕ) : angle (2*(i+1))-angle (2*i)=Real.pi/256 := by
  unfold angle; push_cast; ring

theorem angle_nonneg (k : ℕ) : 0 ≤ angle k := by unfold angle; positivity

private theorem strict_between (F : ℝ→ℝ) (a b M m : ℝ) (hab : a ≤ b)
    (hF : ∃ A B, HasSecondBounds F A B M)
    (h₁ : m+M*(b-a)^2/8<F a) (h₂ : m+M*(b-a)^2/8<F b) :
    ∀ x∈Icc a b, m<F x := by
  obtain ⟨_,_,H⟩:=hF
  have he := interval_lower_bound_from_interpolation F a b (M*(b-a)^2/8) (min (F a) (F b))
    hab (div_nonneg (mul_nonneg H.nonneg.2.2 (sq_nonneg _)) (by norm_num))
    (fun t ht=>H.interpolation a b t hab ht) (min_le_left _ _) (min_le_right _ _)
  intro x hx
  linarith only [he x hx,lt_min h₁ h₂]

private theorem rectangle_transfer (F : ℝ→ℝ→ℝ) (i k : ℕ) (ma mt e m : ℝ)
    (hα : ∀ θ, ∃ A B, HasSecondBounds (fun α=>F α θ) A B ma)
    (hθ : ∀ α, ∃ A B, HasSecondBounds (F α) A B mt)
    (he : ma*(Real.pi/256)^2/8+mt*(Real.pi/512)^2/8  ≤  e)
    (hv : Corners (fun j l => m+e<F (angle (2*j)) (angle l)) i k)
    {α θ : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k) : m<F α θ := by
  obtain ⟨h₀₀,h₁₀,h₀₁,h₁₁⟩:=hv
  have hphase : angle (2*i) ≤ angle (2*(i+1)) := by linarith only [phase_step i,Real.pi_pos]
  have hangle : angle k ≤ angle (k+1) := by linarith only [angle_step k,Real.pi_pos]
  apply strict_between (fun a=>F a θ) _ _ ma m hphase (hα θ) _ _ α ha
  · rw [phase_step]
    apply strict_between (F (angle (2*i))) _ _ mt _ hangle (hθ _) _ _ θ ht <;>
      rw [angle_step] <;> linarith only [h₀₀,h₀₁,he]
  · rw [phase_step]
    apply strict_between (F (angle (2*(i+1)))) _ _ mt _ hangle (hθ _) _ _ θ ht <;>
      rw [angle_step] <;> linarith only [h₁₀,h₁₁,he]

private theorem alpha_sine (x : ℝ) : HasSecondBounds (fun a => Real.sin (x+a)) 1 1 (1^2) := by
  simpa only [abs_one,one_pow,one_mul,add_comm] using hasSecondBounds_sin_affine 1 x

private theorem alpha_even_bounds (h θ : ℝ) :
    ∃ A B, HasSecondBounds (fun a=>cubicEvenSlice 5 a 1 θ h) A B (64/27+16/3*h^2) := by
  have s := alpha_sine (5*θ)
  have j := alpha_sine (3*θ)
  have sqj : HasSecondBounds (fun a=>Real.sin (3*θ+a)^2) 1 1 2 := by
    simpa only [abs_one,one_pow,one_mul,mul_one,add_comm] using hasSecondBounds_sin_sq_affine 1 (3*θ)
  have A := (s.mul_frequency (j.mul_frequency (j.mul_frequency j))).const_mul (4/27)
  have B := sqj.const_mul (-4/3*h^2)
  have D := hasSecondBounds_const (h^2*Real.sin (2*θ)^2+4*h^4*Real.cos (2*θ)-4*h^6)
  have H := (A.add B).add D
  have he : (fun a : ℝ => 4/27*(Real.sin (5*θ+a)*
      (Real.sin (3*θ+a)*(Real.sin (3*θ+a)*Real.sin (3*θ+a))))+
      (-4/3*h^2)*(Real.sin (3*θ+a)^2)+(h^2*Real.sin (2*θ)^2+4*h^4*Real.cos (2*θ)-4*h^6)) =
      fun a => cubicEvenSlice 5 a 1 θ h := by
    funext a; norm_num [cubicEvenSlice]; ring
  rw [he] at H
  refine ⟨_,_,H.mono le_rfl le_rfl ?_⟩
  rw [abs_mul,abs_of_nonneg (sq_nonneg h)]
  norm_num
  nlinarith only [sq_nonneg h]

private theorem theta_even_bounds (h α : ℝ) :
    ∃ A B, HasSecondBounds (fun θ=>cubicEvenSlice 5 α 1 θ h) A B
      (784/27+64*h^2+16*h^4) := by
  obtain ⟨A,B,H⟩ := cubicPhase_angular_bounds 5 α 0 1 0 h (by norm_num) (by norm_num) (by norm_num)
  have he : (fun θ : ℝ=>cubicPhaseTest 5 α 0 1 0 θ h) =
      fun θ=>cubicEvenSlice 5 α 1 θ h := by
    funext θ; norm_num [cubicPhaseTest,cubicEvenSlice]
  rw [he] at H
  refine ⟨A,B,H.mono le_rfl le_rfl ?_⟩
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]; norm_num [cubicAngularError]; nlinarith only [sq_nonneg h]
  · rw [abs_of_nonpos hh]; norm_num [cubicAngularError]; nlinarith only [sq_nonneg h]

def angularError (h : ℝ) : ℝ := (12 + 30*h^2 + 5*h^4)/60000

private theorem interpolation_error (ma mt : ℝ) (ha : 0 ≤ ma) (ht : 0 ≤ mt) :
    ma*(Real.pi/256)^2/8+mt*(Real.pi/512)^2/8  ≤  ma*(1/80)^2/8+mt*(1/160)^2/8 := by
  have h₁ : Real.pi/256 ≤ 1/80 := by linarith only [Real.pi_lt_d2]
  have h₂ : Real.pi/512 ≤ 1/160 := by linarith only [Real.pi_lt_d2]
  gcongr

theorem even_inside (i k : ℕ) {α θ h : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (hv : Corners (fun j l=>angularError h<cubicEvenSlice 5 (angle (2*j)) 1 (angle l) h) i k) :
    0<cubicEvenSlice 5 α 1 θ h := by
  apply rectangle_transfer (fun a θ=>cubicEvenSlice 5 a 1 θ h) i k
    (64/27+16/3*h^2) (784/27+64*h^2+16*h^4) (angularError h) 0
    (alpha_even_bounds h) (theta_even_bounds h) _ (by simpa only [zero_add] using hv) ha ht
  refine (interpolation_error _ _ (by positivity) (by positivity)).trans ?_
  unfold angularError
  nlinarith only [sq_nonneg h, pow_nonneg (sq_nonneg h) 2]

def slope (α θ : ℝ) : ℝ := Real.sin (5*θ+α)*Real.sin (3*θ+α)

theorem slope_inside (i k : ℕ) {α θ m : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (hv : Corners (fun j l=> m+1/2500 < slope (angle (2*j)) (angle l)) i k) :
    m<slope α θ := by
  apply rectangle_transfer slope i k 4 64 (1/2500) m _ _ _ hv ha ht
  · intro t
    have H := (alpha_sine (5*t)).mul_frequency (alpha_sine (3*t))
    exact ⟨1,2,by norm_num [slope] at H ⊢; exact H⟩
  · intro a
    have hy : HasSecondBounds (fun t=>Real.sin (5*t+a)) 1 5 (5^2) := by
      simpa using hasSecondBounds_sin_affine 5 a
    have hj : HasSecondBounds (fun t=>Real.sin (3*t+a)) 1 3 (3^2) := by
      simpa using hasSecondBounds_sin_affine 3 a
    have H := hy.mul_frequency hj
    exact ⟨1,8,by norm_num [slope] at H ⊢; exact H⟩
  · exact (interpolation_error 4 64 (by norm_num) (by norm_num)).trans (by norm_num)

end EHP.Certificates.QuinticPaired

noncomputable section
open Set
open EHP.Certificates.QuinticSineGrid (angle span)

namespace EHP.Certificates.QuinticPaired

private theorem two_angle (k : ℕ) : angle (2*k)=2*angle k := by
  unfold angle
  push_cast
  ring

private theorem sum_angle (n k i : ℕ) :
    angle (n*k+2*i)=(n:ℝ)*angle k+angle (2*i) := by
  unfold angle
  push_cast
  ring

private theorem sin_vertex (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (n k i : ℕ) :
    (span s (n*k+2*i)).Contains (65536*Real.sin ((n:ℝ)*angle k+angle (2*i))) := by
  rw [←sum_angle]
  exact QuinticSineGrid.sin_mem s hs _

/-- At a grid vertex the integer cubic, evaluated at the squared height in
grid units, is a lower bound for the even part after interpolation error. -/
theorem vertex_even_lower (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (i k : ℕ) (h : ℝ) :
    (vertex s i k).poly.value ((512*h)^2)  ≤ 
      512^6*(scale:ℝ)*(cubicEvenSlice 5 (angle (2*i)) 1 (angle k) h-angularError h) := by
  let Y := span s (5*k+2*i)
  let J := span s (3*k+2*i)
  let Z := span s (2*k)
  let C := span s (2*k+256)
  let y := Real.sin (5*angle k+angle (2*i))
  let j := Real.sin (3*angle k+angle (2*i))
  let z := Real.sin (2*angle k)
  let c := Real.cos (2*angle k)
  have hy : Y.Contains (65536*y) := sin_vertex s hs 5 k i
  have hj : J.Contains (65536*j) := sin_vertex s hs 3 k i
  have hz : Z.Contains (65536*z) := by
    simpa only [Z,z,two_angle] using QuinticSineGrid.sin_mem s hs (2*k)
  have hc : C.Contains (65536*c) := by
    simpa only [C,c,two_angle] using QuinticSineGrid.cos_mem s hs (2*k)
  let A : ℤ := 4*60000*(Y.mul (J.mul J.square)).lo-12*27*65536^4
  let B : ℤ := 9*65536^2*60000*(3*Z.square.lo-4*J.square.hi)-30*27*65536^4
  let D : ℤ := 4*27*65536^3*60000*C.lo-5*27*65536^4
  have hA : (A:ℝ)  ≤  (scale:ℝ)*(4/27*y*j^3-12/60000) := by
    dsimp only [A,scale]
    push_cast
    linarith only [(IntSpan.mul_mem hy (IntSpan.mul_mem hj (IntSpan.square_mem hj))).1]
  have hB : (B:ℝ)  ≤  (scale:ℝ)*(z^2-4/3*j^2-30/60000) := by
    dsimp only [B,scale]
    push_cast
    linarith only [(IntSpan.square_mem hz).1,(IntSpan.square_mem hj).2]
  have hD : (D:ℝ)  ≤  (scale:ℝ)*(4*c-5/60000) := by
    dsimp only [D,scale]
    push_cast
    linarith only [hc.1]
  have he : cubicEvenSlice 5 (angle (2*i)) 1 (angle k) h=
      4/27*y*j^3+h^2*(z^2-4/3*j^2)+4*h^4*c-4*h^6 := by
    norm_num [cubicEvenSlice,y,j,z,c]
  change (Cubic.mk (A*512^6) (B*512^4) (D*512^2) (-4*scale)).value _  ≤  _
  rw [he]
  simp only [Cubic.value,angularError]
  push_cast
  linarith only [hA, mul_le_mul_of_nonneg_right hB (sq_nonneg h),
    mul_le_mul_of_nonneg_right hD (pow_nonneg (sq_nonneg h) 2)]

private theorem vertex_slope (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (i k m : ℕ) (hv : (vertex s i k).slopeCheck m=true) :
    3*((m:ℝ)/512)^2+1/2500 < slope (angle (2*i)) (angle k) := by
  let Y := span s (5*k+2*i)
  let J := span s (3*k+2*i)
  have hy := sin_vertex s hs 5 k i
  have hj := sin_vertex s hs 3 k i
  have hc : (7500:ℤ)*65536^2*(m:ℤ)^2 < 512^2*(2500*(Y.mul J).lo-65536^2) := of_decide_eq_true hv
  have hc' : (7500:ℝ)*65536^2*(m:ℝ)^2 < 512^2*(2500*((Y.mul J).lo:ℝ)-65536^2) := by
    exact_mod_cast hc
  have hl : ((Y.mul J).lo:ℝ)  ≤ 
      (65536*Real.sin (5*angle k+angle (2*i)))*(65536*Real.sin (3*angle k+angle (2*i))) :=
    (IntSpan.mul_mem hy hj).1
  unfold slope
  linarith only [hl,hc']

private theorem all_vertices {s : ℕ→ℤ} {i k : ℕ} (P : Vertex → Bool)
    (hc : (vertices s i k).all P=true) : Corners (fun j l => P (vertex s j l)=true) i k := by
  simpa only [Corners,vertices,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] using hc

/-- Every height in the closed certified band makes the even part positive
for the whole angular cell. -/
theorem even_band (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (i k : ℕ) (w : Band) (hlo : w.lo<w.hi)
    (hw : (vertices s i k).all (fun v=>v.poly.positive w)=true)
    {α θ h : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (hh : h∈Icc ((w.lo:ℝ)/512) ((w.hi:ℝ)/512)) : 0<cubicEvenSlice 5 α 1 θ h := by
  have hx : (512*h)^2 ∈ Icc ((w.lo:ℝ)^2) ((w.hi:ℝ)^2) := by
    have hl : (w.lo:ℝ) ≤ 512*h := by linarith only [hh.1]
    have hu : 512*h ≤ (w.hi:ℝ) := by linarith only [hh.2]
    exact ⟨pow_le_pow_left₀ (by positivity) hl 2,
      pow_le_pow_left₀ ((Nat.cast_nonneg w.lo).trans hl) hu 2⟩
  have point (j l : ℕ) (v : (vertex s j l).poly.positive w=true) :
      angularError h < cubicEvenSlice 5 (angle (2*j)) 1 (angle l) h := by
    have hpos := ((vertex s j l).poly.positive_sound w hlo v hx).trans_le (vertex_even_lower s hs j l h)
    exact sub_pos.mp (pos_of_mul_pos_right hpos (by norm_num [scale]))
  obtain ⟨v₀,v₁,v₂,v₃⟩:=all_vertices _ hw
  exact even_inside i k ha ht ⟨point _ _ v₀,point _ _ v₁,point _ _ v₂,point _ _ v₃⟩

/-- Heights up to the certified endpoint satisfy the slope condition. -/
theorem slope_band (s : ℕ→ℤ) (hs : (List.range 257).all (QuinticSineGrid.quarterCheck s)=true)
    (i k m : ℕ) (hm : (vertices s i k).all (fun v=>v.slopeCheck m)=true)
    {α θ h : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (hh : h∈Icc 0 ((m:ℝ)/512)) : 3*h^2<slope α θ := by
  obtain ⟨v₀,v₁,v₂,v₃⟩:=all_vertices _ hm
  have hb := slope_inside i k (m:=3*((m:ℝ)/512)^2) ha ht
    ⟨vertex_slope s hs _ _ m v₀,vertex_slope s hs _ _ m v₁,
      vertex_slope s hs _ _ m v₂,vertex_slope s hs _ _ m v₃⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1 hh.2 2) (by norm_num)) hb

end EHP.Certificates.QuinticPaired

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

noncomputable section
open Set MeasureTheory
open scoped ENNReal
open EHP.Certificates.QuinticSineGrid (angle)
namespace EHP.Certificates.QuinticPaired

private def height (j : ℕ) : ℝ := (j:ℝ)/512

private theorem height_mono {j k : ℕ} (h : j ≤ k) : height j ≤ height k := by
  unfold height
  gcongr

private theorem height_add (j k : ℕ) : height (j+k)=height j+height k := by
  unfold height
  push_cast
  ring

private theorem height_sub {j k : ℕ} (h : j ≤ k) : height (k-j)=height k-height j := by
  simp only [height,Nat.cast_sub h]
  ring

private def evenWeight (α θ h : ℝ) : ℝ≥0∞ := if 0<cubicEvenSlice 5 α 1 θ h then 1 else 0
private def slopeWeight (α θ h : ℝ) : ℝ≥0∞ := if 3*h^2<slope α θ then 1 else 0

private def innerArea (α θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0:ℝ), evenWeight α θ h+slopeWeight α θ h

private theorem strip_lower (F : ℝ→ℝ≥0∞) (a b : ℝ) (c : ℝ≥0∞)
    (hf : ∀ t∈Ioc a b, c ≤ F t) :
    c*ENNReal.ofReal (b-a)  ≤  ∫⁻ t in Ioc a b, F t := by
  rw [←Real.volume_Ioc,←setLIntegral_const]
  exact setLIntegral_mono' measurableSet_Ioc hf

private theorem bands_lower (i k : ℕ) {α θ : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k)
    (ws : List Band) (prev : ℕ) (hc : bandsCheck (vertices quarter i k) prev ws=true) :
    ENNReal.ofReal (height (bandUnits ws))  ≤  ∫⁻ h in Ioi (height prev), evenWeight α θ h := by
  induction ws generalizing prev with
  | nil => simp [bandUnits,height]
  | cons w ws ih =>
    have ok : (prev ≤ w.lo ∧ w.lo<w.hi) ∧
        (vertices quarter i k).all (fun v=>v.poly.positive w)=true ∧
        bandsCheck (vertices quarter i k) w.hi ws=true := by
      simpa only [bandsCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
    obtain ⟨⟨hprev,hlo⟩,hw,htail⟩:=ok
    have hl := height_mono hlo.le
    have H := strip_lower (evenWeight α θ) (height w.lo) (height w.hi) 1 (by
      intro h hh
      simp only [evenWeight,if_pos (even_band quarter quarter_valid i k w hlo hw ha ht
        (Ioc_subset_Icc_self hh)),le_refl])
    rw [one_mul] at H
    change ENNReal.ofReal (height ((w.hi-w.lo)+bandUnits ws))  ≤  _
    rw [height_add,ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity),
      height_sub hlo.le]
    have hb := add_le_add H (ih w.hi htail)
    rw [←lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,Ioc_union_Ioi_eq_Ioi hl] at hb
    exact hb.trans (lintegral_mono_set (fun _ h => (height_mono hprev).trans_lt h))

private theorem column_lower (i k : ℕ) (c : Column) (hc : columnCheck quarter i k c=true)
    {α θ : ℝ} (ha : α∈alphaRange i) (ht : θ∈thetaRange k) :
    ENNReal.ofReal (height (columnUnits c))  ≤  innerArea α θ := by
  have ok : (c.slopeEnd=0 ∨ (vertices quarter i k).all (fun v=>v.slopeCheck c.slopeEnd)=true) ∧
      bandsCheck (vertices quarter i k) 0 c.bands=true := by
    simpa only [columnCheck,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] using hc
  have he := bands_lower i k ha ht c.bands 0 ok.2
  have hz : height 0=0 := by norm_num [height]
  rw [hz] at he
  have hs : ENNReal.ofReal (height c.slopeEnd)  ≤  ∫⁻ h in Ioi (0:ℝ), slopeWeight α θ h := by
    rcases ok.1 with hzero|hv
    · simp [hzero,height]
    · have H := strip_lower (slopeWeight α θ) 0 (height c.slopeEnd) 1 (by
        intro h hh
        simp only [slopeWeight,if_pos (slope_band quarter quarter_valid i k c.slopeEnd hv ha ht
          ⟨hh.1.le,hh.2⟩),le_refl])
      rw [sub_zero,one_mul] at H
      exact H.trans (lintegral_mono_set (fun _ h => h.1))
  have hm : Measurable (evenWeight α θ) := by
    have hcont : Continuous (fun h=>cubicEvenSlice 5 α 1 θ h) := by unfold cubicEvenSlice; fun_prop
    exact Measurable.ite (isOpen_lt continuous_const hcont).measurableSet measurable_const measurable_const
  rw [innerArea,lintegral_add_left hm,columnUnits,height_add,
    ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity),add_comm]
  exact add_le_add he hs

private def areaUnits (u : ℕ) : ℝ≥0∞ := ENNReal.ofReal (height u * (Real.pi/512))

private theorem areaUnits_add (u v : ℕ) : areaUnits (u+v)=areaUnits u+areaUnits v := by
  simp only [areaUnits,height_add,add_mul]
  exact ENNReal.ofReal_add (by unfold height; positivity) (by unfold height; positivity)

private theorem angle_mono {k l : ℕ} (h : k ≤ l) : angle k ≤ angle l := by
  unfold angle
  gcongr

private theorem add_cells (α : ℝ) {k m n u v : ℕ} (hk : k ≤ m) (hn : m ≤ n)
    (h₁ : areaUnits u  ≤  ∫⁻ θ in Ioc (angle k) (angle m), innerArea α θ)
    (h₂ : areaUnits v  ≤  ∫⁻ θ in Ioc (angle m) (angle n), innerArea α θ) :
    areaUnits (u+v)  ≤  ∫⁻ θ in Ioc (angle k) (angle n), innerArea α θ := by
  rw [areaUnits_add,←Ioc_union_Ioc_eq_Ioc (angle_mono hk) (angle_mono hn),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  exact add_le_add h₁ h₂

private theorem block_lower (i : ℕ) {α : ℝ} (ha : α∈alphaRange i) (cs : List Column)
    (k : ℕ) (hc : blockCheck quarter i k cs=true) :
    areaUnits (blockUnits cs)  ≤  ∫⁻ θ in Ioc (angle k) (angle (k+cs.length)), innerArea α θ := by
  induction cs generalizing k with
  | nil => simp [blockUnits,areaUnits,height]
  | cons c cs ih =>
    have hh : columnCheck quarter i k c=true ∧ blockCheck quarter i (k+1) cs=true := by
      simpa only [blockCheck,Bool.and_eq_true] using hc
    obtain ⟨h₁,h₂⟩ := hh
    have point := strip_lower (innerArea α) (angle k) (angle (k+1))
      (ENNReal.ofReal (height (columnUnits c))) (fun θ ht=>
        column_lower i k c h₁ ha (Ioc_subset_Icc_self ht))
    rw [angle_step,←ENNReal.ofReal_mul (by unfold height; positivity)] at point
    have tail := ih (k+1) h₂
    have join := add_cells α (Nat.le_succ k) (Nat.le_add_right _ _) point tail
    simpa only [blockUnits,List.map_cons,List.sum_cons,List.length_cons,
      show k+(cs.length+1)=k+1+cs.length by omega] using join

/-- The integer total in a concatenated row bounds the integral on precisely
the angular interval represented by that row. -/
theorem Segment.area_lower {i k n u : ℕ} (seg : Segment quarter i k n u)
    {α : ℝ} (ha : α∈alphaRange i) :
    ENNReal.ofReal ((u:ℝ)/512*(Real.pi/512))  ≤ 
      ∫⁻ θ in Ioc (angle k) (angle n), ∫⁻ h in Ioi (0:ℝ),
        (if 0<cubicEvenSlice 5 α 1 θ h then (1:ℝ≥0∞) else 0) +
        (if 3*h^2<slope α θ then (1:ℝ≥0∞) else 0) := by
  change areaUnits u  ≤  ∫⁻ θ in Ioc (angle k) (angle n), innerArea α θ
  suffices H : k ≤ n ∧ areaUnits u  ≤  ∫⁻ θ in Ioc (angle k) (angle n), innerArea α θ from H.2
  induction seg with
  | checked k n u cs hc en amount =>
    subst n
    subst u
    exact ⟨Nat.le_add_right _ _,block_lower i ha cs k hc⟩
  | join x y hx hy =>
    exact ⟨hx.1.trans hy.1,add_cells α hx.1 hy.1 hx.2 hy.2⟩


end EHP.Certificates.QuinticPaired
namespace EHP
theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0  ≤  x)
    (ht : x  ≤  (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a  ≤  x ∧ x  ≤  (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a  ≤  x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩


end EHP

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_000 : Segment quarter 56 0 32 21566 :=
  Segment.checked 0 32 21566 [
    ⟨187, [⟨0,96⟩, ⟨96,192⟩, ⟨192,468⟩]⟩, ⟨192, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨198, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨203, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨244, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,422⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,419⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,415⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,408⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,405⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,398⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,394⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,390⟩]⟩, ⟨284, [⟨0,192⟩, ⟨192,387⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,383⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,379⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,375⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,371⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_032 : Segment quarter 56 32 64 17666 :=
  Segment.checked 32 64 17666 [
    ⟨288, [⟨0,288⟩, ⟨288,367⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,359⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,355⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,346⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,342⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,337⟩]⟩,
    ⟨283, [⟨0,312⟩, ⟨312,333⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,328⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,324⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,319⟩]⟩,
    ⟨276, [⟨0,288⟩, ⟨288,314⟩]⟩, ⟨273, [⟨0,306⟩, ⟨306,310⟩]⟩,
    ⟨271, [⟨0,305⟩]⟩, ⟨268, [⟨0,300⟩]⟩,
    ⟨265, [⟨0,295⟩]⟩, ⟨262, [⟨0,290⟩]⟩,
    ⟨258, [⟨0,285⟩]⟩, ⟨255, [⟨0,280⟩]⟩,
    ⟨251, [⟨0,274⟩]⟩, ⟨247, [⟨0,269⟩]⟩,
    ⟨243, [⟨0,264⟩]⟩, ⟨238, [⟨0,258⟩]⟩,
    ⟨234, [⟨0,252⟩]⟩, ⟨229, [⟨0,247⟩]⟩,
    ⟨224, [⟨0,241⟩]⟩, ⟨219, [⟨0,235⟩]⟩,
    ⟨213, [⟨0,229⟩]⟩, ⟨207, [⟨0,223⟩]⟩,
    ⟨202, [⟨0,216⟩]⟩,
    ⟨195, [⟨0,210⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_064 : Segment quarter 56 64 96 7786 :=
  Segment.checked 64 96 7786 [
    ⟨189, [⟨0,203⟩]⟩, ⟨182, [⟨0,196⟩]⟩,
    ⟨175, [⟨0,189⟩]⟩, ⟨168, [⟨0,181⟩]⟩,
    ⟨160, [⟨0,173⟩]⟩, ⟨152, [⟨0,165⟩]⟩,
    ⟨143, [⟨0,156⟩]⟩, ⟨134, [⟨0,147⟩]⟩,
    ⟨124, [⟨0,137⟩]⟩, ⟨114, [⟨0,126⟩, ⟨247,288⟩]⟩,
    ⟨103, [⟨0,114⟩, ⟨235,298⟩]⟩, ⟨91, [⟨0,101⟩, ⟨226,305⟩]⟩,
    ⟨76, [⟨0,85⟩, ⟨218,311⟩]⟩, ⟨59, [⟨0,66⟩, ⟨211,317⟩]⟩,
    ⟨36, [⟨0,39⟩, ⟨204,322⟩]⟩, ⟨0, [⟨198,326⟩]⟩,
    ⟨0, [⟨192,330⟩]⟩, ⟨0, [⟨186,334⟩]⟩,
    ⟨0, [⟨181,337⟩]⟩, ⟨0, [⟨175,340⟩]⟩,
    ⟨0, [⟨170,343⟩]⟩, ⟨0, [⟨164,346⟩]⟩,
    ⟨0, [⟨159,349⟩]⟩, ⟨0, [⟨154,351⟩]⟩,
    ⟨0, [⟨149,354⟩]⟩, ⟨0, [⟨144,356⟩]⟩,
    ⟨0, [⟨140,358⟩]⟩, ⟨0, [⟨135,360⟩]⟩,
    ⟨0, [⟨130,362⟩]⟩, ⟨0, [⟨126,364⟩]⟩,
    ⟨0, [⟨121,365⟩]⟩,
    ⟨0, [⟨116,367⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_096 : Segment quarter 56 96 128 10151 :=
  Segment.checked 96 128 10151 [
    ⟨0, [⟨112,368⟩]⟩, ⟨0, [⟨108,369⟩]⟩,
    ⟨0, [⟨103,371⟩]⟩, ⟨0, [⟨99,372⟩]⟩,
    ⟨0, [⟨95,373⟩]⟩, ⟨0, [⟨91,374⟩]⟩,
    ⟨0, [⟨87,374⟩]⟩, ⟨0, [⟨83,375⟩]⟩,
    ⟨0, [⟨79,375⟩]⟩, ⟨0, [⟨75,376⟩]⟩,
    ⟨0, [⟨71,376⟩]⟩, ⟨0, [⟨67,377⟩]⟩,
    ⟨0, [⟨64,377⟩]⟩, ⟨0, [⟨60,377⟩]⟩,
    ⟨0, [⟨56,377⟩]⟩, ⟨0, [⟨53,377⟩]⟩,
    ⟨0, [⟨50,376⟩]⟩, ⟨0, [⟨46,376⟩]⟩,
    ⟨0, [⟨43,375⟩]⟩, ⟨0, [⟨40,375⟩]⟩,
    ⟨0, [⟨37,374⟩]⟩, ⟨0, [⟨34,373⟩]⟩,
    ⟨0, [⟨31,372⟩]⟩, ⟨0, [⟨28,371⟩]⟩,
    ⟨0, [⟨26,370⟩]⟩, ⟨0, [⟨23,369⟩]⟩,
    ⟨0, [⟨21,368⟩]⟩, ⟨0, [⟨18,367⟩]⟩,
    ⟨0, [⟨16,365⟩]⟩, ⟨0, [⟨14,364⟩]⟩,
    ⟨0, [⟨13,362⟩]⟩,
    ⟨0, [⟨11,360⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_128 : Segment quarter 56 128 160 13120 :=
  Segment.checked 128 160 13120 [
    ⟨0, [⟨10,358⟩]⟩, ⟨0, [⟨9,357⟩]⟩,
    ⟨0, [⟨8,354⟩]⟩, ⟨0, [⟨8,352⟩]⟩,
    ⟨0, [⟨8,350⟩]⟩, ⟨0, [⟨8,348⟩]⟩,
    ⟨32, [⟨8,345⟩]⟩, ⟨51, [⟨8,343⟩]⟩,
    ⟨64, [⟨7,340⟩]⟩, ⟨75, [⟨7,337⟩]⟩,
    ⟨85, [⟨6,334⟩]⟩, ⟨93, [⟨4,332⟩]⟩,
    ⟨101, [⟨0,328⟩]⟩, ⟨108, [⟨0,325⟩]⟩,
    ⟨114, [⟨0,322⟩]⟩, ⟨120, [⟨0,319⟩]⟩,
    ⟨125, [⟨0,315⟩]⟩, ⟨130, [⟨0,312⟩]⟩,
    ⟨134, [⟨0,308⟩]⟩, ⟨138, [⟨0,304⟩]⟩,
    ⟨142, [⟨0,300⟩]⟩, ⟨145, [⟨0,296⟩]⟩,
    ⟨148, [⟨0,292⟩]⟩, ⟨151, [⟨0,288⟩]⟩,
    ⟨153, [⟨0,283⟩]⟩, ⟨155, [⟨0,279⟩]⟩,
    ⟨157, [⟨0,274⟩]⟩, ⟨158, [⟨0,269⟩]⟩,
    ⟨160, [⟨0,264⟩]⟩, ⟨160, [⟨0,259⟩]⟩,
    ⟨161, [⟨0,254⟩]⟩,
    ⟨161, [⟨0,249⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_160 : Segment quarter 56 160 192 6140 :=
  Segment.checked 160 192 6140 [
    ⟨161, [⟨0,243⟩]⟩, ⟨160, [⟨0,237⟩]⟩,
    ⟨159, [⟨0,231⟩]⟩, ⟨157, [⟨0,225⟩]⟩,
    ⟨156, [⟨0,219⟩]⟩, ⟨153, [⟨0,212⟩]⟩,
    ⟨151, [⟨0,206⟩]⟩, ⟨148, [⟨0,199⟩]⟩,
    ⟨144, [⟨0,191⟩]⟩, ⟨141, [⟨0,184⟩]⟩,
    ⟨136, [⟨0,176⟩]⟩, ⟨132, [⟨0,168⟩]⟩,
    ⟨126, [⟨0,159⟩]⟩, ⟨120, [⟨0,150⟩]⟩,
    ⟨114, [⟨0,140⟩]⟩, ⟨106, [⟨0,129⟩]⟩,
    ⟨98, [⟨0,118⟩]⟩, ⟨88, [⟨0,105⟩]⟩,
    ⟨77, [⟨0,90⟩]⟩, ⟨63, [⟨0,73⟩]⟩,
    ⟨45, [⟨0,50⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_192 : Segment quarter 56 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_224 : Segment quarter 56 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_256 : Segment quarter 56 256 288 126 :=
  Segment.checked 256 288 126 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨12, []⟩,
    ⟨31, []⟩,
    ⟨42, [⟨0,41⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_288 : Segment quarter 56 288 320 4536 :=
  Segment.checked 288 320 4536 [
    ⟨49, [⟨0,56⟩]⟩, ⟨54, [⟨0,68⟩]⟩,
    ⟨59, [⟨0,77⟩]⟩, ⟨62, [⟨0,85⟩]⟩,
    ⟨64, [⟨0,92⟩]⟩, ⟨65, [⟨0,99⟩]⟩,
    ⟨65, [⟨7,105⟩]⟩, ⟨63, [⟨10,110⟩]⟩,
    ⟨61, [⟨12,116⟩]⟩, ⟨58, [⟨13,121⟩]⟩,
    ⟨54, [⟨14,125⟩]⟩, ⟨49, [⟨14,129⟩]⟩,
    ⟨42, [⟨14,134⟩]⟩, ⟨32, [⟨14,137⟩]⟩,
    ⟨15, [⟨14,141⟩]⟩, ⟨0, [⟨14,144⟩]⟩,
    ⟨0, [⟨14,147⟩]⟩, ⟨0, [⟨14,150⟩]⟩,
    ⟨0, [⟨14,153⟩]⟩, ⟨0, [⟨15,155⟩]⟩,
    ⟨0, [⟨16,157⟩]⟩, ⟨0, [⟨18,159⟩]⟩,
    ⟨0, [⟨20,161⟩]⟩, ⟨0, [⟨22,163⟩]⟩,
    ⟨0, [⟨25,164⟩]⟩, ⟨0, [⟨28,165⟩]⟩,
    ⟨0, [⟨32,166⟩]⟩, ⟨0, [⟨36,167⟩]⟩,
    ⟨0, [⟨40,167⟩]⟩, ⟨0, [⟨44,167⟩]⟩,
    ⟨0, [⟨49,166⟩]⟩,
    ⟨0, [⟨54,165⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_320 : Segment quarter 56 320 352 465 :=
  Segment.checked 320 352 465 [
    ⟨0, [⟨60,164⟩]⟩, ⟨0, [⟨66,162⟩]⟩,
    ⟨0, [⟨73,160⟩]⟩, ⟨0, [⟨81,156⟩]⟩,
    ⟨0, [⟨90,151⟩]⟩, ⟨0, [⟨102,144⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_352 : Segment quarter 56 352 384 0 :=
  Segment.checked 352 384 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_384 : Segment quarter 56 384 416 10889 :=
  Segment.checked 384 416 10889 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨69, [⟨0,79⟩]⟩,
    ⟨86, [⟨0,99⟩]⟩, ⟨100, [⟨0,115⟩]⟩,
    ⟨112, [⟨0,130⟩]⟩, ⟨124, [⟨0,143⟩]⟩,
    ⟨134, [⟨0,155⟩]⟩, ⟨143, [⟨0,166⟩]⟩,
    ⟨151, [⟨0,176⟩]⟩, ⟨159, [⟨0,186⟩]⟩,
    ⟨167, [⟨0,195⟩]⟩, ⟨174, [⟨0,204⟩]⟩,
    ⟨180, [⟨0,213⟩]⟩, ⟨187, [⟨0,221⟩]⟩,
    ⟨193, [⟨0,229⟩]⟩, ⟨198, [⟨0,237⟩]⟩,
    ⟨203, [⟨0,244⟩]⟩, ⟨208, [⟨0,252⟩]⟩,
    ⟨213, [⟨0,259⟩]⟩, ⟨217, [⟨0,265⟩]⟩,
    ⟨221, [⟨0,272⟩]⟩, ⟨225, [⟨0,279⟩]⟩,
    ⟨228, [⟨0,285⟩]⟩, ⟨231, [⟨0,291⟩]⟩,
    ⟨234, [⟨0,297⟩]⟩, ⟨237, [⟨0,303⟩]⟩,
    ⟨239, [⟨0,309⟩]⟩,
    ⟨241, [⟨0,315⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_416 : Segment quarter 56 416 448 20024 :=
  Segment.checked 416 448 20024 [
    ⟨243, [⟨0,320⟩]⟩, ⟨245, [⟨0,326⟩]⟩,
    ⟨247, [⟨0,331⟩]⟩, ⟨248, [⟨0,336⟩]⟩,
    ⟨249, [⟨0,342⟩]⟩, ⟨250, [⟨0,347⟩]⟩,
    ⟨250, [⟨0,352⟩]⟩, ⟨251, [⟨0,356⟩]⟩,
    ⟨251, [⟨0,361⟩]⟩, ⟨250, [⟨0,366⟩]⟩,
    ⟨250, [⟨0,371⟩]⟩, ⟨249, [⟨0,375⟩]⟩,
    ⟨248, [⟨0,380⟩]⟩, ⟨247, [⟨0,384⟩]⟩,
    ⟨246, [⟨0,388⟩]⟩, ⟨244, [⟨0,392⟩]⟩,
    ⟨243, [⟨0,396⟩]⟩, ⟨241, [⟨0,400⟩]⟩,
    ⟨239, [⟨0,404⟩]⟩, ⟨236, [⟨0,408⟩]⟩,
    ⟨234, [⟨0,412⟩]⟩, ⟨231, [⟨0,416⟩]⟩,
    ⟨228, [⟨0,419⟩]⟩, ⟨225, [⟨0,423⟩]⟩,
    ⟨222, [⟨0,426⟩]⟩, ⟨219, [⟨0,430⟩]⟩,
    ⟨215, [⟨0,433⟩]⟩, ⟨212, [⟨0,436⟩]⟩,
    ⟨208, [⟨0,439⟩]⟩, ⟨204, [⟨0,442⟩]⟩,
    ⟨200, [⟨0,445⟩]⟩,
    ⟨195, [⟨0,448⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_448 : Segment quarter 56 448 480 18202 :=
  Segment.checked 448 480 18202 [
    ⟨191, [⟨0,451⟩]⟩, ⟨186, [⟨0,454⟩]⟩,
    ⟨181, [⟨0,457⟩]⟩, ⟨176, [⟨0,459⟩]⟩,
    ⟨171, [⟨0,462⟩]⟩, ⟨166, [⟨0,464⟩]⟩,
    ⟨161, [⟨0,467⟩]⟩, ⟨155, [⟨0,469⟩]⟩,
    ⟨149, [⟨0,471⟩]⟩, ⟨143, [⟨0,473⟩]⟩,
    ⟨137, [⟨0,475⟩]⟩, ⟨131, [⟨0,477⟩]⟩,
    ⟨125, [⟨0,479⟩]⟩, ⟨118, [⟨0,481⟩]⟩,
    ⟨112, [⟨0,483⟩]⟩, ⟨105, [⟨0,484⟩]⟩,
    ⟨98, [⟨0,486⟩]⟩, ⟨91, [⟨0,488⟩]⟩,
    ⟨83, [⟨2,489⟩]⟩, ⟨76, [⟨10,490⟩]⟩,
    ⟨68, [⟨12,492⟩]⟩, ⟨59, [⟨14,493⟩]⟩,
    ⟨50, [⟨15,494⟩]⟩, ⟨39, [⟨16,495⟩]⟩,
    ⟨27, [⟨16,496⟩]⟩, ⟨0, [⟨16,497⟩]⟩,
    ⟨0, [⟨17,498⟩]⟩, ⟨0, [⟨17,498⟩]⟩,
    ⟨0, [⟨18,499⟩]⟩, ⟨0, [⟨19,499⟩]⟩,
    ⟨0, [⟨21,500⟩]⟩,
    ⟨0, [⟨23,500⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment056_480 : Segment quarter 56 480 512 17307 :=
  Segment.checked 480 512 17307 [
    ⟨0, [⟨25,501⟩]⟩, ⟨0, [⟨27,501⟩]⟩,
    ⟨0, [⟨30,501⟩]⟩, ⟨0, [⟨33,501⟩]⟩,
    ⟨0, [⟨37,501⟩]⟩, ⟨0, [⟨41,501⟩]⟩,
    ⟨0, [⟨45,500⟩]⟩, ⟨0, [⟨49,500⟩]⟩,
    ⟨0, [⟨54,500⟩]⟩, ⟨0, [⟨59,499⟩]⟩,
    ⟨16, [⟨65,499⟩]⟩, ⟨32, [⟨70,498⟩]⟩,
    ⟨44, [⟨0,23⟩, ⟨75,497⟩]⟩, ⟨54, [⟨0,35⟩, ⟨80,497⟩]⟩,
    ⟨63, [⟨0,44⟩, ⟨84,496⟩]⟩, ⟨72, [⟨0,52⟩, ⟨89,495⟩]⟩,
    ⟨80, [⟨0,59⟩, ⟨93,494⟩]⟩, ⟨88, [⟨0,66⟩, ⟨96,493⟩]⟩,
    ⟨96, [⟨0,73⟩, ⟨98,492⟩]⟩, ⟨103, [⟨0,80⟩, ⟨98,490⟩]⟩,
    ⟨110, [⟨0,90⟩, ⟨96,120⟩, ⟨120,489⟩]⟩, ⟨117, [⟨0,96⟩, ⟨96,120⟩, ⟨120,488⟩]⟩,
    ⟨124, [⟨0,96⟩, ⟨96,120⟩, ⟨120,486⟩]⟩, ⟨131, [⟨0,96⟩, ⟨96,120⟩, ⟨120,485⟩]⟩,
    ⟨138, [⟨0,96⟩, ⟨96,120⟩, ⟨120,483⟩]⟩, ⟨145, [⟨0,96⟩, ⟨96,144⟩, ⟨144,482⟩]⟩,
    ⟨151, [⟨0,96⟩, ⟨96,144⟩, ⟨144,480⟩]⟩, ⟨157, [⟨0,96⟩, ⟨96,144⟩, ⟨144,478⟩]⟩,
    ⟨163, [⟨0,144⟩, ⟨144,476⟩]⟩, ⟨170, [⟨0,144⟩, ⟨144,474⟩]⟩,
    ⟨175, [⟨0,144⟩, ⟨144,472⟩]⟩,
    ⟨181, [⟨0,144⟩, ⟨144,470⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row056 : Segment quarter 56 0 512 147978 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment056_000 segment056_032) (Segment.join segment056_064 segment056_096)) (Segment.join (Segment.join segment056_128 segment056_160) (Segment.join segment056_192 segment056_224))) (Segment.join (Segment.join (Segment.join segment056_256 segment056_288) (Segment.join segment056_320 segment056_352)) (Segment.join (Segment.join segment056_384 segment056_416) (Segment.join segment056_448 segment056_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_000 : Segment quarter 57 0 32 21560 :=
  Segment.checked 0 32 21560 [
    ⟨190, [⟨0,96⟩, ⟨96,192⟩, ⟨192,467⟩]⟩, ⟨195, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨201, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨206, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨211, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,429⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,426⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,423⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,420⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,417⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,413⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,410⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,406⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,403⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,396⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,392⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,388⟩]⟩, ⟨284, [⟨0,192⟩, ⟨192,384⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,381⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,377⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,373⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,369⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_032 : Segment quarter 57 32 64 17541 :=
  Segment.checked 32 64 17541 [
    ⟨288, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,356⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,352⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,348⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,344⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,339⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,335⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,330⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,326⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,321⟩]⟩, ⟨277, [⟨0,288⟩, ⟨288,316⟩]⟩,
    ⟨275, [⟨0,288⟩, ⟨288,312⟩]⟩, ⟨272, [⟨0,307⟩]⟩,
    ⟨270, [⟨0,302⟩]⟩, ⟨267, [⟨0,297⟩]⟩,
    ⟨264, [⟨0,292⟩]⟩, ⟨260, [⟨0,287⟩]⟩,
    ⟨257, [⟨0,282⟩]⟩, ⟨253, [⟨0,277⟩]⟩,
    ⟨249, [⟨0,272⟩]⟩, ⟨245, [⟨0,266⟩]⟩,
    ⟨241, [⟨0,261⟩]⟩, ⟨237, [⟨0,255⟩]⟩,
    ⟨232, [⟨0,250⟩]⟩, ⟨227, [⟨0,244⟩]⟩,
    ⟨222, [⟨0,238⟩]⟩, ⟨216, [⟨0,232⟩]⟩,
    ⟨211, [⟨0,226⟩]⟩, ⟨205, [⟨0,220⟩]⟩,
    ⟨199, [⟨0,213⟩]⟩,
    ⟨193, [⟨0,207⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_064 : Segment quarter 57 64 96 7869 :=
  Segment.checked 64 96 7869 [
    ⟨186, [⟨0,200⟩]⟩, ⟨179, [⟨0,193⟩]⟩,
    ⟨172, [⟨0,186⟩]⟩, ⟨164, [⟨0,178⟩]⟩,
    ⟨156, [⟨0,170⟩]⟩, ⟨148, [⟨0,161⟩]⟩,
    ⟨139, [⟨0,152⟩]⟩, ⟨130, [⟨0,143⟩]⟩,
    ⟨120, [⟨0,133⟩, ⟨248,288⟩]⟩, ⟨110, [⟨0,121⟩, ⟨236,298⟩]⟩,
    ⟨98, [⟨0,109⟩, ⟨227,306⟩]⟩, ⟨85, [⟨0,95⟩, ⟨219,312⟩]⟩,
    ⟨70, [⟨0,78⟩, ⟨212,317⟩]⟩, ⟨51, [⟨0,57⟩, ⟨205,322⟩]⟩,
    ⟨20, [⟨0,18⟩, ⟨199,327⟩]⟩, ⟨0, [⟨193,331⟩]⟩,
    ⟨0, [⟨187,334⟩]⟩, ⟨0, [⟨182,338⟩]⟩,
    ⟨0, [⟨176,341⟩]⟩, ⟨0, [⟨171,344⟩]⟩,
    ⟨0, [⟨166,347⟩]⟩, ⟨0, [⟨161,350⟩]⟩,
    ⟨0, [⟨156,352⟩]⟩, ⟨0, [⟨151,355⟩]⟩,
    ⟨0, [⟨146,357⟩]⟩, ⟨0, [⟨141,359⟩]⟩,
    ⟨0, [⟨136,361⟩]⟩, ⟨0, [⟨131,363⟩]⟩,
    ⟨0, [⟨127,365⟩]⟩, ⟨0, [⟨122,366⟩]⟩,
    ⟨0, [⟨118,368⟩]⟩,
    ⟨0, [⟨113,369⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_096 : Segment quarter 57 96 128 10261 :=
  Segment.checked 96 128 10261 [
    ⟨0, [⟨109,370⟩]⟩, ⟨0, [⟨105,372⟩]⟩,
    ⟨0, [⟨100,373⟩]⟩, ⟨0, [⟨96,374⟩]⟩,
    ⟨0, [⟨92,375⟩]⟩, ⟨0, [⟨88,375⟩]⟩,
    ⟨0, [⟨84,376⟩]⟩, ⟨0, [⟨80,377⟩]⟩,
    ⟨0, [⟨76,377⟩]⟩, ⟨0, [⟨72,378⟩]⟩,
    ⟨0, [⟨68,378⟩]⟩, ⟨0, [⟨65,378⟩]⟩,
    ⟨0, [⟨61,378⟩]⟩, ⟨0, [⟨58,378⟩]⟩,
    ⟨0, [⟨54,378⟩]⟩, ⟨0, [⟨51,378⟩]⟩,
    ⟨0, [⟨47,377⟩]⟩, ⟨0, [⟨44,377⟩]⟩,
    ⟨0, [⟨41,376⟩]⟩, ⟨0, [⟨38,376⟩]⟩,
    ⟨0, [⟨35,375⟩]⟩, ⟨0, [⟨32,374⟩]⟩,
    ⟨0, [⟨29,373⟩]⟩, ⟨0, [⟨27,372⟩]⟩,
    ⟨0, [⟨24,371⟩]⟩, ⟨0, [⟨22,370⟩]⟩,
    ⟨0, [⟨19,369⟩]⟩, ⟨0, [⟨17,367⟩]⟩,
    ⟨0, [⟨15,366⟩]⟩, ⟨0, [⟨13,364⟩]⟩,
    ⟨0, [⟨12,362⟩]⟩,
    ⟨0, [⟨10,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_128 : Segment quarter 57 128 160 13226 :=
  Segment.checked 128 160 13226 [
    ⟨0, [⟨9,359⟩]⟩, ⟨0, [⟨9,357⟩]⟩,
    ⟨0, [⟨8,355⟩]⟩, ⟨0, [⟨8,352⟩]⟩,
    ⟨0, [⟨8,350⟩]⟩, ⟨22, [⟨8,348⟩]⟩,
    ⟨45, [⟨8,345⟩]⟩, ⟨60, [⟨8,343⟩]⟩,
    ⟨72, [⟨7,340⟩]⟩, ⟨82, [⟨6,337⟩]⟩,
    ⟨91, [⟨5,334⟩]⟩, ⟨99, [⟨0,331⟩]⟩,
    ⟨106, [⟨0,328⟩]⟩, ⟨112, [⟨0,325⟩]⟩,
    ⟨118, [⟨0,321⟩]⟩, ⟨123, [⟨0,318⟩]⟩,
    ⟨128, [⟨0,314⟩]⟩, ⟨133, [⟨0,311⟩]⟩,
    ⟨137, [⟨0,307⟩]⟩, ⟨141, [⟨0,303⟩]⟩,
    ⟨144, [⟨0,299⟩]⟩, ⟨148, [⟨0,295⟩]⟩,
    ⟨150, [⟨0,291⟩]⟩, ⟨153, [⟨0,286⟩]⟩,
    ⟨155, [⟨0,282⟩]⟩, ⟨157, [⟨0,277⟩]⟩,
    ⟨159, [⟨0,273⟩]⟩, ⟨160, [⟨0,268⟩]⟩,
    ⟨161, [⟨0,263⟩]⟩, ⟨161, [⟨0,258⟩]⟩,
    ⟨162, [⟨0,252⟩]⟩,
    ⟨162, [⟨0,247⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_160 : Segment quarter 57 160 192 6011 :=
  Segment.checked 160 192 6011 [
    ⟨161, [⟨0,241⟩]⟩, ⟨160, [⟨0,235⟩]⟩,
    ⟨159, [⟨0,229⟩]⟩, ⟨157, [⟨0,223⟩]⟩,
    ⟨155, [⟨0,217⟩]⟩, ⟨153, [⟨0,210⟩]⟩,
    ⟨150, [⟨0,203⟩]⟩, ⟨147, [⟨0,196⟩]⟩,
    ⟨143, [⟨0,189⟩]⟩, ⟨139, [⟨0,181⟩]⟩,
    ⟨135, [⟨0,173⟩]⟩, ⟨130, [⟨0,165⟩]⟩,
    ⟨124, [⟨0,156⟩]⟩, ⟨118, [⟨0,146⟩]⟩,
    ⟨111, [⟨0,136⟩]⟩, ⟨103, [⟨0,125⟩]⟩,
    ⟨94, [⟨0,113⟩]⟩, ⟨84, [⟨0,100⟩]⟩,
    ⟨72, [⟨0,84⟩]⟩, ⟨57, [⟨0,65⟩]⟩,
    ⟨34, [⟨0,38⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_192 : Segment quarter 57 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_224 : Segment quarter 57 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_256 : Segment quarter 57 256 288 174 :=
  Segment.checked 256 288 174 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, []⟩,
    ⟨36, [⟨0,24⟩]⟩,
    ⟨45, [⟨0,47⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_288 : Segment quarter 57 288 320 4446 :=
  Segment.checked 288 320 4446 [
    ⟨51, [⟨0,60⟩]⟩, ⟨56, [⟨0,71⟩]⟩,
    ⟨59, [⟨0,79⟩]⟩, ⟨62, [⟨0,87⟩]⟩,
    ⟨64, [⟨0,94⟩]⟩, ⟨64, [⟨6,100⟩]⟩,
    ⟨63, [⟨10,106⟩]⟩, ⟨61, [⟨12,112⟩]⟩,
    ⟨59, [⟨13,117⟩]⟩, ⟨55, [⟨14,122⟩]⟩,
    ⟨50, [⟨14,126⟩]⟩, ⟨44, [⟨14,130⟩]⟩,
    ⟨36, [⟨14,134⟩]⟩, ⟨22, [⟨14,138⟩]⟩,
    ⟨0, [⟨14,141⟩]⟩, ⟨0, [⟨14,144⟩]⟩,
    ⟨0, [⟨14,147⟩]⟩, ⟨0, [⟨14,150⟩]⟩,
    ⟨0, [⟨15,152⟩]⟩, ⟨0, [⟨16,155⟩]⟩,
    ⟨0, [⟨17,157⟩]⟩, ⟨0, [⟨19,159⟩]⟩,
    ⟨0, [⟨21,160⟩]⟩, ⟨0, [⟨24,162⟩]⟩,
    ⟨0, [⟨27,163⟩]⟩, ⟨0, [⟨31,164⟩]⟩,
    ⟨0, [⟨34,164⟩]⟩, ⟨0, [⟨39,165⟩]⟩,
    ⟨0, [⟨43,165⟩]⟩, ⟨0, [⟨48,164⟩]⟩,
    ⟨0, [⟨53,163⟩]⟩,
    ⟨0, [⟨59,162⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_320 : Segment quarter 57 320 352 356 :=
  Segment.checked 320 352 356 [
    ⟨0, [⟨65,160⟩]⟩, ⟨0, [⟨72,158⟩]⟩,
    ⟨0, [⟨80,154⟩]⟩, ⟨0, [⟨89,149⟩]⟩,
    ⟨0, [⟨101,142⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_352 : Segment quarter 57 352 384 0 :=
  Segment.checked 352 384 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_384 : Segment quarter 57 384 416 11124 :=
  Segment.checked 384 416 11124 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨56, [⟨0,64⟩]⟩, ⟨76, [⟨0,87⟩]⟩,
    ⟨92, [⟨0,106⟩]⟩, ⟨105, [⟨0,121⟩]⟩,
    ⟨117, [⟨0,135⟩]⟩, ⟨128, [⟨0,148⟩]⟩,
    ⟨137, [⟨0,159⟩]⟩, ⟨146, [⟨0,170⟩]⟩,
    ⟨155, [⟨0,180⟩]⟩, ⟨162, [⟨0,190⟩]⟩,
    ⟨170, [⟨0,199⟩]⟩, ⟨177, [⟨0,208⟩]⟩,
    ⟨183, [⟨0,216⟩]⟩, ⟨189, [⟨0,224⟩]⟩,
    ⟨195, [⟨0,232⟩]⟩, ⟨200, [⟨0,240⟩]⟩,
    ⟨205, [⟨0,247⟩]⟩, ⟨210, [⟨0,254⟩]⟩,
    ⟨214, [⟨0,261⟩]⟩, ⟨218, [⟨0,268⟩]⟩,
    ⟨222, [⟨0,275⟩]⟩, ⟨226, [⟨0,281⟩]⟩,
    ⟨229, [⟨0,287⟩]⟩, ⟨232, [⟨0,294⟩]⟩,
    ⟨235, [⟨0,300⟩]⟩, ⟨238, [⟨0,306⟩]⟩,
    ⟨240, [⟨0,311⟩]⟩,
    ⟨242, [⟨0,317⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_416 : Segment quarter 57 416 448 20040 :=
  Segment.checked 416 448 20040 [
    ⟨244, [⟨0,323⟩]⟩, ⟨246, [⟨0,328⟩]⟩,
    ⟨247, [⟨0,333⟩]⟩, ⟨248, [⟨0,338⟩]⟩,
    ⟨249, [⟨0,344⟩]⟩, ⟨250, [⟨0,349⟩]⟩,
    ⟨250, [⟨0,354⟩]⟩, ⟨250, [⟨0,358⟩]⟩,
    ⟨250, [⟨0,363⟩]⟩, ⟨250, [⟨0,368⟩]⟩,
    ⟨249, [⟨0,372⟩]⟩, ⟨248, [⟨0,377⟩]⟩,
    ⟨247, [⟨0,381⟩]⟩, ⟨246, [⟨0,386⟩]⟩,
    ⟨245, [⟨0,390⟩]⟩, ⟨243, [⟨0,394⟩]⟩,
    ⟨241, [⟨0,398⟩]⟩, ⟨239, [⟨0,402⟩]⟩,
    ⟨237, [⟨0,406⟩]⟩, ⟨235, [⟨0,410⟩]⟩,
    ⟨232, [⟨0,413⟩]⟩, ⟨229, [⟨0,417⟩]⟩,
    ⟨227, [⟨0,421⟩]⟩, ⟨223, [⟨0,424⟩]⟩,
    ⟨220, [⟨0,428⟩]⟩, ⟨217, [⟨0,431⟩]⟩,
    ⟨213, [⟨0,434⟩]⟩, ⟨209, [⟨0,437⟩]⟩,
    ⟨205, [⟨0,441⟩]⟩, ⟨201, [⟨0,444⟩]⟩,
    ⟨197, [⟨0,447⟩]⟩,
    ⟨193, [⟨0,449⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_448 : Segment quarter 57 448 480 18089 :=
  Segment.checked 448 480 18089 [
    ⟨188, [⟨0,452⟩]⟩, ⟨183, [⟨0,455⟩]⟩,
    ⟨178, [⟨0,458⟩]⟩, ⟨173, [⟨0,460⟩]⟩,
    ⟨168, [⟨0,463⟩]⟩, ⟨163, [⟨0,465⟩]⟩,
    ⟨157, [⟨0,467⟩]⟩, ⟨152, [⟨0,470⟩]⟩,
    ⟨146, [⟨0,472⟩]⟩, ⟨140, [⟨0,474⟩]⟩,
    ⟨134, [⟨0,476⟩]⟩, ⟨127, [⟨0,478⟩]⟩,
    ⟨121, [⟨0,480⟩]⟩, ⟨114, [⟨0,482⟩]⟩,
    ⟨108, [⟨0,483⟩]⟩, ⟨101, [⟨0,485⟩]⟩,
    ⟨94, [⟨0,486⟩]⟩, ⟨86, [⟨0,488⟩]⟩,
    ⟨79, [⟨8,489⟩]⟩, ⟨71, [⟨12,491⟩]⟩,
    ⟨62, [⟨13,492⟩]⟩, ⟨53, [⟨15,493⟩]⟩,
    ⟨43, [⟨15,494⟩]⟩, ⟨31, [⟨16,495⟩]⟩,
    ⟨14, [⟨16,496⟩]⟩, ⟨0, [⟨17,497⟩]⟩,
    ⟨0, [⟨17,498⟩]⟩, ⟨0, [⟨18,498⟩]⟩,
    ⟨0, [⟨19,499⟩]⟩, ⟨0, [⟨20,499⟩]⟩,
    ⟨0, [⟨22,500⟩]⟩,
    ⟨0, [⟨24,500⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment057_480 : Segment quarter 57 480 512 17374 :=
  Segment.checked 480 512 17374 [
    ⟨0, [⟨26,500⟩]⟩, ⟨0, [⟨29,500⟩]⟩,
    ⟨0, [⟨32,501⟩]⟩, ⟨0, [⟨35,501⟩]⟩,
    ⟨0, [⟨39,500⟩]⟩, ⟨0, [⟨43,500⟩]⟩,
    ⟨0, [⟨47,500⟩]⟩, ⟨0, [⟨52,500⟩]⟩,
    ⟨0, [⟨57,499⟩]⟩, ⟨0, [⟨62,499⟩]⟩,
    ⟨24, [⟨67,498⟩]⟩, ⟨38, [⟨0,13⟩, ⟨72,497⟩]⟩,
    ⟨49, [⟨0,29⟩, ⟨77,497⟩]⟩, ⟨58, [⟨0,40⟩, ⟨82,496⟩]⟩,
    ⟨67, [⟨0,48⟩, ⟨87,495⟩]⟩, ⟨76, [⟨0,55⟩, ⟨91,494⟩]⟩,
    ⟨84, [⟨0,62⟩, ⟨95,493⟩]⟩, ⟨92, [⟨0,69⟩, ⟨98,492⟩]⟩,
    ⟨99, [⟨0,76⟩, ⟨99,491⟩]⟩, ⟨107, [⟨0,84⟩, ⟨99,489⟩]⟩,
    ⟨114, [⟨0,48⟩, ⟨48,96⟩, ⟨96,108⟩, ⟨108,488⟩]⟩, ⟨121, [⟨0,96⟩, ⟨96,120⟩, ⟨120,487⟩]⟩,
    ⟨128, [⟨0,96⟩, ⟨96,120⟩, ⟨120,485⟩]⟩, ⟨135, [⟨0,96⟩, ⟨96,120⟩, ⟨120,484⟩]⟩,
    ⟨141, [⟨0,120⟩, ⟨120,482⟩]⟩, ⟨148, [⟨0,96⟩, ⟨96,144⟩, ⟨144,480⟩]⟩,
    ⟨154, [⟨0,96⟩, ⟨96,144⟩, ⟨144,479⟩]⟩, ⟨160, [⟨0,96⟩, ⟨96,144⟩, ⟨144,477⟩]⟩,
    ⟨166, [⟨0,144⟩, ⟨144,475⟩]⟩, ⟨172, [⟨0,144⟩, ⟨144,473⟩]⟩,
    ⟨178, [⟨0,144⟩, ⟨144,471⟩]⟩,
    ⟨184, [⟨0,144⟩, ⟨144,469⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row057 : Segment quarter 57 0 512 148071 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment057_000 segment057_032) (Segment.join segment057_064 segment057_096)) (Segment.join (Segment.join segment057_128 segment057_160) (Segment.join segment057_192 segment057_224))) (Segment.join (Segment.join (Segment.join segment057_256 segment057_288) (Segment.join segment057_320 segment057_352)) (Segment.join (Segment.join segment057_384 segment057_416) (Segment.join segment057_448 segment057_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_000 : Segment quarter 58 0 32 21546 :=
  Segment.checked 0 32 21546 [
    ⟨192, [⟨0,96⟩, ⟨96,192⟩, ⟨192,465⟩]⟩, ⟨198, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨203, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨208, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,456⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,439⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,427⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,424⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,421⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,418⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,415⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,411⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,408⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,404⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,401⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,397⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,393⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,390⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,386⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,382⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,378⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,370⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,366⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_032 : Segment quarter 58 32 64 17412 :=
  Segment.checked 32 64 17412 [
    ⟨289, [⟨0,288⟩, ⟨288,362⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,358⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,354⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,350⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,345⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,341⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,337⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,332⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,328⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,323⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,319⟩]⟩, ⟨276, [⟨0,288⟩, ⟨288,314⟩]⟩,
    ⟨274, [⟨0,306⟩, ⟨306,309⟩]⟩, ⟨271, [⟨0,304⟩]⟩,
    ⟨268, [⟨0,299⟩]⟩, ⟨265, [⟨0,295⟩]⟩,
    ⟨262, [⟨0,289⟩]⟩, ⟨259, [⟨0,284⟩]⟩,
    ⟨255, [⟨0,279⟩]⟩, ⟨252, [⟨0,274⟩]⟩,
    ⟨248, [⟨0,269⟩]⟩, ⟨244, [⟨0,263⟩]⟩,
    ⟨239, [⟨0,258⟩]⟩, ⟨235, [⟨0,252⟩]⟩,
    ⟨230, [⟨0,247⟩]⟩, ⟨225, [⟨0,241⟩]⟩,
    ⟨220, [⟨0,235⟩]⟩, ⟨214, [⟨0,229⟩]⟩,
    ⟨208, [⟨0,223⟩]⟩, ⟨202, [⟨0,217⟩]⟩,
    ⟨196, [⟨0,210⟩]⟩,
    ⟨190, [⟨0,204⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_064 : Segment quarter 58 64 96 7945 :=
  Segment.checked 64 96 7945 [
    ⟨183, [⟨0,197⟩]⟩, ⟨176, [⟨0,190⟩]⟩,
    ⟨169, [⟨0,182⟩]⟩, ⟨161, [⟨0,174⟩]⟩,
    ⟨153, [⟨0,166⟩]⟩, ⟨145, [⟨0,158⟩]⟩,
    ⟨136, [⟨0,148⟩]⟩, ⟨126, [⟨0,139⟩, ⟨249,289⟩]⟩,
    ⟨116, [⟨0,128⟩, ⟨237,299⟩]⟩, ⟨105, [⟨0,116⟩, ⟨228,306⟩]⟩,
    ⟨93, [⟨0,103⟩, ⟨220,313⟩]⟩, ⟨79, [⟨0,88⟩, ⟨213,318⟩]⟩,
    ⟨63, [⟨0,70⟩, ⟨207,323⟩]⟩, ⟨41, [⟨0,45⟩, ⟨200,327⟩]⟩,
    ⟨0, [⟨194,331⟩]⟩, ⟨0, [⟨189,335⟩]⟩,
    ⟨0, [⟨183,338⟩]⟩, ⟨0, [⟨178,342⟩]⟩,
    ⟨0, [⟨172,345⟩]⟩, ⟨0, [⟨167,348⟩]⟩,
    ⟨0, [⟨162,350⟩]⟩, ⟨0, [⟨157,353⟩]⟩,
    ⟨0, [⟨152,355⟩]⟩, ⟨0, [⟨147,358⟩]⟩,
    ⟨0, [⟨142,360⟩]⟩, ⟨0, [⟨137,362⟩]⟩,
    ⟨0, [⟨133,364⟩]⟩, ⟨0, [⟨128,365⟩]⟩,
    ⟨0, [⟨124,367⟩]⟩, ⟨0, [⟨119,369⟩]⟩,
    ⟨0, [⟨115,370⟩]⟩,
    ⟨0, [⟨110,371⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_096 : Segment quarter 58 96 128 10368 :=
  Segment.checked 96 128 10368 [
    ⟨0, [⟨106,373⟩]⟩, ⟨0, [⟨102,374⟩]⟩,
    ⟨0, [⟨97,375⟩]⟩, ⟨0, [⟨93,376⟩]⟩,
    ⟨0, [⟨89,377⟩]⟩, ⟨0, [⟨85,377⟩]⟩,
    ⟨0, [⟨81,378⟩]⟩, ⟨0, [⟨77,378⟩]⟩,
    ⟨0, [⟨73,379⟩]⟩, ⟨0, [⟨70,379⟩]⟩,
    ⟨0, [⟨66,379⟩]⟩, ⟨0, [⟨62,380⟩]⟩,
    ⟨0, [⟨59,380⟩]⟩, ⟨0, [⟨55,379⟩]⟩,
    ⟨0, [⟨52,379⟩]⟩, ⟨0, [⟨48,379⟩]⟩,
    ⟨0, [⟨45,378⟩]⟩, ⟨0, [⟨42,378⟩]⟩,
    ⟨0, [⟨39,377⟩]⟩, ⟨0, [⟨36,377⟩]⟩,
    ⟨0, [⟨33,376⟩]⟩, ⟨0, [⟨30,375⟩]⟩,
    ⟨0, [⟨27,374⟩]⟩, ⟨0, [⟨25,373⟩]⟩,
    ⟨0, [⟨22,372⟩]⟩, ⟨0, [⟨20,370⟩]⟩,
    ⟨0, [⟨18,369⟩]⟩, ⟨0, [⟨16,368⟩]⟩,
    ⟨0, [⟨14,366⟩]⟩, ⟨0, [⟨12,364⟩]⟩,
    ⟨0, [⟨11,363⟩]⟩,
    ⟨0, [⟨10,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_128 : Segment quarter 58 128 160 13313 :=
  Segment.checked 128 160 13313 [
    ⟨0, [⟨9,359⟩]⟩, ⟨0, [⟨8,357⟩]⟩,
    ⟨0, [⟨8,355⟩]⟩, ⟨0, [⟨8,352⟩]⟩,
    ⟨0, [⟨8,350⟩]⟩, ⟨39, [⟨8,348⟩]⟩,
    ⟨56, [⟨8,345⟩]⟩, ⟨68, [⟨7,342⟩]⟩,
    ⟨79, [⟨7,340⟩]⟩, ⟨88, [⟨5,337⟩]⟩,
    ⟨96, [⟨2,334⟩]⟩, ⟨103, [⟨0,331⟩]⟩,
    ⟨110, [⟨0,327⟩]⟩, ⟨116, [⟨0,324⟩]⟩,
    ⟨122, [⟨0,321⟩]⟩, ⟨127, [⟨0,317⟩]⟩,
    ⟨132, [⟨0,314⟩]⟩, ⟨136, [⟨0,310⟩]⟩,
    ⟨140, [⟨0,306⟩]⟩, ⟨144, [⟨0,302⟩]⟩,
    ⟨147, [⟨0,298⟩]⟩, ⟨150, [⟨0,294⟩]⟩,
    ⟨152, [⟨0,290⟩]⟩, ⟨155, [⟨0,285⟩]⟩,
    ⟨157, [⟨0,281⟩]⟩, ⟨159, [⟨0,276⟩]⟩,
    ⟨160, [⟨0,271⟩]⟩, ⟨161, [⟨0,266⟩]⟩,
    ⟨162, [⟨0,261⟩]⟩, ⟨162, [⟨0,256⟩]⟩,
    ⟨163, [⟨0,251⟩]⟩,
    ⟨162, [⟨0,245⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_160 : Segment quarter 58 160 192 5864 :=
  Segment.checked 160 192 5864 [
    ⟨161, [⟨0,239⟩]⟩, ⟨160, [⟨0,233⟩]⟩,
    ⟨159, [⟨0,227⟩]⟩, ⟨157, [⟨0,221⟩]⟩,
    ⟨155, [⟨0,215⟩]⟩, ⟨152, [⟨0,208⟩]⟩,
    ⟨149, [⟨0,201⟩]⟩, ⟨146, [⟨0,194⟩]⟩,
    ⟨142, [⟨0,186⟩]⟩, ⟨138, [⟨0,178⟩]⟩,
    ⟨133, [⟨0,170⟩]⟩, ⟨128, [⟨0,161⟩]⟩,
    ⟨122, [⟨0,152⟩]⟩, ⟨116, [⟨0,142⟩]⟩,
    ⟨108, [⟨0,132⟩]⟩, ⟨100, [⟨0,121⟩]⟩,
    ⟨91, [⟨0,108⟩]⟩, ⟨80, [⟨0,94⟩]⟩,
    ⟨67, [⟨0,77⟩]⟩, ⟨49, [⟨0,56⟩]⟩,
    ⟨19, [⟨0,17⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_192 : Segment quarter 58 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_224 : Segment quarter 58 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_256 : Segment quarter 58 256 288 201 :=
  Segment.checked 256 288 201 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨28, []⟩,
    ⟨39, [⟨0,35⟩]⟩,
    ⟨47, [⟨0,52⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_288 : Segment quarter 58 288 320 4335 :=
  Segment.checked 288 320 4335 [
    ⟨53, [⟨0,64⟩]⟩, ⟨57, [⟨0,74⟩]⟩,
    ⟨60, [⟨0,82⟩]⟩, ⟨62, [⟨0,89⟩]⟩,
    ⟨63, [⟨5,96⟩]⟩, ⟨63, [⟨10,102⟩]⟩,
    ⟨61, [⟨12,108⟩]⟩, ⟨59, [⟨13,113⟩]⟩,
    ⟨56, [⟨14,118⟩]⟩, ⟨52, [⟨15,122⟩]⟩,
    ⟨46, [⟨15,127⟩]⟩, ⟨38, [⟨15,131⟩]⟩,
    ⟨27, [⟨15,134⟩]⟩, ⟨0, [⟨14,138⟩]⟩,
    ⟨0, [⟨14,141⟩]⟩, ⟨0, [⟨14,144⟩]⟩,
    ⟨0, [⟨14,147⟩]⟩, ⟨0, [⟨14,150⟩]⟩,
    ⟨0, [⟨15,152⟩]⟩, ⟨0, [⟨17,154⟩]⟩,
    ⟨0, [⟨19,156⟩]⟩, ⟨0, [⟨21,158⟩]⟩,
    ⟨0, [⟨23,159⟩]⟩, ⟨0, [⟨26,160⟩]⟩,
    ⟨0, [⟨30,161⟩]⟩, ⟨0, [⟨34,162⟩]⟩,
    ⟨0, [⟨38,162⟩]⟩, ⟨0, [⟨42,163⟩]⟩,
    ⟨0, [⟨47,162⟩]⟩, ⟨0, [⟨52,161⟩]⟩,
    ⟨0, [⟨58,160⟩]⟩,
    ⟨0, [⟨64,158⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_320 : Segment quarter 58 320 352 262 :=
  Segment.checked 320 352 262 [
    ⟨0, [⟨70,156⟩]⟩, ⟨0, [⟨78,152⟩]⟩,
    ⟨0, [⟨87,148⟩]⟩, ⟨0, [⟨99,140⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_352 : Segment quarter 58 352 384 0 :=
  Segment.checked 352 384 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_384 : Segment quarter 58 384 416 11342 :=
  Segment.checked 384 416 11342 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨39, [⟨0,44⟩]⟩,
    ⟨65, [⟨0,74⟩]⟩, ⟨83, [⟨0,95⟩]⟩,
    ⟨97, [⟨0,112⟩]⟩, ⟨110, [⟨0,127⟩]⟩,
    ⟨121, [⟨0,140⟩]⟩, ⟨132, [⟨0,152⟩]⟩,
    ⟨141, [⟨0,164⟩]⟩, ⟨150, [⟨0,174⟩]⟩,
    ⟨158, [⟨0,184⟩]⟩, ⟨165, [⟨0,194⟩]⟩,
    ⟨172, [⟨0,203⟩]⟩, ⟨179, [⟨0,211⟩]⟩,
    ⟨185, [⟨0,220⟩]⟩, ⟨191, [⟨0,228⟩]⟩,
    ⟨197, [⟨0,235⟩]⟩, ⟨202, [⟨0,243⟩]⟩,
    ⟨207, [⟨0,250⟩]⟩, ⟨211, [⟨0,257⟩]⟩,
    ⟨216, [⟨0,264⟩]⟩, ⟨220, [⟨0,271⟩]⟩,
    ⟨223, [⟨0,277⟩]⟩, ⟨227, [⟨0,284⟩]⟩,
    ⟨230, [⟨0,290⟩]⟩, ⟨233, [⟨0,296⟩]⟩,
    ⟨236, [⟨0,302⟩]⟩, ⟨238, [⟨0,308⟩]⟩,
    ⟨240, [⟨0,314⟩]⟩,
    ⟨242, [⟨0,319⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_416 : Segment quarter 58 416 448 20052 :=
  Segment.checked 416 448 20052 [
    ⟨244, [⟨0,325⟩]⟩, ⟨246, [⟨0,330⟩]⟩,
    ⟨247, [⟨0,335⟩]⟩, ⟨248, [⟨0,341⟩]⟩,
    ⟨249, [⟨0,346⟩]⟩, ⟨249, [⟨0,351⟩]⟩,
    ⟨250, [⟨0,356⟩]⟩, ⟨250, [⟨0,360⟩]⟩,
    ⟨250, [⟨0,365⟩]⟩, ⟨249, [⟨0,370⟩]⟩,
    ⟨248, [⟨0,374⟩]⟩, ⟨247, [⟨0,379⟩]⟩,
    ⟨246, [⟨0,383⟩]⟩, ⟨245, [⟨0,387⟩]⟩,
    ⟨243, [⟨0,391⟩]⟩, ⟨242, [⟨0,396⟩]⟩,
    ⟨240, [⟨0,400⟩]⟩, ⟨238, [⟨0,404⟩]⟩,
    ⟨235, [⟨0,407⟩]⟩, ⟨233, [⟨0,411⟩]⟩,
    ⟨230, [⟨0,415⟩]⟩, ⟨228, [⟨0,419⟩]⟩,
    ⟨225, [⟨0,422⟩]⟩, ⟨221, [⟨0,426⟩]⟩,
    ⟨218, [⟨0,429⟩]⟩, ⟨214, [⟨0,432⟩]⟩,
    ⟨211, [⟨0,435⟩]⟩, ⟨207, [⟨0,439⟩]⟩,
    ⟨203, [⟨0,442⟩]⟩, ⟨199, [⟨0,445⟩]⟩,
    ⟨194, [⟨0,448⟩]⟩,
    ⟨190, [⟨0,450⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_448 : Segment quarter 58 448 480 17968 :=
  Segment.checked 448 480 17968 [
    ⟨185, [⟨0,453⟩]⟩, ⟨180, [⟨0,456⟩]⟩,
    ⟨175, [⟨0,459⟩]⟩, ⟨170, [⟨0,461⟩]⟩,
    ⟨165, [⟨0,463⟩]⟩, ⟨159, [⟨0,466⟩]⟩,
    ⟨154, [⟨0,468⟩]⟩, ⟨148, [⟨0,470⟩]⟩,
    ⟨142, [⟨0,473⟩]⟩, ⟨136, [⟨0,475⟩]⟩,
    ⟨130, [⟨0,477⟩]⟩, ⟨124, [⟨0,478⟩]⟩,
    ⟨117, [⟨0,480⟩]⟩, ⟨110, [⟨0,482⟩]⟩,
    ⟨104, [⟨0,484⟩]⟩, ⟨97, [⟨0,485⟩]⟩,
    ⟨89, [⟨0,487⟩]⟩, ⟨82, [⟨6,488⟩]⟩,
    ⟨74, [⟨10,490⟩]⟩, ⟨65, [⟨13,491⟩]⟩,
    ⟨57, [⟨14,492⟩]⟩, ⟨47, [⟨15,493⟩]⟩,
    ⟨36, [⟨15,494⟩]⟩, ⟨21, [⟨16,495⟩]⟩,
    ⟨0, [⟨16,496⟩]⟩, ⟨0, [⟨17,497⟩]⟩,
    ⟨0, [⟨17,498⟩]⟩, ⟨0, [⟨18,498⟩]⟩,
    ⟨0, [⟨19,499⟩]⟩, ⟨0, [⟨21,499⟩]⟩,
    ⟨0, [⟨23,499⟩]⟩,
    ⟨0, [⟨25,500⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment058_480 : Segment quarter 58 480 512 17429 :=
  Segment.checked 480 512 17429 [
    ⟨0, [⟨27,500⟩]⟩, ⟨0, [⟨30,500⟩]⟩,
    ⟨0, [⟨33,500⟩]⟩, ⟨0, [⟨37,500⟩]⟩,
    ⟨0, [⟨41,500⟩]⟩, ⟨0, [⟨45,500⟩]⟩,
    ⟨0, [⟨49,499⟩]⟩, ⟨0, [⟨54,499⟩]⟩,
    ⟨0, [⟨59,498⟩]⟩, ⟨10, [⟨64,498⟩]⟩,
    ⟨30, [⟨70,497⟩]⟩, ⟨42, [⟨0,22⟩, ⟨75,497⟩]⟩,
    ⟨53, [⟨0,35⟩, ⟨80,496⟩]⟩, ⟨62, [⟨0,44⟩, ⟨85,495⟩]⟩,
    ⟨71, [⟨0,52⟩, ⟨89,494⟩]⟩, ⟨79, [⟨0,59⟩, ⟨93,493⟩]⟩,
    ⟨87, [⟨0,66⟩, ⟨97,492⟩]⟩, ⟨95, [⟨0,73⟩, ⟨99,491⟩]⟩,
    ⟨103, [⟨0,80⟩, ⟨100,490⟩]⟩, ⟨110, [⟨0,88⟩, ⟨100,144⟩, ⟨144,488⟩]⟩,
    ⟨117, [⟨0,96⟩, ⟨96,108⟩, ⟨108,487⟩]⟩, ⟨124, [⟨0,96⟩, ⟨96,120⟩, ⟨120,486⟩]⟩,
    ⟨131, [⟨0,96⟩, ⟨96,120⟩, ⟨120,484⟩]⟩, ⟨138, [⟨0,96⟩, ⟨96,120⟩, ⟨120,482⟩]⟩,
    ⟨144, [⟨0,96⟩, ⟨96,144⟩, ⟨144,481⟩]⟩, ⟨151, [⟨0,96⟩, ⟨96,144⟩, ⟨144,479⟩]⟩,
    ⟨157, [⟨0,96⟩, ⟨96,144⟩, ⟨144,477⟩]⟩, ⟨163, [⟨0,96⟩, ⟨96,144⟩, ⟨144,475⟩]⟩,
    ⟨169, [⟨0,144⟩, ⟨144,473⟩]⟩, ⟨175, [⟨0,144⟩, ⟨144,471⟩]⟩,
    ⟨181, [⟨0,144⟩, ⟨144,469⟩]⟩,
    ⟨187, [⟨0,144⟩, ⟨144,384⟩, ⟨384,467⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row058 : Segment quarter 58 0 512 148037 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment058_000 segment058_032) (Segment.join segment058_064 segment058_096)) (Segment.join (Segment.join segment058_128 segment058_160) (Segment.join segment058_192 segment058_224))) (Segment.join (Segment.join (Segment.join segment058_256 segment058_288) (Segment.join segment058_320 segment058_352)) (Segment.join (Segment.join segment058_384 segment058_416) (Segment.join segment058_448 segment058_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_000 : Segment quarter 59 0 32 21540 :=
  Segment.checked 0 32 21540 [
    ⟨195, [⟨0,96⟩, ⟨96,192⟩, ⟨192,464⟩]⟩, ⟨201, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨206, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨211, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,422⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,419⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,413⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,409⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,406⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,402⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,396⟩, ⟨396,399⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,393⟩, ⟨393,395⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,384⟩, ⟨384,391⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,384⟩, ⟨384,388⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,384⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,380⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,376⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,372⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,368⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,364⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_032 : Segment quarter 59 32 64 17289 :=
  Segment.checked 32 64 17289 [
    ⟨289, [⟨0,288⟩, ⟨288,360⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,347⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,343⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,339⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,334⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,330⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,325⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,321⟩]⟩,
    ⟨277, [⟨0,288⟩, ⟨288,316⟩]⟩, ⟨275, [⟨0,306⟩, ⟨306,311⟩]⟩,
    ⟨273, [⟨0,306⟩, ⟨306,307⟩]⟩, ⟨270, [⟨0,302⟩]⟩,
    ⟨267, [⟨0,297⟩]⟩, ⟨264, [⟨0,292⟩]⟩,
    ⟨261, [⟨0,287⟩]⟩, ⟨258, [⟨0,282⟩]⟩,
    ⟨254, [⟨0,277⟩]⟩, ⟨250, [⟨0,271⟩]⟩,
    ⟨246, [⟨0,266⟩]⟩, ⟨242, [⟨0,261⟩]⟩,
    ⟨237, [⟨0,255⟩]⟩, ⟨233, [⟨0,250⟩]⟩,
    ⟨228, [⟨0,244⟩]⟩, ⟨223, [⟨0,238⟩]⟩,
    ⟨217, [⟨0,232⟩]⟩, ⟨212, [⟨0,226⟩]⟩,
    ⟨206, [⟨0,220⟩]⟩, ⟨200, [⟨0,214⟩]⟩,
    ⟨194, [⟨0,207⟩]⟩,
    ⟨187, [⟨0,200⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_064 : Segment quarter 59 64 96 8052 :=
  Segment.checked 64 96 8052 [
    ⟨180, [⟨0,193⟩]⟩, ⟨173, [⟨0,186⟩]⟩,
    ⟨165, [⟨0,179⟩]⟩, ⟨158, [⟨0,171⟩]⟩,
    ⟨149, [⟨0,162⟩]⟩, ⟨141, [⟨0,154⟩]⟩,
    ⟨132, [⟨0,144⟩, ⟨250,289⟩]⟩, ⟨122, [⟨0,134⟩, ⟨238,300⟩]⟩,
    ⟨111, [⟨0,123⟩, ⟨229,307⟩]⟩, ⟨100, [⟨0,111⟩, ⟨221,313⟩]⟩,
    ⟨87, [⟨0,97⟩, ⟨214,319⟩]⟩, ⟨73, [⟨0,81⟩, ⟨208,323⟩]⟩,
    ⟨55, [⟨0,61⟩, ⟨202,328⟩]⟩, ⟨29, [⟨0,30⟩, ⟨196,332⟩]⟩,
    ⟨0, [⟨190,336⟩]⟩, ⟨0, [⟨184,339⟩]⟩,
    ⟨0, [⟨179,342⟩]⟩, ⟨0, [⟨173,345⟩]⟩,
    ⟨0, [⟨168,348⟩]⟩, ⟨0, [⟨163,351⟩]⟩,
    ⟨0, [⟨158,354⟩]⟩, ⟨0, [⟨153,356⟩]⟩,
    ⟨0, [⟨148,358⟩]⟩, ⟨0, [⟨143,361⟩]⟩,
    ⟨0, [⟨139,363⟩]⟩, ⟨0, [⟨134,365⟩]⟩,
    ⟨0, [⟨129,366⟩]⟩, ⟨0, [⟨125,368⟩]⟩,
    ⟨0, [⟨120,370⟩]⟩, ⟨0, [⟨116,371⟩]⟩,
    ⟨0, [⟨112,372⟩]⟩,
    ⟨0, [⟨107,374⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_096 : Segment quarter 59 96 128 10475 :=
  Segment.checked 96 128 10475 [
    ⟨0, [⟨103,375⟩]⟩, ⟨0, [⟨99,376⟩]⟩,
    ⟨0, [⟨95,377⟩]⟩, ⟨0, [⟨90,378⟩]⟩,
    ⟨0, [⟨86,378⟩]⟩, ⟨0, [⟨82,379⟩]⟩,
    ⟨0, [⟨78,380⟩]⟩, ⟨0, [⟨75,380⟩]⟩,
    ⟨0, [⟨71,381⟩]⟩, ⟨0, [⟨67,381⟩]⟩,
    ⟨0, [⟨63,381⟩]⟩, ⟨0, [⟨60,381⟩]⟩,
    ⟨0, [⟨56,381⟩]⟩, ⟨0, [⟨53,381⟩]⟩,
    ⟨0, [⟨49,380⟩]⟩, ⟨0, [⟨46,380⟩]⟩,
    ⟨0, [⟨43,380⟩]⟩, ⟨0, [⟨40,379⟩]⟩,
    ⟨0, [⟨37,378⟩]⟩, ⟨0, [⟨34,378⟩]⟩,
    ⟨0, [⟨31,377⟩]⟩, ⟨0, [⟨28,376⟩]⟩,
    ⟨0, [⟨26,375⟩]⟩, ⟨0, [⟨23,374⟩]⟩,
    ⟨0, [⟨21,372⟩]⟩, ⟨0, [⟨18,371⟩]⟩,
    ⟨0, [⟨16,370⟩]⟩, ⟨0, [⟨14,368⟩]⟩,
    ⟨0, [⟨13,366⟩]⟩, ⟨0, [⟨11,365⟩]⟩,
    ⟨0, [⟨10,363⟩]⟩,
    ⟨0, [⟨9,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_128 : Segment quarter 59 128 160 13416 :=
  Segment.checked 128 160 13416 [
    ⟨0, [⟨8,359⟩]⟩, ⟨0, [⟨8,357⟩]⟩,
    ⟨0, [⟨8,355⟩]⟩, ⟨0, [⟨8,352⟩]⟩,
    ⟨32, [⟨8,350⟩]⟩, ⟨51, [⟨8,347⟩]⟩,
    ⟨64, [⟨7,345⟩]⟩, ⟨76, [⟨7,342⟩]⟩,
    ⟨85, [⟨6,339⟩]⟩, ⟨94, [⟨4,336⟩]⟩,
    ⟨101, [⟨0,333⟩]⟩, ⟨108, [⟨0,330⟩]⟩,
    ⟨114, [⟨0,327⟩]⟩, ⟨120, [⟨0,324⟩]⟩,
    ⟨125, [⟨0,320⟩]⟩, ⟨130, [⟨0,317⟩]⟩,
    ⟨135, [⟨0,313⟩]⟩, ⟨139, [⟨0,309⟩]⟩,
    ⟨143, [⟨0,305⟩]⟩, ⟨146, [⟨0,301⟩]⟩,
    ⟨149, [⟨0,297⟩]⟩, ⟨152, [⟨0,293⟩]⟩,
    ⟨155, [⟨0,288⟩]⟩, ⟨157, [⟨0,284⟩]⟩,
    ⟨159, [⟨0,279⟩]⟩, ⟨160, [⟨0,275⟩]⟩,
    ⟨161, [⟨0,270⟩]⟩, ⟨162, [⟨0,265⟩]⟩,
    ⟨163, [⟨0,260⟩]⟩, ⟨163, [⟨0,254⟩]⟩,
    ⟨163, [⟨0,249⟩]⟩,
    ⟨163, [⟨0,243⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_160 : Segment quarter 59 160 192 5713 :=
  Segment.checked 160 192 5713 [
    ⟨162, [⟨0,237⟩]⟩, ⟨161, [⟨0,232⟩]⟩,
    ⟨159, [⟨0,225⟩]⟩, ⟨157, [⟨0,219⟩]⟩,
    ⟨154, [⟨0,212⟩]⟩, ⟨152, [⟨0,206⟩]⟩,
    ⟨149, [⟨0,198⟩]⟩, ⟨145, [⟨0,191⟩]⟩,
    ⟨141, [⟨0,183⟩]⟩, ⟨137, [⟨0,175⟩]⟩,
    ⟨132, [⟨0,167⟩]⟩, ⟨126, [⟨0,158⟩]⟩,
    ⟨120, [⟨0,149⟩]⟩, ⟨113, [⟨0,139⟩]⟩,
    ⟨105, [⟨0,128⟩]⟩, ⟨97, [⟨0,116⟩]⟩,
    ⟨87, [⟨0,103⟩]⟩, ⟨75, [⟨0,88⟩]⟩,
    ⟨60, [⟨0,70⟩]⟩, ⟨40, [⟨0,45⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_192 : Segment quarter 59 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_224 : Segment quarter 59 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_256 : Segment quarter 59 256 288 240 :=
  Segment.checked 256 288 240 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨17, []⟩, ⟨33, []⟩,
    ⟨42, [⟨0,42⟩]⟩,
    ⟨49, [⟨0,57⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_288 : Segment quarter 59 288 320 4234 :=
  Segment.checked 288 320 4234 [
    ⟨54, [⟨0,68⟩]⟩, ⟨58, [⟨0,77⟩]⟩,
    ⟨60, [⟨0,84⟩]⟩, ⟨62, [⟨3,91⟩]⟩,
    ⟨62, [⟨9,98⟩]⟩, ⟨61, [⟨12,104⟩]⟩,
    ⟨59, [⟨13,109⟩]⟩, ⟨56, [⟨14,114⟩]⟩,
    ⟨53, [⟨15,119⟩]⟩, ⟨48, [⟨15,123⟩]⟩,
    ⟨41, [⟨15,127⟩]⟩, ⟨31, [⟨15,131⟩]⟩,
    ⟨15, [⟨15,135⟩]⟩, ⟨0, [⟨14,138⟩]⟩,
    ⟨0, [⟨14,141⟩]⟩, ⟨0, [⟨14,144⟩]⟩,
    ⟨0, [⟨14,147⟩]⟩, ⟨0, [⟨15,149⟩]⟩,
    ⟨0, [⟨16,151⟩]⟩, ⟨0, [⟨18,153⟩]⟩,
    ⟨0, [⟨20,155⟩]⟩, ⟨0, [⟨23,156⟩]⟩,
    ⟨0, [⟨26,158⟩]⟩, ⟨0, [⟨29,159⟩]⟩,
    ⟨0, [⟨33,160⟩]⟩, ⟨0, [⟨37,160⟩]⟩,
    ⟨0, [⟨41,160⟩]⟩, ⟨0, [⟨46,160⟩]⟩,
    ⟨0, [⟨51,159⟩]⟩, ⟨0, [⟨56,158⟩]⟩,
    ⟨0, [⟨62,156⟩]⟩,
    ⟨0, [⟨69,154⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_320 : Segment quarter 59 320 352 173 :=
  Segment.checked 320 352 173 [
    ⟨0, [⟨77,150⟩]⟩, ⟨0, [⟨86,146⟩]⟩,
    ⟨0, [⟨98,138⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_352 : Segment quarter 59 352 384 0 :=
  Segment.checked 352 384 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_384 : Segment quarter 59 384 416 11540 :=
  Segment.checked 384 416 11540 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨72, [⟨0,83⟩]⟩, ⟨89, [⟨0,102⟩]⟩,
    ⟨103, [⟨0,118⟩]⟩, ⟨115, [⟨0,132⟩]⟩,
    ⟨126, [⟨0,145⟩]⟩, ⟨135, [⟨0,157⟩]⟩,
    ⟨145, [⟨0,168⟩]⟩, ⟨153, [⟨0,178⟩]⟩,
    ⟨161, [⟨0,188⟩]⟩, ⟨168, [⟨0,197⟩]⟩,
    ⟨175, [⟨0,206⟩]⟩, ⟨181, [⟨0,215⟩]⟩,
    ⟨188, [⟨0,223⟩]⟩, ⟨193, [⟨0,231⟩]⟩,
    ⟨199, [⟨0,238⟩]⟩, ⟨204, [⟨0,246⟩]⟩,
    ⟨208, [⟨0,253⟩]⟩, ⟨213, [⟨0,260⟩]⟩,
    ⟨217, [⟨0,267⟩]⟩, ⟨221, [⟨0,273⟩]⟩,
    ⟨225, [⟨0,280⟩]⟩, ⟨228, [⟨0,286⟩]⟩,
    ⟨231, [⟨0,292⟩]⟩, ⟨234, [⟨0,299⟩]⟩,
    ⟨236, [⟨0,304⟩]⟩, ⟨239, [⟨0,310⟩]⟩,
    ⟨241, [⟨0,316⟩]⟩,
    ⟨243, [⟨0,321⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_416 : Segment quarter 59 416 448 20055 :=
  Segment.checked 416 448 20055 [
    ⟨245, [⟨0,327⟩]⟩, ⟨246, [⟨0,332⟩]⟩,
    ⟨247, [⟨0,338⟩]⟩, ⟨248, [⟨0,343⟩]⟩,
    ⟨249, [⟨0,348⟩]⟩, ⟨249, [⟨0,353⟩]⟩,
    ⟨249, [⟨0,357⟩]⟩, ⟨249, [⟨0,362⟩]⟩,
    ⟨249, [⟨0,367⟩]⟩, ⟨248, [⟨0,372⟩]⟩,
    ⟨247, [⟨0,376⟩]⟩, ⟨246, [⟨0,380⟩]⟩,
    ⟨245, [⟨0,385⟩]⟩, ⟨244, [⟨0,389⟩]⟩,
    ⟨242, [⟨0,393⟩]⟩, ⟨240, [⟨0,397⟩]⟩,
    ⟨238, [⟨0,401⟩]⟩, ⟨236, [⟨0,405⟩]⟩,
    ⟨234, [⟨0,409⟩]⟩, ⟨231, [⟨0,413⟩]⟩,
    ⟨229, [⟨0,416⟩]⟩, ⟨226, [⟨0,420⟩]⟩,
    ⟨222, [⟨0,423⟩]⟩, ⟨219, [⟨0,427⟩]⟩,
    ⟨216, [⟨0,430⟩]⟩, ⟨212, [⟨0,433⟩]⟩,
    ⟨208, [⟨0,437⟩]⟩, ⟨204, [⟨0,440⟩]⟩,
    ⟨200, [⟨0,443⟩]⟩, ⟨196, [⟨0,446⟩]⟩,
    ⟨192, [⟨0,449⟩]⟩,
    ⟨187, [⟨0,451⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_448 : Segment quarter 59 448 480 17849 :=
  Segment.checked 448 480 17849 [
    ⟨182, [⟨0,454⟩]⟩, ⟨177, [⟨0,457⟩]⟩,
    ⟨172, [⟨0,459⟩]⟩, ⟨167, [⟨0,462⟩]⟩,
    ⟨162, [⟨0,464⟩]⟩, ⟨156, [⟨0,467⟩]⟩,
    ⟨150, [⟨0,469⟩]⟩, ⟨145, [⟨0,471⟩]⟩,
    ⟨139, [⟨0,473⟩]⟩, ⟨132, [⟨0,475⟩]⟩,
    ⟨126, [⟨0,477⟩]⟩, ⟨120, [⟨0,479⟩]⟩,
    ⟨113, [⟨0,481⟩]⟩, ⟨106, [⟨0,482⟩]⟩,
    ⟨99, [⟨0,484⟩]⟩, ⟨92, [⟨0,486⟩]⟩,
    ⟨85, [⟨0,487⟩]⟩, ⟨77, [⟨9,489⟩]⟩,
    ⟨69, [⟨12,490⟩]⟩, ⟨60, [⟨13,491⟩]⟩,
    ⟨51, [⟨14,492⟩]⟩, ⟨40, [⟨15,493⟩]⟩,
    ⟨27, [⟨15,494⟩]⟩, ⟨0, [⟨16,495⟩]⟩,
    ⟨0, [⟨16,496⟩]⟩, ⟨0, [⟨17,497⟩]⟩,
    ⟨0, [⟨17,497⟩]⟩, ⟨0, [⟨18,498⟩]⟩,
    ⟨0, [⟨20,499⟩]⟩, ⟨0, [⟨22,499⟩]⟩,
    ⟨0, [⟨24,499⟩]⟩,
    ⟨0, [⟨26,500⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment059_480 : Segment quarter 59 480 512 17497 :=
  Segment.checked 480 512 17497 [
    ⟨0, [⟨29,500⟩]⟩, ⟨0, [⟨32,500⟩]⟩,
    ⟨0, [⟨35,500⟩]⟩, ⟨0, [⟨39,500⟩]⟩,
    ⟨0, [⟨43,499⟩]⟩, ⟨0, [⟨47,499⟩]⟩,
    ⟨0, [⟨52,499⟩]⟩, ⟨0, [⟨57,498⟩]⟩,
    ⟨0, [⟨62,498⟩]⟩, ⟨20, [⟨67,497⟩]⟩,
    ⟨36, [⟨0,10⟩, ⟨72,497⟩]⟩, ⟨47, [⟨0,29⟩, ⟨77,496⟩]⟩,
    ⟨57, [⟨0,40⟩, ⟨83,495⟩]⟩, ⟨66, [⟨0,48⟩, ⟨87,494⟩]⟩,
    ⟨75, [⟨0,56⟩, ⟨92,493⟩]⟩, ⟨83, [⟨0,63⟩, ⟨96,492⟩]⟩,
    ⟨91, [⟨0,69⟩, ⟨99,491⟩]⟩, ⟨99, [⟨0,76⟩, ⟨101,490⟩]⟩,
    ⟨106, [⟨0,84⟩, ⟨101,489⟩]⟩, ⟨113, [⟨0,93⟩, ⟨100,120⟩, ⟨120,487⟩]⟩,
    ⟨121, [⟨0,96⟩, ⟨96,108⟩, ⟨108,486⟩]⟩, ⟨127, [⟨0,96⟩, ⟨96,120⟩, ⟨120,484⟩]⟩,
    ⟨134, [⟨0,96⟩, ⟨96,120⟩, ⟨120,483⟩]⟩, ⟨141, [⟨0,120⟩, ⟨120,481⟩]⟩,
    ⟨148, [⟨0,96⟩, ⟨96,144⟩, ⟨144,480⟩]⟩, ⟨154, [⟨0,96⟩, ⟨96,144⟩, ⟨144,478⟩]⟩,
    ⟨160, [⟨0,96⟩, ⟨96,144⟩, ⟨144,476⟩]⟩, ⟨166, [⟨0,144⟩, ⟨144,474⟩]⟩,
    ⟨172, [⟨0,144⟩, ⟨144,472⟩]⟩, ⟨178, [⟨0,144⟩, ⟨144,470⟩]⟩,
    ⟨184, [⟨0,144⟩, ⟨144,432⟩, ⟨432,468⟩]⟩,
    ⟨190, [⟨0,96⟩, ⟨96,192⟩, ⟨192,466⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row059 : Segment quarter 59 0 512 148073 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment059_000 segment059_032) (Segment.join segment059_064 segment059_096)) (Segment.join (Segment.join segment059_128 segment059_160) (Segment.join segment059_192 segment059_224))) (Segment.join (Segment.join (Segment.join segment059_256 segment059_288) (Segment.join segment059_320 segment059_352)) (Segment.join (Segment.join segment059_384 segment059_416) (Segment.join segment059_448 segment059_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_000 : Segment quarter 60 0 32 21530 :=
  Segment.checked 0 32 21530 [
    ⟨198, [⟨0,96⟩, ⟨96,192⟩, ⟨192,462⟩]⟩, ⟨203, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,424⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,420⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,417⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,410⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,407⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,402⟩, ⟨402,404⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,396⟩, ⟨396,400⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,384⟩, ⟨384,396⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,384⟩, ⟨384,393⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,384⟩, ⟨384,389⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,385⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,382⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,378⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,374⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,370⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,362⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_032 : Segment quarter 60 32 64 17155 :=
  Segment.checked 32 64 17155 [
    ⟨289, [⟨0,288⟩, ⟨288,358⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,353⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,349⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,341⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,336⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,332⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,327⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,323⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,318⟩]⟩,
    ⟨277, [⟨0,288⟩, ⟨288,313⟩]⟩, ⟨274, [⟨0,306⟩, ⟨306,309⟩]⟩,
    ⟨272, [⟨0,304⟩]⟩, ⟨269, [⟨0,299⟩]⟩,
    ⟨266, [⟨0,294⟩]⟩, ⟨263, [⟨0,289⟩]⟩,
    ⟨260, [⟨0,284⟩]⟩, ⟨256, [⟨0,279⟩]⟩,
    ⟨252, [⟨0,274⟩]⟩, ⟨248, [⟨0,269⟩]⟩,
    ⟨244, [⟨0,263⟩]⟩, ⟨240, [⟨0,258⟩]⟩,
    ⟨235, [⟨0,252⟩]⟩, ⟨231, [⟨0,247⟩]⟩,
    ⟨226, [⟨0,241⟩]⟩, ⟨220, [⟨0,235⟩]⟩,
    ⟨215, [⟨0,229⟩]⟩, ⟨209, [⟨0,223⟩]⟩,
    ⟨203, [⟨0,217⟩]⟩, ⟨197, [⟨0,211⟩]⟩,
    ⟨191, [⟨0,204⟩]⟩,
    ⟨184, [⟨0,197⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_064 : Segment quarter 60 64 96 8127 :=
  Segment.checked 64 96 8127 [
    ⟨177, [⟨0,190⟩]⟩, ⟨170, [⟨0,183⟩]⟩,
    ⟨162, [⟨0,175⟩]⟩, ⟨154, [⟨0,167⟩]⟩,
    ⟨146, [⟨0,159⟩]⟩, ⟨137, [⟨0,150⟩, ⟨251,290⟩]⟩,
    ⟨128, [⟨0,140⟩, ⟨239,300⟩]⟩, ⟨118, [⟨0,130⟩, ⟨230,308⟩]⟩,
    ⟨107, [⟨0,118⟩, ⟨223,314⟩]⟩, ⟨95, [⟨0,106⟩, ⟨216,319⟩]⟩,
    ⟨82, [⟨0,91⟩, ⟨209,324⟩]⟩, ⟨66, [⟨0,74⟩, ⟨203,328⟩]⟩,
    ⟨46, [⟨0,51⟩, ⟨197,332⟩]⟩, ⟨0, [⟨191,336⟩]⟩,
    ⟨0, [⟨186,340⟩]⟩, ⟨0, [⟨180,343⟩]⟩,
    ⟨0, [⟨175,346⟩]⟩, ⟨0, [⟨170,349⟩]⟩,
    ⟨0, [⟨164,352⟩]⟩, ⟨0, [⟨159,354⟩]⟩,
    ⟨0, [⟨154,357⟩]⟩, ⟨0, [⟨150,359⟩]⟩,
    ⟨0, [⟨145,361⟩]⟩, ⟨0, [⟨140,363⟩]⟩,
    ⟨0, [⟨135,365⟩]⟩, ⟨0, [⟨131,367⟩]⟩,
    ⟨0, [⟨126,369⟩]⟩, ⟨0, [⟨122,371⟩]⟩,
    ⟨0, [⟨117,372⟩]⟩, ⟨0, [⟨113,373⟩]⟩,
    ⟨0, [⟨108,375⟩]⟩,
    ⟨0, [⟨104,376⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_096 : Segment quarter 60 96 128 10566 :=
  Segment.checked 96 128 10566 [
    ⟨0, [⟨100,377⟩]⟩, ⟨0, [⟨96,378⟩]⟩,
    ⟨0, [⟨92,379⟩]⟩, ⟨0, [⟨88,380⟩]⟩,
    ⟨0, [⟨84,380⟩]⟩, ⟨0, [⟨80,381⟩]⟩,
    ⟨0, [⟨76,381⟩]⟩, ⟨0, [⟨72,382⟩]⟩,
    ⟨0, [⟨68,382⟩]⟩, ⟨0, [⟨65,382⟩]⟩,
    ⟨0, [⟨61,382⟩]⟩, ⟨0, [⟨57,382⟩]⟩,
    ⟨0, [⟨54,382⟩]⟩, ⟨0, [⟨51,382⟩]⟩,
    ⟨0, [⟨47,382⟩]⟩, ⟨0, [⟨44,381⟩]⟩,
    ⟨0, [⟨41,381⟩]⟩, ⟨0, [⟨38,380⟩]⟩,
    ⟨0, [⟨35,379⟩]⟩, ⟨0, [⟨32,378⟩]⟩,
    ⟨0, [⟨29,377⟩]⟩, ⟨0, [⟨26,376⟩]⟩,
    ⟨0, [⟨24,375⟩]⟩, ⟨0, [⟨21,374⟩]⟩,
    ⟨0, [⟨19,373⟩]⟩, ⟨0, [⟨17,371⟩]⟩,
    ⟨0, [⟨15,370⟩]⟩, ⟨0, [⟨13,368⟩]⟩,
    ⟨0, [⟨12,367⟩]⟩, ⟨0, [⟨10,365⟩]⟩,
    ⟨0, [⟨9,363⟩]⟩,
    ⟨0, [⟨9,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_128 : Segment quarter 60 128 160 13517 :=
  Segment.checked 128 160 13517 [
    ⟨0, [⟨8,359⟩]⟩, ⟨0, [⟨8,357⟩]⟩,
    ⟨0, [⟨8,355⟩]⟩, ⟨22, [⟨8,352⟩]⟩,
    ⟨45, [⟨8,350⟩]⟩, ⟨60, [⟨8,347⟩]⟩,
    ⟨72, [⟨7,345⟩]⟩, ⟨82, [⟨6,342⟩]⟩,
    ⟨91, [⟨5,339⟩]⟩, ⟨99, [⟨0,336⟩]⟩,
    ⟨106, [⟨0,333⟩]⟩, ⟨112, [⟨0,330⟩]⟩,
    ⟨118, [⟨0,326⟩]⟩, ⟨124, [⟨0,323⟩]⟩,
    ⟨129, [⟨0,319⟩]⟩, ⟨134, [⟨0,316⟩]⟩,
    ⟨138, [⟨0,312⟩]⟩, ⟨142, [⟨0,308⟩]⟩,
    ⟨145, [⟨0,304⟩]⟩, ⟨149, [⟨0,300⟩]⟩,
    ⟨152, [⟨0,296⟩]⟩, ⟨154, [⟨0,292⟩]⟩,
    ⟨156, [⟨0,287⟩]⟩, ⟨158, [⟨0,283⟩]⟩,
    ⟨160, [⟨0,278⟩]⟩, ⟨162, [⟨0,273⟩]⟩,
    ⟨163, [⟨0,268⟩]⟩, ⟨163, [⟨0,263⟩]⟩,
    ⟨164, [⟨0,258⟩]⟩, ⟨164, [⟨0,253⟩]⟩,
    ⟨164, [⟨0,247⟩]⟩,
    ⟨163, [⟨0,241⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_160 : Segment quarter 60 160 192 5576 :=
  Segment.checked 160 192 5576 [
    ⟨162, [⟨0,236⟩]⟩, ⟨161, [⟨0,229⟩]⟩,
    ⟨159, [⟨0,223⟩]⟩, ⟨156, [⟨0,217⟩]⟩,
    ⟨154, [⟨0,210⟩]⟩, ⟨151, [⟨0,203⟩]⟩,
    ⟨148, [⟨0,196⟩]⟩, ⟨144, [⟨0,188⟩]⟩,
    ⟨140, [⟨0,181⟩]⟩, ⟨135, [⟨0,172⟩]⟩,
    ⟨130, [⟨0,164⟩]⟩, ⟨124, [⟨0,155⟩]⟩,
    ⟨118, [⟨0,145⟩]⟩, ⟨110, [⟨0,135⟩]⟩,
    ⟨102, [⟨0,123⟩]⟩, ⟨93, [⟨0,111⟩]⟩,
    ⟨82, [⟨0,97⟩]⟩, ⟨70, [⟨0,81⟩]⟩,
    ⟨53, [⟨0,61⟩]⟩, ⟨28, [⟨0,29⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_192 : Segment quarter 60 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_224 : Segment quarter 60 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_256 : Segment quarter 60 256 288 292 :=
  Segment.checked 256 288 292 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨25, []⟩, ⟨37, [⟨0,25⟩]⟩,
    ⟨45, [⟨0,48⟩]⟩,
    ⟨51, [⟨0,61⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_288 : Segment quarter 60 288 320 4115 :=
  Segment.checked 288 320 4115 [
    ⟨55, [⟨0,71⟩]⟩, ⟨58, [⟨0,79⟩]⟩,
    ⟨60, [⟨0,87⟩]⟩, ⟨61, [⟨8,93⟩]⟩,
    ⟨61, [⟨11,99⟩]⟩, ⟨59, [⟨13,105⟩]⟩,
    ⟨57, [⟨14,110⟩]⟩, ⟨54, [⟨15,115⟩]⟩,
    ⟨49, [⟨15,120⟩]⟩, ⟨43, [⟨15,124⟩]⟩,
    ⟨35, [⟨15,128⟩]⟩, ⟨22, [⟨15,132⟩]⟩,
    ⟨0, [⟨15,135⟩]⟩, ⟨0, [⟨14,138⟩]⟩,
    ⟨0, [⟨14,141⟩]⟩, ⟨0, [⟨14,144⟩]⟩,
    ⟨0, [⟨15,146⟩]⟩, ⟨0, [⟨16,149⟩]⟩,
    ⟨0, [⟨18,151⟩]⟩, ⟨0, [⟨20,152⟩]⟩,
    ⟨0, [⟨22,154⟩]⟩, ⟨0, [⟨25,155⟩]⟩,
    ⟨0, [⟨28,156⟩]⟩, ⟨0, [⟨32,157⟩]⟩,
    ⟨0, [⟨35,158⟩]⟩, ⟨0, [⟨40,158⟩]⟩,
    ⟨0, [⟨44,158⟩]⟩, ⟨0, [⟨49,157⟩]⟩,
    ⟨0, [⟨55,156⟩]⟩, ⟨0, [⟨61,154⟩]⟩,
    ⟨0, [⟨68,152⟩]⟩,
    ⟨0, [⟨75,148⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_320 : Segment quarter 60 320 352 100 :=
  Segment.checked 320 352 100 [
    ⟨0, [⟨84,144⟩]⟩, ⟨0, [⟨96,136⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_352 : Segment quarter 60 352 384 0 :=
  Segment.checked 352 384 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_384 : Segment quarter 60 384 416 11798 :=
  Segment.checked 384 416 11798 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨32, [⟨0,35⟩]⟩, ⟨60, [⟨0,69⟩]⟩,
    ⟨79, [⟨0,91⟩]⟩, ⟨95, [⟨0,109⟩]⟩,
    ⟨108, [⟨0,124⟩]⟩, ⟨119, [⟨0,138⟩]⟩,
    ⟨130, [⟨0,150⟩]⟩, ⟨139, [⟨0,162⟩]⟩,
    ⟨148, [⟨0,172⟩]⟩, ⟨156, [⟨0,182⟩]⟩,
    ⟨164, [⟨0,192⟩]⟩, ⟨171, [⟨0,201⟩]⟩,
    ⟨178, [⟨0,210⟩]⟩, ⟨184, [⟨0,218⟩]⟩,
    ⟨190, [⟨0,226⟩]⟩, ⟨195, [⟨0,234⟩]⟩,
    ⟨201, [⟨0,241⟩]⟩, ⟨205, [⟨0,249⟩]⟩,
    ⟨210, [⟨0,256⟩]⟩, ⟨214, [⟨0,263⟩]⟩,
    ⟨218, [⟨0,270⟩]⟩, ⟨222, [⟨0,276⟩]⟩,
    ⟨226, [⟨0,283⟩]⟩, ⟨229, [⟨0,289⟩]⟩,
    ⟨232, [⟨0,295⟩]⟩, ⟨235, [⟨0,301⟩]⟩,
    ⟨237, [⟨0,307⟩]⟩, ⟨239, [⟨0,313⟩]⟩,
    ⟨241, [⟨0,318⟩]⟩,
    ⟨243, [⟨0,324⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_416 : Segment quarter 60 416 448 20064 :=
  Segment.checked 416 448 20064 [
    ⟨245, [⟨0,329⟩]⟩, ⟨246, [⟨0,334⟩]⟩,
    ⟨247, [⟨0,340⟩]⟩, ⟨248, [⟨0,345⟩]⟩,
    ⟨249, [⟨0,350⟩]⟩, ⟨249, [⟨0,355⟩]⟩,
    ⟨249, [⟨0,359⟩]⟩, ⟨249, [⟨0,364⟩]⟩,
    ⟨248, [⟨0,369⟩]⟩, ⟨247, [⟨0,373⟩]⟩,
    ⟨246, [⟨0,378⟩]⟩, ⟨245, [⟨0,382⟩]⟩,
    ⟨244, [⟨0,386⟩]⟩, ⟨243, [⟨0,391⟩]⟩,
    ⟨241, [⟨0,395⟩]⟩, ⟨239, [⟨0,399⟩]⟩,
    ⟨237, [⟨0,403⟩]⟩, ⟨235, [⟨0,407⟩]⟩,
    ⟨232, [⟨0,410⟩]⟩, ⟨229, [⟨0,414⟩]⟩,
    ⟨227, [⟨0,418⟩]⟩, ⟨224, [⟨0,421⟩]⟩,
    ⟨220, [⟨0,425⟩]⟩, ⟨217, [⟨0,428⟩]⟩,
    ⟨213, [⟨0,431⟩]⟩, ⟨210, [⟨0,435⟩]⟩,
    ⟨206, [⟨0,438⟩]⟩, ⟨202, [⟨0,441⟩]⟩,
    ⟨198, [⟨0,444⟩]⟩, ⟨193, [⟨0,447⟩]⟩,
    ⟨189, [⟨0,450⟩]⟩,
    ⟨184, [⟨0,452⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_448 : Segment quarter 60 448 480 17736 :=
  Segment.checked 448 480 17736 [
    ⟨179, [⟨0,455⟩]⟩, ⟨174, [⟨0,458⟩]⟩,
    ⟨169, [⟨0,460⟩]⟩, ⟨164, [⟨0,463⟩]⟩,
    ⟨158, [⟨0,465⟩]⟩, ⟨153, [⟨0,467⟩]⟩,
    ⟨147, [⟨0,470⟩]⟩, ⟨141, [⟨0,472⟩]⟩,
    ⟨135, [⟨0,474⟩]⟩, ⟨129, [⟨0,476⟩]⟩,
    ⟨122, [⟨0,478⟩]⟩, ⟨116, [⟨0,480⟩]⟩,
    ⟨109, [⟨0,481⟩]⟩, ⟨102, [⟨0,483⟩]⟩,
    ⟨95, [⟨0,485⟩]⟩, ⟨88, [⟨0,486⟩]⟩,
    ⟨80, [⟨7,487⟩]⟩, ⟨72, [⟨11,489⟩]⟩,
    ⟨63, [⟨13,490⟩]⟩, ⟨54, [⟨14,491⟩]⟩,
    ⟨44, [⟨15,492⟩]⟩, ⟨32, [⟨15,493⟩]⟩,
    ⟨15, [⟨15,494⟩]⟩, ⟨0, [⟨16,495⟩]⟩,
    ⟨0, [⟨16,496⟩]⟩, ⟨0, [⟨17,497⟩]⟩,
    ⟨0, [⟨18,497⟩]⟩, ⟨0, [⟨19,498⟩]⟩,
    ⟨0, [⟨21,498⟩]⟩, ⟨0, [⟨23,499⟩]⟩,
    ⟨0, [⟨25,499⟩]⟩,
    ⟨0, [⟨27,499⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment060_480 : Segment quarter 60 480 512 17562 :=
  Segment.checked 480 512 17562 [
    ⟨0, [⟨30,499⟩]⟩, ⟨0, [⟨33,499⟩]⟩,
    ⟨0, [⟨37,499⟩]⟩, ⟨0, [⟨41,499⟩]⟩,
    ⟨0, [⟨45,499⟩]⟩, ⟨0, [⟨49,499⟩]⟩,
    ⟨0, [⟨54,498⟩]⟩, ⟨0, [⟨59,498⟩]⟩,
    ⟨0, [⟨64,497⟩]⟩, ⟨28, [⟨70,497⟩]⟩,
    ⟨41, [⟨0,21⟩, ⟨75,496⟩]⟩, ⟨52, [⟨0,35⟩, ⟨80,495⟩]⟩,
    ⟨61, [⟨0,44⟩, ⟨85,494⟩]⟩, ⟨70, [⟨0,52⟩, ⟨90,493⟩]⟩,
    ⟨79, [⟨0,59⟩, ⟨94,492⟩]⟩, ⟨87, [⟨0,66⟩, ⟨98,491⟩]⟩,
    ⟨95, [⟨0,73⟩, ⟨101,490⟩]⟩, ⟨102, [⟨0,80⟩, ⟨102,489⟩]⟩,
    ⟨110, [⟨0,87⟩, ⟨102,488⟩]⟩, ⟨117, [⟨0,96⟩, ⟨96,102⟩, ⟨102,120⟩, ⟨120,486⟩]⟩,
    ⟨124, [⟨0,96⟩, ⟨96,108⟩, ⟨108,144⟩, ⟨144,485⟩]⟩, ⟨131, [⟨0,96⟩, ⟨96,120⟩, ⟨120,483⟩]⟩,
    ⟨138, [⟨0,96⟩, ⟨96,120⟩, ⟨120,482⟩]⟩, ⟨144, [⟨0,120⟩, ⟨120,192⟩, ⟨192,480⟩]⟩,
    ⟨151, [⟨0,96⟩, ⟨96,144⟩, ⟨144,478⟩]⟩, ⟨157, [⟨0,96⟩, ⟨96,144⟩, ⟨144,476⟩]⟩,
    ⟨163, [⟨0,96⟩, ⟨96,144⟩, ⟨144,475⟩]⟩, ⟨169, [⟨0,144⟩, ⟨144,473⟩]⟩,
    ⟨175, [⟨0,144⟩, ⟨144,471⟩]⟩, ⟨181, [⟨0,144⟩, ⟨144,469⟩]⟩,
    ⟨187, [⟨0,144⟩, ⟨144,192⟩, ⟨192,466⟩]⟩,
    ⟨192, [⟨0,96⟩, ⟨96,192⟩, ⟨192,464⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row060 : Segment quarter 60 0 512 148138 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment060_000 segment060_032) (Segment.join segment060_064 segment060_096)) (Segment.join (Segment.join segment060_128 segment060_160) (Segment.join segment060_192 segment060_224))) (Segment.join (Segment.join (Segment.join segment060_256 segment060_288) (Segment.join segment060_320 segment060_352)) (Segment.join (Segment.join segment060_384 segment060_416) (Segment.join segment060_448 segment060_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_000 : Segment quarter 61 0 32 21514 :=
  Segment.checked 0 32 21514 [
    ⟨201, [⟨0,96⟩, ⟨96,192⟩, ⟨192,460⟩]⟩, ⟨206, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨211, [⟨0,192⟩, ⟨192,456⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,422⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,418⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,415⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,384⟩, ⟨384,408⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,396⟩, ⟨396,405⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,384⟩, ⟨384,401⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,384⟩, ⟨384,398⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,384⟩, ⟨384,394⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,391⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,387⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,383⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,379⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,375⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,371⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,367⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,359⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_032 : Segment quarter 61 32 64 17021 :=
  Segment.checked 32 64 17021 [
    ⟨289, [⟨0,288⟩, ⟨288,355⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,342⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,338⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,334⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,329⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,325⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,320⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,316⟩]⟩,
    ⟨276, [⟨0,306⟩, ⟨306,311⟩]⟩, ⟨273, [⟨0,300⟩, ⟨300,306⟩]⟩,
    ⟨271, [⟨0,301⟩]⟩, ⟨268, [⟨0,296⟩]⟩,
    ⟨265, [⟨0,291⟩]⟩, ⟨262, [⟨0,286⟩]⟩,
    ⟨258, [⟨0,281⟩]⟩, ⟨254, [⟨0,276⟩]⟩,
    ⟨251, [⟨0,271⟩]⟩, ⟨247, [⟨0,266⟩]⟩,
    ⟨242, [⟨0,260⟩]⟩, ⟨238, [⟨0,255⟩]⟩,
    ⟨233, [⟨0,249⟩]⟩, ⟨228, [⟨0,244⟩]⟩,
    ⟨223, [⟨0,238⟩]⟩, ⟨218, [⟨0,232⟩]⟩,
    ⟨213, [⟨0,226⟩]⟩, ⟨207, [⟨0,220⟩]⟩,
    ⟨201, [⟨0,214⟩]⟩, ⟨194, [⟨0,208⟩]⟩,
    ⟨188, [⟨0,201⟩]⟩,
    ⟨181, [⟨0,194⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_064 : Segment quarter 61 64 96 8259 :=
  Segment.checked 64 96 8259 [
    ⟨174, [⟨0,187⟩]⟩, ⟨167, [⟨0,179⟩]⟩,
    ⟨159, [⟨0,172⟩]⟩, ⟨151, [⟨0,163⟩]⟩,
    ⟨142, [⟨0,155⟩, ⟨252,290⟩]⟩, ⟨133, [⟨0,146⟩, ⟨240,301⟩]⟩,
    ⟨124, [⟨0,136⟩, ⟨232,308⟩]⟩, ⟨113, [⟨0,125⟩, ⟨224,314⟩]⟩,
    ⟨102, [⟨0,113⟩, ⟨217,320⟩]⟩, ⟨90, [⟨0,100⟩, ⟨210,325⟩]⟩,
    ⟨76, [⟨0,85⟩, ⟨204,329⟩]⟩, ⟨59, [⟨0,66⟩, ⟨198,333⟩]⟩,
    ⟨35, [⟨0,38⟩, ⟨192,337⟩]⟩, ⟨0, [⟨187,340⟩]⟩,
    ⟨0, [⟨181,344⟩]⟩, ⟨0, [⟨176,347⟩]⟩,
    ⟨0, [⟨171,350⟩]⟩, ⟨0, [⟨166,352⟩]⟩,
    ⟨0, [⟨161,355⟩]⟩, ⟨0, [⟨156,358⟩]⟩,
    ⟨0, [⟨151,360⟩]⟩, ⟨0, [⟨146,362⟩]⟩,
    ⟨0, [⟨141,364⟩]⟩, ⟨0, [⟨137,366⟩]⟩,
    ⟨0, [⟨132,368⟩]⟩, ⟨0, [⟨127,370⟩]⟩,
    ⟨0, [⟨123,371⟩]⟩, ⟨0, [⟨119,373⟩]⟩,
    ⟨0, [⟨114,374⟩]⟩, ⟨0, [⟨110,376⟩]⟩,
    ⟨0, [⟨105,377⟩]⟩,
    ⟨0, [⟨101,378⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_096 : Segment quarter 61 96 128 10664 :=
  Segment.checked 96 128 10664 [
    ⟨0, [⟨97,379⟩]⟩, ⟨0, [⟨93,380⟩]⟩,
    ⟨0, [⟨89,381⟩]⟩, ⟨0, [⟨85,381⟩]⟩,
    ⟨0, [⟨81,382⟩]⟩, ⟨0, [⟨77,383⟩]⟩,
    ⟨0, [⟨73,383⟩]⟩, ⟨0, [⟨69,383⟩]⟩,
    ⟨0, [⟨66,384⟩]⟩, ⟨0, [⟨62,384⟩]⟩,
    ⟨0, [⟨59,384⟩]⟩, ⟨0, [⟨55,384⟩]⟩,
    ⟨0, [⟨52,383⟩]⟩, ⟨0, [⟨48,383⟩]⟩,
    ⟨0, [⟨45,383⟩]⟩, ⟨0, [⟨42,382⟩]⟩,
    ⟨0, [⟨39,382⟩]⟩, ⟨0, [⟨36,381⟩]⟩,
    ⟨0, [⟨33,380⟩]⟩, ⟨0, [⟨30,379⟩]⟩,
    ⟨0, [⟨27,378⟩]⟩, ⟨0, [⟨25,377⟩]⟩,
    ⟨0, [⟨22,376⟩]⟩, ⟨0, [⟨20,375⟩]⟩,
    ⟨0, [⟨18,373⟩]⟩, ⟨0, [⟨16,372⟩]⟩,
    ⟨0, [⟨14,370⟩]⟩, ⟨0, [⟨12,369⟩]⟩,
    ⟨0, [⟨11,367⟩]⟩, ⟨0, [⟨10,365⟩]⟩,
    ⟨0, [⟨9,363⟩]⟩,
    ⟨0, [⟨8,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_128 : Segment quarter 61 128 160 13603 :=
  Segment.checked 128 160 13603 [
    ⟨0, [⟨8,359⟩]⟩, ⟨0, [⟨8,357⟩]⟩,
    ⟨0, [⟨8,355⟩]⟩, ⟨39, [⟨8,352⟩]⟩,
    ⟨56, [⟨8,350⟩]⟩, ⟨68, [⟨7,347⟩]⟩,
    ⟨79, [⟨7,344⟩]⟩, ⟨88, [⟨5,341⟩]⟩,
    ⟨96, [⟨2,338⟩]⟩, ⟨104, [⟨0,335⟩]⟩,
    ⟨110, [⟨0,332⟩]⟩, ⟨117, [⟨0,329⟩]⟩,
    ⟨122, [⟨0,326⟩]⟩, ⟨128, [⟨0,322⟩]⟩,
    ⟨132, [⟨0,319⟩]⟩, ⟨137, [⟨0,315⟩]⟩,
    ⟨141, [⟨0,311⟩]⟩, ⟨145, [⟨0,307⟩]⟩,
    ⟨148, [⟨0,303⟩]⟩, ⟨151, [⟨0,299⟩]⟩,
    ⟨154, [⟨0,295⟩]⟩, ⟨156, [⟨0,291⟩]⟩,
    ⟨158, [⟨0,286⟩]⟩, ⟨160, [⟨0,281⟩]⟩,
    ⟨162, [⟨0,277⟩]⟩, ⟨163, [⟨0,272⟩]⟩,
    ⟨164, [⟨0,267⟩]⟩, ⟨165, [⟨0,262⟩]⟩,
    ⟨165, [⟨0,256⟩]⟩, ⟨165, [⟨0,251⟩]⟩,
    ⟨164, [⟨0,245⟩]⟩,
    ⟨163, [⟨0,240⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_160 : Segment quarter 61 160 192 5404 :=
  Segment.checked 160 192 5404 [
    ⟨162, [⟨0,234⟩]⟩, ⟨160, [⟨0,227⟩]⟩,
    ⟨158, [⟨0,221⟩]⟩, ⟨156, [⟨0,215⟩]⟩,
    ⟨153, [⟨0,208⟩]⟩, ⟨150, [⟨0,201⟩]⟩,
    ⟨147, [⟨0,193⟩]⟩, ⟨143, [⟨0,186⟩]⟩,
    ⟨138, [⟨0,178⟩]⟩, ⟨133, [⟨0,169⟩]⟩,
    ⟨128, [⟨0,160⟩]⟩, ⟨122, [⟨0,151⟩]⟩,
    ⟨115, [⟨0,141⟩]⟩, ⟨108, [⟨0,131⟩]⟩,
    ⟨99, [⟨0,119⟩]⟩, ⟨89, [⟨0,106⟩]⟩,
    ⟨78, [⟨0,91⟩]⟩, ⟨64, [⟨0,74⟩]⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_192 : Segment quarter 61 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_224 : Segment quarter 61 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_256 : Segment quarter 61 256 288 333 :=
  Segment.checked 256 288 333 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨11, []⟩,
    ⟨30, []⟩, ⟨40, [⟨0,36⟩]⟩,
    ⟨47, [⟨0,53⟩]⟩,
    ⟨52, [⟨0,64⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_288 : Segment quarter 61 288 320 3970 :=
  Segment.checked 288 320 3970 [
    ⟨56, [⟨0,74⟩]⟩, ⟨59, [⟨0,81⟩]⟩,
    ⟨60, [⟨8,89⟩]⟩, ⟨60, [⟨11,95⟩]⟩,
    ⟨59, [⟨13,101⟩]⟩, ⟨57, [⟨14,106⟩]⟩,
    ⟨54, [⟨15,111⟩]⟩, ⟨50, [⟨15,116⟩]⟩,
    ⟨45, [⟨15,120⟩]⟩, ⟨38, [⟨15,124⟩]⟩,
    ⟨27, [⟨15,128⟩]⟩, ⟨0, [⟨15,132⟩]⟩,
    ⟨0, [⟨15,135⟩]⟩, ⟨0, [⟨14,138⟩]⟩,
    ⟨0, [⟨14,141⟩]⟩, ⟨0, [⟨15,143⟩]⟩,
    ⟨0, [⟨16,146⟩]⟩, ⟨0, [⟨17,148⟩]⟩,
    ⟨0, [⟨19,150⟩]⟩, ⟨0, [⟨21,151⟩]⟩,
    ⟨0, [⟨24,153⟩]⟩, ⟨0, [⟨27,154⟩]⟩,
    ⟨0, [⟨31,155⟩]⟩, ⟨0, [⟨34,155⟩]⟩,
    ⟨0, [⟨39,156⟩]⟩, ⟨0, [⟨43,155⟩]⟩,
    ⟨0, [⟨48,155⟩]⟩, ⟨0, [⟨54,154⟩]⟩,
    ⟨0, [⟨60,152⟩]⟩, ⟨0, [⟨67,150⟩]⟩,
    ⟨0, [⟨74,146⟩]⟩,
    ⟨0, [⟨83,142⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_320 : Segment quarter 61 320 352 39 :=
  Segment.checked 320 352 39 [
    ⟨0, [⟨95,134⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_352 : Segment quarter 61 352 384 0 :=
  Segment.checked 352 384 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_384 : Segment quarter 61 384 416 12004 :=
  Segment.checked 384 416 12004 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨69, [⟨0,79⟩]⟩,
    ⟨86, [⟨0,99⟩]⟩, ⟨100, [⟨0,115⟩]⟩,
    ⟨112, [⟨0,130⟩]⟩, ⟨123, [⟨0,143⟩]⟩,
    ⟨133, [⟨0,155⟩]⟩, ⟨143, [⟨0,166⟩]⟩,
    ⟨151, [⟨0,176⟩]⟩, ⟨159, [⟨0,186⟩]⟩,
    ⟨167, [⟨0,196⟩]⟩, ⟨173, [⟨0,205⟩]⟩,
    ⟨180, [⟨0,213⟩]⟩, ⟨186, [⟨0,221⟩]⟩,
    ⟨192, [⟨0,229⟩]⟩, ⟨197, [⟨0,237⟩]⟩,
    ⟨202, [⟨0,244⟩]⟩, ⟨207, [⟨0,252⟩]⟩,
    ⟨212, [⟨0,259⟩]⟩, ⟨216, [⟨0,266⟩]⟩,
    ⟨220, [⟨0,272⟩]⟩, ⟨223, [⟨0,279⟩]⟩,
    ⟨227, [⟨0,285⟩]⟩, ⟨230, [⟨0,291⟩]⟩,
    ⟨233, [⟨0,297⟩]⟩, ⟨235, [⟨0,303⟩]⟩,
    ⟨238, [⟨0,309⟩]⟩, ⟨240, [⟨0,315⟩]⟩,
    ⟨242, [⟨0,320⟩]⟩,
    ⟨244, [⟨0,326⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_416 : Segment quarter 61 416 448 20062 :=
  Segment.checked 416 448 20062 [
    ⟨245, [⟨0,331⟩]⟩, ⟨246, [⟨0,337⟩]⟩,
    ⟨247, [⟨0,342⟩]⟩, ⟨248, [⟨0,347⟩]⟩,
    ⟨248, [⟨0,352⟩]⟩, ⟨248, [⟨0,357⟩]⟩,
    ⟨248, [⟨0,361⟩]⟩, ⟨248, [⟨0,366⟩]⟩,
    ⟨247, [⟨0,371⟩]⟩, ⟨246, [⟨0,375⟩]⟩,
    ⟨245, [⟨0,380⟩]⟩, ⟨244, [⟨0,384⟩]⟩,
    ⟨243, [⟨0,388⟩]⟩, ⟨241, [⟨0,392⟩]⟩,
    ⟨239, [⟨0,396⟩]⟩, ⟨237, [⟨0,400⟩]⟩,
    ⟨235, [⟨0,404⟩]⟩, ⟨233, [⟨0,408⟩]⟩,
    ⟨230, [⟨0,412⟩]⟩, ⟨228, [⟨0,416⟩]⟩,
    ⟨225, [⟨0,419⟩]⟩, ⟨222, [⟨0,423⟩]⟩,
    ⟨218, [⟨0,426⟩]⟩, ⟨215, [⟨0,429⟩]⟩,
    ⟨211, [⟨0,433⟩]⟩, ⟨207, [⟨0,436⟩]⟩,
    ⟨203, [⟨0,439⟩]⟩, ⟨199, [⟨0,442⟩]⟩,
    ⟨195, [⟨0,445⟩]⟩, ⟨191, [⟨0,448⟩]⟩,
    ⟨186, [⟨0,451⟩]⟩,
    ⟨181, [⟨0,453⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_448 : Segment quarter 61 448 480 17616 :=
  Segment.checked 448 480 17616 [
    ⟨176, [⟨0,456⟩]⟩, ⟨171, [⟨0,459⟩]⟩,
    ⟨166, [⟨0,461⟩]⟩, ⟨161, [⟨0,464⟩]⟩,
    ⟨155, [⟨0,466⟩]⟩, ⟨149, [⟨0,468⟩]⟩,
    ⟨143, [⟨0,470⟩]⟩, ⟨137, [⟨0,472⟩]⟩,
    ⟨131, [⟨0,474⟩]⟩, ⟨125, [⟨0,476⟩]⟩,
    ⟨118, [⟨0,478⟩]⟩, ⟨112, [⟨0,480⟩]⟩,
    ⟨105, [⟨0,482⟩]⟩, ⟨98, [⟨0,483⟩]⟩,
    ⟨90, [⟨0,485⟩]⟩, ⟨83, [⟨5,486⟩]⟩,
    ⟨75, [⟨10,488⟩]⟩, ⟨67, [⟨12,489⟩]⟩,
    ⟨58, [⟨13,490⟩]⟩, ⟨48, [⟨14,491⟩]⟩,
    ⟨37, [⟨15,493⟩]⟩, ⟨22, [⟨15,494⟩]⟩,
    ⟨0, [⟨15,494⟩]⟩, ⟨0, [⟨16,495⟩]⟩,
    ⟨0, [⟨16,496⟩]⟩, ⟨0, [⟨17,497⟩]⟩,
    ⟨0, [⟨18,497⟩]⟩, ⟨0, [⟨20,498⟩]⟩,
    ⟨0, [⟨22,498⟩]⟩, ⟨0, [⟨24,498⟩]⟩,
    ⟨0, [⟨26,499⟩]⟩,
    ⟨0, [⟨29,499⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment061_480 : Segment quarter 61 480 512 17623 :=
  Segment.checked 480 512 17623 [
    ⟨0, [⟨32,499⟩]⟩, ⟨0, [⟨35,499⟩]⟩,
    ⟨0, [⟨39,499⟩]⟩, ⟨0, [⟨43,499⟩]⟩,
    ⟨0, [⟨47,498⟩]⟩, ⟨0, [⟨52,498⟩]⟩,
    ⟨0, [⟨56,498⟩]⟩, ⟨0, [⟨62,497⟩]⟩,
    ⟨16, [⟨67,496⟩]⟩, ⟨34, [⟨0,5⟩, ⟨72,496⟩]⟩,
    ⟨46, [⟨0,28⟩, ⟨78,495⟩]⟩, ⟨56, [⟨0,40⟩, ⟨83,494⟩]⟩,
    ⟨65, [⟨0,48⟩, ⟨88,493⟩]⟩, ⟨74, [⟨0,56⟩, ⟨92,492⟩]⟩,
    ⟨82, [⟨0,63⟩, ⟨96,491⟩]⟩, ⟨90, [⟨0,69⟩, ⟨100,490⟩]⟩,
    ⟨98, [⟨0,76⟩, ⟨103,489⟩]⟩, ⟨106, [⟨0,83⟩, ⟨103,488⟩]⟩,
    ⟨113, [⟨0,91⟩, ⟨103,144⟩, ⟨144,486⟩]⟩, ⟨120, [⟨0,96⟩, ⟨96,108⟩, ⟨108,192⟩, ⟨192,485⟩]⟩,
    ⟨127, [⟨0,96⟩, ⟨96,120⟩, ⟨120,484⟩]⟩, ⟨134, [⟨0,96⟩, ⟨96,120⟩, ⟨120,482⟩]⟩,
    ⟨141, [⟨0,120⟩, ⟨120,192⟩, ⟨192,480⟩]⟩, ⟨147, [⟨0,96⟩, ⟨96,144⟩, ⟨144,479⟩]⟩,
    ⟨154, [⟨0,96⟩, ⟨96,144⟩, ⟨144,477⟩]⟩, ⟨160, [⟨0,96⟩, ⟨96,144⟩, ⟨144,475⟩]⟩,
    ⟨166, [⟨0,144⟩, ⟨144,473⟩]⟩, ⟨172, [⟨0,144⟩, ⟨144,471⟩]⟩,
    ⟨178, [⟨0,144⟩, ⟨144,469⟩]⟩, ⟨184, [⟨0,144⟩, ⟨144,192⟩, ⟨192,467⟩]⟩,
    ⟨190, [⟨0,96⟩, ⟨96,192⟩, ⟨192,465⟩]⟩,
    ⟨195, [⟨0,96⟩, ⟨96,192⟩, ⟨192,463⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row061 : Segment quarter 61 0 512 148112 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment061_000 segment061_032) (Segment.join segment061_064 segment061_096)) (Segment.join (Segment.join segment061_128 segment061_160) (Segment.join segment061_192 segment061_224))) (Segment.join (Segment.join (Segment.join segment061_256 segment061_288) (Segment.join segment061_320 segment061_352)) (Segment.join (Segment.join segment061_384 segment061_416) (Segment.join segment061_448 segment061_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_000 : Segment quarter 62 0 32 21496 :=
  Segment.checked 0 32 21496 [
    ⟨203, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨208, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,413⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,384⟩, ⟨384,410⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,396⟩, ⟨396,406⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,384⟩, ⟨384,403⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,384⟩, ⟨384,399⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,396⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,392⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,388⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,385⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,381⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,377⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,373⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,369⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,365⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,357⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_032 : Segment quarter 62 32 64 16889 :=
  Segment.checked 32 64 16889 [
    ⟨289, [⟨0,288⟩, ⟨288,353⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,349⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,344⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,331⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,327⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,322⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,318⟩]⟩, ⟨277, [⟨0,288⟩, ⟨288,313⟩]⟩,
    ⟨275, [⟨0,300⟩, ⟨300,308⟩]⟩, ⟨272, [⟨0,303⟩]⟩,
    ⟨269, [⟨0,299⟩]⟩, ⟨267, [⟨0,294⟩]⟩,
    ⟨263, [⟨0,289⟩]⟩, ⟨260, [⟨0,284⟩]⟩,
    ⟨257, [⟨0,279⟩]⟩, ⟨253, [⟨0,273⟩]⟩,
    ⟨249, [⟨0,268⟩]⟩, ⟨245, [⟨0,263⟩]⟩,
    ⟨241, [⟨0,258⟩]⟩, ⟨236, [⟨0,252⟩]⟩,
    ⟨231, [⟨0,247⟩]⟩, ⟨226, [⟨0,241⟩]⟩,
    ⟨221, [⟨0,235⟩]⟩, ⟨216, [⟨0,229⟩]⟩,
    ⟨210, [⟨0,223⟩]⟩, ⟨204, [⟨0,217⟩]⟩,
    ⟨198, [⟨0,211⟩]⟩, ⟨192, [⟨0,204⟩]⟩,
    ⟨185, [⟨0,198⟩]⟩,
    ⟨178, [⟨0,191⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_064 : Segment quarter 62 64 96 8374 :=
  Segment.checked 64 96 8374 [
    ⟨171, [⟨0,184⟩]⟩, ⟨163, [⟨0,176⟩]⟩,
    ⟨156, [⟨0,168⟩]⟩, ⟨147, [⟨0,160⟩, ⟨253,291⟩]⟩,
    ⟨139, [⟨0,151⟩, ⟨241,301⟩]⟩, ⟨129, [⟨0,141⟩, ⟨233,309⟩]⟩,
    ⟨119, [⟨0,131⟩, ⟨225,315⟩]⟩, ⟨109, [⟨0,120⟩, ⟨218,320⟩]⟩,
    ⟨97, [⟨0,108⟩, ⟨211,325⟩]⟩, ⟨84, [⟨0,94⟩, ⟨205,330⟩]⟩,
    ⟨69, [⟨0,77⟩, ⟨199,334⟩]⟩, ⟨51, [⟨0,56⟩, ⟨194,337⟩]⟩,
    ⟨19, [⟨0,18⟩, ⟨188,341⟩]⟩, ⟨0, [⟨183,344⟩]⟩,
    ⟨0, [⟨177,347⟩]⟩, ⟨0, [⟨172,350⟩]⟩,
    ⟨0, [⟨167,353⟩]⟩, ⟨0, [⟨162,356⟩]⟩,
    ⟨0, [⟨157,358⟩]⟩, ⟨0, [⟨152,361⟩]⟩,
    ⟨0, [⟨147,363⟩]⟩, ⟨0, [⟨143,365⟩]⟩,
    ⟨0, [⟨138,367⟩]⟩, ⟨0, [⟨133,369⟩]⟩,
    ⟨0, [⟨129,371⟩]⟩, ⟨0, [⟨124,372⟩]⟩,
    ⟨0, [⟨120,374⟩]⟩, ⟨0, [⟨115,375⟩]⟩,
    ⟨0, [⟨111,377⟩]⟩, ⟨0, [⟨107,378⟩]⟩,
    ⟨0, [⟨103,379⟩]⟩,
    ⟨0, [⟨98,380⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_096 : Segment quarter 62 96 128 10760 :=
  Segment.checked 96 128 10760 [
    ⟨0, [⟨94,381⟩]⟩, ⟨0, [⟨90,382⟩]⟩,
    ⟨0, [⟨86,383⟩]⟩, ⟨0, [⟨82,383⟩]⟩,
    ⟨0, [⟨78,384⟩]⟩, ⟨0, [⟨74,384⟩]⟩,
    ⟨0, [⟨71,385⟩]⟩, ⟨0, [⟨67,385⟩]⟩,
    ⟨0, [⟨63,385⟩]⟩, ⟨0, [⟨60,385⟩]⟩,
    ⟨0, [⟨56,385⟩]⟩, ⟨0, [⟨53,385⟩]⟩,
    ⟨0, [⟨49,385⟩]⟩, ⟨0, [⟨46,384⟩]⟩,
    ⟨0, [⟨43,384⟩]⟩, ⟨0, [⟨40,383⟩]⟩,
    ⟨0, [⟨37,382⟩]⟩, ⟨0, [⟨34,382⟩]⟩,
    ⟨0, [⟨31,381⟩]⟩, ⟨0, [⟨28,380⟩]⟩,
    ⟨0, [⟨26,379⟩]⟩, ⟨0, [⟨23,378⟩]⟩,
    ⟨0, [⟨21,377⟩]⟩, ⟨0, [⟨18,375⟩]⟩,
    ⟨0, [⟨16,374⟩]⟩, ⟨0, [⟨14,372⟩]⟩,
    ⟨0, [⟨13,371⟩]⟩, ⟨0, [⟨11,369⟩]⟩,
    ⟨0, [⟨10,367⟩]⟩, ⟨0, [⟨9,365⟩]⟩,
    ⟨0, [⟨8,363⟩]⟩,
    ⟨0, [⟨8,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_128 : Segment quarter 62 128 160 13704 :=
  Segment.checked 128 160 13704 [
    ⟨0, [⟨8,359⟩]⟩, ⟨0, [⟨8,357⟩]⟩,
    ⟨32, [⟨8,354⟩]⟩, ⟨51, [⟨8,352⟩]⟩,
    ⟨65, [⟨7,349⟩]⟩, ⟨76, [⟨7,347⟩]⟩,
    ⟨85, [⟨6,344⟩]⟩, ⟨94, [⟨4,341⟩]⟩,
    ⟨101, [⟨0,338⟩]⟩, ⟨108, [⟨0,335⟩]⟩,
    ⟨115, [⟨0,332⟩]⟩, ⟨121, [⟨0,328⟩]⟩,
    ⟨126, [⟨0,325⟩]⟩, ⟨131, [⟨0,321⟩]⟩,
    ⟨136, [⟨0,318⟩]⟩, ⟨140, [⟨0,314⟩]⟩,
    ⟨144, [⟨0,310⟩]⟩, ⟨147, [⟨0,306⟩]⟩,
    ⟨150, [⟨0,302⟩]⟩, ⟨153, [⟨0,298⟩]⟩,
    ⟨156, [⟨0,294⟩]⟩, ⟨158, [⟨0,289⟩]⟩,
    ⟨160, [⟨0,285⟩]⟩, ⟨162, [⟨0,280⟩]⟩,
    ⟨163, [⟨0,275⟩]⟩, ⟨164, [⟨0,270⟩]⟩,
    ⟨165, [⟨0,265⟩]⟩, ⟨166, [⟨0,260⟩]⟩,
    ⟨166, [⟨0,255⟩]⟩, ⟨165, [⟨0,249⟩]⟩,
    ⟨164, [⟨0,243⟩]⟩,
    ⟨163, [⟨0,238⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_160 : Segment quarter 62 160 192 5280 :=
  Segment.checked 160 192 5280 [
    ⟨162, [⟨0,232⟩]⟩, ⟨160, [⟨0,225⟩]⟩,
    ⟨158, [⟨0,219⟩]⟩, ⟨155, [⟨0,212⟩]⟩,
    ⟨153, [⟨0,205⟩]⟩, ⟨149, [⟨0,198⟩]⟩,
    ⟨146, [⟨0,191⟩]⟩, ⟨141, [⟨0,183⟩]⟩,
    ⟨137, [⟨0,175⟩]⟩, ⟨132, [⟨0,166⟩]⟩,
    ⟨126, [⟨0,157⟩]⟩, ⟨120, [⟨0,148⟩]⟩,
    ⟨112, [⟨0,137⟩]⟩, ⟨105, [⟨0,126⟩]⟩,
    ⟨96, [⟨0,114⟩]⟩, ⟨85, [⟨0,101⟩]⟩,
    ⟨73, [⟨0,85⟩]⟩, ⟨57, [⟨0,66⟩]⟩,
    ⟨35, [⟨0,38⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_192 : Segment quarter 62 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_224 : Segment quarter 62 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_256 : Segment quarter 62 256 288 368 :=
  Segment.checked 256 288 368 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨21, []⟩,
    ⟨34, []⟩, ⟨43, [⟨0,43⟩]⟩,
    ⟨49, [⟨0,57⟩]⟩,
    ⟨53, [⟨0,68⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_288 : Segment quarter 62 288 320 3814 :=
  Segment.checked 288 320 3814 [
    ⟨56, [⟨0,76⟩]⟩, ⟨59, [⟨7,84⟩]⟩,
    ⟨59, [⟨11,90⟩]⟩, ⟨59, [⟨13,97⟩]⟩,
    ⟨57, [⟨14,102⟩]⟩, ⟨55, [⟨15,107⟩]⟩,
    ⟨51, [⟨15,112⟩]⟩, ⟨46, [⟨16,117⟩]⟩,
    ⟨40, [⟨16,121⟩]⟩, ⟨31, [⟨16,125⟩]⟩,
    ⟨15, [⟨15,129⟩]⟩, ⟨0, [⟨15,132⟩]⟩,
    ⟨0, [⟨15,135⟩]⟩, ⟨0, [⟨15,138⟩]⟩,
    ⟨0, [⟨15,141⟩]⟩, ⟨0, [⟨16,143⟩]⟩,
    ⟨0, [⟨17,145⟩]⟩, ⟨0, [⟨19,147⟩]⟩,
    ⟨0, [⟨21,149⟩]⟩, ⟨0, [⟨23,150⟩]⟩,
    ⟨0, [⟨26,151⟩]⟩, ⟨0, [⟨30,152⟩]⟩,
    ⟨0, [⟨34,153⟩]⟩, ⟨0, [⟨38,153⟩]⟩,
    ⟨0, [⟨42,153⟩]⟩, ⟨0, [⟨47,153⟩]⟩,
    ⟨0, [⟨53,152⟩]⟩, ⟨0, [⟨59,150⟩]⟩,
    ⟨0, [⟨65,148⟩]⟩, ⟨0, [⟨73,144⟩]⟩,
    ⟨0, [⟨82,140⟩]⟩,
    ⟨0, [⟨93,133⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_320 : Segment quarter 62 320 352 0 :=
  Segment.checked 320 352 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_352 : Segment quarter 62 352 384 0 :=
  Segment.checked 352 384 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_384 : Segment quarter 62 384 416 12242 :=
  Segment.checked 384 416 12242 [
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨56, [⟨0,64⟩]⟩, ⟨76, [⟨0,87⟩]⟩,
    ⟨92, [⟨0,106⟩]⟩, ⟨105, [⟨0,121⟩]⟩,
    ⟨117, [⟨0,135⟩]⟩, ⟨128, [⟨0,148⟩]⟩,
    ⟨137, [⟨0,159⟩]⟩, ⟨146, [⟨0,170⟩]⟩,
    ⟨154, [⟨0,180⟩]⟩, ⟨162, [⟨0,190⟩]⟩,
    ⟨169, [⟨0,199⟩]⟩, ⟨176, [⟨0,208⟩]⟩,
    ⟨182, [⟨0,216⟩]⟩, ⟨188, [⟨0,225⟩]⟩,
    ⟨194, [⟨0,232⟩]⟩, ⟨199, [⟨0,240⟩]⟩,
    ⟨204, [⟨0,247⟩]⟩, ⟨209, [⟨0,255⟩]⟩,
    ⟨213, [⟨0,261⟩]⟩, ⟨217, [⟨0,268⟩]⟩,
    ⟨221, [⟨0,275⟩]⟩, ⟨225, [⟨0,281⟩]⟩,
    ⟨228, [⟨0,288⟩]⟩, ⟨231, [⟨0,294⟩]⟩,
    ⟨234, [⟨0,300⟩]⟩, ⟨236, [⟨0,306⟩]⟩,
    ⟨238, [⟨0,311⟩]⟩, ⟨240, [⟨0,317⟩]⟩,
    ⟨242, [⟨0,323⟩]⟩,
    ⟨244, [⟨0,328⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_416 : Segment quarter 62 416 448 20066 :=
  Segment.checked 416 448 20066 [
    ⟨245, [⟨0,333⟩]⟩, ⟨246, [⟨0,339⟩]⟩,
    ⟨247, [⟨0,344⟩]⟩, ⟨248, [⟨0,349⟩]⟩,
    ⟨248, [⟨0,354⟩]⟩, ⟨248, [⟨0,358⟩]⟩,
    ⟨248, [⟨0,363⟩]⟩, ⟨247, [⟨0,368⟩]⟩,
    ⟨246, [⟨0,372⟩]⟩, ⟨246, [⟨0,377⟩]⟩,
    ⟨244, [⟨0,381⟩]⟩, ⟨243, [⟨0,386⟩]⟩,
    ⟨242, [⟨0,390⟩]⟩, ⟨240, [⟨0,394⟩]⟩,
    ⟨238, [⟨0,398⟩]⟩, ⟨236, [⟨0,402⟩]⟩,
    ⟨234, [⟨0,406⟩]⟩, ⟨231, [⟨0,410⟩]⟩,
    ⟨228, [⟨0,413⟩]⟩, ⟨226, [⟨0,417⟩]⟩,
    ⟨223, [⟨0,420⟩]⟩, ⟨219, [⟨0,424⟩]⟩,
    ⟨216, [⟨0,427⟩]⟩, ⟨213, [⟨0,431⟩]⟩,
    ⟨209, [⟨0,434⟩]⟩, ⟨205, [⟨0,437⟩]⟩,
    ⟨201, [⟨0,440⟩]⟩, ⟨197, [⟨0,443⟩]⟩,
    ⟨192, [⟨0,446⟩]⟩, ⟨188, [⟨0,449⟩]⟩,
    ⟨183, [⟨0,452⟩]⟩,
    ⟨178, [⟨0,454⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_448 : Segment quarter 62 448 480 17502 :=
  Segment.checked 448 480 17502 [
    ⟨173, [⟨0,457⟩]⟩, ⟨168, [⟨0,460⟩]⟩,
    ⟨163, [⟨0,462⟩]⟩, ⟨157, [⟨0,464⟩]⟩,
    ⟨152, [⟨0,467⟩]⟩, ⟨146, [⟨0,469⟩]⟩,
    ⟨140, [⟨0,471⟩]⟩, ⟨134, [⟨0,473⟩]⟩,
    ⟨127, [⟨0,475⟩]⟩, ⟨121, [⟨0,477⟩]⟩,
    ⟨114, [⟨0,479⟩]⟩, ⟨108, [⟨0,481⟩]⟩,
    ⟨101, [⟨0,482⟩]⟩, ⟨93, [⟨0,484⟩]⟩,
    ⟨86, [⟨0,485⟩]⟩, ⟨78, [⟨9,487⟩]⟩,
    ⟨70, [⟨11,488⟩]⟩, ⟨61, [⟨13,489⟩]⟩,
    ⟨52, [⟨14,491⟩]⟩, ⟨41, [⟨14,492⟩]⟩,
    ⟨28, [⟨15,493⟩]⟩, ⟨0, [⟨15,494⟩]⟩,
    ⟨0, [⟨15,495⟩]⟩, ⟨0, [⟨16,495⟩]⟩,
    ⟨0, [⟨17,496⟩]⟩, ⟨0, [⟨18,497⟩]⟩,
    ⟨0, [⟨19,497⟩]⟩, ⟨0, [⟨21,498⟩]⟩,
    ⟨0, [⟨23,498⟩]⟩, ⟨0, [⟨25,498⟩]⟩,
    ⟨0, [⟨27,498⟩]⟩,
    ⟨0, [⟨30,499⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment062_480 : Segment quarter 62 480 512 17693 :=
  Segment.checked 480 512 17693 [
    ⟨0, [⟨34,499⟩]⟩, ⟨0, [⟨37,499⟩]⟩,
    ⟨0, [⟨41,498⟩]⟩, ⟨0, [⟨45,498⟩]⟩,
    ⟨0, [⟨49,498⟩]⟩, ⟨0, [⟨54,497⟩]⟩,
    ⟨0, [⟨59,497⟩]⟩, ⟨0, [⟨64,496⟩]⟩,
    ⟨25, [⟨69,496⟩]⟩, ⟨39, [⟨0,19⟩, ⟨75,495⟩]⟩,
    ⟨50, [⟨0,34⟩, ⟨80,494⟩]⟩, ⟨60, [⟨0,44⟩, ⟨85,493⟩]⟩,
    ⟨69, [⟨0,52⟩, ⟨90,492⟩]⟩, ⟨78, [⟨0,59⟩, ⟨94,491⟩]⟩,
    ⟨86, [⟨0,66⟩, ⟨98,490⟩]⟩, ⟨94, [⟨0,73⟩, ⟨102,489⟩]⟩,
    ⟨102, [⟨0,80⟩, ⟨104,488⟩]⟩, ⟨109, [⟨0,87⟩, ⟨104,487⟩]⟩,
    ⟨116, [⟨0,96⟩, ⟨103,120⟩, ⟨120,485⟩]⟩, ⟨124, [⟨0,96⟩, ⟨96,108⟩, ⟨108,144⟩, ⟨144,484⟩]⟩,
    ⟨130, [⟨0,96⟩, ⟨96,120⟩, ⟨120,482⟩]⟩, ⟨137, [⟨0,96⟩, ⟨96,120⟩, ⟨120,481⟩]⟩,
    ⟨144, [⟨0,120⟩, ⟨120,192⟩, ⟨192,479⟩]⟩, ⟨150, [⟨0,96⟩, ⟨96,144⟩, ⟨144,477⟩]⟩,
    ⟨157, [⟨0,96⟩, ⟨96,144⟩, ⟨144,476⟩]⟩, ⟨163, [⟨0,96⟩, ⟨96,144⟩, ⟨144,474⟩]⟩,
    ⟨169, [⟨0,144⟩, ⟨144,472⟩]⟩, ⟨175, [⟨0,144⟩, ⟨144,470⟩]⟩,
    ⟨181, [⟨0,144⟩, ⟨144,384⟩, ⟨384,468⟩]⟩, ⟨187, [⟨0,144⟩, ⟨144,192⟩, ⟨192,466⟩]⟩,
    ⟨192, [⟨0,96⟩, ⟨96,192⟩, ⟨192,463⟩]⟩,
    ⟨198, [⟨0,96⟩, ⟨96,192⟩, ⟨192,461⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row062 : Segment quarter 62 0 512 148188 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment062_000 segment062_032) (Segment.join segment062_064 segment062_096)) (Segment.join (Segment.join segment062_128 segment062_160) (Segment.join segment062_192 segment062_224))) (Segment.join (Segment.join (Segment.join segment062_256 segment062_288) (Segment.join segment062_320 segment062_352)) (Segment.join (Segment.join segment062_384 segment062_416) (Segment.join segment062_448 segment062_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_000 : Segment quarter 63 0 32 21476 :=
  Segment.checked 0 32 21476 [
    ⟨206, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨211, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,424⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,418⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,384⟩, ⟨384,411⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,384⟩, ⟨384,408⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,384⟩, ⟨384,404⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,384⟩, ⟨384,401⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,397⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,393⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,390⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,386⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,382⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,378⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,375⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,371⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,367⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,354⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_032 : Segment quarter 63 32 64 16747 :=
  Segment.checked 32 64 16747 [
    ⟨289, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,346⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,342⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,337⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,333⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,329⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,324⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,320⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,315⟩]⟩, ⟨276, [⟨0,300⟩, ⟨300,310⟩]⟩,
    ⟨274, [⟨0,300⟩, ⟨300,306⟩]⟩, ⟨271, [⟨0,301⟩]⟩,
    ⟨268, [⟨0,296⟩]⟩, ⟨265, [⟨0,291⟩]⟩,
    ⟨262, [⟨0,286⟩]⟩, ⟨259, [⟨0,281⟩]⟩,
    ⟨255, [⟨0,276⟩]⟩, ⟨251, [⟨0,271⟩]⟩,
    ⟨247, [⟨0,265⟩]⟩, ⟨243, [⟨0,260⟩]⟩,
    ⟨239, [⟨0,255⟩]⟩, ⟨234, [⟨0,249⟩]⟩,
    ⟨229, [⟨0,244⟩]⟩, ⟨224, [⟨0,238⟩]⟩,
    ⟨219, [⟨0,232⟩]⟩, ⟨213, [⟨0,226⟩]⟩,
    ⟨208, [⟨0,220⟩]⟩, ⟨202, [⟨0,214⟩]⟩,
    ⟨195, [⟨0,208⟩]⟩, ⟨189, [⟨0,201⟩]⟩,
    ⟨182, [⟨0,195⟩]⟩,
    ⟨175, [⟨0,187⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_064 : Segment quarter 63 64 96 8486 :=
  Segment.checked 64 96 8486 [
    ⟨168, [⟨0,180⟩]⟩, ⟨160, [⟨0,172⟩]⟩,
    ⟨152, [⟨0,164⟩, ⟨254,292⟩]⟩, ⟨144, [⟨0,156⟩, ⟨243,302⟩]⟩,
    ⟨135, [⟨0,147⟩, ⟨234,309⟩]⟩, ⟨125, [⟨0,137⟩, ⟨226,316⟩]⟩,
    ⟨115, [⟨0,127⟩, ⟨219,321⟩]⟩, ⟨104, [⟨0,115⟩, ⟨213,326⟩]⟩,
    ⟨92, [⟨0,102⟩, ⟨206,330⟩]⟩, ⟨79, [⟨0,87⟩, ⟨201,334⟩]⟩,
    ⟨62, [⟨0,69⟩, ⟨195,338⟩]⟩, ⟨41, [⟨0,45⟩, ⟨189,342⟩]⟩,
    ⟨0, [⟨184,345⟩]⟩, ⟨0, [⟨179,348⟩]⟩,
    ⟨0, [⟨173,351⟩]⟩, ⟨0, [⟨168,354⟩]⟩,
    ⟨0, [⟨163,356⟩]⟩, ⟨0, [⟨158,359⟩]⟩,
    ⟨0, [⟨154,361⟩]⟩, ⟨0, [⟨149,364⟩]⟩,
    ⟨0, [⟨144,366⟩]⟩, ⟨0, [⟨139,368⟩]⟩,
    ⟨0, [⟨135,370⟩]⟩, ⟨0, [⟨130,371⟩]⟩,
    ⟨0, [⟨126,373⟩]⟩, ⟨0, [⟨121,375⟩]⟩,
    ⟨0, [⟨117,376⟩]⟩, ⟨0, [⟨112,378⟩]⟩,
    ⟨0, [⟨108,379⟩]⟩, ⟨0, [⟨104,380⟩]⟩,
    ⟨0, [⟨100,381⟩]⟩,
    ⟨0, [⟨95,382⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_096 : Segment quarter 63 96 128 10849 :=
  Segment.checked 96 128 10849 [
    ⟨0, [⟨91,383⟩]⟩, ⟨0, [⟨87,384⟩]⟩,
    ⟨0, [⟨83,384⟩]⟩, ⟨0, [⟨79,385⟩]⟩,
    ⟨0, [⟨76,385⟩]⟩, ⟨0, [⟨72,386⟩]⟩,
    ⟨0, [⟨68,386⟩]⟩, ⟨0, [⟨64,386⟩]⟩,
    ⟨0, [⟨61,386⟩]⟩, ⟨0, [⟨57,386⟩]⟩,
    ⟨0, [⟨54,386⟩]⟩, ⟨0, [⟨50,386⟩]⟩,
    ⟨0, [⟨47,386⟩]⟩, ⟨0, [⟨44,385⟩]⟩,
    ⟨0, [⟨41,385⟩]⟩, ⟨0, [⟨38,384⟩]⟩,
    ⟨0, [⟨35,383⟩]⟩, ⟨0, [⟨32,383⟩]⟩,
    ⟨0, [⟨29,382⟩]⟩, ⟨0, [⟨26,381⟩]⟩,
    ⟨0, [⟨24,380⟩]⟩, ⟨0, [⟨21,378⟩]⟩,
    ⟨0, [⟨19,377⟩]⟩, ⟨0, [⟨17,376⟩]⟩,
    ⟨0, [⟨15,374⟩]⟩, ⟨0, [⟨13,373⟩]⟩,
    ⟨0, [⟨12,371⟩]⟩, ⟨0, [⟨10,369⟩]⟩,
    ⟨0, [⟨9,367⟩]⟩, ⟨0, [⟨9,366⟩]⟩,
    ⟨0, [⟨8,364⟩]⟩,
    ⟨0, [⟨8,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_128 : Segment quarter 63 128 160 13805 :=
  Segment.checked 128 160 13805 [
    ⟨0, [⟨8,359⟩]⟩, ⟨22, [⟨8,357⟩]⟩,
    ⟨45, [⟨8,354⟩]⟩, ⟨60, [⟨8,352⟩]⟩,
    ⟨72, [⟨7,349⟩]⟩, ⟨82, [⟨6,346⟩]⟩,
    ⟨91, [⟨5,344⟩]⟩, ⟨99, [⟨0,341⟩]⟩,
    ⟨106, [⟨0,338⟩]⟩, ⟨113, [⟨0,334⟩]⟩,
    ⟨119, [⟨0,331⟩]⟩, ⟨124, [⟨0,328⟩]⟩,
    ⟨130, [⟨0,324⟩]⟩, ⟨134, [⟨0,321⟩]⟩,
    ⟨139, [⟨0,317⟩]⟩, ⟨143, [⟨0,313⟩]⟩,
    ⟨146, [⟨0,309⟩]⟩, ⟨150, [⟨0,305⟩]⟩,
    ⟨153, [⟨0,301⟩]⟩, ⟨155, [⟨0,297⟩]⟩,
    ⟨158, [⟨0,293⟩]⟩, ⟨160, [⟨0,288⟩]⟩,
    ⟨162, [⟨0,284⟩]⟩, ⟨163, [⟨0,279⟩]⟩,
    ⟨164, [⟨0,274⟩]⟩, ⟨165, [⟨0,269⟩]⟩,
    ⟨166, [⟨0,264⟩]⟩, ⟨166, [⟨0,258⟩]⟩,
    ⟨166, [⟨0,253⟩]⟩, ⟨166, [⟨0,247⟩]⟩,
    ⟨165, [⟨0,242⟩]⟩,
    ⟨164, [⟨0,236⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_160 : Segment quarter 63 160 192 5135 :=
  Segment.checked 160 192 5135 [
    ⟨162, [⟨0,230⟩]⟩, ⟨160, [⟨0,223⟩]⟩,
    ⟨158, [⟨0,217⟩]⟩, ⟨155, [⟨0,210⟩]⟩,
    ⟨152, [⟨0,203⟩]⟩, ⟨148, [⟨0,195⟩]⟩,
    ⟨144, [⟨0,188⟩]⟩, ⟨140, [⟨0,180⟩]⟩,
    ⟨135, [⟨0,172⟩]⟩, ⟨130, [⟨0,163⟩]⟩,
    ⟨124, [⟨0,154⟩]⟩, ⟨117, [⟨0,144⟩]⟩,
    ⟨110, [⟨0,133⟩]⟩, ⟨101, [⟨0,122⟩]⟩,
    ⟨92, [⟨0,109⟩]⟩, ⟨81, [⟨0,95⟩]⟩,
    ⟨67, [⟨0,78⟩]⟩, ⟨50, [⟨0,56⟩]⟩,
    ⟨19, [⟨0,18⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_192 : Segment quarter 63 192 224 0 :=
  Segment.checked 192 224 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_224 : Segment quarter 63 224 256 0 :=
  Segment.checked 224 256 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_256 : Segment quarter 63 256 288 403 :=
  Segment.checked 256 288 403 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨27, []⟩,
    ⟨38, [⟨12,22⟩]⟩, ⟨45, [⟨0,48⟩]⟩,
    ⟨50, [⟨0,61⟩]⟩,
    ⟨54, [⟨0,70⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_288 : Segment quarter 63 288 320 3616 :=
  Segment.checked 288 320 3616 [
    ⟨57, [⟨6,79⟩]⟩, ⟨58, [⟨10,86⟩]⟩,
    ⟨58, [⟨13,92⟩]⟩, ⟨57, [⟨14,98⟩]⟩,
    ⟨55, [⟨15,103⟩]⟩, ⟨52, [⟨16,108⟩]⟩,
    ⟨48, [⟨16,113⟩]⟩, ⟨42, [⟨16,117⟩]⟩,
    ⟨34, [⟨16,122⟩]⟩, ⟨21, [⟨16,125⟩]⟩,
    ⟨0, [⟨15,129⟩]⟩, ⟨0, [⟨15,132⟩]⟩,
    ⟨0, [⟨15,135⟩]⟩, ⟨0, [⟨15,138⟩]⟩,
    ⟨0, [⟨16,140⟩]⟩, ⟨0, [⟨17,142⟩]⟩,
    ⟨0, [⟨18,144⟩]⟩, ⟨0, [⟨20,146⟩]⟩,
    ⟨0, [⟨23,148⟩]⟩, ⟨0, [⟨26,149⟩]⟩,
    ⟨0, [⟨29,150⟩]⟩, ⟨0, [⟨33,151⟩]⟩,
    ⟨0, [⟨37,151⟩]⟩, ⟨0, [⟨41,151⟩]⟩,
    ⟨0, [⟨46,150⟩]⟩, ⟨0, [⟨51,149⟩]⟩,
    ⟨0, [⟨57,148⟩]⟩, ⟨0, [⟨64,146⟩]⟩,
    ⟨0, [⟨71,142⟩]⟩, ⟨0, [⟨80,138⟩]⟩,
    ⟨0, [⟨92,131⟩]⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_320 : Segment quarter 63 320 352 0 :=
  Segment.checked 320 352 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_352 : Segment quarter 63 352 384 0 :=
  Segment.checked 352 384 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_384 : Segment quarter 63 384 416 12467 :=
  Segment.checked 384 416 12467 [
    ⟨0, []⟩, ⟨39, [⟨0,44⟩]⟩,
    ⟨65, [⟨0,74⟩]⟩, ⟨83, [⟨0,95⟩]⟩,
    ⟨97, [⟨0,112⟩]⟩, ⟨110, [⟨0,127⟩]⟩,
    ⟨121, [⟨0,140⟩]⟩, ⟨131, [⟨0,152⟩]⟩,
    ⟨141, [⟨0,164⟩]⟩, ⟨149, [⟨0,174⟩]⟩,
    ⟨157, [⟨0,184⟩]⟩, ⟨165, [⟨0,194⟩]⟩,
    ⟨172, [⟨0,203⟩]⟩, ⟨179, [⟨0,211⟩]⟩,
    ⟨185, [⟨0,220⟩]⟩, ⟨191, [⟨0,228⟩]⟩,
    ⟨196, [⟨0,236⟩]⟩, ⟨201, [⟨0,243⟩]⟩,
    ⟨206, [⟨0,250⟩]⟩, ⟨210, [⟨0,257⟩]⟩,
    ⟨215, [⟨0,264⟩]⟩, ⟨219, [⟨0,271⟩]⟩,
    ⟨222, [⟨0,278⟩]⟩, ⟨226, [⟨0,284⟩]⟩,
    ⟨229, [⟨0,290⟩]⟩, ⟨232, [⟨0,296⟩]⟩,
    ⟨234, [⟨0,302⟩]⟩, ⟨237, [⟨0,308⟩]⟩,
    ⟨239, [⟨0,314⟩]⟩, ⟨241, [⟨0,319⟩]⟩,
    ⟨242, [⟨0,325⟩]⟩,
    ⟨244, [⟨0,330⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_416 : Segment quarter 63 416 448 20057 :=
  Segment.checked 416 448 20057 [
    ⟨245, [⟨0,335⟩]⟩, ⟨246, [⟨0,341⟩]⟩,
    ⟨247, [⟨0,346⟩]⟩, ⟨247, [⟨0,351⟩]⟩,
    ⟨247, [⟨0,356⟩]⟩, ⟨247, [⟨0,360⟩]⟩,
    ⟨247, [⟨0,365⟩]⟩, ⟨246, [⟨0,370⟩]⟩,
    ⟨246, [⟨0,374⟩]⟩, ⟨245, [⟨0,379⟩]⟩,
    ⟨243, [⟨0,383⟩]⟩, ⟨242, [⟨0,387⟩]⟩,
    ⟨240, [⟨0,391⟩]⟩, ⟨238, [⟨0,395⟩]⟩,
    ⟨236, [⟨0,399⟩]⟩, ⟨234, [⟨0,403⟩]⟩,
    ⟨232, [⟨0,407⟩]⟩, ⟨229, [⟨0,411⟩]⟩,
    ⟨227, [⟨0,415⟩]⟩, ⟨224, [⟨0,418⟩]⟩,
    ⟨221, [⟨0,422⟩]⟩, ⟨217, [⟨0,425⟩]⟩,
    ⟨214, [⟨0,429⟩]⟩, ⟨210, [⟨0,432⟩]⟩,
    ⟨206, [⟨0,435⟩]⟩, ⟨202, [⟨0,438⟩]⟩,
    ⟨198, [⟨0,441⟩]⟩, ⟨194, [⟨0,444⟩]⟩,
    ⟨190, [⟨0,447⟩]⟩, ⟨185, [⟨0,450⟩]⟩,
    ⟨180, [⟨0,453⟩]⟩,
    ⟨175, [⟨0,455⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_448 : Segment quarter 63 448 480 17386 :=
  Segment.checked 448 480 17386 [
    ⟨170, [⟨0,458⟩]⟩, ⟨165, [⟨0,460⟩]⟩,
    ⟨159, [⟨0,463⟩]⟩, ⟨154, [⟨0,465⟩]⟩,
    ⟨148, [⟨0,467⟩]⟩, ⟨142, [⟨0,470⟩]⟩,
    ⟨136, [⟨0,472⟩]⟩, ⟨130, [⟨0,474⟩]⟩,
    ⟨124, [⟨0,476⟩]⟩, ⟨117, [⟨0,477⟩]⟩,
    ⟨110, [⟨0,479⟩]⟩, ⟨103, [⟨0,481⟩]⟩,
    ⟨96, [⟨0,483⟩]⟩, ⟨89, [⟨0,484⟩]⟩,
    ⟨81, [⟨7,486⟩]⟩, ⟨73, [⟨10,487⟩]⟩,
    ⟨64, [⟨12,488⟩]⟩, ⟨55, [⟨13,490⟩]⟩,
    ⟨45, [⟨14,491⟩]⟩, ⟨33, [⟨15,492⟩]⟩,
    ⟨15, [⟨15,493⟩]⟩, ⟨0, [⟨15,494⟩]⟩,
    ⟨0, [⟨16,495⟩]⟩, ⟨0, [⟨16,495⟩]⟩,
    ⟨0, [⟨17,496⟩]⟩, ⟨0, [⟨18,496⟩]⟩,
    ⟨0, [⟨20,497⟩]⟩, ⟨0, [⟨22,497⟩]⟩,
    ⟨0, [⟨24,498⟩]⟩, ⟨0, [⟨26,498⟩]⟩,
    ⟨0, [⟨29,498⟩]⟩,
    ⟨0, [⟨32,498⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment063_480 : Segment quarter 63 480 512 17761 :=
  Segment.checked 480 512 17761 [
    ⟨0, [⟨35,498⟩]⟩, ⟨0, [⟨39,498⟩]⟩,
    ⟨0, [⟨43,498⟩]⟩, ⟨0, [⟨47,498⟩]⟩,
    ⟨0, [⟨52,497⟩]⟩, ⟨0, [⟨56,497⟩]⟩,
    ⟨0, [⟨61,496⟩]⟩, ⟨11, [⟨67,496⟩]⟩,
    ⟨31, [⟨72,495⟩]⟩, ⟨44, [⟨0,27⟩, ⟨78,494⟩]⟩,
    ⟨55, [⟨0,39⟩, ⟨83,493⟩]⟩, ⟨64, [⟨0,48⟩, ⟨88,492⟩]⟩,
    ⟨73, [⟨0,56⟩, ⟨93,492⟩]⟩, ⟨82, [⟨0,63⟩, ⟨97,490⟩]⟩,
    ⟨90, [⟨0,70⟩, ⟨101,489⟩]⟩, ⟨98, [⟨0,76⟩, ⟨104,488⟩]⟩,
    ⟨105, [⟨0,83⟩, ⟨106,487⟩]⟩, ⟨113, [⟨0,91⟩, ⟨106,486⟩]⟩,
    ⟨120, [⟨0,102⟩, ⟨102,108⟩, ⟨108,144⟩, ⟨144,484⟩]⟩, ⟨127, [⟨0,108⟩, ⟨108,144⟩, ⟨144,483⟩]⟩,
    ⟨134, [⟨0,96⟩, ⟨96,120⟩, ⟨120,481⟩]⟩, ⟨140, [⟨0,120⟩, ⟨120,192⟩, ⟨192,480⟩]⟩,
    ⟨147, [⟨0,96⟩, ⟨96,144⟩, ⟨144,478⟩]⟩, ⟨154, [⟨0,96⟩, ⟨96,144⟩, ⟨144,476⟩]⟩,
    ⟨160, [⟨0,96⟩, ⟨96,144⟩, ⟨144,474⟩]⟩, ⟨166, [⟨0,144⟩, ⟨144,472⟩]⟩,
    ⟨172, [⟨0,144⟩, ⟨144,470⟩]⟩, ⟨178, [⟨0,144⟩, ⟨144,468⟩]⟩,
    ⟨184, [⟨0,144⟩, ⟨144,192⟩, ⟨192,466⟩]⟩, ⟨190, [⟨0,144⟩, ⟨144,192⟩, ⟨192,464⟩]⟩,
    ⟨195, [⟨0,96⟩, ⟨96,192⟩, ⟨192,462⟩]⟩,
    ⟨201, [⟨0,96⟩, ⟨96,192⟩, ⟨192,460⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row063 : Segment quarter 63 0 512 148188 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment063_000 segment063_032) (Segment.join segment063_064 segment063_096)) (Segment.join (Segment.join segment063_128 segment063_160) (Segment.join segment063_192 segment063_224))) (Segment.join (Segment.join (Segment.join segment063_256 segment063_288) (Segment.join segment063_320 segment063_352)) (Segment.join (Segment.join segment063_384 segment063_416) (Segment.join segment063_448 segment063_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(56:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+56
  have hk0 : 56 ≤ k := by dsimp [k]; omega
  have hk1 : k < 64 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row056,by decide⟩
    · exact ⟨_,row057,by decide⟩
    · exact ⟨_,row058,by decide⟩
    · exact ⟨_,row059,by decide⟩
    · exact ⟨_,row060,by decide⟩
    · exact ⟨_,row061,by decide⟩
    · exact ⟨_,row062,by decide⟩
    · exact ⟨_,row063,by decide⟩
  obtain ⟨u,seg,hmin⟩ := hrow
  have area := seg.area_lower hag
  rw [show angle 0 = 0 by norm_num [angle],show angle 512 = Real.pi by unfold angle; norm_num] at area
  have hcast : (147058:ℝ) ≤ u := by exact_mod_cast hmin
  have target : ENNReal.ofReal (147058/512*(Real.pi/512)) ≤ ENNReal.ofReal ((u:ℝ)/512*(Real.pi/512)) := by
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hh := target.trans (area.trans (lintegral_mono_set Ioc_subset_Icc_self))
  norm_num [EHP.cubicEvenSlice,EHP.Certificates.QuinticPaired.slope] at hh ⊢
  exact hh

