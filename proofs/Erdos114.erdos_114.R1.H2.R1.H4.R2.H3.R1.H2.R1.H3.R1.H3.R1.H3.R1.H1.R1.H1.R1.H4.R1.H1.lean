import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
theorem segment096_000 : Segment quarter 96 0 32 19611 :=
  Segment.checked 0 32 19611 [
    ⟨273, [⟨0,192⟩, ⟨192,288⟩, ⟨288,391⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,387⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,384⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,380⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,377⟩]⟩, ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,373⟩]⟩,
    ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,370⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,362⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,358⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,354⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,343⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,339⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,334⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,330⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,326⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,321⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,317⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,312⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,307⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,302⟩]⟩, ⟨285, [⟨0,294⟩, ⟨294,297⟩]⟩,
    ⟨283, [⟨0,291⟩]⟩, ⟨281, [⟨0,285⟩]⟩,
    ⟨279, [⟨0,280⟩]⟩, ⟨277, [⟨0,275⟩]⟩,
    ⟨274, [⟨0,270⟩]⟩, ⟨271, [⟨0,265⟩]⟩,
    ⟨268, [⟨0,261⟩]⟩,
    ⟨265, [⟨0,256⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment096_032 : Segment quarter 96 32 64 15705 :=
  Segment.checked 32 64 15705 [
    ⟨262, [⟨0,252⟩]⟩, ⟨258, [⟨0,248⟩]⟩,
    ⟨254, [⟨0,244⟩, ⟨284,310⟩]⟩, ⟨250, [⟨0,240⟩, ⟨276,318⟩]⟩,
    ⟨246, [⟨0,236⟩, ⟨269,324⟩]⟩, ⟨242, [⟨0,232⟩, ⟨264,330⟩]⟩,
    ⟨237, [⟨0,227⟩, ⟨258,335⟩]⟩, ⟨232, [⟨0,223⟩, ⟨253,339⟩]⟩,
    ⟨227, [⟨0,219⟩, ⟨248,344⟩]⟩, ⟨222, [⟨0,214⟩, ⟨243,348⟩]⟩,
    ⟨217, [⟨0,210⟩, ⟨238,352⟩]⟩, ⟨211, [⟨0,205⟩, ⟨234,356⟩]⟩,
    ⟨206, [⟨0,201⟩, ⟨229,359⟩]⟩, ⟨200, [⟨0,196⟩, ⟨224,363⟩]⟩,
    ⟨194, [⟨0,191⟩, ⟨219,366⟩]⟩, ⟨187, [⟨0,185⟩, ⟨214,369⟩]⟩,
    ⟨181, [⟨0,180⟩, ⟨209,372⟩]⟩, ⟨174, [⟨0,174⟩, ⟨204,375⟩]⟩,
    ⟨167, [⟨0,169⟩, ⟨199,378⟩]⟩, ⟨159, [⟨0,162⟩, ⟨194,381⟩]⟩,
    ⟨151, [⟨0,156⟩, ⟨189,384⟩]⟩, ⟨143, [⟨0,149⟩, ⟨184,386⟩]⟩,
    ⟨135, [⟨0,141⟩, ⟨179,389⟩]⟩, ⟨126, [⟨0,133⟩, ⟨174,391⟩]⟩,
    ⟨117, [⟨0,124⟩, ⟨169,394⟩]⟩, ⟨107, [⟨0,114⟩, ⟨164,396⟩]⟩,
    ⟨96, [⟨0,104⟩, ⟨160,398⟩]⟩, ⟨84, [⟨0,91⟩, ⟨155,400⟩]⟩,
    ⟨71, [⟨0,77⟩, ⟨150,402⟩]⟩, ⟨55, [⟨0,60⟩, ⟨146,404⟩]⟩,
    ⟨33, [⟨0,34⟩, ⟨141,406⟩]⟩,
    ⟨0, [⟨137,408⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment096_064 : Segment quarter 96 64 96 11190 :=
  Segment.checked 64 96 11190 [
    ⟨0, [⟨132,410⟩]⟩, ⟨0, [⟨128,411⟩]⟩,
    ⟨0, [⟨124,413⟩]⟩, ⟨0, [⟨120,414⟩]⟩,
    ⟨0, [⟨115,416⟩]⟩, ⟨0, [⟨111,417⟩]⟩,
    ⟨0, [⟨107,418⟩]⟩, ⟨0, [⟨103,419⟩]⟩,
    ⟨0, [⟨99,420⟩]⟩, ⟨0, [⟨95,421⟩]⟩,
    ⟨0, [⟨91,422⟩]⟩, ⟨0, [⟨87,423⟩]⟩,
    ⟨0, [⟨83,424⟩]⟩, ⟨0, [⟨79,424⟩]⟩,
    ⟨0, [⟨75,425⟩]⟩, ⟨0, [⟨72,426⟩]⟩,
    ⟨0, [⟨68,426⟩]⟩, ⟨0, [⟨64,426⟩]⟩,
    ⟨0, [⟨61,427⟩]⟩, ⟨0, [⟨57,427⟩]⟩,
    ⟨0, [⟨54,427⟩]⟩, ⟨0, [⟨51,427⟩]⟩,
    ⟨0, [⟨47,426⟩]⟩, ⟨0, [⟨44,426⟩]⟩,
    ⟨0, [⟨41,426⟩]⟩, ⟨0, [⟨38,425⟩]⟩,
    ⟨0, [⟨35,425⟩]⟩, ⟨0, [⟨32,424⟩]⟩,
    ⟨0, [⟨29,424⟩]⟩, ⟨0, [⟨27,423⟩]⟩,
    ⟨0, [⟨24,422⟩]⟩,
    ⟨0, [⟨22,421⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment096_096 : Segment quarter 96 96 128 14758 :=
  Segment.checked 96 128 14758 [
    ⟨0, [⟨20,420⟩]⟩, ⟨0, [⟨17,419⟩]⟩,
    ⟨0, [⟨15,418⟩]⟩, ⟨0, [⟨14,416⟩]⟩,
    ⟨0, [⟨12,415⟩]⟩, ⟨0, [⟨11,414⟩]⟩,
    ⟨0, [⟨10,412⟩]⟩, ⟨0, [⟨9,410⟩]⟩,
    ⟨0, [⟨8,409⟩]⟩, ⟨0, [⟨8,407⟩]⟩,
    ⟨0, [⟨8,405⟩]⟩, ⟨21, [⟨8,403⟩]⟩,
    ⟨45, [⟨8,401⟩]⟩, ⟨60, [⟨8,399⟩]⟩,
    ⟨72, [⟨7,396⟩]⟩, ⟨82, [⟨6,394⟩]⟩,
    ⟨92, [⟨5,391⟩]⟩, ⟨100, [⟨0,389⟩]⟩,
    ⟨108, [⟨0,386⟩]⟩, ⟨115, [⟨0,383⟩]⟩,
    ⟨122, [⟨0,381⟩]⟩, ⟨128, [⟨0,378⟩]⟩,
    ⟨134, [⟨0,375⟩]⟩, ⟨139, [⟨0,371⟩]⟩,
    ⟨144, [⟨0,368⟩]⟩, ⟨149, [⟨0,365⟩]⟩,
    ⟨154, [⟨0,362⟩]⟩, ⟨158, [⟨0,358⟩]⟩,
    ⟨162, [⟨0,354⟩]⟩, ⟨166, [⟨0,351⟩]⟩,
    ⟨169, [⟨0,347⟩]⟩,
    ⟨172, [⟨0,343⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment096_128 : Segment quarter 96 128 160 13633 :=
  Segment.checked 128 160 13633 [
    ⟨175, [⟨0,339⟩]⟩, ⟨178, [⟨0,335⟩]⟩,
    ⟨180, [⟨0,331⟩]⟩, ⟨182, [⟨0,326⟩]⟩,
    ⟨184, [⟨0,322⟩]⟩, ⟨186, [⟨0,317⟩]⟩,
    ⟨187, [⟨0,313⟩]⟩, ⟨188, [⟨0,308⟩]⟩,
    ⟨189, [⟨0,303⟩]⟩, ⟨190, [⟨0,298⟩]⟩,
    ⟨190, [⟨0,293⟩]⟩, ⟨190, [⟨0,288⟩]⟩,
    ⟨190, [⟨0,282⟩]⟩, ⟨189, [⟨0,277⟩]⟩,
    ⟨188, [⟨0,271⟩]⟩, ⟨187, [⟨0,265⟩]⟩,
    ⟨185, [⟨0,259⟩]⟩, ⟨183, [⟨0,253⟩]⟩,
    ⟨181, [⟨0,247⟩]⟩, ⟨178, [⟨0,240⟩]⟩,
    ⟨175, [⟨0,233⟩]⟩, ⟨172, [⟨0,226⟩]⟩,
    ⟨168, [⟨0,219⟩]⟩, ⟨164, [⟨0,212⟩]⟩,
    ⟨160, [⟨0,204⟩]⟩, ⟨155, [⟨0,196⟩]⟩,
    ⟨150, [⟨0,187⟩]⟩, ⟨144, [⟨0,178⟩]⟩,
    ⟨138, [⟨0,169⟩]⟩, ⟨131, [⟨0,159⟩]⟩,
    ⟨124, [⟨0,149⟩]⟩,
    ⟨115, [⟨0,138⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment096_160 : Segment quarter 96 160 192 866 :=
  Segment.checked 160 192 866 [
    ⟨106, [⟨0,125⟩]⟩, ⟨95, [⟨0,112⟩]⟩,
    ⟨83, [⟨0,97⟩]⟩, ⟨68, [⟨0,78⟩]⟩,
    ⟨48, [⟨0,54⟩]⟩, ⟨0, []⟩,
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
theorem segment096_192 : Segment quarter 96 192 224 0 :=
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
theorem segment096_224 : Segment quarter 96 224 256 0 :=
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
theorem segment096_256 : Segment quarter 96 256 288 394 :=
  Segment.checked 256 288 394 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨6, []⟩,
    ⟨19, []⟩, ⟨25, []⟩,
    ⟨28, []⟩, ⟨26, []⟩,
    ⟨22, []⟩, ⟨14, []⟩,
    ⟨0, [⟨39,49⟩]⟩, ⟨0, [⟨33,56⟩]⟩,
    ⟨0, [⟨31,61⟩]⟩, ⟨0, [⟨30,64⟩]⟩,
    ⟨0, [⟨30,66⟩]⟩, ⟨0, [⟨31,68⟩]⟩,
    ⟨0, [⟨34,69⟩]⟩, ⟨0, [⟨38,68⟩]⟩,
    ⟨0, [⟨45,64⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment096_288 : Segment quarter 96 288 320 0 :=
  Segment.checked 288 320 0 [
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
theorem segment096_320 : Segment quarter 96 320 352 0 :=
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
theorem segment096_352 : Segment quarter 96 352 384 3129 :=
  Segment.checked 352 384 3129 [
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
    ⟨45, [⟨0,51⟩]⟩, ⟨68, [⟨0,78⟩]⟩,
    ⟨85, [⟨0,98⟩]⟩, ⟨99, [⟨0,115⟩]⟩,
    ⟨111, [⟨0,129⟩]⟩, ⟨122, [⟨0,142⟩]⟩,
    ⟨131, [⟨0,154⟩]⟩, ⟨140, [⟨0,165⟩]⟩,
    ⟨148, [⟨0,176⟩]⟩, ⟨156, [⟨0,185⟩]⟩,
    ⟨163, [⟨0,195⟩]⟩,
    ⟨169, [⟨0,204⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment096_384 : Segment quarter 96 384 416 16844 :=
  Segment.checked 384 416 16844 [
    ⟨175, [⟨0,212⟩]⟩, ⟨181, [⟨0,220⟩]⟩,
    ⟨186, [⟨0,228⟩]⟩, ⟨191, [⟨0,236⟩]⟩,
    ⟨196, [⟨0,243⟩]⟩, ⟨200, [⟨0,251⟩]⟩,
    ⟨204, [⟨0,258⟩]⟩, ⟨207, [⟨0,264⟩]⟩,
    ⟨211, [⟨0,271⟩]⟩, ⟨214, [⟨0,277⟩]⟩,
    ⟨217, [⟨0,284⟩]⟩, ⟨219, [⟨0,290⟩]⟩,
    ⟨221, [⟨0,296⟩]⟩, ⟨223, [⟨0,302⟩]⟩,
    ⟨225, [⟨0,307⟩]⟩, ⟨227, [⟨0,313⟩]⟩,
    ⟨228, [⟨0,319⟩]⟩, ⟨229, [⟨0,324⟩]⟩,
    ⟨229, [⟨0,329⟩]⟩, ⟨230, [⟨0,334⟩]⟩,
    ⟨230, [⟨0,339⟩]⟩, ⟨230, [⟨0,344⟩]⟩,
    ⟨229, [⟨0,349⟩]⟩, ⟨229, [⟨0,354⟩]⟩,
    ⟨228, [⟨0,358⟩]⟩, ⟨227, [⟨0,363⟩]⟩,
    ⟨226, [⟨0,367⟩]⟩, ⟨224, [⟨0,372⟩]⟩,
    ⟨222, [⟨0,376⟩]⟩, ⟨220, [⟨0,380⟩]⟩,
    ⟨218, [⟨0,384⟩]⟩,
    ⟨216, [⟨0,388⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment096_416 : Segment quarter 96 416 448 18331 :=
  Segment.checked 416 448 18331 [
    ⟨213, [⟨0,392⟩]⟩, ⟨211, [⟨0,396⟩]⟩,
    ⟨208, [⟨0,400⟩]⟩, ⟨204, [⟨0,403⟩]⟩,
    ⟨201, [⟨0,407⟩]⟩, ⟨198, [⟨0,410⟩]⟩,
    ⟨194, [⟨0,414⟩]⟩, ⟨190, [⟨0,417⟩]⟩,
    ⟨186, [⟨0,420⟩]⟩, ⟨182, [⟨0,423⟩]⟩,
    ⟨177, [⟨0,426⟩]⟩, ⟨172, [⟨0,429⟩]⟩,
    ⟨168, [⟨0,432⟩]⟩, ⟨162, [⟨0,435⟩]⟩,
    ⟨157, [⟨0,438⟩]⟩, ⟨152, [⟨0,440⟩]⟩,
    ⟨146, [⟨0,443⟩]⟩, ⟨140, [⟨0,445⟩]⟩,
    ⟨134, [⟨0,448⟩]⟩, ⟨128, [⟨0,450⟩]⟩,
    ⟨121, [⟨0,452⟩]⟩, ⟨114, [⟨0,454⟩]⟩,
    ⟨107, [⟨0,456⟩]⟩, ⟨99, [⟨0,458⟩]⟩,
    ⟨91, [⟨2,460⟩]⟩, ⟨83, [⟨7,462⟩]⟩,
    ⟨74, [⟨9,464⟩]⟩, ⟨64, [⟨10,465⟩]⟩,
    ⟨53, [⟨10,467⟩]⟩, ⟨39, [⟨10,468⟩]⟩,
    ⟨18, [⟨11,470⟩]⟩,
    ⟨0, [⟨11,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment096_448 : Segment quarter 96 448 480 14342 :=
  Segment.checked 448 480 14342 [
    ⟨0, [⟨11,472⟩]⟩, ⟨0, [⟨11,474⟩]⟩,
    ⟨0, [⟨12,475⟩]⟩, ⟨0, [⟨13,476⟩]⟩,
    ⟨0, [⟨14,476⟩]⟩, ⟨0, [⟨16,477⟩]⟩,
    ⟨0, [⟨17,478⟩]⟩, ⟨0, [⟨19,479⟩]⟩,
    ⟨0, [⟨21,479⟩]⟩, ⟨0, [⟨24,480⟩]⟩,
    ⟨0, [⟨26,480⟩]⟩, ⟨0, [⟨29,480⟩]⟩,
    ⟨0, [⟨32,481⟩]⟩, ⟨0, [⟨35,481⟩]⟩,
    ⟨0, [⟨38,481⟩]⟩, ⟨0, [⟨42,481⟩]⟩,
    ⟨0, [⟨45,481⟩]⟩, ⟨0, [⟨49,480⟩]⟩,
    ⟨0, [⟨52,480⟩]⟩, ⟨0, [⟨56,480⟩]⟩,
    ⟨0, [⟨60,479⟩]⟩, ⟨0, [⟨64,479⟩]⟩,
    ⟨0, [⟨68,478⟩]⟩, ⟨0, [⟨73,478⟩]⟩,
    ⟨0, [⟨77,477⟩]⟩, ⟨0, [⟨82,476⟩]⟩,
    ⟨21, [⟨87,475⟩]⟩, ⟨41, [⟨0,37⟩, ⟨92,474⟩]⟩,
    ⟨55, [⟨0,52⟩, ⟨97,473⟩]⟩, ⟨67, [⟨0,64⟩, ⟨103,472⟩]⟩,
    ⟨78, [⟨0,73⟩, ⟨108,471⟩]⟩,
    ⟨88, [⟨0,81⟩, ⟨114,469⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment096_480 : Segment quarter 96 480 512 20040 :=
  Segment.checked 480 512 20040 [
    ⟨97, [⟨0,88⟩, ⟨119,468⟩]⟩, ⟨105, [⟨0,95⟩, ⟨125,467⟩]⟩,
    ⟨114, [⟨0,101⟩, ⟨130,465⟩]⟩, ⟨122, [⟨0,107⟩, ⟨134,464⟩]⟩,
    ⟨129, [⟨0,113⟩, ⟨138,462⟩]⟩, ⟨137, [⟨0,119⟩, ⟨142,460⟩]⟩,
    ⟨144, [⟨0,125⟩, ⟨145,459⟩]⟩, ⟨151, [⟨0,131⟩, ⟨145,457⟩]⟩,
    ⟨158, [⟨0,140⟩, ⟨144,156⟩, ⟨156,455⟩]⟩, ⟨164, [⟨0,144⟩, ⟨144,156⟩, ⟨156,453⟩]⟩,
    ⟨171, [⟨0,144⟩, ⟨144,156⟩, ⟨156,192⟩, ⟨192,451⟩]⟩, ⟨177, [⟨0,144⟩, ⟨144,168⟩, ⟨168,449⟩]⟩,
    ⟨183, [⟨0,144⟩, ⟨144,168⟩, ⟨168,447⟩]⟩, ⟨189, [⟨0,144⟩, ⟨144,168⟩, ⟨168,192⟩, ⟨192,444⟩]⟩,
    ⟨195, [⟨0,144⟩, ⟨144,192⟩, ⟨192,442⟩]⟩, ⟨201, [⟨0,144⟩, ⟨144,192⟩, ⟨192,440⟩]⟩,
    ⟨206, [⟨0,144⟩, ⟨144,192⟩, ⟨192,437⟩]⟩, ⟨212, [⟨0,144⟩, ⟨144,192⟩, ⟨192,435⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,288⟩, ⟨288,427⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,288⟩, ⟨288,424⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,288⟩, ⟨288,422⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,288⟩, ⟨288,419⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,240⟩, ⟨240,416⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,240⟩, ⟨240,413⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,240⟩, ⟨240,410⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,407⟩]⟩,
    ⟨260, [⟨0,240⟩, ⟨240,404⟩]⟩, ⟨263, [⟨0,240⟩, ⟨240,400⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,288⟩, ⟨288,397⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,288⟩, ⟨288,394⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row096 : Segment quarter 96 0 512 148843 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment096_000 segment096_032) (Segment.join segment096_064 segment096_096)) (Segment.join (Segment.join segment096_128 segment096_160) (Segment.join segment096_192 segment096_224))) (Segment.join (Segment.join (Segment.join segment096_256 segment096_288) (Segment.join segment096_320 segment096_352)) (Segment.join (Segment.join segment096_384 segment096_416) (Segment.join segment096_448 segment096_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment097_000 : Segment quarter 97 0 32 19511 :=
  Segment.checked 0 32 19511 [
    ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,388⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,385⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,381⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,378⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,374⟩]⟩, ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,371⟩]⟩,
    ⟨287, [⟨0,192⟩, ⟨192,288⟩, ⟨288,367⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,359⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,344⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,331⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,327⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,323⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,318⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,314⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,309⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,304⟩]⟩,
    ⟨286, [⟨0,294⟩, ⟨294,298⟩]⟩, ⟨285, [⟨0,293⟩]⟩,
    ⟨283, [⟨0,287⟩]⟩, ⟨280, [⟨0,281⟩]⟩,
    ⟨278, [⟨0,275⟩]⟩, ⟨276, [⟨0,270⟩]⟩,
    ⟨273, [⟨0,266⟩]⟩, ⟨270, [⟨0,262⟩]⟩,
    ⟨267, [⟨0,257⟩]⟩,
    ⟨263, [⟨0,253⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment097_032 : Segment quarter 97 32 64 15697 :=
  Segment.checked 32 64 15697 [
    ⟨260, [⟨0,249⟩]⟩, ⟨256, [⟨0,245⟩, ⟨285,309⟩]⟩,
    ⟨252, [⟨0,241⟩, ⟨277,318⟩]⟩, ⟨248, [⟨0,237⟩, ⟨271,324⟩]⟩,
    ⟨244, [⟨0,233⟩, ⟨265,330⟩]⟩, ⟨240, [⟨0,229⟩, ⟨260,335⟩]⟩,
    ⟨235, [⟨0,225⟩, ⟨255,339⟩]⟩, ⟨230, [⟨0,221⟩, ⟨250,344⟩]⟩,
    ⟨225, [⟨0,216⟩, ⟨245,348⟩]⟩, ⟨220, [⟨0,212⟩, ⟨240,352⟩]⟩,
    ⟨215, [⟨0,207⟩, ⟨235,356⟩]⟩, ⟨209, [⟨0,203⟩, ⟨230,359⟩]⟩,
    ⟨203, [⟨0,198⟩, ⟨226,363⟩]⟩, ⟨197, [⟨0,193⟩, ⟨221,366⟩]⟩,
    ⟨191, [⟨0,188⟩, ⟨216,369⟩]⟩, ⟨184, [⟨0,183⟩, ⟨211,372⟩]⟩,
    ⟨178, [⟨0,177⟩, ⟨206,375⟩]⟩, ⟨171, [⟨0,171⟩, ⟨201,378⟩]⟩,
    ⟨163, [⟨0,165⟩, ⟨196,381⟩]⟩, ⟨156, [⟨0,159⟩, ⟨191,384⟩]⟩,
    ⟨148, [⟨0,152⟩, ⟨186,387⟩]⟩, ⟨140, [⟨0,145⟩, ⟨181,389⟩]⟩,
    ⟨131, [⟨0,137⟩, ⟨176,392⟩]⟩, ⟨122, [⟨0,129⟩, ⟨171,394⟩]⟩,
    ⟨113, [⟨0,120⟩, ⟨166,396⟩]⟩, ⟨102, [⟨0,110⟩, ⟨161,398⟩]⟩,
    ⟨91, [⟨0,99⟩, ⟨157,401⟩]⟩, ⟨79, [⟨0,86⟩, ⟨152,403⟩]⟩,
    ⟨65, [⟨0,71⟩, ⟨147,405⟩]⟩, ⟨47, [⟨0,51⟩, ⟨143,407⟩]⟩,
    ⟨18, [⟨0,13⟩, ⟨138,408⟩]⟩,
    ⟨0, [⟨134,410⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment097_064 : Segment quarter 97 64 96 11307 :=
  Segment.checked 64 96 11307 [
    ⟨0, [⟨130,412⟩]⟩, ⟨0, [⟨125,413⟩]⟩,
    ⟨0, [⟨121,415⟩]⟩, ⟨0, [⟨117,416⟩]⟩,
    ⟨0, [⟨113,418⟩]⟩, ⟨0, [⟨108,419⟩]⟩,
    ⟨0, [⟨104,420⟩]⟩, ⟨0, [⟨100,421⟩]⟩,
    ⟨0, [⟨96,422⟩]⟩, ⟨0, [⟨92,423⟩]⟩,
    ⟨0, [⟨88,424⟩]⟩, ⟨0, [⟨84,425⟩]⟩,
    ⟨0, [⟨81,425⟩]⟩, ⟨0, [⟨77,426⟩]⟩,
    ⟨0, [⟨73,426⟩]⟩, ⟨0, [⟨69,427⟩]⟩,
    ⟨0, [⟨66,427⟩]⟩, ⟨0, [⟨62,428⟩]⟩,
    ⟨0, [⟨59,428⟩]⟩, ⟨0, [⟨55,428⟩]⟩,
    ⟨0, [⟨52,428⟩]⟩, ⟨0, [⟨49,428⟩]⟩,
    ⟨0, [⟨45,427⟩]⟩, ⟨0, [⟨42,427⟩]⟩,
    ⟨0, [⟨39,427⟩]⟩, ⟨0, [⟨36,426⟩]⟩,
    ⟨0, [⟨33,426⟩]⟩, ⟨0, [⟨30,425⟩]⟩,
    ⟨0, [⟨28,424⟩]⟩, ⟨0, [⟨25,423⟩]⟩,
    ⟨0, [⟨23,423⟩]⟩,
    ⟨0, [⟨20,422⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment097_096 : Segment quarter 97 96 128 14867 :=
  Segment.checked 96 128 14867 [
    ⟨0, [⟨18,420⟩]⟩, ⟨0, [⟨16,419⟩]⟩,
    ⟨0, [⟨14,418⟩]⟩, ⟨0, [⟨13,417⟩]⟩,
    ⟨0, [⟨11,415⟩]⟩, ⟨0, [⟨10,414⟩]⟩,
    ⟨0, [⟨9,412⟩]⟩, ⟨0, [⟨9,411⟩]⟩,
    ⟨0, [⟨8,409⟩]⟩, ⟨0, [⟨8,407⟩]⟩,
    ⟨0, [⟨8,405⟩]⟩, ⟨39, [⟨8,403⟩]⟩,
    ⟨55, [⟨8,401⟩]⟩, ⟨68, [⟨7,398⟩]⟩,
    ⟨79, [⟨7,396⟩]⟩, ⟨89, [⟨5,394⟩]⟩,
    ⟨97, [⟨1,391⟩]⟩, ⟨105, [⟨0,388⟩]⟩,
    ⟨113, [⟨0,386⟩]⟩, ⟨119, [⟨0,383⟩]⟩,
    ⟨126, [⟨0,380⟩]⟩, ⟨132, [⟨0,377⟩]⟩,
    ⟨137, [⟨0,374⟩]⟩, ⟨143, [⟨0,371⟩]⟩,
    ⟨148, [⟨0,367⟩]⟩, ⟨152, [⟨0,364⟩]⟩,
    ⟨157, [⟨0,361⟩]⟩, ⟨161, [⟨0,357⟩]⟩,
    ⟨165, [⟨0,353⟩]⟩, ⟨168, [⟨0,350⟩]⟩,
    ⟨171, [⟨0,346⟩]⟩,
    ⟨174, [⟨0,342⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment097_128 : Segment quarter 97 128 160 13556 :=
  Segment.checked 128 160 13556 [
    ⟨177, [⟨0,338⟩]⟩, ⟨180, [⟨0,334⟩]⟩,
    ⟨182, [⟨0,329⟩]⟩, ⟨184, [⟨0,325⟩]⟩,
    ⟨186, [⟨0,321⟩]⟩, ⟨187, [⟨0,316⟩]⟩,
    ⟨189, [⟨0,311⟩]⟩, ⟨190, [⟨0,306⟩]⟩,
    ⟨190, [⟨0,301⟩]⟩, ⟨191, [⟨0,296⟩]⟩,
    ⟨191, [⟨0,291⟩]⟩, ⟨191, [⟨0,286⟩]⟩,
    ⟨190, [⟨0,280⟩]⟩, ⟨189, [⟨0,275⟩]⟩,
    ⟨188, [⟨0,269⟩]⟩, ⟨187, [⟨0,263⟩]⟩,
    ⟨185, [⟨0,257⟩]⟩, ⟨183, [⟨0,251⟩]⟩,
    ⟨180, [⟨0,244⟩]⟩, ⟨178, [⟨0,238⟩]⟩,
    ⟨175, [⟨0,231⟩]⟩, ⟨171, [⟨0,224⟩]⟩,
    ⟨167, [⟨0,216⟩]⟩, ⟨163, [⟨0,209⟩]⟩,
    ⟨159, [⟨0,201⟩]⟩, ⟨154, [⟨0,193⟩]⟩,
    ⟨148, [⟨0,184⟩]⟩, ⟨142, [⟨0,175⟩]⟩,
    ⟨136, [⟨0,166⟩]⟩, ⟨128, [⟨0,155⟩]⟩,
    ⟨120, [⟨0,145⟩]⟩,
    ⟨112, [⟨0,133⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment097_160 : Segment quarter 97 160 192 795 :=
  Segment.checked 160 192 795 [
    ⟨102, [⟨0,120⟩]⟩, ⟨91, [⟨0,106⟩]⟩,
    ⟨77, [⟨0,90⟩]⟩, ⟨61, [⟨0,70⟩]⟩,
    ⟨37, [⟨0,41⟩]⟩, ⟨0, []⟩,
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
theorem segment097_192 : Segment quarter 97 192 224 0 :=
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
theorem segment097_224 : Segment quarter 97 224 256 0 :=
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
theorem segment097_256 : Segment quarter 97 256 288 328 :=
  Segment.checked 256 288 328 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨13, []⟩,
    ⟨22, []⟩, ⟨26, []⟩,
    ⟨26, []⟩, ⟨23, []⟩,
    ⟨17, []⟩, ⟨0, []⟩,
    ⟨0, [⟨38,49⟩]⟩, ⟨0, [⟨34,56⟩]⟩,
    ⟨0, [⟨32,60⟩]⟩, ⟨0, [⟨31,63⟩]⟩,
    ⟨0, [⟨32,65⟩]⟩, ⟨0, [⟨34,66⟩]⟩,
    ⟨0, [⟨38,65⟩]⟩, ⟨0, [⟨45,61⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment097_288 : Segment quarter 97 288 320 0 :=
  Segment.checked 288 320 0 [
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
theorem segment097_320 : Segment quarter 97 320 352 0 :=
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
theorem segment097_352 : Segment quarter 97 352 384 3291 :=
  Segment.checked 352 384 3291 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨55, [⟨0,63⟩]⟩, ⟨75, [⟨0,87⟩]⟩,
    ⟨91, [⟨0,105⟩]⟩, ⟨104, [⟨0,121⟩]⟩,
    ⟨115, [⟨0,134⟩]⟩, ⟨125, [⟨0,147⟩]⟩,
    ⟨135, [⟨0,159⟩]⟩, ⟨143, [⟨0,169⟩]⟩,
    ⟨151, [⟨0,179⟩]⟩, ⟨158, [⟨0,189⟩]⟩,
    ⟨165, [⟨0,198⟩]⟩,
    ⟨171, [⟨0,207⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment097_384 : Segment quarter 97 384 416 16921 :=
  Segment.checked 384 416 16921 [
    ⟨177, [⟨0,215⟩]⟩, ⟨183, [⟨0,224⟩]⟩,
    ⟨188, [⟨0,231⟩]⟩, ⟨193, [⟨0,239⟩]⟩,
    ⟨197, [⟨0,246⟩]⟩, ⟨201, [⟨0,253⟩]⟩,
    ⟨205, [⟨0,260⟩]⟩, ⟨208, [⟨0,267⟩]⟩,
    ⟨212, [⟨0,274⟩]⟩, ⟨215, [⟨0,280⟩]⟩,
    ⟨217, [⟨0,286⟩]⟩, ⟨220, [⟨0,292⟩]⟩,
    ⟨222, [⟨0,298⟩]⟩, ⟨224, [⟨0,304⟩]⟩,
    ⟨225, [⟨0,310⟩]⟩, ⟨227, [⟨0,315⟩]⟩,
    ⟨228, [⟨0,321⟩]⟩, ⟨229, [⟨0,326⟩]⟩,
    ⟨229, [⟨0,331⟩]⟩, ⟨230, [⟨0,336⟩]⟩,
    ⟨230, [⟨0,341⟩]⟩, ⟨229, [⟨0,346⟩]⟩,
    ⟨229, [⟨0,351⟩]⟩, ⟨228, [⟨0,356⟩]⟩,
    ⟨227, [⟨0,360⟩]⟩, ⟨226, [⟨0,365⟩]⟩,
    ⟨224, [⟨0,369⟩]⟩, ⟨223, [⟨0,373⟩]⟩,
    ⟨221, [⟨0,378⟩]⟩, ⟨219, [⟨0,382⟩]⟩,
    ⟨216, [⟨0,386⟩]⟩,
    ⟨214, [⟨0,390⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment097_416 : Segment quarter 97 416 448 18207 :=
  Segment.checked 416 448 18207 [
    ⟨211, [⟨0,393⟩]⟩, ⟨209, [⟨0,397⟩]⟩,
    ⟨205, [⟨0,401⟩]⟩, ⟨202, [⟨0,404⟩]⟩,
    ⟨199, [⟨0,408⟩]⟩, ⟨195, [⟨0,411⟩]⟩,
    ⟨191, [⟨0,415⟩]⟩, ⟨187, [⟨0,418⟩]⟩,
    ⟨183, [⟨0,421⟩]⟩, ⟨179, [⟨0,424⟩]⟩,
    ⟨174, [⟨0,427⟩]⟩, ⟨169, [⟨0,430⟩]⟩,
    ⟨164, [⟨0,433⟩]⟩, ⟨159, [⟨0,436⟩]⟩,
    ⟨154, [⟨0,438⟩]⟩, ⟨148, [⟨0,441⟩]⟩,
    ⟨142, [⟨0,444⟩]⟩, ⟨136, [⟨0,446⟩]⟩,
    ⟨130, [⟨0,448⟩]⟩, ⟨123, [⟨0,451⟩]⟩,
    ⟨117, [⟨0,453⟩]⟩, ⟨110, [⟨0,455⟩]⟩,
    ⟨102, [⟨0,457⟩]⟩, ⟨94, [⟨0,459⟩]⟩,
    ⟨86, [⟨6,461⟩]⟩, ⟨77, [⟨8,462⟩]⟩,
    ⟨68, [⟨9,464⟩]⟩, ⟨57, [⟨10,466⟩]⟩,
    ⟨44, [⟨10,467⟩]⟩, ⟨27, [⟨10,469⟩]⟩,
    ⟨0, [⟨11,470⟩]⟩,
    ⟨0, [⟨11,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment097_448 : Segment quarter 97 448 480 14340 :=
  Segment.checked 448 480 14340 [
    ⟨0, [⟨11,472⟩]⟩, ⟨0, [⟨12,473⟩]⟩,
    ⟨0, [⟨12,474⟩]⟩, ⟨0, [⟨13,475⟩]⟩,
    ⟨0, [⟨15,476⟩]⟩, ⟨0, [⟨17,477⟩]⟩,
    ⟨0, [⟨18,478⟩]⟩, ⟨0, [⟨21,478⟩]⟩,
    ⟨0, [⟨23,479⟩]⟩, ⟨0, [⟨25,479⟩]⟩,
    ⟨0, [⟨28,480⟩]⟩, ⟨0, [⟨31,480⟩]⟩,
    ⟨0, [⟨34,480⟩]⟩, ⟨0, [⟨37,480⟩]⟩,
    ⟨0, [⟨40,480⟩]⟩, ⟨0, [⟨44,480⟩]⟩,
    ⟨0, [⟨47,480⟩]⟩, ⟨0, [⟨51,480⟩]⟩,
    ⟨0, [⟨54,479⟩]⟩, ⟨0, [⟨58,479⟩]⟩,
    ⟨0, [⟨62,478⟩]⟩, ⟨0, [⟨66,478⟩]⟩,
    ⟨0, [⟨71,477⟩]⟩, ⟨0, [⟨75,476⟩]⟩,
    ⟨0, [⟨80,476⟩]⟩, ⟨0, [⟨84,475⟩]⟩,
    ⟨31, [⟨0,23⟩, ⟨89,474⟩]⟩, ⟨48, [⟨0,44⟩, ⟨95,473⟩]⟩,
    ⟨61, [⟨0,58⟩, ⟨100,472⟩]⟩, ⟨72, [⟨0,68⟩, ⟨106,471⟩]⟩,
    ⟨82, [⟨0,77⟩, ⟨111,469⟩]⟩,
    ⟨92, [⟨0,85⟩, ⟨117,468⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment097_480 : Segment quarter 97 480 512 20068 :=
  Segment.checked 480 512 20068 [
    ⟨101, [⟨0,92⟩, ⟨122,467⟩]⟩, ⟨109, [⟨0,98⟩, ⟨127,465⟩]⟩,
    ⟨117, [⟨0,104⟩, ⟨132,464⟩]⟩, ⟨125, [⟨0,110⟩, ⟨137,462⟩]⟩,
    ⟨133, [⟨0,116⟩, ⟨141,460⟩]⟩, ⟨140, [⟨0,122⟩, ⟨144,459⟩]⟩,
    ⟨147, [⟨0,128⟩, ⟨147,457⟩]⟩, ⟨154, [⟨0,135⟩, ⟨147,192⟩, ⟨192,455⟩]⟩,
    ⟨161, [⟨0,144⟩, ⟨144,150⟩, ⟨150,168⟩, ⟨168,453⟩]⟩, ⟨167, [⟨0,144⟩, ⟨144,156⟩, ⟨156,451⟩]⟩,
    ⟨174, [⟨0,144⟩, ⟨144,168⟩, ⟨168,449⟩]⟩, ⟨180, [⟨0,144⟩, ⟨144,168⟩, ⟨168,447⟩]⟩,
    ⟨186, [⟨0,144⟩, ⟨144,168⟩, ⟨168,384⟩, ⟨384,445⟩]⟩, ⟨192, [⟨0,168⟩, ⟨168,192⟩, ⟨192,442⟩]⟩,
    ⟨198, [⟨0,144⟩, ⟨144,192⟩, ⟨192,440⟩]⟩, ⟨204, [⟨0,144⟩, ⟨144,192⟩, ⟨192,438⟩]⟩,
    ⟨209, [⟨0,144⟩, ⟨144,192⟩, ⟨192,435⟩]⟩, ⟨214, [⟨0,96⟩, ⟨96,192⟩, ⟨192,433⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨224, [⟨0,192⟩, ⟨192,288⟩, ⟨288,428⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,288⟩, ⟨288,425⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,288⟩, ⟨288,422⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,240⟩, ⟨240,419⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,240⟩, ⟨240,416⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,240⟩, ⟨240,414⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,240⟩, ⟨240,411⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,240⟩, ⟨240,408⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,240⟩, ⟨240,404⟩]⟩,
    ⟨262, [⟨0,240⟩, ⟨240,401⟩]⟩, ⟨265, [⟨0,240⟩, ⟨240,398⟩]⟩,
    ⟨268, [⟨0,240⟩, ⟨240,395⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,288⟩, ⟨288,392⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row097 : Segment quarter 97 0 512 148888 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment097_000 segment097_032) (Segment.join segment097_064 segment097_096)) (Segment.join (Segment.join segment097_128 segment097_160) (Segment.join segment097_192 segment097_224))) (Segment.join (Segment.join (Segment.join segment097_256 segment097_288) (Segment.join segment097_320 segment097_352)) (Segment.join (Segment.join segment097_384 segment097_416) (Segment.join segment097_448 segment097_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment098_000 : Segment quarter 98 0 32 19400 :=
  Segment.checked 0 32 19400 [
    ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,386⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,382⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,379⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,375⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,372⟩]⟩, ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,368⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,364⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,357⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,353⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,349⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,341⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,337⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,333⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,328⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,324⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,320⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,315⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,310⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,305⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,300⟩]⟩,
    ⟨286, [⟨0,294⟩]⟩, ⟨284, [⟨0,288⟩]⟩,
    ⟨282, [⟨0,282⟩]⟩, ⟨279, [⟨0,276⟩]⟩,
    ⟨277, [⟨0,271⟩]⟩, ⟨274, [⟨0,267⟩]⟩,
    ⟨272, [⟨0,262⟩]⟩, ⟨269, [⟨0,258⟩]⟩,
    ⟨265, [⟨0,254⟩]⟩,
    ⟨262, [⟨0,250⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment098_032 : Segment quarter 98 32 64 15688 :=
  Segment.checked 32 64 15688 [
    ⟨258, [⟨0,246⟩, ⟨287,309⟩]⟩, ⟨255, [⟨0,243⟩, ⟨278,318⟩]⟩,
    ⟨251, [⟨0,239⟩, ⟨272,324⟩]⟩, ⟨246, [⟨0,235⟩, ⟨266,330⟩]⟩,
    ⟨242, [⟨0,231⟩, ⟨261,335⟩]⟩, ⟨238, [⟨0,226⟩, ⟨256,339⟩]⟩,
    ⟨233, [⟨0,222⟩, ⟨251,344⟩]⟩, ⟨228, [⟨0,218⟩, ⟨247,348⟩]⟩,
    ⟨223, [⟨0,213⟩, ⟨242,352⟩]⟩, ⟨218, [⟨0,209⟩, ⟨237,356⟩]⟩,
    ⟨212, [⟨0,204⟩, ⟨232,359⟩]⟩, ⟨206, [⟨0,200⟩, ⟨227,363⟩]⟩,
    ⟨200, [⟨0,195⟩, ⟨222,366⟩]⟩, ⟨194, [⟨0,190⟩, ⟨218,369⟩]⟩,
    ⟨188, [⟨0,185⟩, ⟨213,372⟩]⟩, ⟨181, [⟨0,180⟩, ⟨208,375⟩]⟩,
    ⟨175, [⟨0,174⟩, ⟨203,378⟩]⟩, ⟨167, [⟨0,168⟩, ⟨198,381⟩]⟩,
    ⟨160, [⟨0,162⟩, ⟨193,384⟩]⟩, ⟨152, [⟨0,156⟩, ⟨188,387⟩]⟩,
    ⟨145, [⟨0,149⟩, ⟨183,389⟩]⟩, ⟨136, [⟨0,142⟩, ⟨178,392⟩]⟩,
    ⟨127, [⟨0,134⟩, ⟨173,394⟩]⟩, ⟨118, [⟨0,125⟩, ⟨168,397⟩]⟩,
    ⟨108, [⟨0,116⟩, ⟨163,399⟩]⟩, ⟨98, [⟨0,105⟩, ⟨158,401⟩]⟩,
    ⟨86, [⟨0,93⟩, ⟨154,403⟩]⟩, ⟨73, [⟨0,80⟩, ⟨149,405⟩]⟩,
    ⟨58, [⟨0,63⟩, ⟨145,407⟩]⟩, ⟨38, [⟨0,40⟩, ⟨140,409⟩]⟩,
    ⟨0, [⟨136,411⟩]⟩,
    ⟨0, [⟨131,412⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment098_064 : Segment quarter 98 64 96 11417 :=
  Segment.checked 64 96 11417 [
    ⟨0, [⟨127,414⟩]⟩, ⟨0, [⟨123,415⟩]⟩,
    ⟨0, [⟨118,417⟩]⟩, ⟨0, [⟨114,418⟩]⟩,
    ⟨0, [⟨110,419⟩]⟩, ⟨0, [⟨106,421⟩]⟩,
    ⟨0, [⟨102,422⟩]⟩, ⟨0, [⟨98,423⟩]⟩,
    ⟨0, [⟨94,424⟩]⟩, ⟨0, [⟨90,425⟩]⟩,
    ⟨0, [⟨86,425⟩]⟩, ⟨0, [⟨82,426⟩]⟩,
    ⟨0, [⟨78,427⟩]⟩, ⟨0, [⟨74,427⟩]⟩,
    ⟨0, [⟨71,428⟩]⟩, ⟨0, [⟨67,428⟩]⟩,
    ⟨0, [⟨63,428⟩]⟩, ⟨0, [⟨60,429⟩]⟩,
    ⟨0, [⟨56,429⟩]⟩, ⟨0, [⟨53,429⟩]⟩,
    ⟨0, [⟨50,429⟩]⟩, ⟨0, [⟨46,429⟩]⟩,
    ⟨0, [⟨43,428⟩]⟩, ⟨0, [⟨40,428⟩]⟩,
    ⟨0, [⟨37,428⟩]⟩, ⟨0, [⟨34,427⟩]⟩,
    ⟨0, [⟨31,426⟩]⟩, ⟨0, [⟨29,426⟩]⟩,
    ⟨0, [⟨26,425⟩]⟩, ⟨0, [⟨24,424⟩]⟩,
    ⟨0, [⟨21,423⟩]⟩,
    ⟨0, [⟨19,422⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment098_096 : Segment quarter 98 96 128 14992 :=
  Segment.checked 96 128 14992 [
    ⟨0, [⟨17,421⟩]⟩, ⟨0, [⟨15,420⟩]⟩,
    ⟨0, [⟨13,418⟩]⟩, ⟨0, [⟨12,417⟩]⟩,
    ⟨0, [⟨10,416⟩]⟩, ⟨0, [⟨9,414⟩]⟩,
    ⟨0, [⟨9,412⟩]⟩, ⟨0, [⟨8,411⟩]⟩,
    ⟨0, [⟨8,409⟩]⟩, ⟨0, [⟨8,407⟩]⟩,
    ⟨31, [⟨8,405⟩]⟩, ⟨50, [⟨8,403⟩]⟩,
    ⟨64, [⟨8,400⟩]⟩, ⟨75, [⟨7,398⟩]⟩,
    ⟨85, [⟨6,396⟩]⟩, ⟨94, [⟨4,393⟩]⟩,
    ⟨103, [⟨0,391⟩]⟩, ⟨110, [⟨0,388⟩]⟩,
    ⟨117, [⟨0,385⟩]⟩, ⟨124, [⟨0,382⟩]⟩,
    ⟨130, [⟨0,379⟩]⟩, ⟨136, [⟨0,376⟩]⟩,
    ⟨141, [⟨0,373⟩]⟩, ⟨146, [⟨0,370⟩]⟩,
    ⟨151, [⟨0,367⟩]⟩, ⟨155, [⟨0,363⟩]⟩,
    ⟨160, [⟨0,360⟩]⟩, ⟨164, [⟨0,356⟩]⟩,
    ⟨167, [⟨0,352⟩]⟩, ⟨171, [⟨0,349⟩]⟩,
    ⟨174, [⟨0,345⟩]⟩,
    ⟨177, [⟨0,341⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment098_128 : Segment quarter 98 128 160 13470 :=
  Segment.checked 128 160 13470 [
    ⟨179, [⟨0,337⟩]⟩, ⟨182, [⟨0,332⟩]⟩,
    ⟨184, [⟨0,328⟩]⟩, ⟨186, [⟨0,324⟩]⟩,
    ⟨187, [⟨0,319⟩]⟩, ⟨189, [⟨0,314⟩]⟩,
    ⟨190, [⟨0,310⟩]⟩, ⟨191, [⟨0,305⟩]⟩,
    ⟨191, [⟨0,300⟩]⟩, ⟨192, [⟨0,295⟩]⟩,
    ⟨192, [⟨0,289⟩]⟩, ⟨191, [⟨0,284⟩]⟩,
    ⟨191, [⟨0,278⟩]⟩, ⟨190, [⟨0,273⟩]⟩,
    ⟨188, [⟨0,267⟩]⟩, ⟨187, [⟨0,261⟩]⟩,
    ⟨185, [⟨0,255⟩]⟩, ⟨182, [⟨0,248⟩]⟩,
    ⟨180, [⟨0,242⟩]⟩, ⟨177, [⟨0,235⟩]⟩,
    ⟨174, [⟨0,228⟩]⟩, ⟨170, [⟨0,221⟩]⟩,
    ⟨166, [⟨0,214⟩]⟩, ⟨162, [⟨0,206⟩]⟩,
    ⟨157, [⟨0,198⟩]⟩, ⟨152, [⟨0,189⟩]⟩,
    ⟨146, [⟨0,181⟩]⟩, ⟨140, [⟨0,171⟩]⟩,
    ⟨133, [⟨0,162⟩]⟩, ⟨126, [⟨0,151⟩]⟩,
    ⟨117, [⟨0,140⟩]⟩,
    ⟨108, [⟨0,128⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment098_160 : Segment quarter 98 160 192 707 :=
  Segment.checked 160 192 707 [
    ⟨98, [⟨0,115⟩]⟩, ⟨86, [⟨0,100⟩]⟩,
    ⟨71, [⟨0,82⟩]⟩, ⟨53, [⟨0,60⟩]⟩,
    ⟨21, [⟨0,21⟩]⟩, ⟨0, []⟩,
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
theorem segment098_192 : Segment quarter 98 192 224 0 :=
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
theorem segment098_224 : Segment quarter 98 224 256 0 :=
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
theorem segment098_256 : Segment quarter 98 256 288 264 :=
  Segment.checked 256 288 264 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨17, []⟩,
    ⟨23, []⟩, ⟨26, []⟩,
    ⟨24, []⟩, ⟨19, []⟩,
    ⟨9, []⟩, ⟨0, []⟩,
    ⟨0, [⟨38,49⟩]⟩, ⟨0, [⟨34,55⟩]⟩,
    ⟨0, [⟨33,59⟩]⟩, ⟨0, [⟨33,61⟩]⟩,
    ⟨0, [⟨35,62⟩]⟩, ⟨0, [⟨39,61⟩]⟩,
    ⟨0, [⟨46,57⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment098_288 : Segment quarter 98 288 320 0 :=
  Segment.checked 288 320 0 [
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
theorem segment098_320 : Segment quarter 98 320 352 0 :=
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
theorem segment098_352 : Segment quarter 98 352 384 3442 :=
  Segment.checked 352 384 3442 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨39, [⟨0,44⟩]⟩,
    ⟨64, [⟨0,73⟩]⟩, ⟨82, [⟨0,94⟩]⟩,
    ⟨96, [⟨0,111⟩]⟩, ⟨108, [⟨0,126⟩]⟩,
    ⟨119, [⟨0,140⟩]⟩, ⟨129, [⟨0,152⟩]⟩,
    ⟨138, [⟨0,163⟩]⟩, ⟨146, [⟨0,173⟩]⟩,
    ⟨154, [⟨0,183⟩]⟩, ⟨161, [⟨0,193⟩]⟩,
    ⟨168, [⟨0,202⟩]⟩,
    ⟨174, [⟨0,210⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment098_384 : Segment quarter 98 384 416 16981 :=
  Segment.checked 384 416 16981 [
    ⟨179, [⟨0,219⟩]⟩, ⟨185, [⟨0,227⟩]⟩,
    ⟨190, [⟨0,234⟩]⟩, ⟨194, [⟨0,242⟩]⟩,
    ⟨198, [⟨0,249⟩]⟩, ⟨202, [⟨0,256⟩]⟩,
    ⟨206, [⟨0,263⟩]⟩, ⟨209, [⟨0,269⟩]⟩,
    ⟨213, [⟨0,276⟩]⟩, ⟨215, [⟨0,282⟩]⟩,
    ⟨218, [⟨0,288⟩]⟩, ⟨220, [⟨0,294⟩]⟩,
    ⟨222, [⟨0,300⟩]⟩, ⟨224, [⟨0,306⟩]⟩,
    ⟨225, [⟨0,312⟩]⟩, ⟨227, [⟨0,317⟩]⟩,
    ⟨228, [⟨0,323⟩]⟩, ⟨228, [⟨0,328⟩]⟩,
    ⟨229, [⟨0,333⟩]⟩, ⟨229, [⟨0,338⟩]⟩,
    ⟨229, [⟨0,343⟩]⟩, ⟨228, [⟨0,348⟩]⟩,
    ⟨228, [⟨0,353⟩]⟩, ⟨227, [⟨0,357⟩]⟩,
    ⟨226, [⟨0,362⟩]⟩, ⟨224, [⟨0,366⟩]⟩,
    ⟨223, [⟨0,371⟩]⟩, ⟨221, [⟨0,375⟩]⟩,
    ⟨219, [⟨0,379⟩]⟩, ⟨217, [⟨0,383⟩]⟩,
    ⟨215, [⟨0,387⟩]⟩,
    ⟨212, [⟨0,391⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment098_416 : Segment quarter 98 416 448 18077 :=
  Segment.checked 416 448 18077 [
    ⟨209, [⟨0,395⟩]⟩, ⟨206, [⟨0,398⟩]⟩,
    ⟨203, [⟨0,402⟩]⟩, ⟨200, [⟨0,406⟩]⟩,
    ⟨196, [⟨0,409⟩]⟩, ⟨193, [⟨0,412⟩]⟩,
    ⟨189, [⟨0,416⟩]⟩, ⟨185, [⟨0,419⟩]⟩,
    ⟨180, [⟨0,422⟩]⟩, ⟨176, [⟨0,425⟩]⟩,
    ⟨171, [⟨0,428⟩]⟩, ⟨166, [⟨0,431⟩]⟩,
    ⟨161, [⟨0,434⟩]⟩, ⟨156, [⟨0,436⟩]⟩,
    ⟨150, [⟨0,439⟩]⟩, ⟨144, [⟨0,442⟩]⟩,
    ⟨139, [⟨0,444⟩]⟩, ⟨132, [⟨0,447⟩]⟩,
    ⟨126, [⟨0,449⟩]⟩, ⟨119, [⟨0,451⟩]⟩,
    ⟨112, [⟨0,453⟩]⟩, ⟨105, [⟨0,455⟩]⟩,
    ⟨97, [⟨0,457⟩]⟩, ⟨89, [⟨4,459⟩]⟩,
    ⟨80, [⟨7,461⟩]⟩, ⟨71, [⟨9,463⟩]⟩,
    ⟨61, [⟨10,464⟩]⟩, ⟨49, [⟨10,466⟩]⟩,
    ⟨34, [⟨10,467⟩]⟩, ⟨0, [⟨10,469⟩]⟩,
    ⟨0, [⟨11,470⟩]⟩,
    ⟨0, [⟨11,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment098_448 : Segment quarter 98 448 480 14331 :=
  Segment.checked 448 480 14331 [
    ⟨0, [⟨11,472⟩]⟩, ⟨0, [⟨12,473⟩]⟩,
    ⟨0, [⟨13,474⟩]⟩, ⟨0, [⟨14,475⟩]⟩,
    ⟨0, [⟨16,476⟩]⟩, ⟨0, [⟨18,477⟩]⟩,
    ⟨0, [⟨20,477⟩]⟩, ⟨0, [⟨22,478⟩]⟩,
    ⟨0, [⟨24,478⟩]⟩, ⟨0, [⟨27,479⟩]⟩,
    ⟨0, [⟨30,479⟩]⟩, ⟨0, [⟨33,479⟩]⟩,
    ⟨0, [⟨36,480⟩]⟩, ⟨0, [⟨39,480⟩]⟩,
    ⟨0, [⟨42,480⟩]⟩, ⟨0, [⟨46,479⟩]⟩,
    ⟨0, [⟨49,479⟩]⟩, ⟨0, [⟨53,479⟩]⟩,
    ⟨0, [⟨57,478⟩]⟩, ⟨0, [⟨61,478⟩]⟩,
    ⟨0, [⟨65,477⟩]⟩, ⟨0, [⟨69,477⟩]⟩,
    ⟨0, [⟨73,476⟩]⟩, ⟨0, [⟨78,475⟩]⟩,
    ⟨0, [⟨82,475⟩]⟩, ⟨14, [⟨87,474⟩]⟩,
    ⟨38, [⟨0,34⟩, ⟨92,473⟩]⟩, ⟨53, [⟨0,51⟩, ⟨97,472⟩]⟩,
    ⟨66, [⟨0,63⟩, ⟨103,471⟩]⟩, ⟨76, [⟨0,73⟩, ⟨109,469⟩]⟩,
    ⟨86, [⟨0,81⟩, ⟨114,468⟩]⟩,
    ⟨96, [⟨0,88⟩, ⟨120,467⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment098_480 : Segment quarter 98 480 512 20091 :=
  Segment.checked 480 512 20091 [
    ⟨104, [⟨0,95⟩, ⟨125,465⟩]⟩, ⟨113, [⟨0,101⟩, ⟨130,464⟩]⟩,
    ⟨121, [⟨0,107⟩, ⟨135,462⟩]⟩, ⟨129, [⟨0,113⟩, ⟨139,461⟩]⟩,
    ⟨136, [⟨0,119⟩, ⟨143,459⟩]⟩, ⟨143, [⟨0,125⟩, ⟨147,457⟩]⟩,
    ⟨150, [⟨0,131⟩, ⟨149,455⟩]⟩, ⟨157, [⟨0,138⟩, ⟨149,168⟩, ⟨168,453⟩]⟩,
    ⟨164, [⟨0,144⟩, ⟨144,150⟩, ⟨150,168⟩, ⟨168,451⟩]⟩, ⟨170, [⟨0,144⟩, ⟨144,156⟩, ⟨156,192⟩, ⟨192,449⟩]⟩,
    ⟨177, [⟨0,144⟩, ⟨144,168⟩, ⟨168,447⟩]⟩, ⟨183, [⟨0,144⟩, ⟨144,168⟩, ⟨168,445⟩]⟩,
    ⟨189, [⟨0,144⟩, ⟨144,168⟩, ⟨168,192⟩, ⟨192,443⟩]⟩, ⟨195, [⟨0,168⟩, ⟨168,192⟩, ⟨192,441⟩]⟩,
    ⟨201, [⟨0,144⟩, ⟨144,192⟩, ⟨192,438⟩]⟩, ⟨206, [⟨0,144⟩, ⟨144,192⟩, ⟨192,436⟩]⟩,
    ⟨212, [⟨0,144⟩, ⟨144,192⟩, ⟨192,433⟩]⟩, ⟨217, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨222, [⟨0,192⟩, ⟨192,420⟩, ⟨420,428⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,288⟩, ⟨288,426⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,288⟩, ⟨288,423⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,240⟩, ⟨240,420⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,240⟩, ⟨240,417⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,240⟩, ⟨240,414⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,240⟩, ⟨240,411⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,240⟩, ⟨240,408⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,405⟩]⟩, ⟨260, [⟨0,240⟩, ⟨240,402⟩]⟩,
    ⟨263, [⟨0,240⟩, ⟨240,399⟩]⟩, ⟨267, [⟨0,240⟩, ⟨240,396⟩]⟩,
    ⟨270, [⟨0,240⟩, ⟨240,392⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,288⟩, ⟨288,389⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row098 : Segment quarter 98 0 512 148860 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment098_000 segment098_032) (Segment.join segment098_064 segment098_096)) (Segment.join (Segment.join segment098_128 segment098_160) (Segment.join segment098_192 segment098_224))) (Segment.join (Segment.join (Segment.join segment098_256 segment098_288) (Segment.join segment098_320 segment098_352)) (Segment.join (Segment.join segment098_384 segment098_416) (Segment.join segment098_448 segment098_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment099_000 : Segment quarter 99 0 32 19314 :=
  Segment.checked 0 32 19314 [
    ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,383⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,380⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,376⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,373⟩]⟩,
    ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,369⟩]⟩, ⟨287, [⟨0,192⟩, ⟨192,288⟩, ⟨288,365⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,362⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,358⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,354⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,350⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,346⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,342⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,338⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,334⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,330⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,325⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,321⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,316⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,312⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,306⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,301⟩]⟩, ⟨287, [⟨0,294⟩, ⟨294,295⟩]⟩,
    ⟨285, [⟨0,289⟩]⟩, ⟨283, [⟨0,283⟩]⟩,
    ⟨281, [⟨0,277⟩]⟩, ⟨278, [⟨0,272⟩]⟩,
    ⟨276, [⟨0,268⟩]⟩, ⟨273, [⟨0,263⟩]⟩,
    ⟨270, [⟨0,259⟩]⟩, ⟨267, [⟨0,255⟩]⟩,
    ⟨264, [⟨0,251⟩]⟩,
    ⟨260, [⟨0,248⟩, ⟨288,309⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment099_032 : Segment quarter 99 32 64 15684 :=
  Segment.checked 32 64 15684 [
    ⟨257, [⟨0,244⟩, ⟨280,318⟩]⟩, ⟨253, [⟨0,240⟩, ⟨273,324⟩]⟩,
    ⟨249, [⟨0,236⟩, ⟨268,330⟩]⟩, ⟨245, [⟨0,232⟩, ⟨263,335⟩]⟩,
    ⟨240, [⟨0,228⟩, ⟨258,339⟩]⟩, ⟨236, [⟨0,224⟩, ⟨253,344⟩]⟩,
    ⟨231, [⟨0,220⟩, ⟨248,348⟩]⟩, ⟨226, [⟨0,215⟩, ⟨243,352⟩]⟩,
    ⟨221, [⟨0,211⟩, ⟨239,356⟩]⟩, ⟨215, [⟨0,206⟩, ⟨234,359⟩]⟩,
    ⟨210, [⟨0,202⟩, ⟨229,363⟩]⟩, ⟨204, [⟨0,197⟩, ⟨224,366⟩]⟩,
    ⟨198, [⟨0,192⟩, ⟨219,369⟩]⟩, ⟨192, [⟨0,187⟩, ⟨215,372⟩]⟩,
    ⟨185, [⟨0,182⟩, ⟨210,376⟩]⟩, ⟨178, [⟨0,177⟩, ⟨205,378⟩]⟩,
    ⟨171, [⟨0,171⟩, ⟨200,381⟩]⟩, ⟨164, [⟨0,165⟩, ⟨195,384⟩]⟩,
    ⟨157, [⟨0,159⟩, ⟨190,387⟩]⟩, ⟨149, [⟨0,153⟩, ⟨185,389⟩]⟩,
    ⟨141, [⟨0,146⟩, ⟨180,392⟩]⟩, ⟨132, [⟨0,138⟩, ⟨175,394⟩]⟩,
    ⟨124, [⟨0,130⟩, ⟨170,397⟩]⟩, ⟨114, [⟨0,121⟩, ⟨165,399⟩]⟩,
    ⟨104, [⟨0,111⟩, ⟨160,401⟩]⟩, ⟨93, [⟨0,100⟩, ⟨155,403⟩]⟩,
    ⟨81, [⟨0,88⟩, ⟨151,405⟩]⟩, ⟨67, [⟨0,73⟩, ⟨146,407⟩]⟩,
    ⟨51, [⟨0,55⟩, ⟨142,409⟩]⟩, ⟨26, [⟨0,25⟩, ⟨137,411⟩]⟩,
    ⟨0, [⟨133,413⟩]⟩,
    ⟨0, [⟨128,414⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment099_064 : Segment quarter 99 64 96 11528 :=
  Segment.checked 64 96 11528 [
    ⟨0, [⟨124,416⟩]⟩, ⟨0, [⟨120,417⟩]⟩,
    ⟨0, [⟨116,419⟩]⟩, ⟨0, [⟨111,420⟩]⟩,
    ⟨0, [⟨107,421⟩]⟩, ⟨0, [⟨103,422⟩]⟩,
    ⟨0, [⟨99,423⟩]⟩, ⟨0, [⟨95,424⟩]⟩,
    ⟨0, [⟨91,425⟩]⟩, ⟨0, [⟨87,426⟩]⟩,
    ⟨0, [⟨83,427⟩]⟩, ⟨0, [⟨79,428⟩]⟩,
    ⟨0, [⟨76,428⟩]⟩, ⟨0, [⟨72,429⟩]⟩,
    ⟨0, [⟨68,429⟩]⟩, ⟨0, [⟨65,429⟩]⟩,
    ⟨0, [⟨61,430⟩]⟩, ⟨0, [⟨58,430⟩]⟩,
    ⟨0, [⟨54,430⟩]⟩, ⟨0, [⟨51,430⟩]⟩,
    ⟨0, [⟨48,430⟩]⟩, ⟨0, [⟨44,430⟩]⟩,
    ⟨0, [⟨41,429⟩]⟩, ⟨0, [⟨38,429⟩]⟩,
    ⟨0, [⟨35,428⟩]⟩, ⟨0, [⟨32,428⟩]⟩,
    ⟨0, [⟨30,427⟩]⟩, ⟨0, [⟨27,426⟩]⟩,
    ⟨0, [⟨24,425⟩]⟩, ⟨0, [⟨22,425⟩]⟩,
    ⟨0, [⟨20,424⟩]⟩,
    ⟨0, [⟨17,422⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment099_096 : Segment quarter 99 96 128 15117 :=
  Segment.checked 96 128 15117 [
    ⟨0, [⟨16,421⟩]⟩, ⟨0, [⟨14,420⟩]⟩,
    ⟨0, [⟨12,419⟩]⟩, ⟨0, [⟨11,417⟩]⟩,
    ⟨0, [⟨10,416⟩]⟩, ⟨0, [⟨9,414⟩]⟩,
    ⟨0, [⟨8,412⟩]⟩, ⟨0, [⟨8,411⟩]⟩,
    ⟨0, [⟨8,409⟩]⟩, ⟨21, [⟨8,407⟩]⟩,
    ⟨45, [⟨8,405⟩]⟩, ⟨60, [⟨8,402⟩]⟩,
    ⟨72, [⟨7,400⟩]⟩, ⟨82, [⟨6,398⟩]⟩,
    ⟨91, [⟨5,395⟩]⟩, ⟨100, [⟨0,393⟩]⟩,
    ⟨108, [⟨0,390⟩]⟩, ⟨115, [⟨0,388⟩]⟩,
    ⟨122, [⟨0,385⟩]⟩, ⟨128, [⟨0,382⟩]⟩,
    ⟨134, [⟨0,379⟩]⟩, ⟨139, [⟨0,376⟩]⟩,
    ⟨145, [⟨0,373⟩]⟩, ⟨149, [⟨0,369⟩]⟩,
    ⟨154, [⟨0,366⟩]⟩, ⟨158, [⟨0,362⟩]⟩,
    ⟨162, [⟨0,359⟩]⟩, ⟨166, [⟨0,355⟩]⟩,
    ⟨170, [⟨0,351⟩]⟩, ⟨173, [⟨0,348⟩]⟩,
    ⟨176, [⟨0,344⟩]⟩,
    ⟨179, [⟨0,340⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment099_128 : Segment quarter 99 128 160 13378 :=
  Segment.checked 128 160 13378 [
    ⟨181, [⟨0,335⟩]⟩, ⟨184, [⟨0,331⟩]⟩,
    ⟨186, [⟨0,327⟩]⟩, ⟨187, [⟨0,322⟩]⟩,
    ⟨189, [⟨0,318⟩]⟩, ⟨190, [⟨0,313⟩]⟩,
    ⟨191, [⟨0,308⟩]⟩, ⟨192, [⟨0,303⟩]⟩,
    ⟨192, [⟨0,298⟩]⟩, ⟨192, [⟨0,293⟩]⟩,
    ⟨192, [⟨0,288⟩]⟩, ⟨192, [⟨0,282⟩]⟩,
    ⟨191, [⟨0,277⟩]⟩, ⟨190, [⟨0,271⟩]⟩,
    ⟨188, [⟨0,265⟩]⟩, ⟨186, [⟨0,259⟩]⟩,
    ⟨184, [⟨0,253⟩]⟩, ⟨182, [⟨0,246⟩]⟩,
    ⟨179, [⟨0,240⟩]⟩, ⟨176, [⟨0,233⟩]⟩,
    ⟨173, [⟨0,226⟩]⟩, ⟨169, [⟨0,218⟩]⟩,
    ⟨165, [⟨0,211⟩]⟩, ⟨160, [⟨0,203⟩]⟩,
    ⟨155, [⟨0,195⟩]⟩, ⟨150, [⟨0,186⟩]⟩,
    ⟨144, [⟨0,177⟩]⟩, ⟨137, [⟨0,168⟩]⟩,
    ⟨130, [⟨0,158⟩]⟩, ⟨123, [⟨0,147⟩]⟩,
    ⟨114, [⟨0,136⟩]⟩,
    ⟨104, [⟨0,123⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment099_160 : Segment quarter 99 160 192 606 :=
  Segment.checked 160 192 606 [
    ⟨93, [⟨0,109⟩]⟩, ⟨80, [⟨0,94⟩]⟩,
    ⟨65, [⟨0,74⟩]⟩, ⟨43, [⟨0,48⟩]⟩,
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
theorem segment099_192 : Segment quarter 99 192 224 0 :=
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
theorem segment099_224 : Segment quarter 99 224 256 0 :=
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
theorem segment099_256 : Segment quarter 99 256 288 201 :=
  Segment.checked 256 288 201 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨10, []⟩, ⟨20, []⟩,
    ⟨24, []⟩, ⟨24, []⟩,
    ⟨20, []⟩, ⟨13, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨39,48⟩]⟩, ⟨0, [⟨35,54⟩]⟩,
    ⟨0, [⟨34,57⟩]⟩, ⟨0, [⟨36,58⟩]⟩,
    ⟨0, [⟨40,57⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment099_288 : Segment quarter 99 288 320 0 :=
  Segment.checked 288 320 0 [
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
theorem segment099_320 : Segment quarter 99 320 352 0 :=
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
theorem segment099_352 : Segment quarter 99 352 384 3572 :=
  Segment.checked 352 384 3572 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨50, [⟨0,57⟩]⟩,
    ⟨72, [⟨0,82⟩]⟩, ⟨88, [⟨0,101⟩]⟩,
    ⟨101, [⟨0,118⟩]⟩, ⟨113, [⟨0,132⟩]⟩,
    ⟨123, [⟨0,144⟩]⟩, ⟨133, [⟨0,156⟩]⟩,
    ⟨141, [⟨0,167⟩]⟩, ⟨149, [⟨0,177⟩]⟩,
    ⟨157, [⟨0,187⟩]⟩, ⟨163, [⟨0,196⟩]⟩,
    ⟨170, [⟨0,205⟩]⟩,
    ⟨176, [⟨0,214⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment099_384 : Segment quarter 99 384 416 17045 :=
  Segment.checked 384 416 17045 [
    ⟨181, [⟨0,222⟩]⟩, ⟨186, [⟨0,230⟩]⟩,
    ⟨191, [⟨0,237⟩]⟩, ⟨196, [⟨0,245⟩]⟩,
    ⟨200, [⟨0,252⟩]⟩, ⟨204, [⟨0,259⟩]⟩,
    ⟨207, [⟨0,265⟩]⟩, ⟨210, [⟨0,272⟩]⟩,
    ⟨213, [⟨0,278⟩]⟩, ⟨216, [⟨0,285⟩]⟩,
    ⟨218, [⟨0,291⟩]⟩, ⟨221, [⟨0,297⟩]⟩,
    ⟨223, [⟨0,303⟩]⟩, ⟨224, [⟨0,308⟩]⟩,
    ⟨226, [⟨0,314⟩]⟩, ⟨227, [⟨0,319⟩]⟩,
    ⟨227, [⟨0,325⟩]⟩, ⟨228, [⟨0,330⟩]⟩,
    ⟨228, [⟨0,335⟩]⟩, ⟨228, [⟨0,340⟩]⟩,
    ⟨228, [⟨0,345⟩]⟩, ⟨227, [⟨0,350⟩]⟩,
    ⟨227, [⟨0,354⟩]⟩, ⟨226, [⟨0,359⟩]⟩,
    ⟨225, [⟨0,363⟩]⟩, ⟨223, [⟨0,368⟩]⟩,
    ⟨221, [⟨0,372⟩]⟩, ⟨220, [⟨0,376⟩]⟩,
    ⟨218, [⟨0,380⟩]⟩, ⟨215, [⟨0,384⟩]⟩,
    ⟨213, [⟨0,388⟩]⟩,
    ⟨210, [⟨0,392⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment099_416 : Segment quarter 99 416 448 17968 :=
  Segment.checked 416 448 17968 [
    ⟨207, [⟨0,396⟩]⟩, ⟨204, [⟨0,400⟩]⟩,
    ⟨201, [⟨0,403⟩]⟩, ⟨198, [⟨0,407⟩]⟩,
    ⟨194, [⟨0,410⟩]⟩, ⟨190, [⟨0,414⟩]⟩,
    ⟨186, [⟨0,417⟩]⟩, ⟨182, [⟨0,420⟩]⟩,
    ⟨177, [⟨0,423⟩]⟩, ⟨173, [⟨0,426⟩]⟩,
    ⟨168, [⟨0,429⟩]⟩, ⟨163, [⟨0,432⟩]⟩,
    ⟨158, [⟨0,435⟩]⟩, ⟨152, [⟨0,437⟩]⟩,
    ⟨147, [⟨0,440⟩]⟩, ⟨141, [⟨0,442⟩]⟩,
    ⟨135, [⟨0,445⟩]⟩, ⟨128, [⟨0,447⟩]⟩,
    ⟨122, [⟨0,449⟩]⟩, ⟨115, [⟨0,451⟩]⟩,
    ⟨108, [⟨0,454⟩]⟩, ⟨100, [⟨0,456⟩]⟩,
    ⟨92, [⟨2,458⟩]⟩, ⟨84, [⟨7,459⟩]⟩,
    ⟨75, [⟨8,461⟩]⟩, ⟨65, [⟨9,463⟩]⟩,
    ⟨53, [⟨10,464⟩]⟩, ⟨39, [⟨10,466⟩]⟩,
    ⟨18, [⟨10,467⟩]⟩, ⟨0, [⟨10,469⟩]⟩,
    ⟨0, [⟨11,470⟩]⟩,
    ⟨0, [⟨11,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment099_448 : Segment quarter 99 448 480 14332 :=
  Segment.checked 448 480 14332 [
    ⟨0, [⟨12,472⟩]⟩, ⟨0, [⟨13,473⟩]⟩,
    ⟨0, [⟨14,474⟩]⟩, ⟨0, [⟨15,475⟩]⟩,
    ⟨0, [⟨17,476⟩]⟩, ⟨0, [⟨19,476⟩]⟩,
    ⟨0, [⟨21,477⟩]⟩, ⟨0, [⟨23,478⟩]⟩,
    ⟨0, [⟨26,478⟩]⟩, ⟨0, [⟨29,478⟩]⟩,
    ⟨0, [⟨32,479⟩]⟩, ⟨0, [⟨35,479⟩]⟩,
    ⟨0, [⟨38,479⟩]⟩, ⟨0, [⟨41,479⟩]⟩,
    ⟨0, [⟨44,479⟩]⟩, ⟨0, [⟨48,479⟩]⟩,
    ⟨0, [⟨51,478⟩]⟩, ⟨0, [⟨55,478⟩]⟩,
    ⟨0, [⟨59,478⟩]⟩, ⟨0, [⟨63,477⟩]⟩,
    ⟨0, [⟨67,477⟩]⟩, ⟨0, [⟨71,476⟩]⟩,
    ⟨0, [⟨76,475⟩]⟩, ⟨0, [⟨80,474⟩]⟩,
    ⟨0, [⟨85,473⟩]⟩, ⟨27, [⟨0,16⟩, ⟨90,473⟩]⟩,
    ⟨45, [⟨0,42⟩, ⟨95,471⟩]⟩, ⟨59, [⟨0,56⟩, ⟨100,470⟩]⟩,
    ⟨70, [⟨0,68⟩, ⟨106,469⟩]⟩, ⟨81, [⟨0,77⟩, ⟨111,468⟩]⟩,
    ⟨90, [⟨0,85⟩, ⟨117,467⟩]⟩,
    ⟨99, [⟨0,92⟩, ⟨122,465⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment099_480 : Segment quarter 99 480 512 20120 :=
  Segment.checked 480 512 20120 [
    ⟨108, [⟨0,98⟩, ⟨128,464⟩]⟩, ⟨116, [⟨0,104⟩, ⟨133,462⟩]⟩,
    ⟨124, [⟨0,110⟩, ⟨137,461⟩]⟩, ⟨132, [⟨0,116⟩, ⟨142,459⟩]⟩,
    ⟨139, [⟨0,122⟩, ⟨145,457⟩]⟩, ⟨147, [⟨0,128⟩, ⟨149,456⟩]⟩,
    ⟨154, [⟨0,134⟩, ⟨150,454⟩]⟩, ⟨160, [⟨0,142⟩, ⟨150,168⟩, ⟨168,452⟩]⟩,
    ⟨167, [⟨0,144⟩, ⟨144,156⟩, ⟨156,192⟩, ⟨192,450⟩]⟩, ⟨173, [⟨0,144⟩, ⟨144,156⟩, ⟨156,168⟩, ⟨168,448⟩]⟩,
    ⟨180, [⟨0,144⟩, ⟨144,168⟩, ⟨168,446⟩]⟩, ⟨186, [⟨0,144⟩, ⟨144,168⟩, ⟨168,192⟩, ⟨192,443⟩]⟩,
    ⟨192, [⟨0,168⟩, ⟨168,192⟩, ⟨192,441⟩]⟩, ⟨198, [⟨0,144⟩, ⟨144,192⟩, ⟨192,439⟩]⟩,
    ⟨203, [⟨0,144⟩, ⟨144,192⟩, ⟨192,436⟩]⟩, ⟨209, [⟨0,144⟩, ⟨144,192⟩, ⟨192,434⟩]⟩,
    ⟨214, [⟨0,96⟩, ⟨96,192⟩, ⟨192,431⟩]⟩, ⟨219, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,288⟩, ⟨288,426⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,288⟩, ⟨288,423⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,240⟩, ⟨240,421⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,240⟩, ⟨240,418⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,240⟩, ⟨240,415⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,240⟩, ⟨240,412⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,240⟩, ⟨240,409⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,240⟩, ⟨240,406⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,240⟩, ⟨240,403⟩]⟩, ⟨262, [⟨0,240⟩, ⟨240,400⟩]⟩,
    ⟨265, [⟨0,240⟩, ⟨240,397⟩]⟩, ⟨268, [⟨0,240⟩, ⟨240,393⟩]⟩,
    ⟨271, [⟨0,240⟩, ⟨240,390⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,288⟩, ⟨288,387⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row099 : Segment quarter 99 0 512 148865 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment099_000 segment099_032) (Segment.join segment099_064 segment099_096)) (Segment.join (Segment.join segment099_128 segment099_160) (Segment.join segment099_192 segment099_224))) (Segment.join (Segment.join (Segment.join segment099_256 segment099_288) (Segment.join segment099_320 segment099_352)) (Segment.join (Segment.join segment099_384 segment099_416) (Segment.join segment099_448 segment099_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment100_000 : Segment quarter 100 0 32 19234 :=
  Segment.checked 0 32 19234 [
    ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,381⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,377⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,374⟩]⟩, ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,370⟩]⟩,
    ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,366⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,359⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,355⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,351⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,347⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,343⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,339⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,335⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,331⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,327⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,322⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,318⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,313⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,308⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,302⟩]⟩,
    ⟨288, [⟨0,295⟩, ⟨295,296⟩]⟩, ⟨286, [⟨0,290⟩]⟩,
    ⟨284, [⟨0,283⟩]⟩, ⟨282, [⟨0,278⟩]⟩,
    ⟨280, [⟨0,273⟩]⟩, ⟨277, [⟨0,268⟩]⟩,
    ⟨275, [⟨0,264⟩]⟩, ⟨272, [⟨0,260⟩]⟩,
    ⟨269, [⟨0,256⟩]⟩, ⟨266, [⟨0,253⟩]⟩,
    ⟨262, [⟨0,249⟩, ⟨290,308⟩]⟩,
    ⟨259, [⟨0,245⟩, ⟨281,317⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment100_032 : Segment quarter 100 32 64 15635 :=
  Segment.checked 32 64 15635 [
    ⟨255, [⟨0,241⟩, ⟨275,324⟩]⟩, ⟨251, [⟨0,237⟩, ⟨269,330⟩]⟩,
    ⟨247, [⟨0,233⟩, ⟨264,335⟩]⟩, ⟨243, [⟨0,229⟩, ⟨259,339⟩]⟩,
    ⟨238, [⟨0,225⟩, ⟨254,344⟩]⟩, ⟨233, [⟨0,221⟩, ⟨250,348⟩]⟩,
    ⟨229, [⟨0,217⟩, ⟨245,352⟩]⟩, ⟨223, [⟨0,213⟩, ⟨240,356⟩]⟩,
    ⟨218, [⟨0,208⟩, ⟨236,359⟩]⟩, ⟨213, [⟨0,204⟩, ⟨231,363⟩]⟩,
    ⟨207, [⟨0,199⟩, ⟨226,366⟩]⟩, ⟨201, [⟨0,194⟩, ⟨221,369⟩]⟩,
    ⟨195, [⟨0,189⟩, ⟨217,373⟩]⟩, ⟨189, [⟨0,184⟩, ⟨212,376⟩]⟩,
    ⟨182, [⟨0,179⟩, ⟨207,379⟩]⟩, ⟨175, [⟨0,174⟩, ⟨202,381⟩]⟩,
    ⟨168, [⟨0,168⟩, ⟨197,384⟩]⟩, ⟨161, [⟨0,162⟩, ⟨192,387⟩]⟩,
    ⟨154, [⟨0,156⟩, ⟨187,390⟩]⟩, ⟨146, [⟨0,149⟩, ⟨182,392⟩]⟩,
    ⟨137, [⟨0,142⟩, ⟨177,395⟩]⟩, ⟨129, [⟨0,134⟩, ⟨172,397⟩]⟩,
    ⟨120, [⟨0,126⟩, ⟨167,399⟩]⟩, ⟨110, [⟨0,117⟩, ⟨162,401⟩]⟩,
    ⟨100, [⟨0,107⟩, ⟨157,404⟩]⟩, ⟨88, [⟨0,95⟩, ⟨153,406⟩]⟩,
    ⟨76, [⟨0,82⟩, ⟨148,408⟩]⟩, ⟨61, [⟨0,66⟩, ⟨143,410⟩]⟩,
    ⟨42, [⟨0,45⟩, ⟨139,411⟩]⟩, ⟨0, [⟨134,413⟩]⟩,
    ⟨0, [⟨130,415⟩]⟩,
    ⟨0, [⟨126,416⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment100_064 : Segment quarter 100 64 96 11641 :=
  Segment.checked 64 96 11641 [
    ⟨0, [⟨121,418⟩]⟩, ⟨0, [⟨117,419⟩]⟩,
    ⟨0, [⟨113,421⟩]⟩, ⟨0, [⟨109,422⟩]⟩,
    ⟨0, [⟨105,423⟩]⟩, ⟨0, [⟨100,424⟩]⟩,
    ⟨0, [⟨96,425⟩]⟩, ⟨0, [⟨92,426⟩]⟩,
    ⟨0, [⟨88,427⟩]⟩, ⟨0, [⟨85,428⟩]⟩,
    ⟨0, [⟨81,428⟩]⟩, ⟨0, [⟨77,429⟩]⟩,
    ⟨0, [⟨73,430⟩]⟩, ⟨0, [⟨69,430⟩]⟩,
    ⟨0, [⟨66,430⟩]⟩, ⟨0, [⟨62,431⟩]⟩,
    ⟨0, [⟨59,431⟩]⟩, ⟨0, [⟨55,431⟩]⟩,
    ⟨0, [⟨52,431⟩]⟩, ⟨0, [⟨49,431⟩]⟩,
    ⟨0, [⟨45,431⟩]⟩, ⟨0, [⟨42,430⟩]⟩,
    ⟨0, [⟨39,430⟩]⟩, ⟨0, [⟨36,430⟩]⟩,
    ⟨0, [⟨33,429⟩]⟩, ⟨0, [⟨31,428⟩]⟩,
    ⟨0, [⟨28,428⟩]⟩, ⟨0, [⟨25,427⟩]⟩,
    ⟨0, [⟨23,426⟩]⟩, ⟨0, [⟨20,425⟩]⟩,
    ⟨0, [⟨18,424⟩]⟩,
    ⟨0, [⟨16,423⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment100_096 : Segment quarter 100 96 128 15222 :=
  Segment.checked 96 128 15222 [
    ⟨0, [⟨14,422⟩]⟩, ⟨0, [⟨13,420⟩]⟩,
    ⟨0, [⟨11,419⟩]⟩, ⟨0, [⟨10,417⟩]⟩,
    ⟨0, [⟨9,416⟩]⟩, ⟨0, [⟨9,414⟩]⟩,
    ⟨0, [⟨8,412⟩]⟩, ⟨0, [⟨8,411⟩]⟩,
    ⟨0, [⟨8,409⟩]⟩, ⟨38, [⟨8,407⟩]⟩,
    ⟨55, [⟨8,404⟩]⟩, ⟨68, [⟨8,402⟩]⟩,
    ⟨79, [⟨7,400⟩]⟩, ⟨88, [⟨5,398⟩]⟩,
    ⟨97, [⟨1,395⟩]⟩, ⟨105, [⟨0,392⟩]⟩,
    ⟨112, [⟨0,390⟩]⟩, ⟨119, [⟨0,387⟩]⟩,
    ⟨126, [⟨0,384⟩]⟩, ⟨132, [⟨0,381⟩]⟩,
    ⟨138, [⟨0,378⟩]⟩, ⟨143, [⟨0,375⟩]⟩,
    ⟨148, [⟨0,372⟩]⟩, ⟨153, [⟨0,368⟩]⟩,
    ⟨157, [⟨0,365⟩]⟩, ⟨161, [⟨0,362⟩]⟩,
    ⟨165, [⟨0,358⟩]⟩, ⟨169, [⟨0,354⟩]⟩,
    ⟨172, [⟨0,350⟩]⟩, ⟨175, [⟨0,347⟩]⟩,
    ⟨178, [⟨0,343⟩]⟩,
    ⟨181, [⟨0,338⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment100_128 : Segment quarter 100 128 160 13280 :=
  Segment.checked 128 160 13280 [
    ⟨183, [⟨0,334⟩]⟩, ⟨185, [⟨0,330⟩]⟩,
    ⟨187, [⟨0,325⟩]⟩, ⟨189, [⟨0,321⟩]⟩,
    ⟨190, [⟨0,316⟩]⟩, ⟨191, [⟨0,311⟩]⟩,
    ⟨192, [⟨0,307⟩]⟩, ⟨193, [⟨0,302⟩]⟩,
    ⟨193, [⟨0,296⟩]⟩, ⟨193, [⟨0,291⟩]⟩,
    ⟨193, [⟨0,286⟩]⟩, ⟨192, [⟨0,280⟩]⟩,
    ⟨191, [⟨0,275⟩]⟩, ⟨190, [⟨0,269⟩]⟩,
    ⟨188, [⟨0,263⟩]⟩, ⟨186, [⟨0,257⟩]⟩,
    ⟨184, [⟨0,250⟩]⟩, ⟨181, [⟨0,244⟩]⟩,
    ⟨178, [⟨0,237⟩]⟩, ⟨175, [⟨0,230⟩]⟩,
    ⟨172, [⟨0,223⟩]⟩, ⟨168, [⟨0,216⟩]⟩,
    ⟨163, [⟨0,208⟩]⟩, ⟨159, [⟨0,200⟩]⟩,
    ⟨153, [⟨0,192⟩]⟩, ⟨148, [⟨0,183⟩]⟩,
    ⟨142, [⟨0,174⟩]⟩, ⟨135, [⟨0,164⟩]⟩,
    ⟨127, [⟨0,154⟩]⟩, ⟨119, [⟨0,143⟩]⟩,
    ⟨110, [⟨0,131⟩]⟩,
    ⟨100, [⟨0,118⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment100_160 : Segment quarter 100 160 192 537 :=
  Segment.checked 160 192 537 [
    ⟨88, [⟨0,103⟩]⟩, ⟨75, [⟨0,86⟩]⟩,
    ⟨57, [⟨0,65⟩]⟩, ⟨30, [⟨0,33⟩]⟩,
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
theorem segment100_192 : Segment quarter 100 192 224 0 :=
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
theorem segment100_224 : Segment quarter 100 224 256 0 :=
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
theorem segment100_256 : Segment quarter 100 256 288 143 :=
  Segment.checked 256 288 143 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨15, []⟩, ⟨21, []⟩,
    ⟨24, []⟩, ⟨21, []⟩,
    ⟨16, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨41,46⟩]⟩, ⟨0, [⟨37,51⟩]⟩,
    ⟨0, [⟨38,54⟩]⟩, ⟨0, [⟨42,53⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment100_288 : Segment quarter 100 288 320 0 :=
  Segment.checked 288 320 0 [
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
theorem segment100_320 : Segment quarter 100 320 352 0 :=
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
theorem segment100_352 : Segment quarter 100 352 384 3759 :=
  Segment.checked 352 384 3759 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,35⟩]⟩, ⟨60, [⟨0,68⟩]⟩,
    ⟨78, [⟨0,90⟩]⟩, ⟨93, [⟨0,108⟩]⟩,
    ⟨106, [⟨0,123⟩]⟩, ⟨117, [⟨0,137⟩]⟩,
    ⟨127, [⟨0,149⟩]⟩, ⟨136, [⟨0,161⟩]⟩,
    ⟨144, [⟨0,171⟩]⟩, ⟨152, [⟨0,181⟩]⟩,
    ⟨159, [⟨0,191⟩]⟩, ⟨166, [⟨0,200⟩]⟩,
    ⟨172, [⟨0,209⟩]⟩,
    ⟨178, [⟨0,217⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment100_384 : Segment quarter 100 384 416 17109 :=
  Segment.checked 384 416 17109 [
    ⟨183, [⟨0,225⟩]⟩, ⟨188, [⟨0,233⟩]⟩,
    ⟨193, [⟨0,240⟩]⟩, ⟨197, [⟨0,247⟩]⟩,
    ⟨201, [⟨0,254⟩]⟩, ⟨205, [⟨0,261⟩]⟩,
    ⟨208, [⟨0,268⟩]⟩, ⟨211, [⟨0,274⟩]⟩,
    ⟨214, [⟨0,281⟩]⟩, ⟨217, [⟨0,287⟩]⟩,
    ⟨219, [⟨0,293⟩]⟩, ⟨221, [⟨0,299⟩]⟩,
    ⟨223, [⟨0,305⟩]⟩, ⟨224, [⟨0,310⟩]⟩,
    ⟨226, [⟨0,316⟩]⟩, ⟨227, [⟨0,321⟩]⟩,
    ⟨227, [⟨0,327⟩]⟩, ⟨228, [⟨0,332⟩]⟩,
    ⟨228, [⟨0,337⟩]⟩, ⟨228, [⟨0,342⟩]⟩,
    ⟨227, [⟨0,347⟩]⟩, ⟨227, [⟨0,351⟩]⟩,
    ⟨226, [⟨0,356⟩]⟩, ⟨225, [⟨0,360⟩]⟩,
    ⟨223, [⟨0,365⟩]⟩, ⟨222, [⟨0,369⟩]⟩,
    ⟨220, [⟨0,374⟩]⟩, ⟨218, [⟨0,378⟩]⟩,
    ⟨216, [⟨0,382⟩]⟩, ⟨214, [⟨0,386⟩]⟩,
    ⟨211, [⟨0,390⟩]⟩,
    ⟨208, [⟨0,394⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment100_416 : Segment quarter 100 416 448 17838 :=
  Segment.checked 416 448 17838 [
    ⟨205, [⟨0,397⟩]⟩, ⟨202, [⟨0,401⟩]⟩,
    ⟨199, [⟨0,404⟩]⟩, ⟨195, [⟨0,408⟩]⟩,
    ⟨191, [⟨0,411⟩]⟩, ⟨187, [⟨0,415⟩]⟩,
    ⟨183, [⟨0,418⟩]⟩, ⟨179, [⟨0,421⟩]⟩,
    ⟨174, [⟨0,424⟩]⟩, ⟨170, [⟨0,427⟩]⟩,
    ⟨165, [⟨0,430⟩]⟩, ⟨160, [⟨0,433⟩]⟩,
    ⟨154, [⟨0,435⟩]⟩, ⟨149, [⟨0,438⟩]⟩,
    ⟨143, [⟨0,440⟩]⟩, ⟨137, [⟨0,443⟩]⟩,
    ⟨131, [⟨0,445⟩]⟩, ⟨124, [⟨0,448⟩]⟩,
    ⟨117, [⟨0,450⟩]⟩, ⟨110, [⟨0,452⟩]⟩,
    ⟨103, [⟨0,454⟩]⟩, ⟨95, [⟨0,456⟩]⟩,
    ⟨87, [⟨6,458⟩]⟩, ⟨78, [⟨8,460⟩]⟩,
    ⟨68, [⟨9,461⟩]⟩, ⟨57, [⟨10,463⟩]⟩,
    ⟨44, [⟨10,465⟩]⟩, ⟨27, [⟨10,466⟩]⟩,
    ⟨0, [⟨10,467⟩]⟩, ⟨0, [⟨11,469⟩]⟩,
    ⟨0, [⟨11,470⟩]⟩,
    ⟨0, [⟨11,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment100_448 : Segment quarter 100 448 480 14320 :=
  Segment.checked 448 480 14320 [
    ⟨0, [⟨12,472⟩]⟩, ⟨0, [⟨13,473⟩]⟩,
    ⟨0, [⟨15,474⟩]⟩, ⟨0, [⟨16,475⟩]⟩,
    ⟨0, [⟨18,475⟩]⟩, ⟨0, [⟨20,476⟩]⟩,
    ⟨0, [⟨23,477⟩]⟩, ⟨0, [⟨25,477⟩]⟩,
    ⟨0, [⟨28,477⟩]⟩, ⟨0, [⟨30,478⟩]⟩,
    ⟨0, [⟨33,478⟩]⟩, ⟨0, [⟨36,478⟩]⟩,
    ⟨0, [⟨40,478⟩]⟩, ⟨0, [⟨43,478⟩]⟩,
    ⟨0, [⟨46,478⟩]⟩, ⟨0, [⟨50,478⟩]⟩,
    ⟨0, [⟨54,478⟩]⟩, ⟨0, [⟨57,477⟩]⟩,
    ⟨0, [⟨61,477⟩]⟩, ⟨0, [⟨65,476⟩]⟩,
    ⟨0, [⟨69,476⟩]⟩, ⟨0, [⟨74,475⟩]⟩,
    ⟨0, [⟨78,474⟩]⟩, ⟨0, [⟨83,473⟩]⟩,
    ⟨0, [⟨87,472⟩]⟩, ⟨35, [⟨0,30⟩, ⟨93,471⟩]⟩,
    ⟨51, [⟨0,49⟩, ⟨98,470⟩]⟩, ⟨64, [⟨0,62⟩, ⟨103,469⟩]⟩,
    ⟨75, [⟨0,72⟩, ⟨109,468⟩]⟩, ⟨85, [⟨0,81⟩, ⟨114,467⟩]⟩,
    ⟨94, [⟨0,88⟩, ⟨120,465⟩]⟩,
    ⟨103, [⟨0,95⟩, ⟨125,464⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment100_480 : Segment quarter 100 480 512 20149 :=
  Segment.checked 480 512 20149 [
    ⟨112, [⟨0,101⟩, ⟨130,462⟩]⟩, ⟨120, [⟨0,107⟩, ⟨135,461⟩]⟩,
    ⟨128, [⟨0,113⟩, ⟨140,459⟩]⟩, ⟨135, [⟨0,119⟩, ⟨144,457⟩]⟩,
    ⟨143, [⟨0,125⟩, ⟨148,456⟩]⟩, ⟨150, [⟨0,131⟩, ⟨151,454⟩]⟩,
    ⟨157, [⟨0,137⟩, ⟨151,452⟩]⟩, ⟨163, [⟨0,146⟩, ⟨150,156⟩, ⟨156,450⟩]⟩,
    ⟨170, [⟨0,144⟩, ⟨144,156⟩, ⟨156,168⟩, ⟨168,448⟩]⟩, ⟨176, [⟨0,144⟩, ⟨144,168⟩, ⟨168,446⟩]⟩,
    ⟨183, [⟨0,144⟩, ⟨144,168⟩, ⟨168,444⟩]⟩, ⟨189, [⟨0,144⟩, ⟨144,168⟩, ⟨168,192⟩, ⟨192,441⟩]⟩,
    ⟨195, [⟨0,168⟩, ⟨168,192⟩, ⟨192,439⟩]⟩, ⟨200, [⟨0,144⟩, ⟨144,192⟩, ⟨192,437⟩]⟩,
    ⟨206, [⟨0,144⟩, ⟨144,192⟩, ⟨192,434⟩]⟩, ⟨211, [⟨0,144⟩, ⟨144,192⟩, ⟨192,432⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,429⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,288⟩, ⟨288,427⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,288⟩, ⟨288,424⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,240⟩, ⟨240,421⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,240⟩, ⟨240,419⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,240⟩, ⟨240,416⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,240⟩, ⟨240,413⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,240⟩, ⟨240,410⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,240⟩, ⟨240,407⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,404⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,240⟩, ⟨240,401⟩]⟩, ⟨263, [⟨0,240⟩, ⟨240,397⟩]⟩,
    ⟨267, [⟨0,240⟩, ⟨240,394⟩]⟩, ⟨270, [⟨0,240⟩, ⟨240,391⟩]⟩,
    ⟨273, [⟨0,240⟩, ⟨240,388⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,288⟩, ⟨288,384⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row100 : Segment quarter 100 0 512 148867 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment100_000 segment100_032) (Segment.join segment100_064 segment100_096)) (Segment.join (Segment.join segment100_128 segment100_160) (Segment.join segment100_192 segment100_224))) (Segment.join (Segment.join (Segment.join segment100_256 segment100_288) (Segment.join segment100_320 segment100_352)) (Segment.join (Segment.join segment100_384 segment100_416) (Segment.join segment100_448 segment100_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment101_000 : Segment quarter 101 0 32 19161 :=
  Segment.checked 0 32 19161 [
    ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,378⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,375⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,371⟩]⟩, ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,367⟩]⟩,
    ⟨287, [⟨0,192⟩, ⟨192,288⟩, ⟨288,364⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,360⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,356⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,352⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,348⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,344⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,340⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,336⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,332⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,328⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,323⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,319⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,314⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,309⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,303⟩]⟩, ⟨288, [⟨0,294⟩, ⟨294,297⟩]⟩,
    ⟨287, [⟨0,291⟩]⟩, ⟨285, [⟨0,284⟩]⟩,
    ⟨283, [⟨0,278⟩]⟩, ⟨281, [⟨0,273⟩]⟩,
    ⟨279, [⟨0,269⟩]⟩, ⟨276, [⟨0,265⟩]⟩,
    ⟨273, [⟨0,261⟩]⟩, ⟨271, [⟨0,257⟩]⟩,
    ⟨267, [⟨0,254⟩]⟩, ⟨264, [⟨0,250⟩, ⟨291,308⟩]⟩,
    ⟨261, [⟨0,246⟩, ⟨282,317⟩]⟩,
    ⟨257, [⟨0,242⟩, ⟨276,324⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment101_032 : Segment quarter 101 32 64 15626 :=
  Segment.checked 32 64 15626 [
    ⟨253, [⟨0,239⟩, ⟨271,330⟩]⟩, ⟨249, [⟨0,235⟩, ⟨265,335⟩]⟩,
    ⟨245, [⟨0,231⟩, ⟨261,339⟩]⟩, ⟨241, [⟨0,227⟩, ⟨256,344⟩]⟩,
    ⟨236, [⟨0,223⟩, ⟨251,348⟩]⟩, ⟨231, [⟨0,219⟩, ⟨247,352⟩]⟩,
    ⟨226, [⟨0,214⟩, ⟨242,355⟩]⟩, ⟨221, [⟨0,210⟩, ⟨237,359⟩]⟩,
    ⟨216, [⟨0,205⟩, ⟨233,363⟩]⟩, ⟨210, [⟨0,201⟩, ⟨228,366⟩]⟩,
    ⟨204, [⟨0,196⟩, ⟨223,369⟩]⟩, ⟨198, [⟨0,192⟩, ⟨219,373⟩]⟩,
    ⟨192, [⟨0,187⟩, ⟨214,376⟩]⟩, ⟨186, [⟨0,182⟩, ⟨209,379⟩]⟩,
    ⟨179, [⟨0,176⟩, ⟨204,382⟩]⟩, ⟨172, [⟨0,171⟩, ⟨199,384⟩]⟩,
    ⟨165, [⟨0,165⟩, ⟨194,387⟩]⟩, ⟨158, [⟨0,159⟩, ⟨189,390⟩]⟩,
    ⟨150, [⟨0,153⟩, ⟨184,392⟩]⟩, ⟨142, [⟨0,146⟩, ⟨179,395⟩]⟩,
    ⟨134, [⟨0,139⟩, ⟨174,397⟩]⟩, ⟨125, [⟨0,131⟩, ⟨169,399⟩]⟩,
    ⟨116, [⟨0,122⟩, ⟨164,402⟩]⟩, ⟨106, [⟨0,113⟩, ⟨159,404⟩]⟩,
    ⟨95, [⟨0,102⟩, ⟨154,406⟩]⟩, ⟨83, [⟨0,90⟩, ⟨150,408⟩]⟩,
    ⟨70, [⟨0,76⟩, ⟨145,410⟩]⟩, ⟨54, [⟨0,59⟩, ⟨140,412⟩]⟩,
    ⟨32, [⟨0,33⟩, ⟨136,413⟩]⟩, ⟨0, [⟨132,415⟩]⟩,
    ⟨0, [⟨127,417⟩]⟩,
    ⟨0, [⟨123,418⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment101_064 : Segment quarter 101 64 96 11744 :=
  Segment.checked 64 96 11744 [
    ⟨0, [⟨119,420⟩]⟩, ⟨0, [⟨114,421⟩]⟩,
    ⟨0, [⟨110,422⟩]⟩, ⟨0, [⟨106,424⟩]⟩,
    ⟨0, [⟨102,425⟩]⟩, ⟨0, [⟨98,426⟩]⟩,
    ⟨0, [⟨94,427⟩]⟩, ⟨0, [⟨90,428⟩]⟩,
    ⟨0, [⟨86,428⟩]⟩, ⟨0, [⟨82,429⟩]⟩,
    ⟨0, [⟨78,430⟩]⟩, ⟨0, [⟨74,430⟩]⟩,
    ⟨0, [⟨71,431⟩]⟩, ⟨0, [⟨67,431⟩]⟩,
    ⟨0, [⟨64,432⟩]⟩, ⟨0, [⟨60,432⟩]⟩,
    ⟨0, [⟨57,432⟩]⟩, ⟨0, [⟨53,432⟩]⟩,
    ⟨0, [⟨50,432⟩]⟩, ⟨0, [⟨47,432⟩]⟩,
    ⟨0, [⟨43,432⟩]⟩, ⟨0, [⟨40,431⟩]⟩,
    ⟨0, [⟨37,431⟩]⟩, ⟨0, [⟨34,430⟩]⟩,
    ⟨0, [⟨31,430⟩]⟩, ⟨0, [⟨29,429⟩]⟩,
    ⟨0, [⟨26,428⟩]⟩, ⟨0, [⟨24,427⟩]⟩,
    ⟨0, [⟨21,427⟩]⟩, ⟨0, [⟨19,426⟩]⟩,
    ⟨0, [⟨17,424⟩]⟩,
    ⟨0, [⟨15,423⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment101_096 : Segment quarter 101 96 128 15349 :=
  Segment.checked 96 128 15349 [
    ⟨0, [⟨13,422⟩]⟩, ⟨0, [⟨12,421⟩]⟩,
    ⟨0, [⟨10,419⟩]⟩, ⟨0, [⟨9,418⟩]⟩,
    ⟨0, [⟨9,416⟩]⟩, ⟨0, [⟨8,414⟩]⟩,
    ⟨0, [⟨8,413⟩]⟩, ⟨0, [⟨8,411⟩]⟩,
    ⟨31, [⟨8,409⟩]⟩, ⟨50, [⟨8,406⟩]⟩,
    ⟨64, [⟨8,404⟩]⟩, ⟨75, [⟨7,402⟩]⟩,
    ⟨85, [⟨6,400⟩]⟩, ⟨94, [⟨4,397⟩]⟩,
    ⟨102, [⟨0,395⟩]⟩, ⟨110, [⟨0,392⟩]⟩,
    ⟨117, [⟨0,389⟩]⟩, ⟨124, [⟨0,386⟩]⟩,
    ⟨130, [⟨0,384⟩]⟩, ⟨136, [⟨0,381⟩]⟩,
    ⟨141, [⟨0,377⟩]⟩, ⟨146, [⟨0,374⟩]⟩,
    ⟨151, [⟨0,371⟩]⟩, ⟨156, [⟨0,368⟩]⟩,
    ⟨160, [⟨0,364⟩]⟩, ⟨164, [⟨0,361⟩]⟩,
    ⟨168, [⟨0,357⟩]⟩, ⟨171, [⟨0,353⟩]⟩,
    ⟨175, [⟨0,349⟩]⟩, ⟨178, [⟨0,345⟩]⟩,
    ⟨180, [⟨0,341⟩]⟩,
    ⟨183, [⟨0,337⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment101_128 : Segment quarter 101 128 160 13179 :=
  Segment.checked 128 160 13179 [
    ⟨185, [⟨0,333⟩]⟩, ⟨187, [⟨0,329⟩]⟩,
    ⟨189, [⟨0,324⟩]⟩, ⟨190, [⟨0,319⟩]⟩,
    ⟨191, [⟨0,315⟩]⟩, ⟨192, [⟨0,310⟩]⟩,
    ⟨193, [⟨0,305⟩]⟩, ⟨194, [⟨0,300⟩]⟩,
    ⟨194, [⟨0,295⟩]⟩, ⟨194, [⟨0,289⟩]⟩,
    ⟨193, [⟨0,284⟩]⟩, ⟨192, [⟨0,278⟩]⟩,
    ⟨191, [⟨0,273⟩]⟩, ⟨190, [⟨0,267⟩]⟩,
    ⟨188, [⟨0,261⟩]⟩, ⟨186, [⟨0,254⟩]⟩,
    ⟨183, [⟨0,248⟩]⟩, ⟨181, [⟨0,241⟩]⟩,
    ⟨177, [⟨0,235⟩]⟩, ⟨174, [⟨0,228⟩]⟩,
    ⟨170, [⟨0,220⟩]⟩, ⟨166, [⟨0,213⟩]⟩,
    ⟨162, [⟨0,205⟩]⟩, ⟨157, [⟨0,197⟩]⟩,
    ⟨151, [⟨0,188⟩]⟩, ⟨146, [⟨0,180⟩]⟩,
    ⟨139, [⟨0,170⟩]⟩, ⟨132, [⟨0,160⟩]⟩,
    ⟨125, [⟨0,150⟩]⟩, ⟨116, [⟨0,138⟩]⟩,
    ⟨107, [⟨0,126⟩]⟩,
    ⟨96, [⟨0,113⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment101_160 : Segment quarter 101 160 192 430 :=
  Segment.checked 160 192 430 [
    ⟨83, [⟨0,97⟩]⟩, ⟨68, [⟨0,79⟩]⟩,
    ⟨48, [⟨0,55⟩]⟩, ⟨0, []⟩,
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
theorem segment101_192 : Segment quarter 101 192 224 0 :=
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
theorem segment101_224 : Segment quarter 101 224 256 0 :=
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
theorem segment101_256 : Segment quarter 101 256 288 97 :=
  Segment.checked 256 288 97 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨5, []⟩,
    ⟨17, []⟩, ⟨22, []⟩,
    ⟨22, []⟩, ⟨18, []⟩,
    ⟨8, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨42,47⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment101_288 : Segment quarter 101 288 320 0 :=
  Segment.checked 288 320 0 [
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
theorem segment101_320 : Segment quarter 101 320 352 0 :=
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
theorem segment101_352 : Segment quarter 101 352 384 3905 :=
  Segment.checked 352 384 3905 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨68, [⟨0,78⟩]⟩,
    ⟨85, [⟨0,98⟩]⟩, ⟨99, [⟨0,114⟩]⟩,
    ⟨110, [⟨0,129⟩]⟩, ⟨121, [⟨0,142⟩]⟩,
    ⟨131, [⟨0,154⟩]⟩, ⟨139, [⟨0,165⟩]⟩,
    ⟨148, [⟨0,175⟩]⟩, ⟨155, [⟨0,185⟩]⟩,
    ⟨162, [⟨0,194⟩]⟩, ⟨168, [⟨0,203⟩]⟩,
    ⟨174, [⟨0,212⟩]⟩,
    ⟨180, [⟨0,220⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment101_384 : Segment quarter 101 384 416 17156 :=
  Segment.checked 384 416 17156 [
    ⟨185, [⟨0,228⟩]⟩, ⟨190, [⟨0,236⟩]⟩,
    ⟨194, [⟨0,243⟩]⟩, ⟨198, [⟨0,250⟩]⟩,
    ⟨202, [⟨0,257⟩]⟩, ⟨206, [⟨0,264⟩]⟩,
    ⟨209, [⟨0,270⟩]⟩, ⟨212, [⟨0,277⟩]⟩,
    ⟨215, [⟨0,283⟩]⟩, ⟨217, [⟨0,289⟩]⟩,
    ⟨219, [⟨0,295⟩]⟩, ⟨221, [⟨0,301⟩]⟩,
    ⟨223, [⟨0,307⟩]⟩, ⟨224, [⟨0,312⟩]⟩,
    ⟨225, [⟨0,318⟩]⟩, ⟨226, [⟨0,323⟩]⟩,
    ⟨227, [⟨0,328⟩]⟩, ⟨227, [⟨0,334⟩]⟩,
    ⟨227, [⟨0,339⟩]⟩, ⟨227, [⟨0,343⟩]⟩,
    ⟨226, [⟨0,348⟩]⟩, ⟨226, [⟨0,353⟩]⟩,
    ⟨225, [⟨0,358⟩]⟩, ⟨223, [⟨0,362⟩]⟩,
    ⟨222, [⟨0,366⟩]⟩, ⟨220, [⟨0,371⟩]⟩,
    ⟨218, [⟨0,375⟩]⟩, ⟨216, [⟨0,379⟩]⟩,
    ⟨214, [⟨0,383⟩]⟩, ⟨212, [⟨0,387⟩]⟩,
    ⟨209, [⟨0,391⟩]⟩,
    ⟨206, [⟨0,395⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment101_416 : Segment quarter 101 416 448 17711 :=
  Segment.checked 416 448 17711 [
    ⟨203, [⟨0,398⟩]⟩, ⟨200, [⟨0,402⟩]⟩,
    ⟨196, [⟨0,406⟩]⟩, ⟨193, [⟨0,409⟩]⟩,
    ⟨189, [⟨0,412⟩]⟩, ⟨185, [⟨0,416⟩]⟩,
    ⟨181, [⟨0,419⟩]⟩, ⟨176, [⟨0,422⟩]⟩,
    ⟨171, [⟨0,425⟩]⟩, ⟨167, [⟨0,428⟩]⟩,
    ⟨161, [⟨0,431⟩]⟩, ⟨156, [⟨0,433⟩]⟩,
    ⟨151, [⟨0,436⟩]⟩, ⟨145, [⟨0,439⟩]⟩,
    ⟨139, [⟨0,441⟩]⟩, ⟨133, [⟨0,444⟩]⟩,
    ⟨127, [⟨0,446⟩]⟩, ⟨120, [⟨0,448⟩]⟩,
    ⟨113, [⟨0,450⟩]⟩, ⟨106, [⟨0,452⟩]⟩,
    ⟨98, [⟨0,454⟩]⟩, ⟨90, [⟨4,456⟩]⟩,
    ⟨81, [⟨7,458⟩]⟩, ⟨72, [⟨9,460⟩]⟩,
    ⟨61, [⟨10,462⟩]⟩, ⟨49, [⟨10,463⟩]⟩,
    ⟨34, [⟨10,465⟩]⟩, ⟨0, [⟨10,466⟩]⟩,
    ⟨0, [⟨10,467⟩]⟩, ⟨0, [⟨11,469⟩]⟩,
    ⟨0, [⟨11,470⟩]⟩,
    ⟨0, [⟨12,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment101_448 : Segment quarter 101 448 480 14317 :=
  Segment.checked 448 480 14317 [
    ⟨0, [⟨13,472⟩]⟩, ⟨0, [⟨14,473⟩]⟩,
    ⟨0, [⟨16,474⟩]⟩, ⟨0, [⟨17,474⟩]⟩,
    ⟨0, [⟨19,475⟩]⟩, ⟨0, [⟨22,476⟩]⟩,
    ⟨0, [⟨24,476⟩]⟩, ⟨0, [⟨27,477⟩]⟩,
    ⟨0, [⟨29,477⟩]⟩, ⟨0, [⟨32,477⟩]⟩,
    ⟨0, [⟨35,477⟩]⟩, ⟨0, [⟨38,478⟩]⟩,
    ⟨0, [⟨42,478⟩]⟩, ⟨0, [⟨45,477⟩]⟩,
    ⟨0, [⟨49,477⟩]⟩, ⟨0, [⟨52,477⟩]⟩,
    ⟨0, [⟨56,477⟩]⟩, ⟨0, [⟨60,476⟩]⟩,
    ⟨0, [⟨64,476⟩]⟩, ⟨0, [⟨68,475⟩]⟩,
    ⟨0, [⟨72,474⟩]⟩, ⟨0, [⟨76,474⟩]⟩,
    ⟨0, [⟨81,473⟩]⟩, ⟨0, [⟨85,472⟩]⟩,
    ⟨21, [⟨0,3⟩, ⟨90,471⟩]⟩, ⟨42, [⟨0,39⟩, ⟨95,470⟩]⟩,
    ⟨57, [⟨0,55⟩, ⟨101,469⟩]⟩, ⟨69, [⟨0,67⟩, ⟨106,468⟩]⟩,
    ⟨79, [⟨0,76⟩, ⟨111,467⟩]⟩, ⟨89, [⟨0,84⟩, ⟨117,465⟩]⟩,
    ⟨98, [⟨0,92⟩, ⟨123,464⟩]⟩,
    ⟨107, [⟨0,98⟩, ⟨128,462⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment101_480 : Segment quarter 101 480 512 20167 :=
  Segment.checked 480 512 20167 [
    ⟨115, [⟨0,104⟩, ⟨133,461⟩]⟩, ⟨123, [⟨0,110⟩, ⟨138,459⟩]⟩,
    ⟨131, [⟨0,116⟩, ⟨142,458⟩]⟩, ⟨139, [⟨0,122⟩, ⟨146,456⟩]⟩,
    ⟨146, [⟨0,128⟩, ⟨150,454⟩]⟩, ⟨153, [⟨0,134⟩, ⟨153,452⟩]⟩,
    ⟨160, [⟨0,141⟩, ⟨153,450⟩]⟩, ⟨167, [⟨0,150⟩, ⟨150,156⟩, ⟨156,192⟩, ⟨192,448⟩]⟩,
    ⟨173, [⟨0,144⟩, ⟨144,156⟩, ⟨156,168⟩, ⟨168,446⟩]⟩, ⟨179, [⟨0,144⟩, ⟨144,168⟩, ⟨168,444⟩]⟩,
    ⟨186, [⟨0,144⟩, ⟨144,168⟩, ⟨168,192⟩, ⟨192,442⟩]⟩, ⟨191, [⟨0,168⟩, ⟨168,192⟩, ⟨192,440⟩]⟩,
    ⟨197, [⟨0,168⟩, ⟨168,192⟩, ⟨192,437⟩]⟩, ⟨203, [⟨0,144⟩, ⟨144,192⟩, ⟨192,435⟩]⟩,
    ⟨208, [⟨0,144⟩, ⟨144,192⟩, ⟨192,432⟩]⟩, ⟨214, [⟨0,96⟩, ⟨96,192⟩, ⟨192,430⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,426⟩, ⟨426,427⟩]⟩, ⟨224, [⟨0,192⟩, ⟨192,288⟩, ⟨288,425⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,240⟩, ⟨240,422⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,240⟩, ⟨240,419⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,240⟩, ⟨240,416⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,240⟩, ⟨240,413⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,240⟩, ⟨240,411⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,240⟩, ⟨240,408⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,240⟩, ⟨240,404⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,240⟩, ⟨240,401⟩]⟩,
    ⟨262, [⟨0,240⟩, ⟨240,398⟩]⟩, ⟨265, [⟨0,240⟩, ⟨240,395⟩]⟩,
    ⟨268, [⟨0,240⟩, ⟨240,392⟩]⟩, ⟨271, [⟨0,240⟩, ⟨240,388⟩]⟩,
    ⟨274, [⟨0,240⟩, ⟨240,385⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,288⟩, ⟨288,382⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row101 : Segment quarter 101 0 512 148842 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment101_000 segment101_032) (Segment.join segment101_064 segment101_096)) (Segment.join (Segment.join segment101_128 segment101_160) (Segment.join segment101_192 segment101_224))) (Segment.join (Segment.join (Segment.join segment101_256 segment101_288) (Segment.join segment101_320 segment101_352)) (Segment.join (Segment.join segment101_384 segment101_416) (Segment.join segment101_448 segment101_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment102_000 : Segment quarter 102 0 32 19105 :=
  Segment.checked 0 32 19105 [
    ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,376⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,372⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,368⟩]⟩, ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,365⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,361⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,357⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,353⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,350⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,346⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,342⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,337⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,333⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,329⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,325⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,320⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,315⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,310⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,305⟩]⟩,
    ⟨289, [⟨0,294⟩, ⟨294,299⟩]⟩, ⟨288, [⟨0,292⟩]⟩,
    ⟨286, [⟨0,285⟩]⟩, ⟨284, [⟨0,279⟩]⟩,
    ⟨282, [⟨0,274⟩]⟩, ⟨280, [⟨0,270⟩]⟩,
    ⟨278, [⟨0,266⟩]⟩, ⟨275, [⟨0,262⟩]⟩,
    ⟨272, [⟨0,258⟩]⟩, ⟨269, [⟨0,255⟩]⟩,
    ⟨266, [⟨0,251⟩, ⟨293,308⟩]⟩, ⟨263, [⟨0,247⟩, ⟨284,317⟩]⟩,
    ⟨259, [⟨0,244⟩, ⟨277,324⟩]⟩,
    ⟨255, [⟨0,240⟩, ⟨272,329⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment102_032 : Segment quarter 102 32 64 15589 :=
  Segment.checked 32 64 15589 [
    ⟨251, [⟨0,236⟩, ⟨267,334⟩]⟩, ⟨247, [⟨0,232⟩, ⟨262,339⟩]⟩,
    ⟨243, [⟨0,228⟩, ⟨257,343⟩]⟩, ⟨239, [⟨0,224⟩, ⟨253,348⟩]⟩,
    ⟨234, [⟨0,220⟩, ⟨248,352⟩]⟩, ⟨229, [⟨0,216⟩, ⟨244,355⟩]⟩,
    ⟨224, [⟨0,212⟩, ⟨239,359⟩]⟩, ⟨219, [⟨0,207⟩, ⟨234,363⟩]⟩,
    ⟨213, [⟨0,203⟩, ⟨230,366⟩]⟩, ⟨208, [⟨0,198⟩, ⟨225,369⟩]⟩,
    ⟨202, [⟨0,194⟩, ⟨220,373⟩]⟩, ⟨196, [⟨0,189⟩, ⟨216,376⟩]⟩,
    ⟨189, [⟨0,184⟩, ⟨211,379⟩]⟩, ⟨183, [⟨0,179⟩, ⟨206,382⟩]⟩,
    ⟨176, [⟨0,173⟩, ⟨201,384⟩]⟩, ⟨169, [⟨0,168⟩, ⟨196,387⟩]⟩,
    ⟨162, [⟨0,162⟩, ⟨191,390⟩]⟩, ⟨155, [⟨0,156⟩, ⟨186,392⟩]⟩,
    ⟨147, [⟨0,150⟩, ⟨181,395⟩]⟩, ⟨139, [⟨0,143⟩, ⟨176,397⟩]⟩,
    ⟨130, [⟨0,135⟩, ⟨171,400⟩]⟩, ⟨121, [⟨0,127⟩, ⟨166,402⟩]⟩,
    ⟨111, [⟨0,118⟩, ⟨161,404⟩]⟩, ⟨101, [⟨0,108⟩, ⟨156,406⟩]⟩,
    ⟨90, [⟨0,97⟩, ⟨151,408⟩]⟩, ⟨78, [⟨0,84⟩, ⟨147,410⟩]⟩,
    ⟨64, [⟨0,69⟩, ⟨142,412⟩]⟩, ⟨47, [⟨0,50⟩, ⟨138,414⟩]⟩,
    ⟨18, [⟨0,12⟩, ⟨133,416⟩]⟩, ⟨0, [⟨129,417⟩]⟩,
    ⟨0, [⟨124,419⟩]⟩,
    ⟨0, [⟨120,420⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment102_064 : Segment quarter 102 64 96 11850 :=
  Segment.checked 64 96 11850 [
    ⟨0, [⟨116,422⟩]⟩, ⟨0, [⟨112,423⟩]⟩,
    ⟨0, [⟨107,424⟩]⟩, ⟨0, [⟨103,425⟩]⟩,
    ⟨0, [⟨99,426⟩]⟩, ⟨0, [⟨95,427⟩]⟩,
    ⟨0, [⟨91,428⟩]⟩, ⟨0, [⟨87,429⟩]⟩,
    ⟨0, [⟨83,430⟩]⟩, ⟨0, [⟨80,431⟩]⟩,
    ⟨0, [⟨76,431⟩]⟩, ⟨0, [⟨72,432⟩]⟩,
    ⟨0, [⟨68,432⟩]⟩, ⟨0, [⟨65,433⟩]⟩,
    ⟨0, [⟨61,433⟩]⟩, ⟨0, [⟨58,433⟩]⟩,
    ⟨0, [⟨54,433⟩]⟩, ⟨0, [⟨51,433⟩]⟩,
    ⟨0, [⟨48,433⟩]⟩, ⟨0, [⟨44,433⟩]⟩,
    ⟨0, [⟨41,432⟩]⟩, ⟨0, [⟨38,432⟩]⟩,
    ⟨0, [⟨35,432⟩]⟩, ⟨0, [⟨32,431⟩]⟩,
    ⟨0, [⟨30,430⟩]⟩, ⟨0, [⟨27,430⟩]⟩,
    ⟨0, [⟨24,429⟩]⟩, ⟨0, [⟨22,428⟩]⟩,
    ⟨0, [⟨20,427⟩]⟩, ⟨0, [⟨18,426⟩]⟩,
    ⟨0, [⟨16,425⟩]⟩,
    ⟨0, [⟨14,424⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment102_096 : Segment quarter 102 96 128 15474 :=
  Segment.checked 96 128 15474 [
    ⟨0, [⟨12,422⟩]⟩, ⟨0, [⟨11,421⟩]⟩,
    ⟨0, [⟨10,419⟩]⟩, ⟨0, [⟨9,418⟩]⟩,
    ⟨0, [⟨9,416⟩]⟩, ⟨0, [⟨8,414⟩]⟩,
    ⟨0, [⟨8,412⟩]⟩, ⟨21, [⟨8,411⟩]⟩,
    ⟨45, [⟨8,408⟩]⟩, ⟨60, [⟨8,406⟩]⟩,
    ⟨72, [⟨7,404⟩]⟩, ⟨82, [⟨6,402⟩]⟩,
    ⟨91, [⟨5,399⟩]⟩, ⟨100, [⟨0,397⟩]⟩,
    ⟨108, [⟨0,394⟩]⟩, ⟨115, [⟨0,392⟩]⟩,
    ⟨122, [⟨0,389⟩]⟩, ⟨128, [⟨0,386⟩]⟩,
    ⟨134, [⟨0,383⟩]⟩, ⟨139, [⟨0,380⟩]⟩,
    ⟨145, [⟨0,377⟩]⟩, ⟨150, [⟨0,374⟩]⟩,
    ⟨154, [⟨0,370⟩]⟩, ⟨159, [⟨0,367⟩]⟩,
    ⟨163, [⟨0,363⟩]⟩, ⟨167, [⟨0,360⟩]⟩,
    ⟨170, [⟨0,356⟩]⟩, ⟨174, [⟨0,352⟩]⟩,
    ⟨177, [⟨0,348⟩]⟩, ⟨180, [⟨0,344⟩]⟩,
    ⟨182, [⟨0,340⟩]⟩,
    ⟨185, [⟨0,336⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment102_128 : Segment quarter 102 128 160 13070 :=
  Segment.checked 128 160 13070 [
    ⟨187, [⟨0,332⟩]⟩, ⟨189, [⟨0,327⟩]⟩,
    ⟨190, [⟨0,323⟩]⟩, ⟨192, [⟨0,318⟩]⟩,
    ⟨193, [⟨0,313⟩]⟩, ⟨194, [⟨0,308⟩]⟩,
    ⟨194, [⟨0,303⟩]⟩, ⟨194, [⟨0,298⟩]⟩,
    ⟨194, [⟨0,293⟩]⟩, ⟨194, [⟨0,288⟩]⟩,
    ⟨193, [⟨0,282⟩]⟩, ⟨192, [⟨0,276⟩]⟩,
    ⟨191, [⟨0,271⟩]⟩, ⟨189, [⟨0,265⟩]⟩,
    ⟨187, [⟨0,258⟩]⟩, ⟨185, [⟨0,252⟩]⟩,
    ⟨183, [⟨0,246⟩]⟩, ⟨180, [⟨0,239⟩]⟩,
    ⟨177, [⟨0,232⟩]⟩, ⟨173, [⟨0,225⟩]⟩,
    ⟨169, [⟨0,218⟩]⟩, ⟨165, [⟨0,210⟩]⟩,
    ⟨160, [⟨0,202⟩]⟩, ⟨155, [⟨0,194⟩]⟩,
    ⟨149, [⟨0,185⟩]⟩, ⟨143, [⟨0,176⟩]⟩,
    ⟨137, [⟨0,166⟩]⟩, ⟨129, [⟨0,156⟩]⟩,
    ⟨121, [⟨0,146⟩]⟩, ⟨113, [⟨0,134⟩]⟩,
    ⟨103, [⟨0,121⟩]⟩,
    ⟨91, [⟨0,107⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment102_160 : Segment quarter 102 160 192 377 :=
  Segment.checked 160 192 377 [
    ⟨78, [⟨0,90⟩]⟩, ⟨61, [⟨0,70⟩]⟩,
    ⟨37, [⟨0,41⟩]⟩, ⟨0, []⟩,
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
theorem segment102_192 : Segment quarter 102 192 224 0 :=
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
theorem segment102_224 : Segment quarter 102 224 256 0 :=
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
theorem segment102_256 : Segment quarter 102 256 288 84 :=
  Segment.checked 256 288 84 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨12, []⟩,
    ⟨19, []⟩, ⟨22, []⟩,
    ⟨19, []⟩, ⟨12, []⟩,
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
theorem segment102_288 : Segment quarter 102 288 320 0 :=
  Segment.checked 288 320 0 [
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
theorem segment102_320 : Segment quarter 102 320 352 0 :=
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
theorem segment102_352 : Segment quarter 102 352 384 4079 :=
  Segment.checked 352 384 4079 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨55, [⟨0,63⟩]⟩, ⟨75, [⟨0,86⟩]⟩,
    ⟨90, [⟨0,105⟩]⟩, ⟨103, [⟨0,120⟩]⟩,
    ⟨115, [⟨0,134⟩]⟩, ⟨125, [⟨0,147⟩]⟩,
    ⟨134, [⟨0,158⟩]⟩, ⟨143, [⟨0,169⟩]⟩,
    ⟨150, [⟨0,179⟩]⟩, ⟨158, [⟨0,189⟩]⟩,
    ⟨164, [⟨0,198⟩]⟩, ⟨171, [⟨0,207⟩]⟩,
    ⟨176, [⟨0,215⟩]⟩,
    ⟨182, [⟨0,223⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment102_384 : Segment quarter 102 384 416 17216 :=
  Segment.checked 384 416 17216 [
    ⟨187, [⟨0,231⟩]⟩, ⟨191, [⟨0,238⟩]⟩,
    ⟨196, [⟨0,246⟩]⟩, ⟨200, [⟨0,253⟩]⟩,
    ⟨203, [⟨0,260⟩]⟩, ⟨207, [⟨0,266⟩]⟩,
    ⟨210, [⟨0,273⟩]⟩, ⟨213, [⟨0,279⟩]⟩,
    ⟨215, [⟨0,286⟩]⟩, ⟨218, [⟨0,292⟩]⟩,
    ⟨220, [⟨0,298⟩]⟩, ⟨222, [⟨0,303⟩]⟩,
    ⟨223, [⟨0,309⟩]⟩, ⟨224, [⟨0,314⟩]⟩,
    ⟨225, [⟨0,320⟩]⟩, ⟨226, [⟨0,325⟩]⟩,
    ⟨227, [⟨0,330⟩]⟩, ⟨227, [⟨0,335⟩]⟩,
    ⟨227, [⟨0,340⟩]⟩, ⟨226, [⟨0,345⟩]⟩,
    ⟨225, [⟨0,350⟩]⟩, ⟨225, [⟨0,355⟩]⟩,
    ⟨223, [⟨0,359⟩]⟩, ⟨222, [⟨0,364⟩]⟩,
    ⟨221, [⟨0,368⟩]⟩, ⟨219, [⟨0,372⟩]⟩,
    ⟨217, [⟨0,376⟩]⟩, ⟨215, [⟨0,381⟩]⟩,
    ⟨212, [⟨0,385⟩]⟩, ⟨210, [⟨0,388⟩]⟩,
    ⟨207, [⟨0,392⟩]⟩,
    ⟨204, [⟨0,396⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment102_416 : Segment quarter 102 416 448 17602 :=
  Segment.checked 416 448 17602 [
    ⟨201, [⟨0,400⟩]⟩, ⟨197, [⟨0,403⟩]⟩,
    ⟨194, [⟨0,407⟩]⟩, ⟨190, [⟨0,410⟩]⟩,
    ⟨186, [⟨0,413⟩]⟩, ⟨182, [⟨0,417⟩]⟩,
    ⟨178, [⟨0,420⟩]⟩, ⟨173, [⟨0,423⟩]⟩,
    ⟨168, [⟨0,426⟩]⟩, ⟨163, [⟨0,429⟩]⟩,
    ⟨158, [⟨0,431⟩]⟩, ⟨153, [⟨0,434⟩]⟩,
    ⟨147, [⟨0,437⟩]⟩, ⟨141, [⟨0,439⟩]⟩,
    ⟨135, [⟨0,442⟩]⟩, ⟨129, [⟨0,444⟩]⟩,
    ⟨122, [⟨0,446⟩]⟩, ⟨116, [⟨0,449⟩]⟩,
    ⟨108, [⟨0,451⟩]⟩, ⟨101, [⟨0,453⟩]⟩,
    ⟨93, [⟨0,455⟩]⟩, ⟨84, [⟨6,457⟩]⟩,
    ⟨75, [⟨8,458⟩]⟩, ⟨65, [⟨9,460⟩]⟩,
    ⟨54, [⟨10,462⟩]⟩, ⟨40, [⟨10,463⟩]⟩,
    ⟨19, [⟨10,465⟩]⟩, ⟨0, [⟨10,466⟩]⟩,
    ⟨0, [⟨10,467⟩]⟩, ⟨0, [⟨11,469⟩]⟩,
    ⟨0, [⟨11,470⟩]⟩,
    ⟨0, [⟨12,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment102_448 : Segment quarter 102 448 480 14319 :=
  Segment.checked 448 480 14319 [
    ⟨0, [⟨13,472⟩]⟩, ⟨0, [⟨15,473⟩]⟩,
    ⟨0, [⟨17,473⟩]⟩, ⟨0, [⟨19,474⟩]⟩,
    ⟨0, [⟨21,475⟩]⟩, ⟨0, [⟨23,475⟩]⟩,
    ⟨0, [⟨26,476⟩]⟩, ⟨0, [⟨28,476⟩]⟩,
    ⟨0, [⟨31,476⟩]⟩, ⟨0, [⟨34,477⟩]⟩,
    ⟨0, [⟨37,477⟩]⟩, ⟨0, [⟨40,477⟩]⟩,
    ⟨0, [⟨44,477⟩]⟩, ⟨0, [⟨47,477⟩]⟩,
    ⟨0, [⟨51,476⟩]⟩, ⟨0, [⟨54,476⟩]⟩,
    ⟨0, [⟨58,476⟩]⟩, ⟨0, [⟨62,475⟩]⟩,
    ⟨0, [⟨66,475⟩]⟩, ⟨0, [⟨70,474⟩]⟩,
    ⟨0, [⟨74,473⟩]⟩, ⟨0, [⟨79,473⟩]⟩,
    ⟨0, [⟨83,472⟩]⟩, ⟨0, [⟨88,471⟩]⟩,
    ⟨31, [⟨0,25⟩, ⟨93,470⟩]⟩, ⟨49, [⟨0,46⟩, ⟨98,469⟩]⟩,
    ⟨62, [⟨0,60⟩, ⟨103,468⟩]⟩, ⟨73, [⟨0,71⟩, ⟨109,466⟩]⟩,
    ⟨84, [⟨0,80⟩, ⟨114,465⟩]⟩, ⟨93, [⟨0,88⟩, ⟨120,464⟩]⟩,
    ⟨102, [⟨0,95⟩, ⟨125,462⟩]⟩,
    ⟨111, [⟨0,101⟩, ⟨131,461⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment102_480 : Segment quarter 102 480 512 20182 :=
  Segment.checked 480 512 20182 [
    ⟨119, [⟨0,107⟩, ⟨136,459⟩]⟩, ⟨127, [⟨0,113⟩, ⟨140,458⟩]⟩,
    ⟨135, [⟨0,119⟩, ⟨145,456⟩]⟩, ⟨142, [⟨0,125⟩, ⟨149,454⟩]⟩,
    ⟨149, [⟨0,131⟩, ⟨152,452⟩]⟩, ⟨156, [⟨0,137⟩, ⟨154,450⟩]⟩,
    ⟨163, [⟨0,144⟩, ⟨154,168⟩, ⟨168,449⟩]⟩, ⟨170, [⟨0,150⟩, ⟨150,156⟩, ⟨156,168⟩, ⟨168,446⟩]⟩,
    ⟨176, [⟨0,156⟩, ⟨156,168⟩, ⟨168,444⟩]⟩, ⟨182, [⟨0,144⟩, ⟨144,168⟩, ⟨168,384⟩, ⟨384,442⟩]⟩,
    ⟨188, [⟨0,168⟩, ⟨168,192⟩, ⟨192,440⟩]⟩, ⟨194, [⟨0,168⟩, ⟨168,192⟩, ⟨192,438⟩]⟩,
    ⟨200, [⟨0,168⟩, ⟨168,192⟩, ⟨192,435⟩]⟩, ⟨206, [⟨0,144⟩, ⟨144,192⟩, ⟨192,433⟩]⟩,
    ⟨211, [⟨0,144⟩, ⟨144,192⟩, ⟨192,430⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,288⟩, ⟨288,425⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,240⟩, ⟨240,422⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,240⟩, ⟨240,420⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,240⟩, ⟨240,417⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,240⟩, ⟨240,414⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,240⟩, ⟨240,411⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,240⟩, ⟨240,408⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,240⟩, ⟨240,405⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,402⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,240⟩, ⟨240,399⟩]⟩,
    ⟨263, [⟨0,240⟩, ⟨240,396⟩]⟩, ⟨266, [⟨0,240⟩, ⟨240,393⟩]⟩,
    ⟨270, [⟨0,240⟩, ⟨240,389⟩]⟩, ⟨272, [⟨0,240⟩, ⟨240,386⟩]⟩,
    ⟨275, [⟨0,240⟩, ⟨240,383⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,288⟩, ⟨288,379⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row102 : Segment quarter 102 0 512 148947 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment102_000 segment102_032) (Segment.join segment102_064 segment102_096)) (Segment.join (Segment.join segment102_128 segment102_160) (Segment.join segment102_192 segment102_224))) (Segment.join (Segment.join (Segment.join segment102_256 segment102_288) (Segment.join segment102_320 segment102_352)) (Segment.join (Segment.join segment102_384 segment102_416) (Segment.join segment102_448 segment102_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment103_000 : Segment quarter 103 0 32 19045 :=
  Segment.checked 0 32 19045 [
    ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,373⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,369⟩]⟩,
    ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,366⟩]⟩, ⟨287, [⟨0,192⟩, ⟨192,288⟩, ⟨288,362⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,358⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,351⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,347⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,343⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,339⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,334⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,330⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,326⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,321⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,317⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,312⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,306⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,300⟩]⟩,
    ⟨289, [⟨0,292⟩]⟩, ⟨287, [⟨0,285⟩]⟩,
    ⟨285, [⟨0,279⟩]⟩, ⟨283, [⟨0,275⟩]⟩,
    ⟨281, [⟨0,270⟩]⟩, ⟨279, [⟨0,266⟩]⟩,
    ⟨276, [⟨0,263⟩]⟩, ⟨274, [⟨0,259⟩]⟩,
    ⟨271, [⟨0,256⟩]⟩, ⟨268, [⟨0,252⟩, ⟨295,307⟩]⟩,
    ⟨265, [⟨0,249⟩, ⟨285,317⟩]⟩, ⟨261, [⟨0,245⟩, ⟨279,324⟩]⟩,
    ⟨257, [⟨0,241⟩, ⟨273,329⟩]⟩,
    ⟨254, [⟨0,238⟩, ⟨268,334⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment103_032 : Segment quarter 103 32 64 15549 :=
  Segment.checked 32 64 15549 [
    ⟨250, [⟨0,234⟩, ⟨263,339⟩]⟩, ⟨245, [⟨0,230⟩, ⟨259,343⟩]⟩,
    ⟨241, [⟨0,226⟩, ⟨254,348⟩]⟩, ⟨237, [⟨0,222⟩, ⟨250,351⟩]⟩,
    ⟨232, [⟨0,218⟩, ⟨245,355⟩]⟩, ⟨227, [⟨0,213⟩, ⟨241,359⟩]⟩,
    ⟨222, [⟨0,209⟩, ⟨236,363⟩]⟩, ⟨216, [⟨0,205⟩, ⟨232,366⟩]⟩,
    ⟨211, [⟨0,200⟩, ⟨227,369⟩]⟩, ⟨205, [⟨0,196⟩, ⟨222,373⟩]⟩,
    ⟨199, [⟨0,191⟩, ⟨218,376⟩]⟩, ⟨193, [⟨0,186⟩, ⟨213,379⟩]⟩,
    ⟨187, [⟨0,181⟩, ⟨208,382⟩]⟩, ⟨180, [⟨0,176⟩, ⟨203,384⟩]⟩,
    ⟨173, [⟨0,171⟩, ⟨198,387⟩]⟩, ⟨166, [⟨0,165⟩, ⟨193,390⟩]⟩,
    ⟨159, [⟨0,159⟩, ⟨188,393⟩]⟩, ⟨151, [⟨0,153⟩, ⟨183,395⟩]⟩,
    ⟨143, [⟨0,146⟩, ⟨178,397⟩]⟩, ⟨135, [⟨0,139⟩, ⟨173,400⟩]⟩,
    ⟨126, [⟨0,131⟩, ⟨168,402⟩]⟩, ⟨117, [⟨0,123⟩, ⟨163,404⟩]⟩,
    ⟨107, [⟨0,114⟩, ⟨158,406⟩]⟩, ⟨97, [⟨0,104⟩, ⟨153,409⟩]⟩,
    ⟨85, [⟨0,92⟩, ⟨149,411⟩]⟩, ⟨72, [⟨0,79⟩, ⟨144,412⟩]⟩,
    ⟨57, [⟨0,62⟩, ⟨139,414⟩]⟩, ⟨37, [⟨0,39⟩, ⟨135,416⟩]⟩,
    ⟨0, [⟨130,418⟩]⟩, ⟨0, [⟨126,419⟩]⟩,
    ⟨0, [⟨122,421⟩]⟩,
    ⟨0, [⟨117,422⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment103_064 : Segment quarter 103 64 96 11948 :=
  Segment.checked 64 96 11948 [
    ⟨0, [⟨113,423⟩]⟩, ⟨0, [⟨109,425⟩]⟩,
    ⟨0, [⟨105,426⟩]⟩, ⟨0, [⟨101,427⟩]⟩,
    ⟨0, [⟨97,428⟩]⟩, ⟨0, [⟨93,429⟩]⟩,
    ⟨0, [⟨89,430⟩]⟩, ⟨0, [⟨85,431⟩]⟩,
    ⟨0, [⟨81,431⟩]⟩, ⟨0, [⟨77,432⟩]⟩,
    ⟨0, [⟨73,433⟩]⟩, ⟨0, [⟨70,433⟩]⟩,
    ⟨0, [⟨66,433⟩]⟩, ⟨0, [⟨62,434⟩]⟩,
    ⟨0, [⟨59,434⟩]⟩, ⟨0, [⟨55,434⟩]⟩,
    ⟨0, [⟨52,434⟩]⟩, ⟨0, [⟨49,434⟩]⟩,
    ⟨0, [⟨46,434⟩]⟩, ⟨0, [⟨42,434⟩]⟩,
    ⟨0, [⟨39,433⟩]⟩, ⟨0, [⟨36,433⟩]⟩,
    ⟨0, [⟨33,432⟩]⟩, ⟨0, [⟨31,432⟩]⟩,
    ⟨0, [⟨28,431⟩]⟩, ⟨0, [⟨25,430⟩]⟩,
    ⟨0, [⟨23,429⟩]⟩, ⟨0, [⟨21,428⟩]⟩,
    ⟨0, [⟨18,427⟩]⟩, ⟨0, [⟨16,426⟩]⟩,
    ⟨0, [⟨14,425⟩]⟩,
    ⟨0, [⟨13,424⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment103_096 : Segment quarter 103 96 128 15575 :=
  Segment.checked 96 128 15575 [
    ⟨0, [⟨11,422⟩]⟩, ⟨0, [⟨10,421⟩]⟩,
    ⟨0, [⟨9,420⟩]⟩, ⟨0, [⟨9,418⟩]⟩,
    ⟨0, [⟨8,416⟩]⟩, ⟨0, [⟨8,414⟩]⟩,
    ⟨0, [⟨8,412⟩]⟩, ⟨38, [⟨8,410⟩]⟩,
    ⟨55, [⟨8,408⟩]⟩, ⟨68, [⟨8,406⟩]⟩,
    ⟨79, [⟨7,404⟩]⟩, ⟨88, [⟨5,401⟩]⟩,
    ⟨97, [⟨2,399⟩]⟩, ⟨105, [⟨0,396⟩]⟩,
    ⟨112, [⟨0,394⟩]⟩, ⟨119, [⟨0,391⟩]⟩,
    ⟨126, [⟨0,388⟩]⟩, ⟨132, [⟨0,385⟩]⟩,
    ⟨138, [⟨0,382⟩]⟩, ⟨143, [⟨0,379⟩]⟩,
    ⟨148, [⟨0,376⟩]⟩, ⟨153, [⟨0,373⟩]⟩,
    ⟨157, [⟨0,369⟩]⟩, ⟨162, [⟨0,366⟩]⟩,
    ⟨166, [⟨0,362⟩]⟩, ⟨169, [⟨0,359⟩]⟩,
    ⟨173, [⟨0,355⟩]⟩, ⟨176, [⟨0,351⟩]⟩,
    ⟨179, [⟨0,347⟩]⟩, ⟨182, [⟨0,343⟩]⟩,
    ⟨184, [⟨0,339⟩]⟩,
    ⟨186, [⟨0,335⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment103_128 : Segment quarter 103 128 160 12960 :=
  Segment.checked 128 160 12960 [
    ⟨188, [⟨0,330⟩]⟩, ⟨190, [⟨0,326⟩]⟩,
    ⟨192, [⟨0,321⟩]⟩, ⟨193, [⟨0,317⟩]⟩,
    ⟨194, [⟨0,312⟩]⟩, ⟨195, [⟨0,307⟩]⟩,
    ⟨195, [⟨0,302⟩]⟩, ⟨195, [⟨0,297⟩]⟩,
    ⟨195, [⟨0,291⟩]⟩, ⟨194, [⟨0,286⟩]⟩,
    ⟨194, [⟨0,280⟩]⟩, ⟨192, [⟨0,274⟩]⟩,
    ⟨191, [⟨0,269⟩]⟩, ⟨189, [⟨0,262⟩]⟩,
    ⟨187, [⟨0,256⟩]⟩, ⟨185, [⟨0,250⟩]⟩,
    ⟨182, [⟨0,243⟩]⟩, ⟨179, [⟨0,237⟩]⟩,
    ⟨176, [⟨0,230⟩]⟩, ⟨172, [⟨0,222⟩]⟩,
    ⟨168, [⟨0,215⟩]⟩, ⟨163, [⟨0,207⟩]⟩,
    ⟨158, [⟨0,199⟩]⟩, ⟨153, [⟨0,191⟩]⟩,
    ⟨147, [⟨0,182⟩]⟩, ⟨141, [⟨0,172⟩]⟩,
    ⟨134, [⟨0,163⟩]⟩, ⟨127, [⟨0,152⟩]⟩,
    ⟨118, [⟨0,141⟩]⟩, ⟨109, [⟨0,129⟩]⟩,
    ⟨98, [⟨0,116⟩]⟩,
    ⟨86, [⟨0,101⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment103_160 : Segment quarter 103 160 192 310 :=
  Segment.checked 160 192 310 [
    ⟨72, [⟨0,83⟩]⟩, ⟨53, [⟨0,60⟩]⟩,
    ⟨21, [⟨0,21⟩]⟩, ⟨0, []⟩,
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
theorem segment103_192 : Segment quarter 103 192 224 0 :=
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
theorem segment103_224 : Segment quarter 103 224 256 0 :=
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
theorem segment103_256 : Segment quarter 103 256 288 69 :=
  Segment.checked 256 288 69 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨15, []⟩,
    ⟨20, []⟩, ⟨19, []⟩,
    ⟨15, []⟩, ⟨0, []⟩,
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
theorem segment103_288 : Segment quarter 103 288 320 0 :=
  Segment.checked 288 320 0 [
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
theorem segment103_320 : Segment quarter 103 320 352 0 :=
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
theorem segment103_352 : Segment quarter 103 352 384 4240 :=
  Segment.checked 352 384 4240 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨39, [⟨0,44⟩]⟩,
    ⟨64, [⟨0,73⟩]⟩, ⟨82, [⟨0,94⟩]⟩,
    ⟨96, [⟨0,111⟩]⟩, ⟨108, [⟨0,126⟩]⟩,
    ⟨119, [⟨0,139⟩]⟩, ⟨129, [⟨0,151⟩]⟩,
    ⟨138, [⟨0,163⟩]⟩, ⟨146, [⟨0,173⟩]⟩,
    ⟨153, [⟨0,183⟩]⟩, ⟨160, [⟨0,192⟩]⟩,
    ⟨167, [⟨0,201⟩]⟩, ⟨173, [⟨0,210⟩]⟩,
    ⟨178, [⟨0,218⟩]⟩,
    ⟨184, [⟨0,226⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment103_384 : Segment quarter 103 384 416 17267 :=
  Segment.checked 384 416 17267 [
    ⟨188, [⟨0,234⟩]⟩, ⟨193, [⟨0,241⟩]⟩,
    ⟨197, [⟨0,248⟩]⟩, ⟨201, [⟨0,256⟩]⟩,
    ⟨205, [⟨0,262⟩]⟩, ⟨208, [⟨0,269⟩]⟩,
    ⟨211, [⟨0,275⟩]⟩, ⟨214, [⟨0,282⟩]⟩,
    ⟨216, [⟨0,288⟩]⟩, ⟨218, [⟨0,294⟩]⟩,
    ⟨220, [⟨0,300⟩]⟩, ⟨222, [⟨0,305⟩]⟩,
    ⟨223, [⟨0,311⟩]⟩, ⟨224, [⟨0,316⟩]⟩,
    ⟨225, [⟨0,322⟩]⟩, ⟨226, [⟨0,327⟩]⟩,
    ⟨226, [⟨0,332⟩]⟩, ⟨226, [⟨0,337⟩]⟩,
    ⟨226, [⟨0,342⟩]⟩, ⟨225, [⟨0,347⟩]⟩,
    ⟨224, [⟨0,352⟩]⟩, ⟨223, [⟨0,356⟩]⟩,
    ⟨222, [⟨0,361⟩]⟩, ⟨221, [⟨0,365⟩]⟩,
    ⟨219, [⟨0,370⟩]⟩, ⟨217, [⟨0,374⟩]⟩,
    ⟨215, [⟨0,378⟩]⟩, ⟨213, [⟨0,382⟩]⟩,
    ⟨211, [⟨0,386⟩]⟩, ⟨208, [⟨0,390⟩]⟩,
    ⟨205, [⟨0,394⟩]⟩,
    ⟨202, [⟨0,397⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment103_416 : Segment quarter 103 416 448 17474 :=
  Segment.checked 416 448 17474 [
    ⟨199, [⟨0,401⟩]⟩, ⟨195, [⟨0,404⟩]⟩,
    ⟨191, [⟨0,408⟩]⟩, ⟨188, [⟨0,411⟩]⟩,
    ⟨183, [⟨0,414⟩]⟩, ⟨179, [⟨0,418⟩]⟩,
    ⟨175, [⟨0,421⟩]⟩, ⟨170, [⟨0,424⟩]⟩,
    ⟨165, [⟨0,427⟩]⟩, ⟨160, [⟨0,429⟩]⟩,
    ⟨155, [⟨0,432⟩]⟩, ⟨149, [⟨0,435⟩]⟩,
    ⟨144, [⟨0,437⟩]⟩, ⟨138, [⟨0,440⟩]⟩,
    ⟨131, [⟨0,442⟩]⟩, ⟨125, [⟨0,445⟩]⟩,
    ⟨118, [⟨0,447⟩]⟩, ⟨111, [⟨0,449⟩]⟩,
    ⟨104, [⟨0,451⟩]⟩, ⟨96, [⟨0,453⟩]⟩,
    ⟨87, [⟨5,455⟩]⟩, ⟨79, [⟨8,457⟩]⟩,
    ⟨69, [⟨9,459⟩]⟩, ⟨58, [⟨10,460⟩]⟩,
    ⟨45, [⟨10,462⟩]⟩, ⟨27, [⟨10,463⟩]⟩,
    ⟨0, [⟨10,465⟩]⟩, ⟨0, [⟨10,466⟩]⟩,
    ⟨0, [⟨11,467⟩]⟩, ⟨0, [⟨11,469⟩]⟩,
    ⟨0, [⟨12,470⟩]⟩,
    ⟨0, [⟨13,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment103_448 : Segment quarter 103 448 480 14319 :=
  Segment.checked 448 480 14319 [
    ⟨0, [⟨14,472⟩]⟩, ⟨0, [⟨16,472⟩]⟩,
    ⟨0, [⟨18,473⟩]⟩, ⟨0, [⟨20,474⟩]⟩,
    ⟨0, [⟨22,474⟩]⟩, ⟨0, [⟨25,475⟩]⟩,
    ⟨0, [⟨27,475⟩]⟩, ⟨0, [⟨30,476⟩]⟩,
    ⟨0, [⟨33,476⟩]⟩, ⟨0, [⟨36,476⟩]⟩,
    ⟨0, [⟨39,476⟩]⟩, ⟨0, [⟨42,476⟩]⟩,
    ⟨0, [⟨46,476⟩]⟩, ⟨0, [⟨49,476⟩]⟩,
    ⟨0, [⟨53,476⟩]⟩, ⟨0, [⟨57,475⟩]⟩,
    ⟨0, [⟨60,475⟩]⟩, ⟨0, [⟨64,474⟩]⟩,
    ⟨0, [⟨68,474⟩]⟩, ⟨0, [⟨72,473⟩]⟩,
    ⟨0, [⟨77,472⟩]⟩, ⟨0, [⟨81,472⟩]⟩,
    ⟨0, [⟨86,471⟩]⟩, ⟨15, [⟨91,470⟩]⟩,
    ⟨39, [⟨0,36⟩, ⟨96,469⟩]⟩, ⟨54, [⟨0,53⟩, ⟨101,468⟩]⟩,
    ⟨67, [⟨0,65⟩, ⟨106,466⟩]⟩, ⟨78, [⟨0,76⟩, ⟨112,465⟩]⟩,
    ⟨88, [⟨0,84⟩, ⟨117,464⟩]⟩, ⟨97, [⟨0,92⟩, ⟨123,462⟩]⟩,
    ⟨106, [⟨0,98⟩, ⟨128,461⟩]⟩,
    ⟨115, [⟨0,105⟩, ⟨133,459⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment103_480 : Segment quarter 103 480 512 20203 :=
  Segment.checked 480 512 20203 [
    ⟨123, [⟨0,110⟩, ⟨138,458⟩]⟩, ⟨130, [⟨0,116⟩, ⟨143,456⟩]⟩,
    ⟨138, [⟨0,122⟩, ⟨147,454⟩]⟩, ⟨145, [⟨0,128⟩, ⟨151,453⟩]⟩,
    ⟨152, [⟨0,134⟩, ⟨154,451⟩]⟩, ⟨159, [⟨0,140⟩, ⟨156,449⟩]⟩,
    ⟨166, [⟨0,147⟩, ⟨156,168⟩, ⟨168,447⟩]⟩, ⟨173, [⟨0,144⟩, ⟨144,156⟩, ⟨156,168⟩, ⟨168,445⟩]⟩,
    ⟨179, [⟨0,156⟩, ⟨156,168⟩, ⟨168,443⟩]⟩, ⟨185, [⟨0,144⟩, ⟨144,168⟩, ⟨168,192⟩, ⟨192,440⟩]⟩,
    ⟨191, [⟨0,168⟩, ⟨168,192⟩, ⟨192,438⟩]⟩, ⟨197, [⟨0,168⟩, ⟨168,192⟩, ⟨192,436⟩]⟩,
    ⟨203, [⟨0,168⟩, ⟨168,192⟩, ⟨192,433⟩]⟩, ⟨208, [⟨0,144⟩, ⟨144,192⟩, ⟨192,431⟩]⟩,
    ⟨214, [⟨0,96⟩, ⟨96,192⟩, ⟨192,428⟩]⟩, ⟨219, [⟨0,192⟩, ⟨192,288⟩, ⟨288,426⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,288⟩, ⟨288,423⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,240⟩, ⟨240,420⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,240⟩, ⟨240,418⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,240⟩, ⟨240,415⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,240⟩, ⟨240,412⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,240⟩, ⟨240,409⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,240⟩, ⟨240,406⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,240⟩, ⟨240,403⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,240⟩, ⟨240,400⟩]⟩, ⟨262, [⟨0,240⟩, ⟨240,397⟩]⟩,
    ⟨265, [⟨0,240⟩, ⟨240,393⟩]⟩, ⟨268, [⟨0,240⟩, ⟨240,390⟩]⟩,
    ⟨271, [⟨0,240⟩, ⟨240,387⟩]⟩, ⟨274, [⟨0,240⟩, ⟨240,383⟩]⟩,
    ⟨276, [⟨0,240⟩, ⟨240,380⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,288⟩, ⟨288,376⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row103 : Segment quarter 103 0 512 148959 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment103_000 segment103_032) (Segment.join segment103_064 segment103_096)) (Segment.join (Segment.join segment103_128 segment103_160) (Segment.join segment103_192 segment103_224))) (Segment.join (Segment.join (Segment.join segment103_256 segment103_288) (Segment.join segment103_320 segment103_352)) (Segment.join (Segment.join segment103_384 segment103_416) (Segment.join segment103_448 segment103_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(96:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+96
  have hk0 : 96 ≤ k := by dsimp [k]; omega
  have hk1 : k < 104 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row096,by decide⟩
    · exact ⟨_,row097,by decide⟩
    · exact ⟨_,row098,by decide⟩
    · exact ⟨_,row099,by decide⟩
    · exact ⟨_,row100,by decide⟩
    · exact ⟨_,row101,by decide⟩
    · exact ⟨_,row102,by decide⟩
    · exact ⟨_,row103,by decide⟩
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

