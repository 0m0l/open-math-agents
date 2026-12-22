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
theorem segment104_000 : Segment quarter 104 0 32 18995 :=
  Segment.checked 0 32 18995 [
    ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,370⟩]⟩, ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,367⟩]⟩,
    ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,363⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,355⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,352⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,348⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,344⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,340⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,336⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,331⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,327⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,322⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,318⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,313⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,307⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,301⟩]⟩, ⟨289, [⟨0,293⟩]⟩,
    ⟨288, [⟨0,286⟩]⟩, ⟨286, [⟨0,280⟩]⟩,
    ⟨285, [⟨0,275⟩]⟩, ⟨282, [⟨0,271⟩]⟩,
    ⟨280, [⟨0,267⟩]⟩, ⟨278, [⟨0,263⟩]⟩,
    ⟨275, [⟨0,260⟩]⟩, ⟨272, [⟨0,257⟩]⟩,
    ⟨270, [⟨0,253⟩, ⟨296,306⟩]⟩, ⟨266, [⟨0,250⟩, ⟨286,317⟩]⟩,
    ⟨263, [⟨0,246⟩, ⟨280,324⟩]⟩, ⟨260, [⟨0,243⟩, ⟨274,329⟩]⟩,
    ⟨256, [⟨0,239⟩, ⟨269,334⟩]⟩,
    ⟨252, [⟨0,235⟩, ⟨265,339⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment104_032 : Segment quarter 104 32 64 15521 :=
  Segment.checked 32 64 15521 [
    ⟨248, [⟨0,231⟩, ⟨260,343⟩]⟩, ⟨244, [⟨0,227⟩, ⟨256,347⟩]⟩,
    ⟨239, [⟨0,223⟩, ⟨251,351⟩]⟩, ⟨234, [⟨0,219⟩, ⟨247,355⟩]⟩,
    ⟨230, [⟨0,215⟩, ⟨242,359⟩]⟩, ⟨225, [⟨0,211⟩, ⟨238,362⟩]⟩,
    ⟨219, [⟨0,206⟩, ⟨233,366⟩]⟩, ⟨214, [⟨0,202⟩, ⟨229,369⟩]⟩,
    ⟨208, [⟨0,198⟩, ⟨224,372⟩]⟩, ⟨202, [⟨0,193⟩, ⟨219,376⟩]⟩,
    ⟨196, [⟨0,188⟩, ⟨215,379⟩]⟩, ⟨190, [⟨0,183⟩, ⟨210,382⟩]⟩,
    ⟨184, [⟨0,178⟩, ⟨205,384⟩]⟩, ⟨177, [⟨0,173⟩, ⟨200,387⟩]⟩,
    ⟨170, [⟨0,168⟩, ⟨195,390⟩]⟩, ⟨163, [⟨0,162⟩, ⟨190,393⟩]⟩,
    ⟨155, [⟨0,156⟩, ⟨185,395⟩]⟩, ⟨148, [⟨0,150⟩, ⟨180,398⟩]⟩,
    ⟨140, [⟨0,143⟩, ⟨175,400⟩]⟩, ⟨131, [⟨0,136⟩, ⟨170,402⟩]⟩,
    ⟨122, [⟨0,128⟩, ⟨165,405⟩]⟩, ⟨113, [⟨0,119⟩, ⟨160,407⟩]⟩,
    ⟨103, [⟨0,109⟩, ⟨155,409⟩]⟩, ⟨92, [⟨0,99⟩, ⟨150,411⟩]⟩,
    ⟨80, [⟨0,87⟩, ⟨146,413⟩]⟩, ⟨67, [⟨0,72⟩, ⟨141,415⟩]⟩,
    ⟨50, [⟨0,54⟩, ⟨137,416⟩]⟩, ⟨26, [⟨0,24⟩, ⟨132,418⟩]⟩,
    ⟨0, [⟨128,420⟩]⟩, ⟨0, [⟨123,421⟩]⟩,
    ⟨0, [⟨119,423⟩]⟩,
    ⟨0, [⟨115,424⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment104_064 : Segment quarter 104 64 96 12051 :=
  Segment.checked 64 96 12051 [
    ⟨0, [⟨110,425⟩]⟩, ⟨0, [⟨106,426⟩]⟩,
    ⟨0, [⟨102,428⟩]⟩, ⟨0, [⟨98,429⟩]⟩,
    ⟨0, [⟨94,430⟩]⟩, ⟨0, [⟨90,431⟩]⟩,
    ⟨0, [⟨86,431⟩]⟩, ⟨0, [⟨82,432⟩]⟩,
    ⟨0, [⟨78,433⟩]⟩, ⟨0, [⟨75,433⟩]⟩,
    ⟨0, [⟨71,434⟩]⟩, ⟨0, [⟨67,434⟩]⟩,
    ⟨0, [⟨64,435⟩]⟩, ⟨0, [⟨60,435⟩]⟩,
    ⟨0, [⟨57,435⟩]⟩, ⟨0, [⟨53,435⟩]⟩,
    ⟨0, [⟨50,435⟩]⟩, ⟨0, [⟨47,435⟩]⟩,
    ⟨0, [⟨44,435⟩]⟩, ⟨0, [⟨40,434⟩]⟩,
    ⟨0, [⟨37,434⟩]⟩, ⟨0, [⟨34,434⟩]⟩,
    ⟨0, [⟨32,433⟩]⟩, ⟨0, [⟨29,432⟩]⟩,
    ⟨0, [⟨26,432⟩]⟩, ⟨0, [⟨24,431⟩]⟩,
    ⟨0, [⟨21,430⟩]⟩, ⟨0, [⟨19,429⟩]⟩,
    ⟨0, [⟨17,428⟩]⟩, ⟨0, [⟨15,427⟩]⟩,
    ⟨0, [⟨13,425⟩]⟩,
    ⟨0, [⟨12,424⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment104_096 : Segment quarter 104 96 128 15704 :=
  Segment.checked 96 128 15704 [
    ⟨0, [⟨11,423⟩]⟩, ⟨0, [⟨10,421⟩]⟩,
    ⟨0, [⟨9,420⟩]⟩, ⟨0, [⟨8,418⟩]⟩,
    ⟨0, [⟨8,416⟩]⟩, ⟨0, [⟨8,414⟩]⟩,
    ⟨31, [⟨8,412⟩]⟩, ⟨50, [⟨8,410⟩]⟩,
    ⟨64, [⟨8,408⟩]⟩, ⟨75, [⟨7,406⟩]⟩,
    ⟨85, [⟨6,404⟩]⟩, ⟨94, [⟨4,401⟩]⟩,
    ⟨102, [⟨0,399⟩]⟩, ⟨110, [⟨0,396⟩]⟩,
    ⟨117, [⟨0,393⟩]⟩, ⟨124, [⟨0,391⟩]⟩,
    ⟨130, [⟨0,388⟩]⟩, ⟨136, [⟨0,385⟩]⟩,
    ⟨141, [⟨0,382⟩]⟩, ⟨147, [⟨0,379⟩]⟩,
    ⟨151, [⟨0,375⟩]⟩, ⟨156, [⟨0,372⟩]⟩,
    ⟨160, [⟨0,369⟩]⟩, ⟨165, [⟨0,365⟩]⟩,
    ⟨168, [⟨0,361⟩]⟩, ⟨172, [⟨0,358⟩]⟩,
    ⟨175, [⟨0,354⟩]⟩, ⟨178, [⟨0,350⟩]⟩,
    ⟨181, [⟨0,346⟩]⟩, ⟨184, [⟨0,342⟩]⟩,
    ⟨186, [⟨0,338⟩]⟩,
    ⟨188, [⟨0,333⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment104_128 : Segment quarter 104 128 160 12842 :=
  Segment.checked 128 160 12842 [
    ⟨190, [⟨0,329⟩]⟩, ⟨192, [⟨0,324⟩]⟩,
    ⟨193, [⟨0,320⟩]⟩, ⟨194, [⟨0,315⟩]⟩,
    ⟨195, [⟨0,310⟩]⟩, ⟨196, [⟨0,305⟩]⟩,
    ⟨196, [⟨0,300⟩]⟩, ⟨196, [⟨0,295⟩]⟩,
    ⟨195, [⟨0,289⟩]⟩, ⟨195, [⟨0,284⟩]⟩,
    ⟨194, [⟨0,278⟩]⟩, ⟨192, [⟨0,272⟩]⟩,
    ⟨191, [⟨0,266⟩]⟩, ⟨189, [⟨0,260⟩]⟩,
    ⟨187, [⟨0,254⟩]⟩, ⟨184, [⟨0,248⟩]⟩,
    ⟨181, [⟨0,241⟩]⟩, ⟨178, [⟨0,234⟩]⟩,
    ⟨175, [⟨0,227⟩]⟩, ⟨171, [⟨0,220⟩]⟩,
    ⟨166, [⟨0,212⟩]⟩, ⟨162, [⟨0,204⟩]⟩,
    ⟨157, [⟨0,196⟩]⟩, ⟨151, [⟨0,187⟩]⟩,
    ⟨145, [⟨0,178⟩]⟩, ⟨139, [⟨0,169⟩]⟩,
    ⟨131, [⟨0,159⟩]⟩, ⟨123, [⟨0,148⟩]⟩,
    ⟨115, [⟨0,137⟩]⟩, ⟨105, [⟨0,124⟩]⟩,
    ⟨94, [⟨0,110⟩]⟩,
    ⟨81, [⟨0,94⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment104_160 : Segment quarter 104 160 192 232 :=
  Segment.checked 160 192 232 [
    ⟨65, [⟨0,75⟩]⟩, ⟨43, [⟨0,49⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment104_192 : Segment quarter 104 192 224 0 :=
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
theorem segment104_224 : Segment quarter 104 224 256 0 :=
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
theorem segment104_256 : Segment quarter 104 256 288 69 :=
  Segment.checked 256 288 69 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨9, []⟩, ⟨17, []⟩,
    ⟨20, []⟩, ⟨16, []⟩,
    ⟨7, []⟩, ⟨0, []⟩,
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
theorem segment104_288 : Segment quarter 104 288 320 0 :=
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
theorem segment104_320 : Segment quarter 104 320 352 0 :=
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
theorem segment104_352 : Segment quarter 104 352 384 4377 :=
  Segment.checked 352 384 4377 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨50, [⟨0,57⟩]⟩,
    ⟨71, [⟨0,82⟩]⟩, ⟨87, [⟨0,101⟩]⟩,
    ⟨101, [⟨0,117⟩]⟩, ⟨112, [⟨0,131⟩]⟩,
    ⟨123, [⟨0,144⟩]⟩, ⟨132, [⟨0,156⟩]⟩,
    ⟨141, [⟨0,167⟩]⟩, ⟨149, [⟨0,177⟩]⟩,
    ⟨156, [⟨0,187⟩]⟩, ⟨163, [⟨0,196⟩]⟩,
    ⟨169, [⟨0,205⟩]⟩, ⟨175, [⟨0,213⟩]⟩,
    ⟨180, [⟨0,221⟩]⟩,
    ⟨185, [⟨0,229⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment104_384 : Segment quarter 104 384 416 17315 :=
  Segment.checked 384 416 17315 [
    ⟨190, [⟨0,237⟩]⟩, ⟨194, [⟨0,244⟩]⟩,
    ⟨198, [⟨0,251⟩]⟩, ⟨202, [⟨0,258⟩]⟩,
    ⟨206, [⟨0,265⟩]⟩, ⟨209, [⟨0,271⟩]⟩,
    ⟨212, [⟨0,278⟩]⟩, ⟨214, [⟨0,284⟩]⟩,
    ⟨217, [⟨0,290⟩]⟩, ⟨219, [⟨0,296⟩]⟩,
    ⟨220, [⟨0,302⟩]⟩, ⟨222, [⟨0,308⟩]⟩,
    ⟨223, [⟨0,313⟩]⟩, ⟨224, [⟨0,318⟩]⟩,
    ⟨225, [⟨0,324⟩]⟩, ⟨225, [⟨0,329⟩]⟩,
    ⟨226, [⟨0,334⟩]⟩, ⟨225, [⟨0,339⟩]⟩,
    ⟨225, [⟨0,344⟩]⟩, ⟨224, [⟨0,349⟩]⟩,
    ⟨223, [⟨0,353⟩]⟩, ⟨222, [⟨0,358⟩]⟩,
    ⟨221, [⟨0,362⟩]⟩, ⟨219, [⟨0,367⟩]⟩,
    ⟨218, [⟨0,371⟩]⟩, ⟨216, [⟨0,375⟩]⟩,
    ⟨214, [⟨0,379⟩]⟩, ⟨211, [⟨0,383⟩]⟩,
    ⟨209, [⟨0,387⟩]⟩, ⟨206, [⟨0,391⟩]⟩,
    ⟨203, [⟨0,395⟩]⟩,
    ⟨200, [⟨0,398⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment104_416 : Segment quarter 104 416 448 17339 :=
  Segment.checked 416 448 17339 [
    ⟨196, [⟨0,402⟩]⟩, ⟨193, [⟨0,405⟩]⟩,
    ⟨189, [⟨0,409⟩]⟩, ⟨185, [⟨0,412⟩]⟩,
    ⟨181, [⟨0,415⟩]⟩, ⟨176, [⟨0,418⟩]⟩,
    ⟨172, [⟨0,421⟩]⟩, ⟨167, [⟨0,424⟩]⟩,
    ⟨162, [⟨0,427⟩]⟩, ⟨157, [⟨0,430⟩]⟩,
    ⟨151, [⟨0,433⟩]⟩, ⟨146, [⟨0,435⟩]⟩,
    ⟨140, [⟨0,438⟩]⟩, ⟨134, [⟨0,440⟩]⟩,
    ⟨127, [⟨0,443⟩]⟩, ⟨121, [⟨0,445⟩]⟩,
    ⟨114, [⟨0,447⟩]⟩, ⟨106, [⟨0,449⟩]⟩,
    ⟨99, [⟨0,451⟩]⟩, ⟨91, [⟨4,453⟩]⟩,
    ⟨82, [⟨7,455⟩]⟩, ⟨72, [⟨9,457⟩]⟩,
    ⟨62, [⟨9,459⟩]⟩, ⟨50, [⟨10,460⟩]⟩,
    ⟨34, [⟨10,462⟩]⟩, ⟨0, [⟨10,464⟩]⟩,
    ⟨0, [⟨10,465⟩]⟩, ⟨0, [⟨10,466⟩]⟩,
    ⟨0, [⟨11,467⟩]⟩, ⟨0, [⟨12,468⟩]⟩,
    ⟨0, [⟨12,470⟩]⟩,
    ⟨0, [⟨14,470⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment104_448 : Segment quarter 104 448 480 14319 :=
  Segment.checked 448 480 14319 [
    ⟨0, [⟨15,471⟩]⟩, ⟨0, [⟨17,472⟩]⟩,
    ⟨0, [⟨19,473⟩]⟩, ⟨0, [⟨21,473⟩]⟩,
    ⟨0, [⟨24,474⟩]⟩, ⟨0, [⟨26,474⟩]⟩,
    ⟨0, [⟨29,475⟩]⟩, ⟨0, [⟨32,475⟩]⟩,
    ⟨0, [⟨35,475⟩]⟩, ⟨0, [⟨38,476⟩]⟩,
    ⟨0, [⟨41,476⟩]⟩, ⟨0, [⟨44,475⟩]⟩,
    ⟨0, [⟨48,475⟩]⟩, ⟨0, [⟨51,475⟩]⟩,
    ⟨0, [⟨55,475⟩]⟩, ⟨0, [⟨59,474⟩]⟩,
    ⟨0, [⟨63,474⟩]⟩, ⟨0, [⟨67,473⟩]⟩,
    ⟨0, [⟨71,473⟩]⟩, ⟨0, [⟨75,472⟩]⟩,
    ⟨0, [⟨79,471⟩]⟩, ⟨0, [⟨84,470⟩]⟩,
    ⟨0, [⟨88,469⟩]⟩, ⟨27, [⟨0,19⟩, ⟨93,468⟩]⟩,
    ⟨46, [⟨0,44⟩, ⟨98,467⟩]⟩, ⟨60, [⟨0,59⟩, ⟨104,466⟩]⟩,
    ⟨72, [⟨0,70⟩, ⟨109,465⟩]⟩, ⟨82, [⟨0,80⟩, ⟨115,464⟩]⟩,
    ⟨92, [⟨0,88⟩, ⟨120,462⟩]⟩, ⟨101, [⟨0,95⟩, ⟨126,461⟩]⟩,
    ⟨110, [⟨0,101⟩, ⟨131,459⟩]⟩,
    ⟨118, [⟨0,108⟩, ⟨136,458⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment104_480 : Segment quarter 104 480 512 20219 :=
  Segment.checked 480 512 20219 [
    ⟨126, [⟨0,114⟩, ⟨141,456⟩]⟩, ⟨134, [⟨0,119⟩, ⟨146,455⟩]⟩,
    ⟨141, [⟨0,125⟩, ⟨150,453⟩]⟩, ⟨149, [⟨0,131⟩, ⟨153,451⟩]⟩,
    ⟨156, [⟨0,137⟩, ⟨156,449⟩]⟩, ⟨162, [⟨0,143⟩, ⟨156,447⟩]⟩,
    ⟨169, [⟨0,151⟩, ⟨156,168⟩, ⟨168,445⟩]⟩, ⟨176, [⟨0,156⟩, ⟨156,168⟩, ⟨168,443⟩]⟩,
    ⟨182, [⟨0,144⟩, ⟨144,168⟩, ⟨168,192⟩, ⟨192,441⟩]⟩, ⟨188, [⟨0,168⟩, ⟨168,192⟩, ⟨192,438⟩]⟩,
    ⟨194, [⟨0,168⟩, ⟨168,192⟩, ⟨192,436⟩]⟩, ⟨200, [⟨0,168⟩, ⟨168,192⟩, ⟨192,434⟩]⟩,
    ⟨205, [⟨0,144⟩, ⟨144,192⟩, ⟨192,431⟩]⟩, ⟨211, [⟨0,144⟩, ⟨144,192⟩, ⟨192,429⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,288⟩, ⟨288,424⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,240⟩, ⟨240,421⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,240⟩, ⟨240,418⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,240⟩, ⟨240,415⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,240⟩, ⟨240,412⟩]⟩,
    ⟨244, [⟨0,192⟩, ⟨192,240⟩, ⟨240,410⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,240⟩, ⟨240,407⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,240⟩, ⟨240,404⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,400⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,240⟩, ⟨240,397⟩]⟩, ⟨263, [⟨0,240⟩, ⟨240,394⟩]⟩,
    ⟨266, [⟨0,240⟩, ⟨240,391⟩]⟩, ⟨270, [⟨0,240⟩, ⟨240,388⟩]⟩,
    ⟨272, [⟨0,240⟩, ⟨240,384⟩]⟩, ⟨275, [⟨0,240⟩, ⟨240,381⟩]⟩,
    ⟨278, [⟨0,240⟩, ⟨240,377⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,288⟩, ⟨288,374⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row104 : Segment quarter 104 0 512 148983 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment104_000 segment104_032) (Segment.join segment104_064 segment104_096)) (Segment.join (Segment.join segment104_128 segment104_160) (Segment.join segment104_192 segment104_224))) (Segment.join (Segment.join (Segment.join segment104_256 segment104_288) (Segment.join segment104_320 segment104_352)) (Segment.join (Segment.join segment104_384 segment104_416) (Segment.join segment104_448 segment104_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment105_000 : Segment quarter 105 0 32 18941 :=
  Segment.checked 0 32 18941 [
    ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,368⟩]⟩, ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,364⟩]⟩,
    ⟨287, [⟨0,192⟩, ⟨192,288⟩, ⟨288,360⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,353⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,349⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,345⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,341⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,337⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,332⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,328⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,324⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,319⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,314⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,308⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,302⟩]⟩,
    ⟨290, [⟨0,295⟩]⟩, ⟨289, [⟨0,287⟩]⟩,
    ⟨287, [⟨0,280⟩]⟩, ⟨286, [⟨0,275⟩]⟩,
    ⟨284, [⟨0,271⟩]⟩, ⟨282, [⟨0,268⟩]⟩,
    ⟨279, [⟨0,264⟩]⟩, ⟨277, [⟨0,261⟩]⟩,
    ⟨274, [⟨0,257⟩]⟩, ⟨271, [⟨0,254⟩, ⟨300,304⟩]⟩,
    ⟨268, [⟨0,251⟩, ⟨287,316⟩]⟩, ⟨265, [⟨0,247⟩, ⟨281,323⟩]⟩,
    ⟨261, [⟨0,244⟩, ⟨276,329⟩]⟩, ⟨258, [⟨0,240⟩, ⟨271,334⟩]⟩,
    ⟨254, [⟨0,237⟩, ⟨266,339⟩]⟩,
    ⟨250, [⟨0,233⟩, ⟨261,343⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment105_032 : Segment quarter 105 32 64 15462 :=
  Segment.checked 32 64 15462 [
    ⟨246, [⟨0,229⟩, ⟨257,347⟩]⟩, ⟨242, [⟨0,225⟩, ⟨252,351⟩]⟩,
    ⟨237, [⟨0,221⟩, ⟨248,355⟩]⟩, ⟨232, [⟨0,217⟩, ⟨244,359⟩]⟩,
    ⟨227, [⟨0,213⟩, ⟨239,362⟩]⟩, ⟨222, [⟨0,208⟩, ⟨235,366⟩]⟩,
    ⟨217, [⟨0,204⟩, ⟨230,369⟩]⟩, ⟨211, [⟨0,199⟩, ⟨226,372⟩]⟩,
    ⟨206, [⟨0,195⟩, ⟨221,376⟩]⟩, ⟨200, [⟨0,190⟩, ⟨217,379⟩]⟩,
    ⟨194, [⟨0,185⟩, ⟨212,382⟩]⟩, ⟨187, [⟨0,181⟩, ⟨207,384⟩]⟩,
    ⟨181, [⟨0,175⟩, ⟨202,387⟩]⟩, ⟨174, [⟨0,170⟩, ⟨197,390⟩]⟩,
    ⟨167, [⟨0,165⟩, ⟨192,393⟩]⟩, ⟨160, [⟨0,159⟩, ⟨187,395⟩]⟩,
    ⟨152, [⟨0,153⟩, ⟨182,398⟩]⟩, ⟨144, [⟨0,146⟩, ⟨177,400⟩]⟩,
    ⟨136, [⟨0,139⟩, ⟨172,402⟩]⟩, ⟨127, [⟨0,132⟩, ⟨167,405⟩]⟩,
    ⟨118, [⟨0,124⟩, ⟨162,407⟩]⟩, ⟨109, [⟨0,115⟩, ⟨157,409⟩]⟩,
    ⟨98, [⟨0,105⟩, ⟨152,411⟩]⟩, ⟨87, [⟨0,94⟩, ⟨147,413⟩]⟩,
    ⟨75, [⟨0,81⟩, ⟨143,415⟩]⟩, ⟨60, [⟨0,65⟩, ⟨138,417⟩]⟩,
    ⟨42, [⟨0,44⟩, ⟨134,418⟩]⟩, ⟨0, [⟨129,420⟩]⟩,
    ⟨0, [⟨125,422⟩]⟩, ⟨0, [⟨121,423⟩]⟩,
    ⟨0, [⟨116,424⟩]⟩,
    ⟨0, [⟨112,426⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment105_064 : Segment quarter 105 64 96 12141 :=
  Segment.checked 64 96 12141 [
    ⟨0, [⟨108,427⟩]⟩, ⟨0, [⟨104,428⟩]⟩,
    ⟨0, [⟨100,429⟩]⟩, ⟨0, [⟨96,430⟩]⟩,
    ⟨0, [⟨92,431⟩]⟩, ⟨0, [⟨88,432⟩]⟩,
    ⟨0, [⟨84,433⟩]⟩, ⟨0, [⟨80,434⟩]⟩,
    ⟨0, [⟨76,434⟩]⟩, ⟨0, [⟨72,435⟩]⟩,
    ⟨0, [⟨69,435⟩]⟩, ⟨0, [⟨65,436⟩]⟩,
    ⟨0, [⟨61,436⟩]⟩, ⟨0, [⟨58,436⟩]⟩,
    ⟨0, [⟨54,436⟩]⟩, ⟨0, [⟨51,436⟩]⟩,
    ⟨0, [⟨48,436⟩]⟩, ⟨0, [⟨45,436⟩]⟩,
    ⟨0, [⟨41,436⟩]⟩, ⟨0, [⟨38,435⟩]⟩,
    ⟨0, [⟨35,435⟩]⟩, ⟨0, [⟨33,434⟩]⟩,
    ⟨0, [⟨30,434⟩]⟩, ⟨0, [⟨27,433⟩]⟩,
    ⟨0, [⟨25,432⟩]⟩, ⟨0, [⟨22,431⟩]⟩,
    ⟨0, [⟨20,430⟩]⟩, ⟨0, [⟨18,429⟩]⟩,
    ⟨0, [⟨16,428⟩]⟩, ⟨0, [⟨14,427⟩]⟩,
    ⟨0, [⟨12,426⟩]⟩,
    ⟨0, [⟨11,424⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment105_096 : Segment quarter 105 96 128 15826 :=
  Segment.checked 96 128 15826 [
    ⟨0, [⟨10,423⟩]⟩, ⟨0, [⟨9,421⟩]⟩,
    ⟨0, [⟨9,420⟩]⟩, ⟨0, [⟨8,418⟩]⟩,
    ⟨0, [⟨8,416⟩]⟩, ⟨21, [⟨8,414⟩]⟩,
    ⟨44, [⟨8,412⟩]⟩, ⟨59, [⟨8,410⟩]⟩,
    ⟨71, [⟨7,408⟩]⟩, ⟨82, [⟨7,406⟩]⟩,
    ⟨91, [⟨5,403⟩]⟩, ⟨100, [⟨0,401⟩]⟩,
    ⟨107, [⟨0,398⟩]⟩, ⟨115, [⟨0,396⟩]⟩,
    ⟨121, [⟨0,393⟩]⟩, ⟨128, [⟨0,390⟩]⟩,
    ⟨134, [⟨0,387⟩]⟩, ⟨140, [⟨0,384⟩]⟩,
    ⟨145, [⟨0,381⟩]⟩, ⟨150, [⟨0,378⟩]⟩,
    ⟨155, [⟨0,375⟩]⟩, ⟨159, [⟨0,371⟩]⟩,
    ⟨163, [⟨0,368⟩]⟩, ⟨167, [⟨0,364⟩]⟩,
    ⟨171, [⟨0,360⟩]⟩, ⟨174, [⟨0,357⟩]⟩,
    ⟨178, [⟨0,353⟩]⟩, ⟨181, [⟨0,349⟩]⟩,
    ⟨183, [⟨0,345⟩]⟩, ⟨186, [⟨0,341⟩]⟩,
    ⟨188, [⟨0,336⟩]⟩,
    ⟨190, [⟨0,332⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment105_128 : Segment quarter 105 128 160 12713 :=
  Segment.checked 128 160 12713 [
    ⟨192, [⟨0,328⟩]⟩, ⟨193, [⟨0,323⟩]⟩,
    ⟨194, [⟨0,318⟩]⟩, ⟨195, [⟨0,313⟩]⟩,
    ⟨196, [⟨0,308⟩]⟩, ⟨196, [⟨0,303⟩]⟩,
    ⟨197, [⟨0,298⟩]⟩, ⟨196, [⟨0,293⟩]⟩,
    ⟨196, [⟨0,288⟩]⟩, ⟨195, [⟨0,282⟩]⟩,
    ⟨194, [⟨0,276⟩]⟩, ⟨192, [⟨0,270⟩]⟩,
    ⟨191, [⟨0,264⟩]⟩, ⟨188, [⟨0,258⟩]⟩,
    ⟨186, [⟨0,252⟩]⟩, ⟨183, [⟨0,245⟩]⟩,
    ⟨180, [⟨0,238⟩]⟩, ⟨177, [⟨0,231⟩]⟩,
    ⟨173, [⟨0,224⟩]⟩, ⟨169, [⟨0,217⟩]⟩,
    ⟨165, [⟨0,209⟩]⟩, ⟨160, [⟨0,201⟩]⟩,
    ⟨155, [⟨0,193⟩]⟩, ⟨149, [⟨0,184⟩]⟩,
    ⟨143, [⟨0,175⟩]⟩, ⟨136, [⟨0,165⟩]⟩,
    ⟨129, [⟨0,155⟩]⟩, ⟨120, [⟨0,144⟩]⟩,
    ⟨111, [⟨0,132⟩]⟩, ⟨101, [⟨0,119⟩]⟩,
    ⟨89, [⟨0,104⟩]⟩,
    ⟨75, [⟨0,87⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment105_160 : Segment quarter 105 160 192 186 :=
  Segment.checked 160 192 186 [
    ⟨57, [⟨0,66⟩]⟩, ⟨30, [⟨0,33⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment105_192 : Segment quarter 105 192 224 0 :=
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
theorem segment105_224 : Segment quarter 105 224 256 0 :=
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
theorem segment105_256 : Segment quarter 105 256 288 59 :=
  Segment.checked 256 288 59 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨13, []⟩, ⟨18, []⟩,
    ⟨17, []⟩, ⟨11, []⟩,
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
theorem segment105_288 : Segment quarter 105 288 320 0 :=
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
theorem segment105_320 : Segment quarter 105 320 352 0 :=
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
theorem segment105_352 : Segment quarter 105 352 384 4575 :=
  Segment.checked 352 384 4575 [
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
    ⟨127, [⟨0,149⟩]⟩, ⟨136, [⟨0,160⟩]⟩,
    ⟨144, [⟨0,171⟩]⟩, ⟨151, [⟨0,181⟩]⟩,
    ⟨159, [⟨0,190⟩]⟩, ⟨165, [⟨0,199⟩]⟩,
    ⟨171, [⟨0,208⟩]⟩, ⟨177, [⟨0,216⟩]⟩,
    ⟨182, [⟨0,224⟩]⟩,
    ⟨187, [⟨0,232⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment105_384 : Segment quarter 105 384 416 17364 :=
  Segment.checked 384 416 17364 [
    ⟨192, [⟨0,240⟩]⟩, ⟨196, [⟨0,247⟩]⟩,
    ⟨200, [⟨0,254⟩]⟩, ⟨203, [⟨0,261⟩]⟩,
    ⟨207, [⟨0,267⟩]⟩, ⟨210, [⟨0,274⟩]⟩,
    ⟨212, [⟨0,280⟩]⟩, ⟨215, [⟨0,286⟩]⟩,
    ⟨217, [⟨0,292⟩]⟩, ⟨219, [⟨0,298⟩]⟩,
    ⟨221, [⟨0,304⟩]⟩, ⟨222, [⟨0,310⟩]⟩,
    ⟨223, [⟨0,315⟩]⟩, ⟨224, [⟨0,320⟩]⟩,
    ⟨225, [⟨0,326⟩]⟩, ⟨225, [⟨0,331⟩]⟩,
    ⟨225, [⟨0,336⟩]⟩, ⟨225, [⟨0,341⟩]⟩,
    ⟨224, [⟨0,346⟩]⟩, ⟨223, [⟨0,350⟩]⟩,
    ⟨222, [⟨0,355⟩]⟩, ⟨221, [⟨0,359⟩]⟩,
    ⟨220, [⟨0,364⟩]⟩, ⟨218, [⟨0,368⟩]⟩,
    ⟨216, [⟨0,372⟩]⟩, ⟨214, [⟨0,377⟩]⟩,
    ⟨212, [⟨0,381⟩]⟩, ⟨209, [⟨0,385⟩]⟩,
    ⟨207, [⟨0,388⟩]⟩, ⟨204, [⟨0,392⟩]⟩,
    ⟨201, [⟨0,396⟩]⟩,
    ⟨197, [⟨0,400⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment105_416 : Segment quarter 105 416 448 17232 :=
  Segment.checked 416 448 17232 [
    ⟨194, [⟨0,403⟩]⟩, ⟨190, [⟨0,406⟩]⟩,
    ⟨186, [⟨0,410⟩]⟩, ⟨182, [⟨0,413⟩]⟩,
    ⟨178, [⟨0,416⟩]⟩, ⟨173, [⟨0,419⟩]⟩,
    ⟨169, [⟨0,422⟩]⟩, ⟨164, [⟨0,425⟩]⟩,
    ⟨159, [⟨0,428⟩]⟩, ⟨153, [⟨0,431⟩]⟩,
    ⟨148, [⟨0,434⟩]⟩, ⟨142, [⟨0,436⟩]⟩,
    ⟨136, [⟨0,439⟩]⟩, ⟨130, [⟨0,441⟩]⟩,
    ⟨123, [⟨0,443⟩]⟩, ⟨116, [⟨0,446⟩]⟩,
    ⟨109, [⟨0,448⟩]⟩, ⟨101, [⟨0,450⟩]⟩,
    ⟨94, [⟨0,452⟩]⟩, ⟨85, [⟨6,454⟩]⟩,
    ⟨76, [⟨8,456⟩]⟩, ⟨66, [⟨9,457⟩]⟩,
    ⟨54, [⟨10,459⟩]⟩, ⟨40, [⟨10,461⟩]⟩,
    ⟨19, [⟨10,462⟩]⟩, ⟨0, [⟨10,464⟩]⟩,
    ⟨0, [⟨10,465⟩]⟩, ⟨0, [⟨11,466⟩]⟩,
    ⟨0, [⟨11,467⟩]⟩, ⟨0, [⟨12,468⟩]⟩,
    ⟨0, [⟨13,469⟩]⟩,
    ⟨0, [⟨15,470⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment105_448 : Segment quarter 105 448 480 14315 :=
  Segment.checked 448 480 14315 [
    ⟨0, [⟨16,471⟩]⟩, ⟨0, [⟨18,472⟩]⟩,
    ⟨0, [⟨20,472⟩]⟩, ⟨0, [⟨23,473⟩]⟩,
    ⟨0, [⟨25,474⟩]⟩, ⟨0, [⟨28,474⟩]⟩,
    ⟨0, [⟨31,474⟩]⟩, ⟨0, [⟨34,475⟩]⟩,
    ⟨0, [⟨37,475⟩]⟩, ⟨0, [⟨40,475⟩]⟩,
    ⟨0, [⟨43,475⟩]⟩, ⟨0, [⟨46,475⟩]⟩,
    ⟨0, [⟨50,474⟩]⟩, ⟨0, [⟨54,474⟩]⟩,
    ⟨0, [⟨57,474⟩]⟩, ⟨0, [⟨61,473⟩]⟩,
    ⟨0, [⟨65,473⟩]⟩, ⟨0, [⟨69,472⟩]⟩,
    ⟨0, [⟨73,472⟩]⟩, ⟨0, [⟨77,471⟩]⟩,
    ⟨0, [⟨82,470⟩]⟩, ⟨0, [⟨86,469⟩]⟩,
    ⟨0, [⟨91,468⟩]⟩, ⟨36, [⟨0,32⟩, ⟨96,467⟩]⟩,
    ⟨52, [⟨0,51⟩, ⟨101,466⟩]⟩, ⟨65, [⟨0,64⟩, ⟨106,465⟩]⟩,
    ⟨76, [⟨0,75⟩, ⟨112,464⟩]⟩, ⟨87, [⟨0,84⟩, ⟨117,462⟩]⟩,
    ⟨96, [⟨0,91⟩, ⟨123,461⟩]⟩, ⟨105, [⟨0,98⟩, ⟨128,459⟩]⟩,
    ⟨114, [⟨0,105⟩, ⟨134,458⟩]⟩,
    ⟨122, [⟨0,111⟩, ⟨139,456⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment105_480 : Segment quarter 105 480 512 20231 :=
  Segment.checked 480 512 20231 [
    ⟨130, [⟨0,117⟩, ⟨144,455⟩]⟩, ⟨137, [⟨0,122⟩, ⟨148,453⟩]⟩,
    ⟨145, [⟨0,128⟩, ⟨152,451⟩]⟩, ⟨152, [⟨0,134⟩, ⟨156,449⟩]⟩,
    ⟨159, [⟨0,140⟩, ⟨158,447⟩]⟩, ⟨166, [⟨0,146⟩, ⟨158,168⟩, ⟨168,445⟩]⟩,
    ⟨172, [⟨0,156⟩, ⟨156,162⟩, ⟨162,192⟩, ⟨192,443⟩]⟩, ⟨178, [⟨0,156⟩, ⟨156,168⟩, ⟨168,441⟩]⟩,
    ⟨185, [⟨0,144⟩, ⟨144,168⟩, ⟨168,192⟩, ⟨192,439⟩]⟩, ⟨191, [⟨0,168⟩, ⟨168,192⟩, ⟨192,436⟩]⟩,
    ⟨197, [⟨0,168⟩, ⟨168,192⟩, ⟨192,434⟩]⟩, ⟨202, [⟨0,168⟩, ⟨168,192⟩, ⟨192,432⟩]⟩,
    ⟨208, [⟨0,144⟩, ⟨144,192⟩, ⟨192,429⟩]⟩, ⟨213, [⟨0,144⟩, ⟨144,192⟩, ⟨192,427⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,288⟩, ⟨288,424⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,240⟩, ⟨240,421⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,240⟩, ⟨240,419⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,240⟩, ⟨240,416⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,240⟩, ⟨240,413⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,240⟩, ⟨240,410⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,240⟩, ⟨240,407⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,240⟩, ⟨240,404⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,240⟩, ⟨240,401⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,240⟩, ⟨240,398⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,240⟩, ⟨240,395⟩]⟩, ⟨265, [⟨0,240⟩, ⟨240,392⟩]⟩,
    ⟨268, [⟨0,240⟩, ⟨240,388⟩]⟩, ⟨271, [⟨0,240⟩, ⟨240,385⟩]⟩,
    ⟨274, [⟨0,240⟩, ⟨240,382⟩]⟩, ⟨276, [⟨0,240⟩, ⟨240,378⟩]⟩,
    ⟨279, [⟨0,240⟩, ⟨240,375⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,288⟩, ⟨288,371⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row105 : Segment quarter 105 0 512 149045 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment105_000 segment105_032) (Segment.join segment105_064 segment105_096)) (Segment.join (Segment.join segment105_128 segment105_160) (Segment.join segment105_192 segment105_224))) (Segment.join (Segment.join (Segment.join segment105_256 segment105_288) (Segment.join segment105_320 segment105_352)) (Segment.join (Segment.join segment105_384 segment105_416) (Segment.join segment105_448 segment105_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment106_000 : Segment quarter 106 0 32 18901 :=
  Segment.checked 0 32 18901 [
    ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,365⟩]⟩, ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,361⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,357⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,346⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,342⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,338⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,334⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,329⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,325⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,320⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,315⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,310⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,303⟩]⟩, ⟨291, [⟨0,295⟩]⟩,
    ⟨290, [⟨0,287⟩]⟩, ⟨288, [⟨0,281⟩]⟩,
    ⟨287, [⟨0,276⟩]⟩, ⟨285, [⟨0,272⟩]⟩,
    ⟨283, [⟨0,268⟩]⟩, ⟨281, [⟨0,265⟩]⟩,
    ⟨278, [⟨0,262⟩]⟩, ⟨276, [⟨0,258⟩]⟩,
    ⟨273, [⟨0,255⟩]⟩, ⟨270, [⟨0,252⟩, ⟨289,316⟩]⟩,
    ⟨267, [⟨0,249⟩, ⟨282,323⟩]⟩, ⟨263, [⟨0,245⟩, ⟨277,329⟩]⟩,
    ⟨260, [⟨0,242⟩, ⟨272,334⟩]⟩, ⟨256, [⟨0,238⟩, ⟨267,338⟩]⟩,
    ⟨252, [⟨0,234⟩, ⟨262,343⟩]⟩,
    ⟨248, [⟨0,231⟩, ⟨258,347⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment106_032 : Segment quarter 106 32 64 15448 :=
  Segment.checked 32 64 15448 [
    ⟨244, [⟨0,227⟩, ⟨254,351⟩]⟩, ⟨240, [⟨0,223⟩, ⟨249,355⟩]⟩,
    ⟨235, [⟨0,219⟩, ⟨245,359⟩]⟩, ⟨230, [⟨0,214⟩, ⟨241,362⟩]⟩,
    ⟨225, [⟨0,210⟩, ⟨236,366⟩]⟩, ⟨220, [⟨0,206⟩, ⟨232,369⟩]⟩,
    ⟨214, [⟨0,201⟩, ⟨228,372⟩]⟩, ⟨209, [⟨0,197⟩, ⟨223,376⟩]⟩,
    ⟨203, [⟨0,192⟩, ⟨218,379⟩]⟩, ⟨197, [⟨0,187⟩, ⟨214,382⟩]⟩,
    ⟨191, [⟨0,183⟩, ⟨209,384⟩]⟩, ⟨184, [⟨0,178⟩, ⟨204,387⟩]⟩,
    ⟨178, [⟨0,173⟩, ⟨199,390⟩]⟩, ⟨171, [⟨0,167⟩, ⟨194,393⟩]⟩,
    ⟨164, [⟨0,162⟩, ⟨189,395⟩]⟩, ⟨156, [⟨0,156⟩, ⟨184,398⟩]⟩,
    ⟨149, [⟨0,150⟩, ⟨179,400⟩]⟩, ⟨141, [⟨0,143⟩, ⟨174,403⟩]⟩,
    ⟨132, [⟨0,136⟩, ⟨169,405⟩]⟩, ⟨124, [⟨0,128⟩, ⟨164,407⟩]⟩,
    ⟨114, [⟨0,120⟩, ⟨159,409⟩]⟩, ⟨105, [⟨0,111⟩, ⟨154,411⟩]⟩,
    ⟨94, [⟨0,100⟩, ⟨149,413⟩]⟩, ⟨82, [⟨0,89⟩, ⟨145,415⟩]⟩,
    ⟨69, [⟨0,75⟩, ⟨140,417⟩]⟩, ⟨54, [⟨0,58⟩, ⟨135,419⟩]⟩,
    ⟨32, [⟨0,32⟩, ⟨131,420⟩]⟩, ⟨0, [⟨126,422⟩]⟩,
    ⟨0, [⟨122,423⟩]⟩, ⟨0, [⟨118,425⟩]⟩,
    ⟨0, [⟨114,426⟩]⟩,
    ⟨0, [⟨109,428⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment106_064 : Segment quarter 106 64 96 12244 :=
  Segment.checked 64 96 12244 [
    ⟨0, [⟨105,429⟩]⟩, ⟨0, [⟨101,430⟩]⟩,
    ⟨0, [⟨97,431⟩]⟩, ⟨0, [⟨93,432⟩]⟩,
    ⟨0, [⟨89,433⟩]⟩, ⟨0, [⟨85,434⟩]⟩,
    ⟨0, [⟨81,434⟩]⟩, ⟨0, [⟨77,435⟩]⟩,
    ⟨0, [⟨74,436⟩]⟩, ⟨0, [⟨70,436⟩]⟩,
    ⟨0, [⟨66,436⟩]⟩, ⟨0, [⟨63,437⟩]⟩,
    ⟨0, [⟨59,437⟩]⟩, ⟨0, [⟨56,437⟩]⟩,
    ⟨0, [⟨52,437⟩]⟩, ⟨0, [⟨49,437⟩]⟩,
    ⟨0, [⟨46,437⟩]⟩, ⟨0, [⟨43,437⟩]⟩,
    ⟨0, [⟨39,436⟩]⟩, ⟨0, [⟨36,436⟩]⟩,
    ⟨0, [⟨34,436⟩]⟩, ⟨0, [⟨31,435⟩]⟩,
    ⟨0, [⟨28,434⟩]⟩, ⟨0, [⟨25,434⟩]⟩,
    ⟨0, [⟨23,433⟩]⟩, ⟨0, [⟨21,432⟩]⟩,
    ⟨0, [⟨18,431⟩]⟩, ⟨0, [⟨16,430⟩]⟩,
    ⟨0, [⟨14,429⟩]⟩, ⟨0, [⟨13,427⟩]⟩,
    ⟨0, [⟨11,426⟩]⟩,
    ⟨0, [⟨10,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment106_096 : Segment quarter 106 96 128 15929 :=
  Segment.checked 96 128 15929 [
    ⟨0, [⟨9,423⟩]⟩, ⟨0, [⟨9,421⟩]⟩,
    ⟨0, [⟨8,420⟩]⟩, ⟨0, [⟨8,418⟩]⟩,
    ⟨0, [⟨8,416⟩]⟩, ⟨38, [⟨8,414⟩]⟩,
    ⟨55, [⟨8,412⟩]⟩, ⟨68, [⟨8,410⟩]⟩,
    ⟨78, [⟨7,408⟩]⟩, ⟨88, [⟨6,405⟩]⟩,
    ⟨97, [⟨2,403⟩]⟩, ⟨105, [⟨0,400⟩]⟩,
    ⟨112, [⟨0,398⟩]⟩, ⟨119, [⟨0,395⟩]⟩,
    ⟨126, [⟨0,392⟩]⟩, ⟨132, [⟨0,389⟩]⟩,
    ⟨138, [⟨0,386⟩]⟩, ⟨143, [⟨0,383⟩]⟩,
    ⟨148, [⟨0,380⟩]⟩, ⟨153, [⟨0,377⟩]⟩,
    ⟨158, [⟨0,374⟩]⟩, ⟨162, [⟨0,370⟩]⟩,
    ⟨166, [⟨0,367⟩]⟩, ⟨170, [⟨0,363⟩]⟩,
    ⟨173, [⟨0,359⟩]⟩, ⟨177, [⟨0,356⟩]⟩,
    ⟨180, [⟨0,352⟩]⟩, ⟨183, [⟨0,348⟩]⟩,
    ⟨185, [⟨0,344⟩]⟩, ⟨187, [⟨0,339⟩]⟩,
    ⟨190, [⟨0,335⟩]⟩,
    ⟨191, [⟨0,331⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment106_128 : Segment quarter 106 128 160 12579 :=
  Segment.checked 128 160 12579 [
    ⟨193, [⟨0,326⟩]⟩, ⟨194, [⟨0,321⟩]⟩,
    ⟨195, [⟨0,317⟩]⟩, ⟨196, [⟨0,312⟩]⟩,
    ⟨197, [⟨0,307⟩]⟩, ⟨197, [⟨0,302⟩]⟩,
    ⟨197, [⟨0,296⟩]⟩, ⟨197, [⟨0,291⟩]⟩,
    ⟨196, [⟨0,286⟩]⟩, ⟨195, [⟨0,280⟩]⟩,
    ⟨194, [⟨0,274⟩]⟩, ⟨192, [⟨0,268⟩]⟩,
    ⟨190, [⟨0,262⟩]⟩, ⟨188, [⟨0,256⟩]⟩,
    ⟨185, [⟨0,249⟩]⟩, ⟨183, [⟨0,243⟩]⟩,
    ⟨179, [⟨0,236⟩]⟩, ⟨176, [⟨0,229⟩]⟩,
    ⟨172, [⟨0,222⟩]⟩, ⟨168, [⟨0,214⟩]⟩,
    ⟨163, [⟨0,206⟩]⟩, ⟨158, [⟨0,198⟩]⟩,
    ⟨153, [⟨0,189⟩]⟩, ⟨147, [⟨0,180⟩]⟩,
    ⟨140, [⟨0,171⟩]⟩, ⟨133, [⟨0,161⟩]⟩,
    ⟨125, [⟨0,151⟩]⟩, ⟨117, [⟨0,139⟩]⟩,
    ⟨107, [⟨0,127⟩]⟩, ⟨96, [⟨0,113⟩]⟩,
    ⟨84, [⟨0,98⟩]⟩,
    ⟨69, [⟨0,79⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment106_160 : Segment quarter 106 160 192 103 :=
  Segment.checked 160 192 103 [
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
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment106_192 : Segment quarter 106 192 224 0 :=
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
theorem segment106_224 : Segment quarter 106 224 256 0 :=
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
theorem segment106_256 : Segment quarter 106 256 288 49 :=
  Segment.checked 256 288 49 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨4, []⟩,
    ⟨15, []⟩, ⟨17, []⟩,
    ⟨13, []⟩, ⟨0, []⟩,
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
theorem segment106_288 : Segment quarter 106 288 320 0 :=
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
theorem segment106_320 : Segment quarter 106 320 352 0 :=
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
theorem segment106_352 : Segment quarter 106 352 384 4728 :=
  Segment.checked 352 384 4728 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨68, [⟨0,78⟩]⟩,
    ⟨84, [⟨0,98⟩]⟩, ⟨98, [⟨0,114⟩]⟩,
    ⟨110, [⟨0,129⟩]⟩, ⟨121, [⟨0,142⟩]⟩,
    ⟨130, [⟨0,153⟩]⟩, ⟨139, [⟨0,164⟩]⟩,
    ⟨147, [⟨0,175⟩]⟩, ⟨154, [⟨0,185⟩]⟩,
    ⟨161, [⟨0,194⟩]⟩, ⟨167, [⟨0,203⟩]⟩,
    ⟨173, [⟨0,211⟩]⟩, ⟨179, [⟨0,220⟩]⟩,
    ⟨184, [⟨0,227⟩]⟩,
    ⟨189, [⟨0,235⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment106_384 : Segment quarter 106 384 416 17403 :=
  Segment.checked 384 416 17403 [
    ⟨193, [⟨0,242⟩]⟩, ⟨197, [⟨0,250⟩]⟩,
    ⟨201, [⟨0,257⟩]⟩, ⟨204, [⟨0,263⟩]⟩,
    ⟨207, [⟨0,270⟩]⟩, ⟨210, [⟨0,276⟩]⟩,
    ⟨213, [⟨0,283⟩]⟩, ⟨215, [⟨0,289⟩]⟩,
    ⟨217, [⟨0,295⟩]⟩, ⟨219, [⟨0,300⟩]⟩,
    ⟨221, [⟨0,306⟩]⟩, ⟨222, [⟨0,312⟩]⟩,
    ⟨223, [⟨0,317⟩]⟩, ⟨224, [⟨0,322⟩]⟩,
    ⟨224, [⟨0,328⟩]⟩, ⟨224, [⟨0,333⟩]⟩,
    ⟨224, [⟨0,338⟩]⟩, ⟨224, [⟨0,343⟩]⟩,
    ⟨223, [⟨0,347⟩]⟩, ⟨222, [⟨0,352⟩]⟩,
    ⟨221, [⟨0,357⟩]⟩, ⟨220, [⟨0,361⟩]⟩,
    ⟨218, [⟨0,365⟩]⟩, ⟨216, [⟨0,370⟩]⟩,
    ⟨215, [⟨0,374⟩]⟩, ⟨212, [⟨0,378⟩]⟩,
    ⟨210, [⟨0,382⟩]⟩, ⟨207, [⟨0,386⟩]⟩,
    ⟨205, [⟨0,390⟩]⟩, ⟨202, [⟨0,393⟩]⟩,
    ⟨198, [⟨0,397⟩]⟩,
    ⟨195, [⟨0,401⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment106_416 : Segment quarter 106 416 448 17102 :=
  Segment.checked 416 448 17102 [
    ⟨191, [⟨0,404⟩]⟩, ⟨188, [⟨0,408⟩]⟩,
    ⟨184, [⟨0,411⟩]⟩, ⟨179, [⟨0,414⟩]⟩,
    ⟨175, [⟨0,417⟩]⟩, ⟨170, [⟨0,420⟩]⟩,
    ⟨165, [⟨0,423⟩]⟩, ⟨160, [⟨0,426⟩]⟩,
    ⟨155, [⟨0,429⟩]⟩, ⟨150, [⟨0,432⟩]⟩,
    ⟨144, [⟨0,434⟩]⟩, ⟨138, [⟨0,437⟩]⟩,
    ⟨132, [⟨0,439⟩]⟩, ⟨125, [⟨0,442⟩]⟩,
    ⟨119, [⟨0,444⟩]⟩, ⟨112, [⟨0,446⟩]⟩,
    ⟨104, [⟨0,448⟩]⟩, ⟨96, [⟨0,450⟩]⟩,
    ⟨88, [⟨5,452⟩]⟩, ⟨79, [⟨8,454⟩]⟩,
    ⟨69, [⟨9,456⟩]⟩, ⟨58, [⟨9,458⟩]⟩,
    ⟨45, [⟨10,459⟩]⟩, ⟨28, [⟨10,461⟩]⟩,
    ⟨0, [⟨10,462⟩]⟩, ⟨0, [⟨10,464⟩]⟩,
    ⟨0, [⟨10,465⟩]⟩, ⟨0, [⟨11,466⟩]⟩,
    ⟨0, [⟨12,467⟩]⟩, ⟨0, [⟨13,468⟩]⟩,
    ⟨0, [⟨14,469⟩]⟩,
    ⟨0, [⟨16,470⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment106_448 : Segment quarter 106 448 480 14323 :=
  Segment.checked 448 480 14323 [
    ⟨0, [⟨18,471⟩]⟩, ⟨0, [⟨20,471⟩]⟩,
    ⟨0, [⟨22,472⟩]⟩, ⟨0, [⟨24,473⟩]⟩,
    ⟨0, [⟨27,473⟩]⟩, ⟨0, [⟨30,473⟩]⟩,
    ⟨0, [⟨33,474⟩]⟩, ⟨0, [⟨35,474⟩]⟩,
    ⟨0, [⟨39,474⟩]⟩, ⟨0, [⟨42,474⟩]⟩,
    ⟨0, [⟨45,474⟩]⟩, ⟨0, [⟨49,474⟩]⟩,
    ⟨0, [⟨52,474⟩]⟩, ⟨0, [⟨56,473⟩]⟩,
    ⟨0, [⟨60,473⟩]⟩, ⟨0, [⟨63,472⟩]⟩,
    ⟨0, [⟨67,472⟩]⟩, ⟨0, [⟨71,471⟩]⟩,
    ⟨0, [⟨76,471⟩]⟩, ⟨0, [⟨80,470⟩]⟩,
    ⟨0, [⟨84,469⟩]⟩, ⟨0, [⟨89,468⟩]⟩,
    ⟨22, [⟨0,9⟩, ⟨94,467⟩]⟩, ⟨43, [⟨0,41⟩, ⟨99,466⟩]⟩,
    ⟨58, [⟨0,57⟩, ⟨104,465⟩]⟩, ⟨70, [⟨0,69⟩, ⟨109,464⟩]⟩,
    ⟨81, [⟨0,79⟩, ⟨115,462⟩]⟩, ⟨91, [⟨0,87⟩, ⟨120,461⟩]⟩,
    ⟨100, [⟨0,95⟩, ⟨126,459⟩]⟩, ⟨109, [⟨0,102⟩, ⟨131,458⟩]⟩,
    ⟨117, [⟨0,108⟩, ⟨136,456⟩]⟩,
    ⟨125, [⟨0,114⟩, ⟨141,455⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment106_480 : Segment quarter 106 480 512 20242 :=
  Segment.checked 480 512 20242 [
    ⟨133, [⟨0,119⟩, ⟨146,453⟩]⟩, ⟨141, [⟨0,125⟩, ⟨150,451⟩]⟩,
    ⟨148, [⟨0,131⟩, ⟨154,449⟩]⟩, ⟨155, [⟨0,137⟩, ⟨158,447⟩]⟩,
    ⟨162, [⟨0,143⟩, ⟨160,445⟩]⟩, ⟨169, [⟨0,149⟩, ⟨160,168⟩, ⟨168,443⟩]⟩,
    ⟨175, [⟨0,156⟩, ⟨156,162⟩, ⟨162,168⟩, ⟨168,441⟩]⟩, ⟨181, [⟨0,156⟩, ⟨156,168⟩, ⟨168,192⟩, ⟨192,439⟩]⟩,
    ⟨188, [⟨0,168⟩, ⟨168,192⟩, ⟨192,437⟩]⟩, ⟨194, [⟨0,168⟩, ⟨168,192⟩, ⟨192,434⟩]⟩,
    ⟨199, [⟨0,168⟩, ⟨168,192⟩, ⟨192,432⟩]⟩, ⟨205, [⟨0,168⟩, ⟨168,192⟩, ⟨192,430⟩]⟩,
    ⟨210, [⟨0,144⟩, ⟨144,192⟩, ⟨192,427⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,288⟩, ⟨288,425⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,240⟩, ⟨240,422⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,240⟩, ⟨240,419⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,240⟩, ⟨240,417⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,240⟩, ⟨240,414⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,240⟩, ⟨240,411⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,240⟩, ⟨240,408⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,240⟩, ⟨240,405⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,240⟩, ⟨240,402⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,399⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,240⟩, ⟨240,396⟩]⟩,
    ⟨263, [⟨0,240⟩, ⟨240,392⟩]⟩, ⟨266, [⟨0,240⟩, ⟨240,389⟩]⟩,
    ⟨269, [⟨0,240⟩, ⟨240,386⟩]⟩, ⟨272, [⟨0,240⟩, ⟨240,383⟩]⟩,
    ⟨275, [⟨0,240⟩, ⟨240,379⟩]⟩, ⟨278, [⟨0,240⟩, ⟨240,376⟩]⟩,
    ⟨280, [⟨0,240⟩, ⟨240,360⟩, ⟨360,372⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,288⟩, ⟨288,369⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row106 : Segment quarter 106 0 512 149051 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment106_000 segment106_032) (Segment.join segment106_064 segment106_096)) (Segment.join (Segment.join segment106_128 segment106_160) (Segment.join segment106_192 segment106_224))) (Segment.join (Segment.join (Segment.join segment106_256 segment106_288) (Segment.join segment106_320 segment106_352)) (Segment.join (Segment.join segment106_384 segment106_416) (Segment.join segment106_448 segment106_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment107_000 : Segment quarter 107 0 32 18858 :=
  Segment.checked 0 32 18858 [
    ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,362⟩]⟩, ⟨287, [⟨0,192⟩, ⟨192,288⟩, ⟨288,358⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,355⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,343⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,339⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,335⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,330⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,326⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,321⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,316⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,311⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,304⟩]⟩,
    ⟨292, [⟨0,295⟩, ⟨295,296⟩]⟩, ⟨290, [⟨0,287⟩]⟩,
    ⟨289, [⟨0,281⟩]⟩, ⟨288, [⟨0,276⟩]⟩,
    ⟨286, [⟨0,272⟩]⟩, ⟨284, [⟨0,269⟩]⟩,
    ⟨282, [⟨0,265⟩]⟩, ⟨279, [⟨0,262⟩]⟩,
    ⟨277, [⟨0,259⟩]⟩, ⟨274, [⟨0,256⟩]⟩,
    ⟨271, [⟨0,253⟩, ⟨290,316⟩]⟩, ⟨268, [⟨0,250⟩, ⟨283,323⟩]⟩,
    ⟨265, [⟨0,246⟩, ⟨278,329⟩]⟩, ⟨262, [⟨0,243⟩, ⟨273,334⟩]⟩,
    ⟨258, [⟨0,240⟩, ⟨268,338⟩]⟩, ⟨254, [⟨0,236⟩, ⟨264,343⟩]⟩,
    ⟨250, [⟨0,232⟩, ⟨259,347⟩]⟩,
    ⟨246, [⟨0,228⟩, ⟨255,351⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment107_032 : Segment quarter 107 32 64 15401 :=
  Segment.checked 32 64 15401 [
    ⟨242, [⟨0,224⟩, ⟨251,355⟩]⟩, ⟨237, [⟨0,220⟩, ⟨246,358⟩]⟩,
    ⟨233, [⟨0,216⟩, ⟨242,362⟩]⟩, ⟨228, [⟨0,212⟩, ⟨238,366⟩]⟩,
    ⟨223, [⟨0,208⟩, ⟨234,369⟩]⟩, ⟨217, [⟨0,203⟩, ⟨229,372⟩]⟩,
    ⟨212, [⟨0,199⟩, ⟨225,375⟩]⟩, ⟨206, [⟨0,194⟩, ⟨220,379⟩]⟩,
    ⟨200, [⟨0,190⟩, ⟨216,382⟩]⟩, ⟨194, [⟨0,185⟩, ⟨211,384⟩]⟩,
    ⟨188, [⟨0,180⟩, ⟨206,387⟩]⟩, ⟨182, [⟨0,175⟩, ⟨201,390⟩]⟩,
    ⟨175, [⟨0,170⟩, ⟨196,393⟩]⟩, ⟨168, [⟨0,164⟩, ⟨191,395⟩]⟩,
    ⟨161, [⟨0,159⟩, ⟨186,398⟩]⟩, ⟨153, [⟨0,153⟩, ⟨181,400⟩]⟩,
    ⟨145, [⟨0,147⟩, ⟨176,403⟩]⟩, ⟨137, [⟨0,140⟩, ⟨171,405⟩]⟩,
    ⟨129, [⟨0,132⟩, ⟨166,407⟩]⟩, ⟨120, [⟨0,125⟩, ⟨161,409⟩]⟩,
    ⟨110, [⟨0,116⟩, ⟨156,412⟩]⟩, ⟨100, [⟨0,106⟩, ⟨151,414⟩]⟩,
    ⟨89, [⟨0,95⟩, ⟨146,415⟩]⟩, ⟨77, [⟨0,83⟩, ⟨142,417⟩]⟩,
    ⟨63, [⟨0,68⟩, ⟨137,419⟩]⟩, ⟨46, [⟨0,49⟩, ⟨133,421⟩]⟩,
    ⟨17, [⟨0,10⟩, ⟨128,422⟩]⟩, ⟨0, [⟨124,424⟩]⟩,
    ⟨0, [⟨119,425⟩]⟩, ⟨0, [⟨115,427⟩]⟩,
    ⟨0, [⟨111,428⟩]⟩,
    ⟨0, [⟨107,429⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment107_064 : Segment quarter 107 64 96 12331 :=
  Segment.checked 64 96 12331 [
    ⟨0, [⟨103,430⟩]⟩, ⟨0, [⟨98,432⟩]⟩,
    ⟨0, [⟨94,433⟩]⟩, ⟨0, [⟨90,433⟩]⟩,
    ⟨0, [⟨86,434⟩]⟩, ⟨0, [⟨83,435⟩]⟩,
    ⟨0, [⟨79,436⟩]⟩, ⟨0, [⟨75,436⟩]⟩,
    ⟨0, [⟨71,437⟩]⟩, ⟨0, [⟨68,437⟩]⟩,
    ⟨0, [⟨64,438⟩]⟩, ⟨0, [⟨60,438⟩]⟩,
    ⟨0, [⟨57,438⟩]⟩, ⟨0, [⟨53,438⟩]⟩,
    ⟨0, [⟨50,438⟩]⟩, ⟨0, [⟨47,438⟩]⟩,
    ⟨0, [⟨44,438⟩]⟩, ⟨0, [⟨41,438⟩]⟩,
    ⟨0, [⟨38,437⟩]⟩, ⟨0, [⟨35,437⟩]⟩,
    ⟨0, [⟨32,436⟩]⟩, ⟨0, [⟨29,436⟩]⟩,
    ⟨0, [⟨26,435⟩]⟩, ⟨0, [⟨24,434⟩]⟩,
    ⟨0, [⟨21,433⟩]⟩, ⟨0, [⟨19,432⟩]⟩,
    ⟨0, [⟨17,431⟩]⟩, ⟨0, [⟨15,430⟩]⟩,
    ⟨0, [⟨13,429⟩]⟩, ⟨0, [⟨12,428⟩]⟩,
    ⟨0, [⟨11,426⟩]⟩,
    ⟨0, [⟨10,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment107_096 : Segment quarter 107 96 128 16057 :=
  Segment.checked 96 128 16057 [
    ⟨0, [⟨9,423⟩]⟩, ⟨0, [⟨9,422⟩]⟩,
    ⟨0, [⟨8,420⟩]⟩, ⟨0, [⟨8,418⟩]⟩,
    ⟨31, [⟨8,416⟩]⟩, ⟨50, [⟨8,414⟩]⟩,
    ⟨63, [⟨8,412⟩]⟩, ⟨75, [⟨7,410⟩]⟩,
    ⟨85, [⟨6,407⟩]⟩, ⟨94, [⟨4,405⟩]⟩,
    ⟨102, [⟨0,402⟩]⟩, ⟨110, [⟨0,400⟩]⟩,
    ⟨117, [⟨0,397⟩]⟩, ⟨124, [⟨0,395⟩]⟩,
    ⟨130, [⟨0,392⟩]⟩, ⟨136, [⟨0,389⟩]⟩,
    ⟨141, [⟨0,386⟩]⟩, ⟨147, [⟨0,383⟩]⟩,
    ⟨152, [⟨0,379⟩]⟩, ⟨156, [⟨0,376⟩]⟩,
    ⟨161, [⟨0,373⟩]⟩, ⟨165, [⟨0,369⟩]⟩,
    ⟨169, [⟨0,366⟩]⟩, ⟨173, [⟨0,362⟩]⟩,
    ⟨176, [⟨0,358⟩]⟩, ⟨179, [⟨0,355⟩]⟩,
    ⟨182, [⟨0,351⟩]⟩, ⟨185, [⟨0,346⟩]⟩,
    ⟨187, [⟨0,342⟩]⟩, ⟨189, [⟨0,338⟩]⟩,
    ⟨191, [⟨0,334⟩]⟩,
    ⟨193, [⟨0,329⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment107_128 : Segment quarter 107 128 160 12444 :=
  Segment.checked 128 160 12444 [
    ⟨194, [⟨0,325⟩]⟩, ⟨196, [⟨0,320⟩]⟩,
    ⟨197, [⟨0,315⟩]⟩, ⟨197, [⟨0,310⟩]⟩,
    ⟨198, [⟨0,305⟩]⟩, ⟨198, [⟨0,300⟩]⟩,
    ⟨198, [⟨0,295⟩]⟩, ⟨197, [⟨0,289⟩]⟩,
    ⟨196, [⟨0,284⟩]⟩, ⟨195, [⟨0,278⟩]⟩,
    ⟨194, [⟨0,272⟩]⟩, ⟨192, [⟨0,266⟩]⟩,
    ⟨190, [⟨0,260⟩]⟩, ⟨187, [⟨0,254⟩]⟩,
    ⟨185, [⟨0,247⟩]⟩, ⟨182, [⟨0,240⟩]⟩,
    ⟨179, [⟨0,233⟩]⟩, ⟨175, [⟨0,226⟩]⟩,
    ⟨171, [⟨0,219⟩]⟩, ⟨166, [⟨0,211⟩]⟩,
    ⟨162, [⟨0,203⟩]⟩, ⟨156, [⟨0,195⟩]⟩,
    ⟨151, [⟨0,186⟩]⟩, ⟨145, [⟨0,177⟩]⟩,
    ⟨138, [⟨0,167⟩]⟩, ⟨130, [⟨0,157⟩]⟩,
    ⟨122, [⟨0,146⟩]⟩, ⟨113, [⟨0,135⟩]⟩,
    ⟨103, [⟨0,122⟩]⟩, ⟨92, [⟨0,107⟩]⟩,
    ⟨78, [⟨0,91⟩]⟩,
    ⟨61, [⟨0,71⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment107_160 : Segment quarter 107 160 192 79 :=
  Segment.checked 160 192 79 [
    ⟨37, [⟨0,42⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment107_192 : Segment quarter 107 192 224 0 :=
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
theorem segment107_224 : Segment quarter 107 224 256 0 :=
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
theorem segment107_256 : Segment quarter 107 256 288 47 :=
  Segment.checked 256 288 47 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨10, []⟩,
    ⟨16, []⟩, ⟨15, []⟩,
    ⟨6, []⟩, ⟨0, []⟩,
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
theorem segment107_288 : Segment quarter 107 288 320 0 :=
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
theorem segment107_320 : Segment quarter 107 320 352 0 :=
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
theorem segment107_352 : Segment quarter 107 352 384 4910 :=
  Segment.checked 352 384 4910 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨55, [⟨0,63⟩]⟩, ⟨75, [⟨0,86⟩]⟩,
    ⟨90, [⟨0,104⟩]⟩, ⟨103, [⟨0,120⟩]⟩,
    ⟨114, [⟨0,134⟩]⟩, ⟨124, [⟨0,146⟩]⟩,
    ⟨134, [⟨0,158⟩]⟩, ⟨142, [⟨0,169⟩]⟩,
    ⟨150, [⟨0,179⟩]⟩, ⟨157, [⟨0,188⟩]⟩,
    ⟨163, [⟨0,197⟩]⟩, ⟨170, [⟨0,206⟩]⟩,
    ⟨175, [⟨0,215⟩]⟩, ⟨181, [⟨0,223⟩]⟩,
    ⟨186, [⟨0,230⟩]⟩,
    ⟨190, [⟨0,238⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment107_384 : Segment quarter 107 384 416 17442 :=
  Segment.checked 384 416 17442 [
    ⟨194, [⟨0,245⟩]⟩, ⟨198, [⟨0,252⟩]⟩,
    ⟨202, [⟨0,259⟩]⟩, ⟨205, [⟨0,266⟩]⟩,
    ⟨208, [⟨0,272⟩]⟩, ⟨211, [⟨0,279⟩]⟩,
    ⟨214, [⟨0,285⟩]⟩, ⟨216, [⟨0,291⟩]⟩,
    ⟨218, [⟨0,297⟩]⟩, ⟨219, [⟨0,303⟩]⟩,
    ⟨221, [⟨0,308⟩]⟩, ⟨222, [⟨0,314⟩]⟩,
    ⟨223, [⟨0,319⟩]⟩, ⟨223, [⟨0,324⟩]⟩,
    ⟨224, [⟨0,329⟩]⟩, ⟨224, [⟨0,335⟩]⟩,
    ⟨223, [⟨0,339⟩]⟩, ⟨223, [⟨0,344⟩]⟩,
    ⟨222, [⟨0,349⟩]⟩, ⟨221, [⟨0,354⟩]⟩,
    ⟨220, [⟨0,358⟩]⟩, ⟨218, [⟨0,363⟩]⟩,
    ⟨217, [⟨0,367⟩]⟩, ⟨215, [⟨0,371⟩]⟩,
    ⟨213, [⟨0,375⟩]⟩, ⟨211, [⟨0,379⟩]⟩,
    ⟨208, [⟨0,383⟩]⟩, ⟨205, [⟨0,387⟩]⟩,
    ⟨203, [⟨0,391⟩]⟩, ⟨199, [⟨0,395⟩]⟩,
    ⟨196, [⟨0,398⟩]⟩,
    ⟨193, [⟨0,402⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment107_416 : Segment quarter 107 416 448 16974 :=
  Segment.checked 416 448 16974 [
    ⟨189, [⟨0,405⟩]⟩, ⟨185, [⟨0,409⟩]⟩,
    ⟨181, [⟨0,412⟩]⟩, ⟨176, [⟨0,415⟩]⟩,
    ⟨172, [⟨0,418⟩]⟩, ⟨167, [⟨0,421⟩]⟩,
    ⟨162, [⟨0,424⟩]⟩, ⟨157, [⟨0,427⟩]⟩,
    ⟨152, [⟨0,430⟩]⟩, ⟨146, [⟨0,432⟩]⟩,
    ⟨140, [⟨0,435⟩]⟩, ⟨134, [⟨0,437⟩]⟩,
    ⟨128, [⟨0,440⟩]⟩, ⟨121, [⟨0,442⟩]⟩,
    ⟨114, [⟨0,444⟩]⟩, ⟨107, [⟨0,446⟩]⟩,
    ⟨99, [⟨0,449⟩]⟩, ⟨91, [⟨4,451⟩]⟩,
    ⟨82, [⟨7,452⟩]⟩, ⟨73, [⟨8,454⟩]⟩,
    ⟨62, [⟨9,456⟩]⟩, ⟨50, [⟨10,458⟩]⟩,
    ⟨35, [⟨10,459⟩]⟩, ⟨0, [⟨10,461⟩]⟩,
    ⟨0, [⟨10,462⟩]⟩, ⟨0, [⟨10,464⟩]⟩,
    ⟨0, [⟨11,465⟩]⟩, ⟨0, [⟨11,466⟩]⟩,
    ⟨0, [⟨12,467⟩]⟩, ⟨0, [⟨13,468⟩]⟩,
    ⟨0, [⟨15,469⟩]⟩,
    ⟨0, [⟨17,470⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment107_448 : Segment quarter 107 448 480 14325 :=
  Segment.checked 448 480 14325 [
    ⟨0, [⟨19,470⟩]⟩, ⟨0, [⟨21,471⟩]⟩,
    ⟨0, [⟨23,472⟩]⟩, ⟨0, [⟨26,472⟩]⟩,
    ⟨0, [⟨29,473⟩]⟩, ⟨0, [⟨31,473⟩]⟩,
    ⟨0, [⟨34,473⟩]⟩, ⟨0, [⟨37,473⟩]⟩,
    ⟨0, [⟨41,473⟩]⟩, ⟨0, [⟨44,473⟩]⟩,
    ⟨0, [⟨47,473⟩]⟩, ⟨0, [⟨51,473⟩]⟩,
    ⟨0, [⟨54,473⟩]⟩, ⟨0, [⟨58,472⟩]⟩,
    ⟨0, [⟨62,472⟩]⟩, ⟨0, [⟨66,471⟩]⟩,
    ⟨0, [⟨70,471⟩]⟩, ⟨0, [⟨74,470⟩]⟩,
    ⟨0, [⟨78,469⟩]⟩, ⟨0, [⟨82,469⟩]⟩,
    ⟨0, [⟨87,468⟩]⟩, ⟨0, [⟨92,467⟩]⟩,
    ⟨32, [⟨0,27⟩, ⟨96,466⟩]⟩, ⟨50, [⟨0,49⟩, ⟨101,465⟩]⟩,
    ⟨63, [⟨0,63⟩, ⟨107,463⟩]⟩, ⟨75, [⟨0,74⟩, ⟨112,462⟩]⟩,
    ⟨85, [⟨0,83⟩, ⟨118,461⟩]⟩, ⟨95, [⟨0,91⟩, ⟨123,459⟩]⟩,
    ⟨104, [⟨0,98⟩, ⟨129,458⟩]⟩, ⟨113, [⟨0,105⟩, ⟨134,456⟩]⟩,
    ⟨121, [⟨0,111⟩, ⟨139,455⟩]⟩,
    ⟨129, [⟨0,117⟩, ⟨144,453⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment107_480 : Segment quarter 107 480 512 20246 :=
  Segment.checked 480 512 20246 [
    ⟨137, [⟨0,122⟩, ⟨149,451⟩]⟩, ⟨144, [⟨0,128⟩, ⟨153,449⟩]⟩,
    ⟨151, [⟨0,134⟩, ⟨157,448⟩]⟩, ⟨158, [⟨0,140⟩, ⟨160,446⟩]⟩,
    ⟨165, [⟨0,146⟩, ⟨162,444⟩]⟩, ⟨172, [⟨0,153⟩, ⟨162,168⟩, ⟨168,442⟩]⟩,
    ⟨178, [⟨0,156⟩, ⟨156,162⟩, ⟨162,168⟩, ⟨168,439⟩]⟩, ⟨184, [⟨0,144⟩, ⟨144,168⟩, ⟨168,192⟩, ⟨192,437⟩]⟩,
    ⟨190, [⟨0,168⟩, ⟨168,192⟩, ⟨192,435⟩]⟩, ⟨196, [⟨0,168⟩, ⟨168,192⟩, ⟨192,432⟩]⟩,
    ⟨202, [⟨0,168⟩, ⟨168,192⟩, ⟨192,430⟩]⟩, ⟨208, [⟨0,144⟩, ⟨144,192⟩, ⟨192,428⟩]⟩,
    ⟨213, [⟨0,144⟩, ⟨144,192⟩, ⟨192,425⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,288⟩, ⟨288,422⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,240⟩, ⟨240,420⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,240⟩, ⟨240,417⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,240⟩, ⟨240,414⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,240⟩, ⟨240,411⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,240⟩, ⟨240,409⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,240⟩, ⟨240,406⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,240⟩, ⟨240,403⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,240⟩, ⟨240,400⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,240⟩, ⟨240,396⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,240⟩, ⟨240,393⟩]⟩,
    ⟨265, [⟨0,240⟩, ⟨240,390⟩]⟩, ⟨268, [⟨0,240⟩, ⟨240,387⟩]⟩,
    ⟨271, [⟨0,240⟩, ⟨240,383⟩]⟩, ⟨274, [⟨0,240⟩, ⟨240,380⟩]⟩,
    ⟨276, [⟨0,240⟩, ⟨240,376⟩]⟩, ⟨279, [⟨0,240⟩, ⟨240,360⟩, ⟨360,373⟩]⟩,
    ⟨281, [⟨0,240⟩, ⟨240,336⟩, ⟨336,369⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,288⟩, ⟨288,366⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row107 : Segment quarter 107 0 512 149114 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment107_000 segment107_032) (Segment.join segment107_064 segment107_096)) (Segment.join (Segment.join segment107_128 segment107_160) (Segment.join segment107_192 segment107_224))) (Segment.join (Segment.join (Segment.join segment107_256 segment107_288) (Segment.join segment107_320 segment107_352)) (Segment.join (Segment.join segment107_384 segment107_416) (Segment.join segment107_448 segment107_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment108_000 : Segment quarter 108 0 32 18831 :=
  Segment.checked 0 32 18831 [
    ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,359⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨289, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,344⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,331⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,327⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,322⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,317⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,312⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,306⟩]⟩, ⟨292, [⟨0,294⟩, ⟨294,297⟩]⟩,
    ⟨291, [⟨0,288⟩]⟩, ⟨290, [⟨0,281⟩]⟩,
    ⟨288, [⟨0,276⟩]⟩, ⟨287, [⟨0,273⟩]⟩,
    ⟨285, [⟨0,269⟩]⟩, ⟨283, [⟨0,266⟩]⟩,
    ⟨281, [⟨0,263⟩]⟩, ⟨278, [⟨0,260⟩]⟩,
    ⟨276, [⟨0,257⟩]⟩, ⟨273, [⟨0,254⟩, ⟨291,315⟩]⟩,
    ⟨270, [⟨0,251⟩, ⟨284,323⟩]⟩, ⟨267, [⟨0,248⟩, ⟨279,328⟩]⟩,
    ⟨264, [⟨0,244⟩, ⟨274,333⟩]⟩, ⟨260, [⟨0,241⟩, ⟨269,338⟩]⟩,
    ⟨257, [⟨0,237⟩, ⟨265,343⟩]⟩, ⟨253, [⟨0,234⟩, ⟨260,347⟩]⟩,
    ⟨249, [⟨0,230⟩, ⟨256,351⟩]⟩,
    ⟨244, [⟨0,226⟩, ⟨252,355⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment108_032 : Segment quarter 108 32 64 15361 :=
  Segment.checked 32 64 15361 [
    ⟨240, [⟨0,222⟩, ⟨248,358⟩]⟩, ⟨235, [⟨0,218⟩, ⟨243,362⟩]⟩,
    ⟨231, [⟨0,214⟩, ⟨239,365⟩]⟩, ⟨226, [⟨0,209⟩, ⟨235,369⟩]⟩,
    ⟨220, [⟨0,205⟩, ⟨231,372⟩]⟩, ⟨215, [⟨0,201⟩, ⟨226,375⟩]⟩,
    ⟨209, [⟨0,196⟩, ⟨222,378⟩]⟩, ⟨204, [⟨0,192⟩, ⟨217,381⟩]⟩,
    ⟨198, [⟨0,187⟩, ⟨213,384⟩]⟩, ⟨192, [⟨0,182⟩, ⟨208,387⟩]⟩,
    ⟨185, [⟨0,177⟩, ⟨203,390⟩]⟩, ⟨179, [⟨0,172⟩, ⟨199,393⟩]⟩,
    ⟨172, [⟨0,167⟩, ⟨194,395⟩]⟩, ⟨165, [⟨0,161⟩, ⟨189,398⟩]⟩,
    ⟨157, [⟨0,156⟩, ⟨184,400⟩]⟩, ⟨150, [⟨0,150⟩, ⟨178,403⟩]⟩,
    ⟨142, [⟨0,143⟩, ⟨173,405⟩]⟩, ⟨134, [⟨0,136⟩, ⟨168,407⟩]⟩,
    ⟨125, [⟨0,129⟩, ⟨163,410⟩]⟩, ⟨116, [⟨0,121⟩, ⟨158,412⟩]⟩,
    ⟨106, [⟨0,112⟩, ⟨153,414⟩]⟩, ⟨96, [⟨0,102⟩, ⟨148,416⟩]⟩,
    ⟨84, [⟨0,90⟩, ⟨144,418⟩]⟩, ⟨72, [⟨0,77⟩, ⟨139,419⟩]⟩,
    ⟨57, [⟨0,61⟩, ⟨134,421⟩]⟩, ⟨37, [⟨0,38⟩, ⟨130,423⟩]⟩,
    ⟨0, [⟨125,424⟩]⟩, ⟨0, [⟨121,426⟩]⟩,
    ⟨0, [⟨117,427⟩]⟩, ⟨0, [⟨112,429⟩]⟩,
    ⟨0, [⟨108,430⟩]⟩,
    ⟨0, [⟨104,431⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment108_064 : Segment quarter 108 64 96 12418 :=
  Segment.checked 64 96 12418 [
    ⟨0, [⟨100,432⟩]⟩, ⟨0, [⟨96,433⟩]⟩,
    ⟨0, [⟨92,434⟩]⟩, ⟨0, [⟨88,435⟩]⟩,
    ⟨0, [⟨84,436⟩]⟩, ⟨0, [⟨80,436⟩]⟩,
    ⟨0, [⟨76,437⟩]⟩, ⟨0, [⟨73,438⟩]⟩,
    ⟨0, [⟨69,438⟩]⟩, ⟨0, [⟨65,439⟩]⟩,
    ⟨0, [⟨62,439⟩]⟩, ⟨0, [⟨58,439⟩]⟩,
    ⟨0, [⟨55,439⟩]⟩, ⟨0, [⟨51,439⟩]⟩,
    ⟨0, [⟨48,439⟩]⟩, ⟨0, [⟨45,439⟩]⟩,
    ⟨0, [⟨42,439⟩]⟩, ⟨0, [⟨39,438⟩]⟩,
    ⟨0, [⟨36,438⟩]⟩, ⟨0, [⟨33,437⟩]⟩,
    ⟨0, [⟨30,437⟩]⟩, ⟨0, [⟨27,436⟩]⟩,
    ⟨0, [⟨25,435⟩]⟩, ⟨0, [⟨22,435⟩]⟩,
    ⟨0, [⟨20,434⟩]⟩, ⟨0, [⟨18,433⟩]⟩,
    ⟨0, [⟨16,432⟩]⟩, ⟨0, [⟨14,430⟩]⟩,
    ⟨0, [⟨12,429⟩]⟩, ⟨0, [⟨11,428⟩]⟩,
    ⟨0, [⟨10,426⟩]⟩,
    ⟨0, [⟨9,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment108_096 : Segment quarter 108 96 128 16174 :=
  Segment.checked 96 128 16174 [
    ⟨0, [⟨9,423⟩]⟩, ⟨0, [⟨8,422⟩]⟩,
    ⟨0, [⟨8,420⟩]⟩, ⟨21, [⟨8,418⟩]⟩,
    ⟨44, [⟨8,416⟩]⟩, ⟨59, [⟨8,414⟩]⟩,
    ⟨71, [⟨7,412⟩]⟩, ⟨82, [⟨7,409⟩]⟩,
    ⟨91, [⟨5,407⟩]⟩, ⟨99, [⟨0,405⟩]⟩,
    ⟨107, [⟨0,402⟩]⟩, ⟨115, [⟨0,399⟩]⟩,
    ⟨121, [⟨0,397⟩]⟩, ⟨128, [⟨0,394⟩]⟩,
    ⟨134, [⟨0,391⟩]⟩, ⟨140, [⟨0,388⟩]⟩,
    ⟨145, [⟨0,385⟩]⟩, ⟨150, [⟨0,382⟩]⟩,
    ⟨155, [⟨0,379⟩]⟩, ⟨159, [⟨0,375⟩]⟩,
    ⟨164, [⟨0,372⟩]⟩, ⟨168, [⟨0,368⟩]⟩,
    ⟨171, [⟨0,365⟩]⟩, ⟨175, [⟨0,361⟩]⟩,
    ⟨178, [⟨0,357⟩]⟩, ⟨181, [⟨0,353⟩]⟩,
    ⟨184, [⟨0,349⟩]⟩, ⟨187, [⟨0,345⟩]⟩,
    ⟨189, [⟨0,341⟩]⟩, ⟨191, [⟨0,337⟩]⟩,
    ⟨193, [⟨0,332⟩]⟩,
    ⟨194, [⟨0,328⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment108_128 : Segment quarter 108 128 160 12297 :=
  Segment.checked 128 160 12297 [
    ⟨196, [⟨0,323⟩]⟩, ⟨197, [⟨0,318⟩]⟩,
    ⟨198, [⟨0,314⟩]⟩, ⟨198, [⟨0,309⟩]⟩,
    ⟨199, [⟨0,303⟩]⟩, ⟨198, [⟨0,298⟩]⟩,
    ⟨198, [⟨0,293⟩]⟩, ⟨197, [⟨0,287⟩]⟩,
    ⟨196, [⟨0,282⟩]⟩, ⟨195, [⟨0,276⟩]⟩,
    ⟨194, [⟨0,270⟩]⟩, ⟨192, [⟨0,264⟩]⟩,
    ⟨189, [⟨0,258⟩]⟩, ⟨187, [⟨0,251⟩]⟩,
    ⟨184, [⟨0,245⟩]⟩, ⟨181, [⟨0,238⟩]⟩,
    ⟨177, [⟨0,231⟩]⟩, ⟨174, [⟨0,223⟩]⟩,
    ⟨169, [⟨0,216⟩]⟩, ⟨165, [⟨0,208⟩]⟩,
    ⟨160, [⟨0,200⟩]⟩, ⟨155, [⟨0,192⟩]⟩,
    ⟨149, [⟨0,183⟩]⟩, ⟨142, [⟨0,173⟩]⟩,
    ⟨135, [⟨0,164⟩]⟩, ⟨127, [⟨0,153⟩]⟩,
    ⟨119, [⟨0,142⟩]⟩, ⟨110, [⟨0,130⟩]⟩,
    ⟨99, [⟨0,116⟩]⟩, ⟨87, [⟨0,101⟩]⟩,
    ⟨72, [⟨0,83⟩]⟩,
    ⟨53, [⟨0,61⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment108_160 : Segment quarter 108 160 192 42 :=
  Segment.checked 160 192 42 [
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
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment108_192 : Segment quarter 108 192 224 0 :=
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
theorem segment108_224 : Segment quarter 108 224 256 0 :=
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
theorem segment108_256 : Segment quarter 108 256 288 38 :=
  Segment.checked 256 288 38 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨13, []⟩,
    ⟨15, []⟩, ⟨10, []⟩,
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
theorem segment108_288 : Segment quarter 108 288 320 0 :=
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
theorem segment108_320 : Segment quarter 108 320 352 0 :=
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
theorem segment108_352 : Segment quarter 108 352 384 5077 :=
  Segment.checked 352 384 5077 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨39, [⟨0,43⟩]⟩,
    ⟨64, [⟨0,73⟩]⟩, ⟨81, [⟨0,94⟩]⟩,
    ⟨95, [⟨0,111⟩]⟩, ⟨108, [⟨0,126⟩]⟩,
    ⟨118, [⟨0,139⟩]⟩, ⟨128, [⟨0,151⟩]⟩,
    ⟨137, [⟨0,162⟩]⟩, ⟨145, [⟨0,173⟩]⟩,
    ⟨152, [⟨0,183⟩]⟩, ⟨159, [⟨0,192⟩]⟩,
    ⟨166, [⟨0,201⟩]⟩, ⟨172, [⟨0,209⟩]⟩,
    ⟨177, [⟨0,218⟩]⟩, ⟨182, [⟨0,226⟩]⟩,
    ⟨187, [⟨0,233⟩]⟩,
    ⟨192, [⟨0,241⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment108_384 : Segment quarter 108 384 416 17480 :=
  Segment.checked 384 416 17480 [
    ⟨196, [⟨0,248⟩]⟩, ⟨199, [⟨0,255⟩]⟩,
    ⟨203, [⟨0,262⟩]⟩, ⟨206, [⟨0,268⟩]⟩,
    ⟨209, [⟨0,275⟩]⟩, ⟨212, [⟨0,281⟩]⟩,
    ⟨214, [⟨0,287⟩]⟩, ⟨216, [⟨0,293⟩]⟩,
    ⟨218, [⟨0,299⟩]⟩, ⟨220, [⟨0,305⟩]⟩,
    ⟨221, [⟨0,310⟩]⟩, ⟨222, [⟨0,316⟩]⟩,
    ⟨223, [⟨0,321⟩]⟩, ⟨223, [⟨0,326⟩]⟩,
    ⟨223, [⟨0,331⟩]⟩, ⟨223, [⟨0,336⟩]⟩,
    ⟨223, [⟨0,341⟩]⟩, ⟨222, [⟨0,346⟩]⟩,
    ⟨221, [⟨0,351⟩]⟩, ⟨220, [⟨0,355⟩]⟩,
    ⟨219, [⟨0,360⟩]⟩, ⟨217, [⟨0,364⟩]⟩,
    ⟨215, [⟨0,368⟩]⟩, ⟨213, [⟨0,373⟩]⟩,
    ⟨211, [⟨0,377⟩]⟩, ⟨209, [⟨0,381⟩]⟩,
    ⟨206, [⟨0,385⟩]⟩, ⟨203, [⟨0,388⟩]⟩,
    ⟨200, [⟨0,392⟩]⟩, ⟨197, [⟨0,396⟩]⟩,
    ⟨194, [⟨0,399⟩]⟩,
    ⟨190, [⟨0,403⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment108_416 : Segment quarter 108 416 448 16868 :=
  Segment.checked 416 448 16868 [
    ⟨186, [⟨0,406⟩]⟩, ⟨182, [⟨0,410⟩]⟩,
    ⟨178, [⟨0,413⟩]⟩, ⟨174, [⟨0,416⟩]⟩,
    ⟨169, [⟨0,419⟩]⟩, ⟨164, [⟨0,422⟩]⟩,
    ⟨159, [⟨0,425⟩]⟩, ⟨154, [⟨0,428⟩]⟩,
    ⟨148, [⟨0,430⟩]⟩, ⟨142, [⟨0,433⟩]⟩,
    ⟨136, [⟨0,435⟩]⟩, ⟨130, [⟨0,438⟩]⟩,
    ⟨124, [⟨0,440⟩]⟩, ⟨117, [⟨0,443⟩]⟩,
    ⟨110, [⟨0,445⟩]⟩, ⟨102, [⟨0,447⟩]⟩,
    ⟨94, [⟨0,449⟩]⟩, ⟨86, [⟨6,451⟩]⟩,
    ⟨76, [⟨8,453⟩]⟩, ⟨66, [⟨9,455⟩]⟩,
    ⟨55, [⟨9,456⟩]⟩, ⟨41, [⟨10,458⟩]⟩,
    ⟨19, [⟨10,459⟩]⟩, ⟨0, [⟨10,461⟩]⟩,
    ⟨0, [⟨10,462⟩]⟩, ⟨0, [⟨10,464⟩]⟩,
    ⟨0, [⟨11,465⟩]⟩, ⟨0, [⟨12,466⟩]⟩,
    ⟨0, [⟨13,467⟩]⟩, ⟨0, [⟨14,468⟩]⟩,
    ⟨0, [⟨16,469⟩]⟩,
    ⟨0, [⟨18,469⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment108_448 : Segment quarter 108 448 480 14328 :=
  Segment.checked 448 480 14328 [
    ⟨0, [⟨20,470⟩]⟩, ⟨0, [⟨22,471⟩]⟩,
    ⟨0, [⟨25,471⟩]⟩, ⟨0, [⟨28,472⟩]⟩,
    ⟨0, [⟨30,472⟩]⟩, ⟨0, [⟨33,472⟩]⟩,
    ⟨0, [⟨36,473⟩]⟩, ⟨0, [⟨39,473⟩]⟩,
    ⟨0, [⟨43,473⟩]⟩, ⟨0, [⟨46,473⟩]⟩,
    ⟨0, [⟨49,472⟩]⟩, ⟨0, [⟨53,472⟩]⟩,
    ⟨0, [⟨57,472⟩]⟩, ⟨0, [⟨60,471⟩]⟩,
    ⟨0, [⟨64,471⟩]⟩, ⟨0, [⟨68,470⟩]⟩,
    ⟨0, [⟨72,470⟩]⟩, ⟨0, [⟨76,469⟩]⟩,
    ⟨0, [⟨80,468⟩]⟩, ⟨0, [⟨85,467⟩]⟩,
    ⟨0, [⟨89,466⟩]⟩, ⟨15, [⟨94,465⟩]⟩,
    ⟨40, [⟨0,38⟩, ⟨99,464⟩]⟩, ⟨56, [⟨0,55⟩, ⟨104,463⟩]⟩,
    ⟨68, [⟨0,68⟩, ⟨109,462⟩]⟩, ⟨79, [⟨0,78⟩, ⟨115,461⟩]⟩,
    ⟨89, [⟨0,87⟩, ⟨120,459⟩]⟩, ⟨99, [⟨0,95⟩, ⟨126,458⟩]⟩,
    ⟨108, [⟨0,102⟩, ⟨131,456⟩]⟩, ⟨116, [⟨0,108⟩, ⟨137,455⟩]⟩,
    ⟨125, [⟨0,114⟩, ⟨142,453⟩]⟩,
    ⟨132, [⟨0,120⟩, ⟨147,451⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment108_480 : Segment quarter 108 480 512 20252 :=
  Segment.checked 480 512 20252 [
    ⟨140, [⟨0,125⟩, ⟨151,450⟩]⟩, ⟨147, [⟨0,131⟩, ⟨155,448⟩]⟩,
    ⟨154, [⟨0,137⟩, ⟨159,446⟩]⟩, ⟨161, [⟨0,143⟩, ⟨162,444⟩]⟩,
    ⟨168, [⟨0,149⟩, ⟨163,442⟩]⟩, ⟨175, [⟨0,156⟩, ⟨163,168⟩, ⟨168,440⟩]⟩,
    ⟨181, [⟨0,156⟩, ⟨156,168⟩, ⟨168,192⟩, ⟨192,437⟩]⟩, ⟨187, [⟨0,168⟩, ⟨168,192⟩, ⟨192,435⟩]⟩,
    ⟨193, [⟨0,168⟩, ⟨168,192⟩, ⟨192,433⟩]⟩, ⟨199, [⟨0,168⟩, ⟨168,192⟩, ⟨192,430⟩]⟩,
    ⟨205, [⟨0,168⟩, ⟨168,192⟩, ⟨192,428⟩]⟩, ⟨210, [⟨0,144⟩, ⟨144,192⟩, ⟨192,425⟩]⟩,
    ⟨215, [⟨0,192⟩, ⟨192,288⟩, ⟨288,423⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,240⟩, ⟨240,420⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,240⟩, ⟨240,418⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,240⟩, ⟨240,415⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,240⟩, ⟨240,412⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,240⟩, ⟨240,409⟩]⟩,
    ⟨244, [⟨0,192⟩, ⟨192,240⟩, ⟨240,406⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,240⟩, ⟨240,403⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,240⟩, ⟨240,400⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,397⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,240⟩, ⟨240,394⟩]⟩, ⟨263, [⟨0,240⟩, ⟨240,391⟩]⟩,
    ⟨266, [⟨0,240⟩, ⟨240,387⟩]⟩, ⟨269, [⟨0,240⟩, ⟨240,384⟩]⟩,
    ⟨272, [⟨0,240⟩, ⟨240,381⟩]⟩, ⟨275, [⟨0,240⟩, ⟨240,377⟩]⟩,
    ⟨278, [⟨0,240⟩, ⟨240,372⟩, ⟨372,374⟩]⟩, ⟨280, [⟨0,240⟩, ⟨240,336⟩, ⟨336,370⟩]⟩,
    ⟨282, [⟨0,240⟩, ⟨240,336⟩, ⟨336,367⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,363⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row108 : Segment quarter 108 0 512 149166 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment108_000 segment108_032) (Segment.join segment108_064 segment108_096)) (Segment.join (Segment.join segment108_128 segment108_160) (Segment.join segment108_192 segment108_224))) (Segment.join (Segment.join (Segment.join segment108_256 segment108_288) (Segment.join segment108_320 segment108_352)) (Segment.join (Segment.join segment108_384 segment108_416) (Segment.join segment108_448 segment108_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment109_000 : Segment quarter 109 0 32 18807 :=
  Segment.checked 0 32 18807 [
    ⟨287, [⟨0,192⟩, ⟨192,288⟩, ⟨288,356⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,353⟩]⟩,
    ⟨290, [⟨0,288⟩, ⟨288,349⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,341⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,337⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,332⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,328⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,323⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,319⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,313⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,307⟩]⟩,
    ⟨293, [⟨0,294⟩, ⟨294,298⟩]⟩, ⟨292, [⟨0,288⟩]⟩,
    ⟨291, [⟨0,281⟩]⟩, ⟨289, [⟨0,277⟩]⟩,
    ⟨288, [⟨0,273⟩]⟩, ⟨286, [⟨0,270⟩]⟩,
    ⟨284, [⟨0,267⟩]⟩, ⟨282, [⟨0,264⟩]⟩,
    ⟨280, [⟨0,261⟩]⟩, ⟨277, [⟨0,258⟩]⟩,
    ⟨275, [⟨0,255⟩, ⟨292,315⟩]⟩, ⟨272, [⟨0,252⟩, ⟨285,322⟩]⟩,
    ⟨269, [⟨0,249⟩, ⟨280,328⟩]⟩, ⟨266, [⟨0,246⟩, ⟨275,333⟩]⟩,
    ⟨262, [⟨0,242⟩, ⟨270,338⟩]⟩, ⟨259, [⟨0,239⟩, ⟨266,342⟩]⟩,
    ⟨255, [⟨0,235⟩, ⟨261,347⟩]⟩, ⟨251, [⟨0,232⟩, ⟨257,351⟩]⟩,
    ⟨247, [⟨0,228⟩, ⟨253,354⟩]⟩,
    ⟨242, [⟨0,224⟩, ⟨249,358⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment109_032 : Segment quarter 109 32 64 15330 :=
  Segment.checked 32 64 15330 [
    ⟨238, [⟨0,220⟩, ⟨245,362⟩]⟩, ⟨233, [⟨0,216⟩, ⟨240,365⟩]⟩,
    ⟨228, [⟨0,211⟩, ⟨236,369⟩]⟩, ⟨223, [⟨0,207⟩, ⟨232,372⟩]⟩,
    ⟨218, [⟨0,203⟩, ⟨228,375⟩]⟩, ⟨213, [⟨0,198⟩, ⟨224,378⟩]⟩,
    ⟨207, [⟨0,194⟩, ⟨219,381⟩]⟩, ⟨201, [⟨0,189⟩, ⟨215,384⟩]⟩,
    ⟨195, [⟨0,184⟩, ⟨210,387⟩]⟩, ⟨189, [⟨0,179⟩, ⟨205,390⟩]⟩,
    ⟨182, [⟨0,174⟩, ⟨201,393⟩]⟩, ⟨176, [⟨0,169⟩, ⟨196,395⟩]⟩,
    ⟨169, [⟨0,164⟩, ⟨191,398⟩]⟩, ⟨162, [⟨0,159⟩, ⟨186,401⟩]⟩,
    ⟨154, [⟨0,153⟩, ⟨181,403⟩]⟩, ⟨146, [⟨0,147⟩, ⟨175,405⟩]⟩,
    ⟨138, [⟨0,140⟩, ⟨170,408⟩]⟩, ⟨130, [⟨0,133⟩, ⟨165,410⟩]⟩,
    ⟨121, [⟨0,125⟩, ⟨160,412⟩]⟩, ⟨112, [⟨0,117⟩, ⟨155,414⟩]⟩,
    ⟨102, [⟨0,107⟩, ⟨150,416⟩]⟩, ⟨91, [⟨0,97⟩, ⟨146,418⟩]⟩,
    ⟨79, [⟨0,85⟩, ⟨141,420⟩]⟩, ⟨66, [⟨0,71⟩, ⟨136,421⟩]⟩,
    ⟨49, [⟨0,53⟩, ⟨132,423⟩]⟩, ⟨25, [⟨0,23⟩, ⟨127,425⟩]⟩,
    ⟨0, [⟨123,426⟩]⟩, ⟨0, [⟨118,428⟩]⟩,
    ⟨0, [⟨114,429⟩]⟩, ⟨0, [⟨110,430⟩]⟩,
    ⟨0, [⟨106,432⟩]⟩,
    ⟨0, [⟨101,433⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment109_064 : Segment quarter 109 64 96 12509 :=
  Segment.checked 64 96 12509 [
    ⟨0, [⟨97,434⟩]⟩, ⟨0, [⟨93,435⟩]⟩,
    ⟨0, [⟨89,436⟩]⟩, ⟨0, [⟨85,436⟩]⟩,
    ⟨0, [⟨81,437⟩]⟩, ⟨0, [⟨78,438⟩]⟩,
    ⟨0, [⟨74,438⟩]⟩, ⟨0, [⟨70,439⟩]⟩,
    ⟨0, [⟨66,439⟩]⟩, ⟨0, [⟨63,440⟩]⟩,
    ⟨0, [⟨59,440⟩]⟩, ⟨0, [⟨56,440⟩]⟩,
    ⟨0, [⟨53,440⟩]⟩, ⟨0, [⟨49,440⟩]⟩,
    ⟨0, [⟨46,440⟩]⟩, ⟨0, [⟨43,440⟩]⟩,
    ⟨0, [⟨40,440⟩]⟩, ⟨0, [⟨37,439⟩]⟩,
    ⟨0, [⟨34,439⟩]⟩, ⟨0, [⟨31,438⟩]⟩,
    ⟨0, [⟨28,438⟩]⟩, ⟨0, [⟨26,437⟩]⟩,
    ⟨0, [⟨23,436⟩]⟩, ⟨0, [⟨21,435⟩]⟩,
    ⟨0, [⟨19,434⟩]⟩, ⟨0, [⟨16,433⟩]⟩,
    ⟨0, [⟨15,432⟩]⟩, ⟨0, [⟨13,431⟩]⟩,
    ⟨0, [⟨11,429⟩]⟩, ⟨0, [⟨10,428⟩]⟩,
    ⟨0, [⟨9,427⟩]⟩,
    ⟨0, [⟨9,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment109_096 : Segment quarter 109 96 128 16281 :=
  Segment.checked 96 128 16281 [
    ⟨0, [⟨8,423⟩]⟩, ⟨0, [⟨8,422⟩]⟩,
    ⟨0, [⟨8,420⟩]⟩, ⟨38, [⟨8,418⟩]⟩,
    ⟨55, [⟨8,416⟩]⟩, ⟨67, [⟨8,414⟩]⟩,
    ⟨78, [⟨7,411⟩]⟩, ⟨88, [⟨6,409⟩]⟩,
    ⟨97, [⟨2,407⟩]⟩, ⟨105, [⟨0,404⟩]⟩,
    ⟨112, [⟨0,402⟩]⟩, ⟨119, [⟨0,399⟩]⟩,
    ⟨126, [⟨0,396⟩]⟩, ⟨132, [⟨0,393⟩]⟩,
    ⟨138, [⟨0,391⟩]⟩, ⟨143, [⟨0,387⟩]⟩,
    ⟨148, [⟨0,384⟩]⟩, ⟨153, [⟨0,381⟩]⟩,
    ⟨158, [⟨0,378⟩]⟩, ⟨162, [⟨0,375⟩]⟩,
    ⟨167, [⟨0,371⟩]⟩, ⟨170, [⟨0,367⟩]⟩,
    ⟨174, [⟨0,364⟩]⟩, ⟨177, [⟨0,360⟩]⟩,
    ⟨181, [⟨0,356⟩]⟩, ⟨183, [⟨0,352⟩]⟩,
    ⟨186, [⟨0,348⟩]⟩, ⟨189, [⟨0,344⟩]⟩,
    ⟨191, [⟨0,340⟩]⟩, ⟨193, [⟨0,335⟩]⟩,
    ⟨194, [⟨0,331⟩]⟩,
    ⟨196, [⟨0,326⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment109_128 : Segment quarter 109 128 160 12136 :=
  Segment.checked 128 160 12136 [
    ⟨197, [⟨0,322⟩]⟩, ⟨198, [⟨0,317⟩]⟩,
    ⟨199, [⟨0,312⟩]⟩, ⟨199, [⟨0,307⟩]⟩,
    ⟨199, [⟨0,302⟩]⟩, ⟨199, [⟨0,296⟩]⟩,
    ⟨198, [⟨0,291⟩]⟩, ⟨198, [⟨0,285⟩]⟩,
    ⟨197, [⟨0,280⟩]⟩, ⟨195, [⟨0,274⟩]⟩,
    ⟨193, [⟨0,268⟩]⟩, ⟨191, [⟨0,262⟩]⟩,
    ⟨189, [⟨0,255⟩]⟩, ⟨186, [⟨0,249⟩]⟩,
    ⟨183, [⟨0,242⟩]⟩, ⟨180, [⟨0,235⟩]⟩,
    ⟨176, [⟨0,228⟩]⟩, ⟨172, [⟨0,221⟩]⟩,
    ⟨168, [⟨0,213⟩]⟩, ⟨163, [⟨0,205⟩]⟩,
    ⟨158, [⟨0,197⟩]⟩, ⟨152, [⟨0,188⟩]⟩,
    ⟨146, [⟨0,179⟩]⟩, ⟨140, [⟨0,170⟩]⟩,
    ⟨132, [⟨0,160⟩]⟩, ⟨124, [⟨0,149⟩]⟩,
    ⟨116, [⟨0,137⟩]⟩, ⟨106, [⟨0,125⟩]⟩,
    ⟨94, [⟨0,111⟩]⟩, ⟨81, [⟨0,95⟩]⟩,
    ⟨65, [⟨0,75⟩]⟩,
    ⟨43, [⟨0,49⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment109_160 : Segment quarter 109 160 192 0 :=
  Segment.checked 160 192 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment109_192 : Segment quarter 109 192 224 0 :=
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
theorem segment109_224 : Segment quarter 109 224 256 0 :=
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
theorem segment109_256 : Segment quarter 109 256 288 33 :=
  Segment.checked 256 288 33 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨7, []⟩, ⟨14, []⟩,
    ⟨12, []⟩, ⟨0, []⟩,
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
theorem segment109_288 : Segment quarter 109 288 320 0 :=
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
theorem segment109_320 : Segment quarter 109 320 352 0 :=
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
theorem segment109_352 : Segment quarter 109 352 384 5224 :=
  Segment.checked 352 384 5224 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨50, [⟨0,57⟩]⟩,
    ⟨71, [⟨0,82⟩]⟩, ⟨87, [⟨0,101⟩]⟩,
    ⟨100, [⟨0,117⟩]⟩, ⟨112, [⟨0,131⟩]⟩,
    ⟨122, [⟨0,144⟩]⟩, ⟨132, [⟨0,155⟩]⟩,
    ⟨140, [⟨0,166⟩]⟩, ⟨148, [⟨0,177⟩]⟩,
    ⟨155, [⟨0,186⟩]⟩, ⟨162, [⟨0,195⟩]⟩,
    ⟨168, [⟨0,204⟩]⟩, ⟨174, [⟨0,213⟩]⟩,
    ⟨179, [⟨0,221⟩]⟩, ⟨184, [⟨0,229⟩]⟩,
    ⟨189, [⟨0,236⟩]⟩,
    ⟨193, [⟨0,244⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment109_384 : Segment quarter 109 384 416 17515 :=
  Segment.checked 384 416 17515 [
    ⟨197, [⟨0,251⟩]⟩, ⟨201, [⟨0,258⟩]⟩,
    ⟨204, [⟨0,264⟩]⟩, ⟨207, [⟨0,271⟩]⟩,
    ⟨210, [⟨0,277⟩]⟩, ⟨212, [⟨0,283⟩]⟩,
    ⟨214, [⟨0,289⟩]⟩, ⟨216, [⟨0,295⟩]⟩,
    ⟨218, [⟨0,301⟩]⟩, ⟨220, [⟨0,307⟩]⟩,
    ⟨221, [⟨0,312⟩]⟩, ⟨222, [⟨0,318⟩]⟩,
    ⟨222, [⟨0,323⟩]⟩, ⟨223, [⟨0,328⟩]⟩,
    ⟨223, [⟨0,333⟩]⟩, ⟨222, [⟨0,338⟩]⟩,
    ⟨222, [⟨0,343⟩]⟩, ⟨221, [⟨0,348⟩]⟩,
    ⟨220, [⟨0,352⟩]⟩, ⟨219, [⟨0,357⟩]⟩,
    ⟨217, [⟨0,361⟩]⟩, ⟨216, [⟨0,366⟩]⟩,
    ⟨214, [⟨0,370⟩]⟩, ⟨212, [⟨0,374⟩]⟩,
    ⟨209, [⟨0,378⟩]⟩, ⟨207, [⟨0,382⟩]⟩,
    ⟨204, [⟨0,386⟩]⟩, ⟨201, [⟨0,390⟩]⟩,
    ⟨198, [⟨0,393⟩]⟩, ⟨195, [⟨0,397⟩]⟩,
    ⟨191, [⟨0,400⟩]⟩,
    ⟨188, [⟨0,404⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment109_416 : Segment quarter 109 416 448 16740 :=
  Segment.checked 416 448 16740 [
    ⟨184, [⟨0,407⟩]⟩, ⟨179, [⟨0,411⟩]⟩,
    ⟨175, [⟨0,414⟩]⟩, ⟨171, [⟨0,417⟩]⟩,
    ⟨166, [⟨0,420⟩]⟩, ⟨161, [⟨0,423⟩]⟩,
    ⟨156, [⟨0,426⟩]⟩, ⟨150, [⟨0,428⟩]⟩,
    ⟨145, [⟨0,431⟩]⟩, ⟨139, [⟨0,434⟩]⟩,
    ⟨132, [⟨0,436⟩]⟩, ⟨126, [⟨0,438⟩]⟩,
    ⟨119, [⟨0,441⟩]⟩, ⟨112, [⟨0,443⟩]⟩,
    ⟨105, [⟨0,445⟩]⟩, ⟨97, [⟨0,447⟩]⟩,
    ⟨89, [⟨5,449⟩]⟩, ⟨80, [⟨7,451⟩]⟩,
    ⟨70, [⟨9,453⟩]⟩, ⟨59, [⟨9,455⟩]⟩,
    ⟨46, [⟨10,456⟩]⟩, ⟨28, [⟨10,458⟩]⟩,
    ⟨0, [⟨10,459⟩]⟩, ⟨0, [⟨10,461⟩]⟩,
    ⟨0, [⟨10,462⟩]⟩, ⟨0, [⟨11,463⟩]⟩,
    ⟨0, [⟨11,465⟩]⟩, ⟨0, [⟨12,466⟩]⟩,
    ⟨0, [⟨14,467⟩]⟩, ⟨0, [⟨15,467⟩]⟩,
    ⟨0, [⟨17,468⟩]⟩,
    ⟨0, [⟨19,469⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment109_448 : Segment quarter 109 448 480 14342 :=
  Segment.checked 448 480 14342 [
    ⟨0, [⟨22,470⟩]⟩, ⟨0, [⟨24,470⟩]⟩,
    ⟨0, [⟨27,471⟩]⟩, ⟨0, [⟨29,471⟩]⟩,
    ⟨0, [⟨32,471⟩]⟩, ⟨0, [⟨35,472⟩]⟩,
    ⟨0, [⟨38,472⟩]⟩, ⟨0, [⟨41,472⟩]⟩,
    ⟨0, [⟨45,472⟩]⟩, ⟨0, [⟨48,472⟩]⟩,
    ⟨0, [⟨52,472⟩]⟩, ⟨0, [⟨55,471⟩]⟩,
    ⟨0, [⟨59,471⟩]⟩, ⟨0, [⟨63,470⟩]⟩,
    ⟨0, [⟨66,470⟩]⟩, ⟨0, [⟨70,469⟩]⟩,
    ⟨0, [⟨74,469⟩]⟩, ⟨0, [⟨79,468⟩]⟩,
    ⟨0, [⟨83,467⟩]⟩, ⟨0, [⟨87,466⟩]⟩,
    ⟨0, [⟨92,465⟩]⟩, ⟨28, [⟨0,21⟩, ⟨97,464⟩]⟩,
    ⟨47, [⟨0,46⟩, ⟨102,463⟩]⟩, ⟨61, [⟨0,61⟩, ⟨107,462⟩]⟩,
    ⟨73, [⟨0,73⟩, ⟨112,461⟩]⟩, ⟨84, [⟨0,82⟩, ⟨118,459⟩]⟩,
    ⟨94, [⟨0,91⟩, ⟨123,458⟩]⟩, ⟨103, [⟨0,98⟩, ⟨129,456⟩]⟩,
    ⟨112, [⟨0,105⟩, ⟨134,455⟩]⟩, ⟨120, [⟨0,111⟩, ⟨139,453⟩]⟩,
    ⟨128, [⟨0,117⟩, ⟨144,451⟩]⟩,
    ⟨136, [⟨0,123⟩, ⟨149,450⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment109_480 : Segment quarter 109 480 512 20264 :=
  Segment.checked 480 512 20264 [
    ⟨143, [⟨0,128⟩, ⟨154,448⟩]⟩, ⟨151, [⟨0,134⟩, ⟨158,446⟩]⟩,
    ⟨158, [⟨0,140⟩, ⟨161,444⟩]⟩, ⟨164, [⟨0,146⟩, ⟨164,442⟩]⟩,
    ⟨171, [⟨0,152⟩, ⟨164,192⟩, ⟨192,440⟩]⟩, ⟨178, [⟨0,161⟩, ⟨163,168⟩, ⟨168,192⟩, ⟨192,438⟩]⟩,
    ⟨184, [⟨0,144⟩, ⟨144,168⟩, ⟨168,180⟩, ⟨180,435⟩]⟩, ⟨190, [⟨0,168⟩, ⟨168,180⟩, ⟨180,433⟩]⟩,
    ⟨196, [⟨0,168⟩, ⟨168,192⟩, ⟨192,431⟩]⟩, ⟨202, [⟨0,168⟩, ⟨168,192⟩, ⟨192,428⟩]⟩,
    ⟨207, [⟨0,168⟩, ⟨168,192⟩, ⟨192,426⟩]⟩, ⟨213, [⟨0,144⟩, ⟨144,192⟩, ⟨192,288⟩, ⟨288,423⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,240⟩, ⟨240,421⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,240⟩, ⟨240,418⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,240⟩, ⟨240,415⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,240⟩, ⟨240,413⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,240⟩, ⟨240,410⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,240⟩, ⟨240,407⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,240⟩, ⟨240,404⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,240⟩, ⟨240,401⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,240⟩, ⟨240,398⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,240⟩, ⟨240,395⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,240⟩, ⟨240,391⟩]⟩, ⟨265, [⟨0,240⟩, ⟨240,388⟩]⟩,
    ⟨268, [⟨0,240⟩, ⟨240,385⟩]⟩, ⟨271, [⟨0,240⟩, ⟨240,382⟩]⟩,
    ⟨274, [⟨0,240⟩, ⟨240,378⟩]⟩, ⟨276, [⟨0,240⟩, ⟨240,375⟩]⟩,
    ⟨279, [⟨0,240⟩, ⟨240,336⟩, ⟨336,371⟩]⟩, ⟨281, [⟨0,240⟩, ⟨240,336⟩, ⟨336,368⟩]⟩,
    ⟨283, [⟨0,240⟩, ⟨240,288⟩, ⟨288,364⟩]⟩,
    ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,360⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row109 : Segment quarter 109 0 512 149181 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment109_000 segment109_032) (Segment.join segment109_064 segment109_096)) (Segment.join (Segment.join segment109_128 segment109_160) (Segment.join segment109_192 segment109_224))) (Segment.join (Segment.join (Segment.join segment109_256 segment109_288) (Segment.join segment109_320 segment109_352)) (Segment.join (Segment.join segment109_384 segment109_416) (Segment.join segment109_448 segment109_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment110_000 : Segment quarter 110 0 32 18781 :=
  Segment.checked 0 32 18781 [
    ⟨288, [⟨0,192⟩, ⟨192,288⟩, ⟨288,354⟩]⟩, ⟨289, [⟨0,288⟩, ⟨288,350⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,346⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,342⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,338⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,333⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,329⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,324⟩]⟩,
    ⟨295, [⟨0,288⟩, ⟨288,320⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,314⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,308⟩]⟩, ⟨293, [⟨0,294⟩, ⟨294,299⟩]⟩,
    ⟨292, [⟨0,288⟩]⟩, ⟨291, [⟨0,281⟩]⟩,
    ⟨290, [⟨0,277⟩]⟩, ⟨289, [⟨0,273⟩]⟩,
    ⟨287, [⟨0,270⟩]⟩, ⟨285, [⟨0,267⟩]⟩,
    ⟨283, [⟨0,264⟩]⟩, ⟨281, [⟨0,262⟩]⟩,
    ⟨279, [⟨0,259⟩]⟩, ⟨276, [⟨0,256⟩, ⟨294,314⟩]⟩,
    ⟨273, [⟨0,253⟩, ⟨286,322⟩]⟩, ⟨270, [⟨0,250⟩, ⟨281,328⟩]⟩,
    ⟨267, [⟨0,247⟩, ⟨276,333⟩]⟩, ⟨264, [⟨0,244⟩, ⟨271,338⟩]⟩,
    ⟨261, [⟨0,241⟩, ⟨267,342⟩]⟩, ⟨257, [⟨0,237⟩, ⟨262,346⟩]⟩,
    ⟨253, [⟨0,233⟩, ⟨258,350⟩]⟩, ⟨249, [⟨0,230⟩, ⟨254,354⟩]⟩,
    ⟨245, [⟨0,226⟩, ⟨250,358⟩]⟩,
    ⟨240, [⟨0,222⟩, ⟨246,362⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment110_032 : Segment quarter 110 32 64 15268 :=
  Segment.checked 32 64 15268 [
    ⟨236, [⟨0,217⟩, ⟨242,365⟩]⟩, ⟨231, [⟨0,213⟩, ⟨238,368⟩]⟩,
    ⟨226, [⟨0,209⟩, ⟨234,372⟩]⟩, ⟨221, [⟨0,205⟩, ⟨229,375⟩]⟩,
    ⟨216, [⟨0,200⟩, ⟨225,378⟩]⟩, ⟨210, [⟨0,196⟩, ⟨221,381⟩]⟩,
    ⟨204, [⟨0,191⟩, ⟨216,384⟩]⟩, ⟨198, [⟨0,186⟩, ⟨212,387⟩]⟩,
    ⟨192, [⟨0,181⟩, ⟨207,390⟩]⟩, ⟨186, [⟨0,177⟩, ⟨203,393⟩]⟩,
    ⟨179, [⟨0,172⟩, ⟨198,395⟩]⟩, ⟨173, [⟨0,167⟩, ⟨193,398⟩]⟩,
    ⟨166, [⟨0,161⟩, ⟨188,401⟩]⟩, ⟨158, [⟨0,156⟩, ⟨183,403⟩]⟩,
    ⟨151, [⟨0,150⟩, ⟨178,405⟩]⟩, ⟨143, [⟨0,143⟩, ⟨173,408⟩]⟩,
    ⟨135, [⟨0,137⟩, ⟨167,410⟩]⟩, ⟨126, [⟨0,129⟩, ⟨162,412⟩]⟩,
    ⟨117, [⟨0,121⟩, ⟨157,414⟩]⟩, ⟨108, [⟨0,113⟩, ⟨152,416⟩]⟩,
    ⟨97, [⟨0,103⟩, ⟨147,418⟩]⟩, ⟨86, [⟨0,92⟩, ⟨143,420⟩]⟩,
    ⟨74, [⟨0,79⟩, ⟨138,422⟩]⟩, ⟨60, [⟨0,64⟩, ⟨133,423⟩]⟩,
    ⟨41, [⟨0,43⟩, ⟨129,425⟩]⟩, ⟨0, [⟨124,427⟩]⟩,
    ⟨0, [⟨120,428⟩]⟩, ⟨0, [⟨116,429⟩]⟩,
    ⟨0, [⟨111,431⟩]⟩, ⟨0, [⟨107,432⟩]⟩,
    ⟨0, [⟨103,433⟩]⟩,
    ⟨0, [⟨99,434⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment110_064 : Segment quarter 110 64 96 12591 :=
  Segment.checked 64 96 12591 [
    ⟨0, [⟨95,435⟩]⟩, ⟨0, [⟨91,436⟩]⟩,
    ⟨0, [⟨87,437⟩]⟩, ⟨0, [⟨83,438⟩]⟩,
    ⟨0, [⟨79,439⟩]⟩, ⟨0, [⟨75,439⟩]⟩,
    ⟨0, [⟨71,440⟩]⟩, ⟨0, [⟨68,440⟩]⟩,
    ⟨0, [⟨64,441⟩]⟩, ⟨0, [⟨61,441⟩]⟩,
    ⟨0, [⟨57,441⟩]⟩, ⟨0, [⟨54,441⟩]⟩,
    ⟨0, [⟨50,441⟩]⟩, ⟨0, [⟨47,441⟩]⟩,
    ⟨0, [⟨44,441⟩]⟩, ⟨0, [⟨41,441⟩]⟩,
    ⟨0, [⟨38,440⟩]⟩, ⟨0, [⟨35,440⟩]⟩,
    ⟨0, [⟨32,439⟩]⟩, ⟨0, [⟨29,439⟩]⟩,
    ⟨0, [⟨26,438⟩]⟩, ⟨0, [⟨24,437⟩]⟩,
    ⟨0, [⟨22,437⟩]⟩, ⟨0, [⟨19,436⟩]⟩,
    ⟨0, [⟨17,435⟩]⟩, ⟨0, [⟨15,433⟩]⟩,
    ⟨0, [⟨13,432⟩]⟩, ⟨0, [⟨12,431⟩]⟩,
    ⟨0, [⟨11,430⟩]⟩, ⟨0, [⟨10,428⟩]⟩,
    ⟨0, [⟨9,427⟩]⟩,
    ⟨0, [⟨9,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment110_096 : Segment quarter 110 96 128 16410 :=
  Segment.checked 96 128 16410 [
    ⟨0, [⟨8,423⟩]⟩, ⟨0, [⟨8,422⟩]⟩,
    ⟨31, [⟨8,420⟩]⟩, ⟨50, [⟨8,418⟩]⟩,
    ⟨63, [⟨8,416⟩]⟩, ⟨75, [⟨7,413⟩]⟩,
    ⟨85, [⟨6,411⟩]⟩, ⟨94, [⟨4,409⟩]⟩,
    ⟨102, [⟨0,406⟩]⟩, ⟨110, [⟨0,404⟩]⟩,
    ⟨117, [⟨0,401⟩]⟩, ⟨124, [⟨0,398⟩]⟩,
    ⟨130, [⟨0,396⟩]⟩, ⟨136, [⟨0,393⟩]⟩,
    ⟨141, [⟨0,390⟩]⟩, ⟨147, [⟨0,387⟩]⟩,
    ⟨152, [⟨0,384⟩]⟩, ⟨157, [⟨0,380⟩]⟩,
    ⟨161, [⟨0,377⟩]⟩, ⟨165, [⟨0,374⟩]⟩,
    ⟨169, [⟨0,370⟩]⟩, ⟨173, [⟨0,366⟩]⟩,
    ⟨177, [⟨0,363⟩]⟩, ⟨180, [⟨0,359⟩]⟩,
    ⟨183, [⟨0,355⟩]⟩, ⟨186, [⟨0,351⟩]⟩,
    ⟨188, [⟨0,347⟩]⟩, ⟨190, [⟨0,343⟩]⟩,
    ⟨192, [⟨0,338⟩]⟩, ⟨194, [⟨0,334⟩]⟩,
    ⟨196, [⟨0,329⟩]⟩,
    ⟨197, [⟨0,325⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment110_128 : Segment quarter 110 128 160 11965 :=
  Segment.checked 128 160 11965 [
    ⟨198, [⟨0,320⟩]⟩, ⟨199, [⟨0,315⟩]⟩,
    ⟨200, [⟨0,310⟩]⟩, ⟨200, [⟨0,305⟩]⟩,
    ⟨200, [⟨0,300⟩]⟩, ⟨199, [⟨0,295⟩]⟩,
    ⟨199, [⟨0,289⟩]⟩, ⟨198, [⟨0,283⟩]⟩,
    ⟨197, [⟨0,278⟩]⟩, ⟨195, [⟨0,272⟩]⟩,
    ⟨193, [⟨0,266⟩]⟩, ⟨191, [⟨0,260⟩]⟩,
    ⟨188, [⟨0,253⟩]⟩, ⟨186, [⟨0,246⟩]⟩,
    ⟨182, [⟨0,240⟩]⟩, ⟨179, [⟨0,233⟩]⟩,
    ⟨175, [⟨0,225⟩]⟩, ⟨171, [⟨0,218⟩]⟩,
    ⟨166, [⟨0,210⟩]⟩, ⟨162, [⟨0,202⟩]⟩,
    ⟨156, [⟨0,194⟩]⟩, ⟨150, [⟨0,185⟩]⟩,
    ⟨144, [⟨0,176⟩]⟩, ⟨137, [⟨0,166⟩]⟩,
    ⟨129, [⟨0,156⟩]⟩, ⟨121, [⟨0,144⟩]⟩,
    ⟨112, [⟨0,133⟩]⟩, ⟨101, [⟨0,119⟩]⟩,
    ⟨90, [⟨0,105⟩]⟩, ⟨75, [⟨0,87⟩]⟩,
    ⟨58, [⟨0,66⟩]⟩,
    ⟨30, [⟨0,33⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment110_160 : Segment quarter 110 160 192 0 :=
  Segment.checked 160 192 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment110_192 : Segment quarter 110 192 224 0 :=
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
theorem segment110_224 : Segment quarter 110 224 256 0 :=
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
theorem segment110_256 : Segment quarter 110 256 288 29 :=
  Segment.checked 256 288 29 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨11, []⟩, ⟨13, []⟩,
    ⟨5, []⟩, ⟨0, []⟩,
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
theorem segment110_288 : Segment quarter 110 288 320 0 :=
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
theorem segment110_320 : Segment quarter 110 320 352 0 :=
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
theorem segment110_352 : Segment quarter 110 352 384 5427 :=
  Segment.checked 352 384 5427 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,34⟩]⟩, ⟨59, [⟨0,68⟩]⟩,
    ⟨78, [⟨0,90⟩]⟩, ⟨93, [⟨0,108⟩]⟩,
    ⟨105, [⟨0,123⟩]⟩, ⟨116, [⟨0,136⟩]⟩,
    ⟨126, [⟨0,148⟩]⟩, ⟨135, [⟨0,160⟩]⟩,
    ⟨143, [⟨0,170⟩]⟩, ⟨151, [⟨0,180⟩]⟩,
    ⟨158, [⟨0,190⟩]⟩, ⟨164, [⟨0,199⟩]⟩,
    ⟨170, [⟨0,208⟩]⟩, ⟨176, [⟨0,216⟩]⟩,
    ⟨181, [⟨0,224⟩]⟩, ⟨186, [⟨0,232⟩]⟩,
    ⟨190, [⟨0,239⟩]⟩,
    ⟨194, [⟨0,246⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment110_384 : Segment quarter 110 384 416 17544 :=
  Segment.checked 384 416 17544 [
    ⟨198, [⟨0,253⟩]⟩, ⟨202, [⟨0,260⟩]⟩,
    ⟨205, [⟨0,267⟩]⟩, ⟨208, [⟨0,273⟩]⟩,
    ⟨210, [⟨0,279⟩]⟩, ⟨213, [⟨0,286⟩]⟩,
    ⟨215, [⟨0,292⟩]⟩, ⟨217, [⟨0,297⟩]⟩,
    ⟨218, [⟨0,303⟩]⟩, ⟨220, [⟨0,309⟩]⟩,
    ⟨221, [⟨0,314⟩]⟩, ⟨221, [⟨0,320⟩]⟩,
    ⟨222, [⟨0,325⟩]⟩, ⟨222, [⟨0,330⟩]⟩,
    ⟨222, [⟨0,335⟩]⟩, ⟨221, [⟨0,340⟩]⟩,
    ⟨221, [⟨0,345⟩]⟩, ⟨220, [⟨0,349⟩]⟩,
    ⟨219, [⟨0,354⟩]⟩, ⟨217, [⟨0,358⟩]⟩,
    ⟨216, [⟨0,363⟩]⟩, ⟨214, [⟨0,367⟩]⟩,
    ⟨212, [⟨0,371⟩]⟩, ⟨210, [⟨0,375⟩]⟩,
    ⟨208, [⟨0,379⟩]⟩, ⟨205, [⟨0,383⟩]⟩,
    ⟨202, [⟨0,387⟩]⟩, ⟨199, [⟨0,391⟩]⟩,
    ⟨196, [⟨0,394⟩]⟩, ⟨192, [⟨0,398⟩]⟩,
    ⟨189, [⟨0,402⟩]⟩,
    ⟨185, [⟨0,405⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment110_416 : Segment quarter 110 416 448 16608 :=
  Segment.checked 416 448 16608 [
    ⟨181, [⟨0,408⟩]⟩, ⟨177, [⟨0,411⟩]⟩,
    ⟨172, [⟨0,415⟩]⟩, ⟨167, [⟨0,418⟩]⟩,
    ⟨163, [⟨0,421⟩]⟩, ⟨157, [⟨0,423⟩]⟩,
    ⟨152, [⟨0,426⟩]⟩, ⟨147, [⟨0,429⟩]⟩,
    ⟨141, [⟨0,432⟩]⟩, ⟨135, [⟨0,434⟩]⟩,
    ⟨128, [⟨0,437⟩]⟩, ⟨122, [⟨0,439⟩]⟩,
    ⟨115, [⟨0,441⟩]⟩, ⟨108, [⟨0,443⟩]⟩,
    ⟨100, [⟨0,446⟩]⟩, ⟨92, [⟨4,448⟩]⟩,
    ⟨83, [⟨7,450⟩]⟩, ⟨74, [⟨8,451⟩]⟩,
    ⟨63, [⟨9,453⟩]⟩, ⟨51, [⟨9,455⟩]⟩,
    ⟨35, [⟨10,457⟩]⟩, ⟨0, [⟨10,458⟩]⟩,
    ⟨0, [⟨10,460⟩]⟩, ⟨0, [⟨10,461⟩]⟩,
    ⟨0, [⟨10,462⟩]⟩, ⟨0, [⟨11,463⟩]⟩,
    ⟨0, [⟨12,464⟩]⟩, ⟨0, [⟨13,465⟩]⟩,
    ⟨0, [⟨15,466⟩]⟩, ⟨0, [⟨17,467⟩]⟩,
    ⟨0, [⟨19,468⟩]⟩,
    ⟨0, [⟨21,469⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment110_448 : Segment quarter 110 448 480 14333 :=
  Segment.checked 448 480 14333 [
    ⟨0, [⟨23,469⟩]⟩, ⟨0, [⟨26,470⟩]⟩,
    ⟨0, [⟨28,470⟩]⟩, ⟨0, [⟨31,471⟩]⟩,
    ⟨0, [⟨34,471⟩]⟩, ⟨0, [⟨37,471⟩]⟩,
    ⟨0, [⟨40,471⟩]⟩, ⟨0, [⟨43,471⟩]⟩,
    ⟨0, [⟨47,471⟩]⟩, ⟨0, [⟨50,471⟩]⟩,
    ⟨0, [⟨54,471⟩]⟩, ⟨0, [⟨57,470⟩]⟩,
    ⟨0, [⟨61,470⟩]⟩, ⟨0, [⟨65,469⟩]⟩,
    ⟨0, [⟨69,469⟩]⟩, ⟨0, [⟨73,468⟩]⟩,
    ⟨0, [⟨77,468⟩]⟩, ⟨0, [⟨81,467⟩]⟩,
    ⟨0, [⟨86,466⟩]⟩, ⟨0, [⟨90,465⟩]⟩,
    ⟨0, [⟨95,464⟩]⟩, ⟨37, [⟨0,34⟩, ⟨100,463⟩]⟩,
    ⟨53, [⟨0,53⟩, ⟨105,462⟩]⟩, ⟨66, [⟨0,67⟩, ⟨110,460⟩]⟩,
    ⟨78, [⟨0,77⟩, ⟨115,459⟩]⟩, ⟨88, [⟨0,86⟩, ⟨121,458⟩]⟩,
    ⟨98, [⟨0,94⟩, ⟨126,456⟩]⟩, ⟨107, [⟨0,102⟩, ⟨132,455⟩]⟩,
    ⟨115, [⟨0,108⟩, ⟨137,453⟩]⟩, ⟨124, [⟨0,114⟩, ⟨142,452⟩]⟩,
    ⟨132, [⟨0,120⟩, ⟨147,450⟩]⟩,
    ⟨139, [⟨0,126⟩, ⟨152,448⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment110_480 : Segment quarter 110 480 512 20257 :=
  Segment.checked 480 512 20257 [
    ⟨147, [⟨0,131⟩, ⟨156,446⟩]⟩, ⟨154, [⟨0,137⟩, ⟨160,444⟩]⟩,
    ⟨161, [⟨0,143⟩, ⟨164,442⟩]⟩, ⟨168, [⟨0,148⟩, ⟨166,440⟩]⟩,
    ⟨174, [⟨0,155⟩, ⟨166,168⟩, ⟨168,438⟩]⟩, ⟨180, [⟨0,162⟩, ⟨162,168⟩, ⟨168,180⟩, ⟨180,436⟩]⟩,
    ⟨187, [⟨0,168⟩, ⟨168,180⟩, ⟨180,434⟩]⟩, ⟨193, [⟨0,168⟩, ⟨168,180⟩, ⟨180,431⟩]⟩,
    ⟨199, [⟨0,168⟩, ⟨168,192⟩, ⟨192,429⟩]⟩, ⟨204, [⟨0,168⟩, ⟨168,192⟩, ⟨192,426⟩]⟩,
    ⟨210, [⟨0,144⟩, ⟨144,192⟩, ⟨192,424⟩]⟩, ⟨215, [⟨0,192⟩, ⟨192,240⟩, ⟨240,421⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,240⟩, ⟨240,419⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,240⟩, ⟨240,416⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,240⟩, ⟨240,413⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,240⟩, ⟨240,410⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,240⟩, ⟨240,407⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,240⟩, ⟨240,404⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,240⟩, ⟨240,401⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,240⟩, ⟨240,398⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,395⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,240⟩, ⟨240,392⟩]⟩,
    ⟨263, [⟨0,240⟩, ⟨240,389⟩]⟩, ⟨266, [⟨0,240⟩, ⟨240,386⟩]⟩,
    ⟨269, [⟨0,240⟩, ⟨240,382⟩]⟩, ⟨272, [⟨0,240⟩, ⟨240,379⟩]⟩,
    ⟨275, [⟨0,240⟩, ⟨240,375⟩]⟩, ⟨278, [⟨0,240⟩, ⟨240,336⟩, ⟨336,372⟩]⟩,
    ⟨280, [⟨0,240⟩, ⟨240,336⟩, ⟨336,368⟩]⟩, ⟨282, [⟨0,240⟩, ⟨240,288⟩, ⟨288,365⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,288⟩, ⟨288,361⟩]⟩,
    ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,357⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row110 : Segment quarter 110 0 512 149213 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment110_000 segment110_032) (Segment.join segment110_064 segment110_096)) (Segment.join (Segment.join segment110_128 segment110_160) (Segment.join segment110_192 segment110_224))) (Segment.join (Segment.join (Segment.join segment110_256 segment110_288) (Segment.join segment110_320 segment110_352)) (Segment.join (Segment.join segment110_384 segment110_416) (Segment.join segment110_448 segment110_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment111_000 : Segment quarter 111 0 32 18765 :=
  Segment.checked 0 32 18765 [
    ⟨289, [⟨0,192⟩, ⟨192,288⟩, ⟨288,351⟩]⟩, ⟨290, [⟨0,288⟩, ⟨288,347⟩]⟩,
    ⟨291, [⟨0,288⟩, ⟨288,343⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,339⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,334⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,330⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,325⟩]⟩, ⟨295, [⟨0,288⟩, ⟨288,321⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,315⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,309⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,300⟩]⟩, ⟨293, [⟨0,288⟩]⟩,
    ⟨292, [⟨0,281⟩]⟩, ⟨291, [⟨0,277⟩]⟩,
    ⟨289, [⟨0,273⟩]⟩, ⟨288, [⟨0,271⟩]⟩,
    ⟨286, [⟨0,268⟩]⟩, ⟨284, [⟨0,265⟩]⟩,
    ⟨282, [⟨0,263⟩]⟩, ⟨280, [⟨0,260⟩]⟩,
    ⟨278, [⟨0,257⟩, ⟨295,314⟩]⟩, ⟨275, [⟨0,255⟩, ⟨288,321⟩]⟩,
    ⟨272, [⟨0,252⟩, ⟨282,327⟩]⟩, ⟨269, [⟨0,249⟩, ⟨277,333⟩]⟩,
    ⟨266, [⟨0,246⟩, ⟨272,337⟩]⟩, ⟨262, [⟨0,242⟩, ⟨268,342⟩]⟩,
    ⟨259, [⟨0,239⟩, ⟨263,346⟩]⟩, ⟨255, [⟨0,235⟩, ⟨259,350⟩]⟩,
    ⟨251, [⟨0,231⟩, ⟨255,354⟩]⟩, ⟨247, [⟨0,228⟩, ⟨251,358⟩]⟩,
    ⟨243, [⟨0,224⟩, ⟨247,361⟩]⟩,
    ⟨238, [⟨0,219⟩, ⟨243,365⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment111_032 : Segment quarter 111 32 64 15246 :=
  Segment.checked 32 64 15246 [
    ⟨234, [⟨0,215⟩, ⟨239,368⟩]⟩, ⟨229, [⟨0,211⟩, ⟨235,372⟩]⟩,
    ⟨224, [⟨0,207⟩, ⟨231,375⟩]⟩, ⟨219, [⟨0,202⟩, ⟨227,378⟩]⟩,
    ⟨213, [⟨0,198⟩, ⟨222,381⟩]⟩, ⟨208, [⟨0,193⟩, ⟨218,384⟩]⟩,
    ⟨202, [⟨0,188⟩, ⟨214,387⟩]⟩, ⟨196, [⟨0,184⟩, ⟨209,390⟩]⟩,
    ⟨189, [⟨0,179⟩, ⟨205,393⟩]⟩, ⟨183, [⟨0,174⟩, ⟨200,395⟩]⟩,
    ⟨176, [⟨0,169⟩, ⟨195,398⟩]⟩, ⟨170, [⟨0,164⟩, ⟨190,401⟩]⟩,
    ⟨162, [⟨0,158⟩, ⟨185,403⟩]⟩, ⟨155, [⟨0,153⟩, ⟨180,405⟩]⟩,
    ⟨147, [⟨0,147⟩, ⟨175,408⟩]⟩, ⟨139, [⟨0,140⟩, ⟨170,410⟩]⟩,
    ⟨131, [⟨0,133⟩, ⟨165,412⟩]⟩, ⟨122, [⟨0,126⟩, ⟨159,414⟩]⟩,
    ⟨113, [⟨0,118⟩, ⟨154,416⟩]⟩, ⟨103, [⟨0,109⟩, ⟨149,418⟩]⟩,
    ⟨93, [⟨0,98⟩, ⟨145,420⟩]⟩, ⟨81, [⟨0,87⟩, ⟨140,422⟩]⟩,
    ⟨68, [⟨0,73⟩, ⟨135,424⟩]⟩, ⟨53, [⟨0,56⟩, ⟨131,425⟩]⟩,
    ⟨31, [⟨0,31⟩, ⟨126,427⟩]⟩, ⟨0, [⟨122,428⟩]⟩,
    ⟨0, [⟨117,430⟩]⟩, ⟨0, [⟨113,431⟩]⟩,
    ⟨0, [⟨109,432⟩]⟩, ⟨0, [⟨104,434⟩]⟩,
    ⟨0, [⟨100,435⟩]⟩,
    ⟨0, [⟨96,436⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment111_064 : Segment quarter 111 64 96 12675 :=
  Segment.checked 64 96 12675 [
    ⟨0, [⟨92,437⟩]⟩, ⟨0, [⟨88,438⟩]⟩,
    ⟨0, [⟨84,439⟩]⟩, ⟨0, [⟨80,439⟩]⟩,
    ⟨0, [⟨77,440⟩]⟩, ⟨0, [⟨73,440⟩]⟩,
    ⟨0, [⟨69,441⟩]⟩, ⟨0, [⟨65,441⟩]⟩,
    ⟨0, [⟨62,442⟩]⟩, ⟨0, [⟨58,442⟩]⟩,
    ⟨0, [⟨55,442⟩]⟩, ⟨0, [⟨52,442⟩]⟩,
    ⟨0, [⟨48,442⟩]⟩, ⟨0, [⟨45,442⟩]⟩,
    ⟨0, [⟨42,442⟩]⟩, ⟨0, [⟨39,441⟩]⟩,
    ⟨0, [⟨36,441⟩]⟩, ⟨0, [⟨33,441⟩]⟩,
    ⟨0, [⟨30,440⟩]⟩, ⟨0, [⟨27,439⟩]⟩,
    ⟨0, [⟨25,439⟩]⟩, ⟨0, [⟨22,438⟩]⟩,
    ⟨0, [⟨20,437⟩]⟩, ⟨0, [⟨18,436⟩]⟩,
    ⟨0, [⟨16,435⟩]⟩, ⟨0, [⟨14,434⟩]⟩,
    ⟨0, [⟨12,433⟩]⟩, ⟨0, [⟨11,431⟩]⟩,
    ⟨0, [⟨10,430⟩]⟩, ⟨0, [⟨9,428⟩]⟩,
    ⟨0, [⟨9,427⟩]⟩,
    ⟨0, [⟨8,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment111_096 : Segment quarter 111 96 128 16525 :=
  Segment.checked 96 128 16525 [
    ⟨0, [⟨8,423⟩]⟩, ⟨21, [⟨8,421⟩]⟩,
    ⟨44, [⟨8,420⟩]⟩, ⟨59, [⟨8,417⟩]⟩,
    ⟨71, [⟨8,415⟩]⟩, ⟨81, [⟨7,413⟩]⟩,
    ⟨91, [⟨5,411⟩]⟩, ⟨99, [⟨0,408⟩]⟩,
    ⟨107, [⟨0,406⟩]⟩, ⟨114, [⟨0,403⟩]⟩,
    ⟨121, [⟨0,401⟩]⟩, ⟨128, [⟨0,398⟩]⟩,
    ⟨134, [⟨0,395⟩]⟩, ⟨140, [⟨0,392⟩]⟩,
    ⟨145, [⟨0,389⟩]⟩, ⟨150, [⟨0,386⟩]⟩,
    ⟨155, [⟨0,383⟩]⟩, ⟨160, [⟨0,380⟩]⟩,
    ⟨164, [⟨0,376⟩]⟩, ⟨168, [⟨0,373⟩]⟩,
    ⟨172, [⟨0,369⟩]⟩, ⟨176, [⟨0,365⟩]⟩,
    ⟨179, [⟨0,362⟩]⟩, ⟨182, [⟨0,358⟩]⟩,
    ⟨185, [⟨0,354⟩]⟩, ⟨188, [⟨0,350⟩]⟩,
    ⟨190, [⟨0,346⟩]⟩, ⟨192, [⟨0,341⟩]⟩,
    ⟨194, [⟨0,337⟩]⟩, ⟨196, [⟨0,333⟩]⟩,
    ⟨197, [⟨0,328⟩]⟩,
    ⟨198, [⟨0,323⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment111_128 : Segment quarter 111 128 160 11750 :=
  Segment.checked 128 160 11750 [
    ⟨199, [⟨0,319⟩]⟩, ⟨200, [⟨0,314⟩]⟩,
    ⟨200, [⟨0,309⟩]⟩, ⟨201, [⟨0,303⟩]⟩,
    ⟨200, [⟨0,298⟩]⟩, ⟨200, [⟨0,293⟩]⟩,
    ⟨199, [⟨0,287⟩]⟩, ⟨198, [⟨0,282⟩]⟩,
    ⟨196, [⟨0,276⟩]⟩, ⟨195, [⟨0,270⟩]⟩,
    ⟨193, [⟨0,264⟩]⟩, ⟨190, [⟨0,257⟩]⟩,
    ⟨188, [⟨0,251⟩]⟩, ⟨185, [⟨0,244⟩]⟩,
    ⟨181, [⟨0,237⟩]⟩, ⟨178, [⟨0,230⟩]⟩,
    ⟨174, [⟨0,223⟩]⟩, ⟨170, [⟨0,215⟩]⟩,
    ⟨165, [⟨0,207⟩]⟩, ⟨160, [⟨0,199⟩]⟩,
    ⟨154, [⟨0,190⟩]⟩, ⟨148, [⟨0,181⟩]⟩,
    ⟨142, [⟨0,172⟩]⟩, ⟨134, [⟨0,162⟩]⟩,
    ⟨126, [⟨0,151⟩]⟩, ⟨118, [⟨0,140⟩]⟩,
    ⟨108, [⟨0,128⟩]⟩, ⟨97, [⟨0,114⟩]⟩,
    ⟨84, [⟨0,98⟩]⟩, ⟨69, [⟨0,80⟩]⟩,
    ⟨49, [⟨0,55⟩]⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment111_160 : Segment quarter 111 160 192 0 :=
  Segment.checked 160 192 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment111_192 : Segment quarter 111 192 224 0 :=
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
theorem segment111_224 : Segment quarter 111 224 256 0 :=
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
theorem segment111_256 : Segment quarter 111 256 288 23 :=
  Segment.checked 256 288 23 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨2, []⟩,
    ⟨12, []⟩, ⟨9, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment111_288 : Segment quarter 111 288 320 0 :=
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
theorem segment111_320 : Segment quarter 111 320 352 0 :=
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
theorem segment111_352 : Segment quarter 111 352 384 5586 :=
  Segment.checked 352 384 5586 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨67, [⟨0,78⟩]⟩,
    ⟨84, [⟨0,97⟩]⟩, ⟨98, [⟨0,114⟩]⟩,
    ⟨110, [⟨0,128⟩]⟩, ⟨120, [⟨0,141⟩]⟩,
    ⟨130, [⟨0,153⟩]⟩, ⟨138, [⟨0,164⟩]⟩,
    ⟨146, [⟨0,174⟩]⟩, ⟨153, [⟨0,184⟩]⟩,
    ⟨160, [⟨0,193⟩]⟩, ⟨166, [⟨0,202⟩]⟩,
    ⟨172, [⟨0,211⟩]⟩, ⟨178, [⟨0,219⟩]⟩,
    ⟨183, [⟨0,227⟩]⟩, ⟨187, [⟨0,234⟩]⟩,
    ⟨192, [⟨0,242⟩]⟩,
    ⟨196, [⟨0,249⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment111_384 : Segment quarter 111 384 416 17574 :=
  Segment.checked 384 416 17574 [
    ⟨199, [⟨0,256⟩]⟩, ⟨203, [⟨0,263⟩]⟩,
    ⟨206, [⟨0,269⟩]⟩, ⟨208, [⟨0,276⟩]⟩,
    ⟨211, [⟨0,282⟩]⟩, ⟨213, [⟨0,288⟩]⟩,
    ⟨215, [⟨0,294⟩]⟩, ⟨217, [⟨0,300⟩]⟩,
    ⟨218, [⟨0,305⟩]⟩, ⟨220, [⟨0,311⟩]⟩,
    ⟨220, [⟨0,316⟩]⟩, ⟨221, [⟨0,321⟩]⟩,
    ⟨221, [⟨0,327⟩]⟩, ⟨221, [⟨0,332⟩]⟩,
    ⟨221, [⟨0,337⟩]⟩, ⟨221, [⟨0,342⟩]⟩,
    ⟨220, [⟨0,346⟩]⟩, ⟨219, [⟨0,351⟩]⟩,
    ⟨218, [⟨0,355⟩]⟩, ⟨216, [⟨0,360⟩]⟩,
    ⟨214, [⟨0,364⟩]⟩, ⟨213, [⟨0,368⟩]⟩,
    ⟨210, [⟨0,373⟩]⟩, ⟨208, [⟨0,377⟩]⟩,
    ⟨206, [⟨0,381⟩]⟩, ⟨203, [⟨0,385⟩]⟩,
    ⟨200, [⟨0,388⟩]⟩, ⟨197, [⟨0,392⟩]⟩,
    ⟨194, [⟨0,396⟩]⟩, ⟨190, [⟨0,399⟩]⟩,
    ⟨186, [⟨0,403⟩]⟩,
    ⟨182, [⟨0,406⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment111_416 : Segment quarter 111 416 448 16493 :=
  Segment.checked 416 448 16493 [
    ⟨178, [⟨0,409⟩]⟩, ⟨174, [⟨0,412⟩]⟩,
    ⟨169, [⟨0,415⟩]⟩, ⟨164, [⟨0,418⟩]⟩,
    ⟨159, [⟨0,421⟩]⟩, ⟨154, [⟨0,424⟩]⟩,
    ⟨149, [⟨0,427⟩]⟩, ⟨143, [⟨0,430⟩]⟩,
    ⟨137, [⟨0,432⟩]⟩, ⟨131, [⟨0,435⟩]⟩,
    ⟨124, [⟨0,437⟩]⟩, ⟨117, [⟨0,439⟩]⟩,
    ⟨110, [⟨0,442⟩]⟩, ⟨103, [⟨0,444⟩]⟩,
    ⟨95, [⟨0,446⟩]⟩, ⟨86, [⟨6,448⟩]⟩,
    ⟨77, [⟨8,450⟩]⟩, ⟨67, [⟨9,452⟩]⟩,
    ⟨55, [⟨9,453⟩]⟩, ⟨41, [⟨9,455⟩]⟩,
    ⟨19, [⟨10,457⟩]⟩, ⟨0, [⟨10,458⟩]⟩,
    ⟨0, [⟨10,460⟩]⟩, ⟨0, [⟨10,461⟩]⟩,
    ⟨0, [⟨11,462⟩]⟩, ⟨0, [⟨12,463⟩]⟩,
    ⟨0, [⟨13,464⟩]⟩, ⟨0, [⟨14,465⟩]⟩,
    ⟨0, [⟨16,466⟩]⟩, ⟨0, [⟨18,467⟩]⟩,
    ⟨0, [⟨20,468⟩]⟩,
    ⟨0, [⟨22,468⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment111_448 : Segment quarter 111 448 480 14354 :=
  Segment.checked 448 480 14354 [
    ⟨0, [⟨25,469⟩]⟩, ⟨0, [⟨27,469⟩]⟩,
    ⟨0, [⟨30,470⟩]⟩, ⟨0, [⟨33,470⟩]⟩,
    ⟨0, [⟨36,470⟩]⟩, ⟨0, [⟨39,470⟩]⟩,
    ⟨0, [⟨42,471⟩]⟩, ⟨0, [⟨45,470⟩]⟩,
    ⟨0, [⟨49,470⟩]⟩, ⟨0, [⟨52,470⟩]⟩,
    ⟨0, [⟨56,470⟩]⟩, ⟨0, [⟨60,469⟩]⟩,
    ⟨0, [⟨63,469⟩]⟩, ⟨0, [⟨67,468⟩]⟩,
    ⟨0, [⟨71,468⟩]⟩, ⟨0, [⟨75,467⟩]⟩,
    ⟨0, [⟨79,466⟩]⟩, ⟨0, [⟨84,466⟩]⟩,
    ⟨0, [⟨88,465⟩]⟩, ⟨0, [⟨93,464⟩]⟩,
    ⟨22, [⟨0,12⟩, ⟨97,463⟩]⟩, ⟨44, [⟨0,43⟩, ⟨102,461⟩]⟩,
    ⟨59, [⟨0,59⟩, ⟨107,460⟩]⟩, ⟨71, [⟨0,72⟩, ⟨113,459⟩]⟩,
    ⟨82, [⟨0,82⟩, ⟨118,458⟩]⟩, ⟨92, [⟨0,90⟩, ⟨123,456⟩]⟩,
    ⟨102, [⟨0,98⟩, ⟨129,455⟩]⟩, ⟨111, [⟨0,105⟩, ⟨134,453⟩]⟩,
    ⟨119, [⟨0,111⟩, ⟨140,452⟩]⟩, ⟨127, [⟨0,117⟩, ⟨145,450⟩]⟩,
    ⟨135, [⟨0,123⟩, ⟨150,448⟩]⟩,
    ⟨143, [⟨0,129⟩, ⟨154,446⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment111_480 : Segment quarter 111 480 512 20253 :=
  Segment.checked 480 512 20253 [
    ⟨150, [⟨0,134⟩, ⟨159,444⟩]⟩, ⟨157, [⟨0,140⟩, ⟨163,442⟩]⟩,
    ⟨164, [⟨0,145⟩, ⟨166,440⟩]⟩, ⟨171, [⟨0,151⟩, ⟨168,438⟩]⟩,
    ⟨177, [⟨0,158⟩, ⟨168,180⟩, ⟨180,436⟩]⟩, ⟨183, [⟨0,156⟩, ⟨156,168⟩, ⟨168,180⟩, ⟨180,434⟩]⟩,
    ⟨189, [⟨0,168⟩, ⟨168,180⟩, ⟨180,432⟩]⟩, ⟨195, [⟨0,168⟩, ⟨168,180⟩, ⟨180,192⟩, ⟨192,429⟩]⟩,
    ⟨201, [⟨0,168⟩, ⟨168,192⟩, ⟨192,427⟩]⟩, ⟨207, [⟨0,168⟩, ⟨168,192⟩, ⟨192,424⟩]⟩,
    ⟨212, [⟨0,144⟩, ⟨144,192⟩, ⟨192,288⟩, ⟨288,422⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,240⟩, ⟨240,419⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,240⟩, ⟨240,416⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,240⟩, ⟨240,414⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,240⟩, ⟨240,411⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,240⟩, ⟨240,408⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,240⟩, ⟨240,405⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,240⟩, ⟨240,402⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,240⟩, ⟨240,399⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,240⟩, ⟨240,396⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,240⟩, ⟨240,393⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,240⟩, ⟨240,390⟩]⟩,
    ⟨264, [⟨0,240⟩, ⟨240,386⟩]⟩, ⟨268, [⟨0,240⟩, ⟨240,383⟩]⟩,
    ⟨271, [⟨0,240⟩, ⟨240,380⟩]⟩, ⟨274, [⟨0,240⟩, ⟨240,376⟩]⟩,
    ⟨276, [⟨0,240⟩, ⟨240,336⟩, ⟨336,373⟩]⟩, ⟨279, [⟨0,240⟩, ⟨240,336⟩, ⟨336,369⟩]⟩,
    ⟨281, [⟨0,240⟩, ⟨240,288⟩, ⟨288,366⟩]⟩, ⟨283, [⟨0,240⟩, ⟨240,288⟩, ⟨288,362⟩]⟩,
    ⟨285, [⟨0,192⟩, ⟨192,288⟩, ⟨288,358⟩]⟩,
    ⟨287, [⟨0,192⟩, ⟨192,288⟩, ⟨288,354⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row111 : Segment quarter 111 0 512 149244 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment111_000 segment111_032) (Segment.join segment111_064 segment111_096)) (Segment.join (Segment.join segment111_128 segment111_160) (Segment.join segment111_192 segment111_224))) (Segment.join (Segment.join (Segment.join segment111_256 segment111_288) (Segment.join segment111_320 segment111_352)) (Segment.join (Segment.join segment111_384 segment111_416) (Segment.join segment111_448 segment111_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(104:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+104
  have hk0 : 104 ≤ k := by dsimp [k]; omega
  have hk1 : k < 112 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row104,by decide⟩
    · exact ⟨_,row105,by decide⟩
    · exact ⟨_,row106,by decide⟩
    · exact ⟨_,row107,by decide⟩
    · exact ⟨_,row108,by decide⟩
    · exact ⟨_,row109,by decide⟩
    · exact ⟨_,row110,by decide⟩
    · exact ⟨_,row111,by decide⟩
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

