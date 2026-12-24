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
theorem segment112_000 : Segment quarter 112 0 32 18751 :=
  Segment.checked 0 32 18751 [
    ⟨289, [⟨0,192⟩, ⟨192,288⟩, ⟨288,348⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,344⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,340⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,335⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,331⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,326⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,322⟩]⟩, ⟨295, [⟨0,288⟩, ⟨288,316⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,310⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,302⟩]⟩,
    ⟨293, [⟨0,288⟩]⟩, ⟨292, [⟨0,281⟩]⟩,
    ⟨291, [⟨0,277⟩]⟩, ⟨290, [⟨0,274⟩]⟩,
    ⟨289, [⟨0,271⟩]⟩, ⟨287, [⟨0,268⟩]⟩,
    ⟨285, [⟨0,266⟩]⟩, ⟨283, [⟨0,263⟩]⟩,
    ⟨281, [⟨0,261⟩]⟩, ⟨279, [⟨0,258⟩, ⟨296,313⟩]⟩,
    ⟨276, [⟨0,256⟩, ⟨289,321⟩]⟩, ⟨274, [⟨0,253⟩, ⟨283,327⟩]⟩,
    ⟨271, [⟨0,250⟩, ⟨278,332⟩]⟩, ⟨268, [⟨0,247⟩, ⟨273,337⟩]⟩,
    ⟨264, [⟨0,244⟩, ⟨268,342⟩]⟩, ⟨261, [⟨0,241⟩, ⟨264,346⟩]⟩,
    ⟨257, [⟨0,237⟩, ⟨260,350⟩]⟩, ⟨253, [⟨0,233⟩, ⟨256,354⟩]⟩,
    ⟨249, [⟨0,229⟩, ⟨252,357⟩]⟩, ⟨245, [⟨0,225⟩, ⟨248,361⟩]⟩,
    ⟨241, [⟨0,221⟩, ⟨244,365⟩]⟩,
    ⟨236, [⟨0,217⟩, ⟨240,368⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment112_032 : Segment quarter 112 32 64 15198 :=
  Segment.checked 32 64 15198 [
    ⟨231, [⟨0,213⟩, ⟨236,371⟩]⟩, ⟨227, [⟨0,209⟩, ⟨232,375⟩]⟩,
    ⟨221, [⟨0,204⟩, ⟨228,378⟩]⟩, ⟨216, [⟨0,200⟩, ⟨224,381⟩]⟩,
    ⟨211, [⟨0,195⟩, ⟨220,384⟩]⟩, ⟨205, [⟨0,190⟩, ⟨215,387⟩]⟩,
    ⟨199, [⟨0,186⟩, ⟨211,390⟩]⟩, ⟨193, [⟨0,181⟩, ⟨207,393⟩]⟩,
    ⟨187, [⟨0,176⟩, ⟨202,395⟩]⟩, ⟨180, [⟨0,171⟩, ⟨197,398⟩]⟩,
    ⟨173, [⟨0,166⟩, ⟨192,401⟩]⟩, ⟨166, [⟨0,161⟩, ⟨187,403⟩]⟩,
    ⟨159, [⟨0,155⟩, ⟨182,405⟩]⟩, ⟨152, [⟨0,150⟩, ⟨177,408⟩]⟩,
    ⟨144, [⟨0,143⟩, ⟨172,410⟩]⟩, ⟨136, [⟨0,137⟩, ⟨167,412⟩]⟩,
    ⟨127, [⟨0,130⟩, ⟨162,414⟩]⟩, ⟨118, [⟨0,122⟩, ⟨157,416⟩]⟩,
    ⟨109, [⟨0,114⟩, ⟨152,418⟩]⟩, ⟨99, [⟨0,104⟩, ⟨147,420⟩]⟩,
    ⟨88, [⟨0,94⟩, ⟨142,422⟩]⟩, ⟨76, [⟨0,81⟩, ⟨137,424⟩]⟩,
    ⟨62, [⟨0,67⟩, ⟨132,426⟩]⟩, ⟨45, [⟨0,48⟩, ⟨128,427⟩]⟩,
    ⟨17, [⟨0,9⟩, ⟨123,429⟩]⟩, ⟨0, [⟨119,430⟩]⟩,
    ⟨0, [⟨115,432⟩]⟩, ⟨0, [⟨110,433⟩]⟩,
    ⟨0, [⟨106,434⟩]⟩, ⟨0, [⟨102,435⟩]⟩,
    ⟨0, [⟨98,436⟩]⟩,
    ⟨0, [⟨94,437⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment112_064 : Segment quarter 112 64 96 12747 :=
  Segment.checked 64 96 12747 [
    ⟨0, [⟨90,438⟩]⟩, ⟨0, [⟨86,439⟩]⟩,
    ⟨0, [⟨82,440⟩]⟩, ⟨0, [⟨78,441⟩]⟩,
    ⟨0, [⟨74,441⟩]⟩, ⟨0, [⟨70,442⟩]⟩,
    ⟨0, [⟨67,442⟩]⟩, ⟨0, [⟨63,443⟩]⟩,
    ⟨0, [⟨60,443⟩]⟩, ⟨0, [⟨56,443⟩]⟩,
    ⟨0, [⟨53,443⟩]⟩, ⟨0, [⟨49,443⟩]⟩,
    ⟨0, [⟨46,443⟩]⟩, ⟨0, [⟨43,443⟩]⟩,
    ⟨0, [⟨40,443⟩]⟩, ⟨0, [⟨37,442⟩]⟩,
    ⟨0, [⟨34,442⟩]⟩, ⟨0, [⟨31,441⟩]⟩,
    ⟨0, [⟨28,441⟩]⟩, ⟨0, [⟨26,440⟩]⟩,
    ⟨0, [⟨23,439⟩]⟩, ⟨0, [⟨21,438⟩]⟩,
    ⟨0, [⟨19,437⟩]⟩, ⟨0, [⟨17,436⟩]⟩,
    ⟨0, [⟨15,435⟩]⟩, ⟨0, [⟨13,434⟩]⟩,
    ⟨0, [⟨12,433⟩]⟩, ⟨0, [⟨10,431⟩]⟩,
    ⟨0, [⟨10,430⟩]⟩, ⟨0, [⟨9,428⟩]⟩,
    ⟨0, [⟨9,427⟩]⟩,
    ⟨0, [⟨8,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment112_096 : Segment quarter 112 96 128 16630 :=
  Segment.checked 96 128 16630 [
    ⟨0, [⟨8,423⟩]⟩, ⟨38, [⟨8,421⟩]⟩,
    ⟨54, [⟨8,419⟩]⟩, ⟨67, [⟨8,417⟩]⟩,
    ⟨78, [⟨7,415⟩]⟩, ⟨88, [⟨6,413⟩]⟩,
    ⟨96, [⟨2,410⟩]⟩, ⟨104, [⟨0,408⟩]⟩,
    ⟨112, [⟨0,405⟩]⟩, ⟨119, [⟨0,403⟩]⟩,
    ⟨126, [⟨0,400⟩]⟩, ⟨132, [⟨0,397⟩]⟩,
    ⟨138, [⟨0,394⟩]⟩, ⟨143, [⟨0,392⟩]⟩,
    ⟨149, [⟨0,388⟩]⟩, ⟨154, [⟨0,385⟩]⟩,
    ⟨158, [⟨0,382⟩]⟩, ⟨163, [⟨0,379⟩]⟩,
    ⟨167, [⟨0,375⟩]⟩, ⟨171, [⟨0,372⟩]⟩,
    ⟨175, [⟨0,368⟩]⟩, ⟨178, [⟨0,364⟩]⟩,
    ⟨181, [⟨0,361⟩]⟩, ⟨184, [⟨0,357⟩]⟩,
    ⟨187, [⟨0,353⟩]⟩, ⟨189, [⟨0,349⟩]⟩,
    ⟨192, [⟨0,344⟩]⟩, ⟨194, [⟨0,340⟩]⟩,
    ⟨196, [⟨0,336⟩]⟩, ⟨197, [⟨0,331⟩]⟩,
    ⟨198, [⟨0,327⟩]⟩,
    ⟨199, [⟨0,322⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment112_128 : Segment quarter 112 128 160 11581 :=
  Segment.checked 128 160 11581 [
    ⟨200, [⟨0,317⟩]⟩, ⟨201, [⟨0,312⟩]⟩,
    ⟨201, [⟨0,307⟩]⟩, ⟨201, [⟨0,302⟩]⟩,
    ⟨201, [⟨0,296⟩]⟩, ⟨200, [⟨0,291⟩]⟩,
    ⟨199, [⟨0,285⟩]⟩, ⟨198, [⟨0,279⟩]⟩,
    ⟨196, [⟨0,274⟩]⟩, ⟨194, [⟨0,268⟩]⟩,
    ⟨192, [⟨0,261⟩]⟩, ⟨190, [⟨0,255⟩]⟩,
    ⟨187, [⟨0,248⟩]⟩, ⟨184, [⟨0,242⟩]⟩,
    ⟨180, [⟨0,235⟩]⟩, ⟨177, [⟨0,227⟩]⟩,
    ⟨173, [⟨0,220⟩]⟩, ⟨168, [⟨0,212⟩]⟩,
    ⟨163, [⟨0,204⟩]⟩, ⟨158, [⟨0,196⟩]⟩,
    ⟨152, [⟨0,187⟩]⟩, ⟨146, [⟨0,178⟩]⟩,
    ⟨139, [⟨0,168⟩]⟩, ⟨131, [⟨0,158⟩]⟩,
    ⟨123, [⟨0,147⟩]⟩, ⟨114, [⟨0,135⟩]⟩,
    ⟨104, [⟨0,122⟩]⟩, ⟨92, [⟨0,108⟩]⟩,
    ⟨79, [⟨0,91⟩]⟩, ⟨62, [⟨0,71⟩]⟩,
    ⟨38, [⟨0,42⟩]⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment112_160 : Segment quarter 112 160 192 0 :=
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
theorem segment112_192 : Segment quarter 112 192 224 0 :=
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
theorem segment112_224 : Segment quarter 112 224 256 0 :=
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
theorem segment112_256 : Segment quarter 112 256 288 18 :=
  Segment.checked 256 288 18 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨8, []⟩,
    ⟨10, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment112_288 : Segment quarter 112 288 320 0 :=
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
theorem segment112_320 : Segment quarter 112 320 352 0 :=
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
theorem segment112_352 : Segment quarter 112 352 384 5777 :=
  Segment.checked 352 384 5777 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨21, [⟨0,22⟩]⟩,
    ⟨55, [⟨0,63⟩]⟩, ⟨75, [⟨0,86⟩]⟩,
    ⟨90, [⟨0,104⟩]⟩, ⟨103, [⟨0,120⟩]⟩,
    ⟨114, [⟨0,133⟩]⟩, ⟨124, [⟨0,146⟩]⟩,
    ⟨133, [⟨0,157⟩]⟩, ⟨141, [⟨0,168⟩]⟩,
    ⟨149, [⟨0,178⟩]⟩, ⟨156, [⟨0,188⟩]⟩,
    ⟨163, [⟨0,197⟩]⟩, ⟨169, [⟨0,206⟩]⟩,
    ⟨174, [⟨0,214⟩]⟩, ⟨179, [⟨0,222⟩]⟩,
    ⟨184, [⟨0,230⟩]⟩, ⟨189, [⟨0,237⟩]⟩,
    ⟨193, [⟨0,245⟩]⟩,
    ⟨197, [⟨0,252⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment112_384 : Segment quarter 112 384 416 17597 :=
  Segment.checked 384 416 17597 [
    ⟨200, [⟨0,258⟩]⟩, ⟨204, [⟨0,265⟩]⟩,
    ⟨206, [⟨0,272⟩]⟩, ⟨209, [⟨0,278⟩]⟩,
    ⟨212, [⟨0,284⟩]⟩, ⟨214, [⟨0,290⟩]⟩,
    ⟨215, [⟨0,296⟩]⟩, ⟨217, [⟨0,302⟩]⟩,
    ⟨218, [⟨0,307⟩]⟩, ⟨219, [⟨0,313⟩]⟩,
    ⟨220, [⟨0,318⟩]⟩, ⟨221, [⟨0,323⟩]⟩,
    ⟨221, [⟨0,328⟩]⟩, ⟨221, [⟨0,333⟩]⟩,
    ⟨220, [⟨0,338⟩]⟩, ⟨220, [⟨0,343⟩]⟩,
    ⟨219, [⟨0,348⟩]⟩, ⟨218, [⟨0,352⟩]⟩,
    ⟨216, [⟨0,357⟩]⟩, ⟨215, [⟨0,361⟩]⟩,
    ⟨213, [⟨0,366⟩]⟩, ⟨211, [⟨0,370⟩]⟩,
    ⟨209, [⟨0,374⟩]⟩, ⟨206, [⟨0,378⟩]⟩,
    ⟨204, [⟨0,382⟩]⟩, ⟨201, [⟨0,386⟩]⟩,
    ⟨198, [⟨0,390⟩]⟩, ⟨195, [⟨0,393⟩]⟩,
    ⟨191, [⟨0,397⟩]⟩, ⟨187, [⟨0,400⟩]⟩,
    ⟨184, [⟨0,404⟩]⟩,
    ⟨180, [⟨0,407⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment112_416 : Segment quarter 112 416 448 16368 :=
  Segment.checked 416 448 16368 [
    ⟨175, [⟨0,410⟩]⟩, ⟨171, [⟨0,413⟩]⟩,
    ⟨166, [⟨0,416⟩]⟩, ⟨161, [⟨0,419⟩]⟩,
    ⟨156, [⟨0,422⟩]⟩, ⟨151, [⟨0,425⟩]⟩,
    ⟨145, [⟨0,428⟩]⟩, ⟨139, [⟨0,430⟩]⟩,
    ⟨133, [⟨0,433⟩]⟩, ⟨127, [⟨0,435⟩]⟩,
    ⟨120, [⟨0,438⟩]⟩, ⟨113, [⟨0,440⟩]⟩,
    ⟨105, [⟨0,442⟩]⟩, ⟨98, [⟨0,444⟩]⟩,
    ⟨89, [⟨5,446⟩]⟩, ⟨80, [⟨7,448⟩]⟩,
    ⟨70, [⟨8,450⟩]⟩, ⟨59, [⟨9,452⟩]⟩,
    ⟨46, [⟨9,454⟩]⟩, ⟨28, [⟨10,455⟩]⟩,
    ⟨0, [⟨10,457⟩]⟩, ⟨0, [⟨10,458⟩]⟩,
    ⟨0, [⟨10,459⟩]⟩, ⟨0, [⟨10,461⟩]⟩,
    ⟨0, [⟨11,462⟩]⟩, ⟨0, [⟨12,463⟩]⟩,
    ⟨0, [⟨14,464⟩]⟩, ⟨0, [⟨15,465⟩]⟩,
    ⟨0, [⟨17,466⟩]⟩, ⟨0, [⟨19,467⟩]⟩,
    ⟨0, [⟨21,467⟩]⟩,
    ⟨0, [⟨24,468⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment112_448 : Segment quarter 112 448 480 14356 :=
  Segment.checked 448 480 14356 [
    ⟨0, [⟨26,468⟩]⟩, ⟨0, [⟨29,469⟩]⟩,
    ⟨0, [⟨32,469⟩]⟩, ⟨0, [⟨35,469⟩]⟩,
    ⟨0, [⟨38,470⟩]⟩, ⟨0, [⟨41,470⟩]⟩,
    ⟨0, [⟨44,470⟩]⟩, ⟨0, [⟨47,470⟩]⟩,
    ⟨0, [⟨51,469⟩]⟩, ⟨0, [⟨54,469⟩]⟩,
    ⟨0, [⟨58,469⟩]⟩, ⟨0, [⟨62,468⟩]⟩,
    ⟨0, [⟨66,468⟩]⟩, ⟨0, [⟨70,467⟩]⟩,
    ⟨0, [⟨74,467⟩]⟩, ⟨0, [⟨78,466⟩]⟩,
    ⟨0, [⟨82,465⟩]⟩, ⟨0, [⟨86,464⟩]⟩,
    ⟨0, [⟨91,463⟩]⟩, ⟨0, [⟨95,462⟩]⟩,
    ⟨33, [⟨0,29⟩, ⟨100,461⟩]⟩, ⟨51, [⟨0,51⟩, ⟨105,460⟩]⟩,
    ⟨64, [⟨0,65⟩, ⟨110,459⟩]⟩, ⟨76, [⟨0,76⟩, ⟨115,458⟩]⟩,
    ⟨87, [⟨0,86⟩, ⟨121,456⟩]⟩, ⟨96, [⟨0,94⟩, ⟨126,455⟩]⟩,
    ⟨106, [⟨0,101⟩, ⟨132,453⟩]⟩, ⟨114, [⟨0,108⟩, ⟨137,452⟩]⟩,
    ⟨123, [⟨0,114⟩, ⟨142,450⟩]⟩, ⟨131, [⟨0,120⟩, ⟨148,448⟩]⟩,
    ⟨138, [⟨0,126⟩, ⟨152,446⟩]⟩,
    ⟨146, [⟨0,131⟩, ⟨157,444⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment112_480 : Segment quarter 112 480 512 20249 :=
  Segment.checked 480 512 20249 [
    ⟨153, [⟨0,137⟩, ⟨161,443⟩]⟩, ⟨160, [⟨0,143⟩, ⟨165,441⟩]⟩,
    ⟨167, [⟨0,148⟩, ⟨168,438⟩]⟩, ⟨174, [⟨0,154⟩, ⟨170,436⟩]⟩,
    ⟨180, [⟨0,161⟩, ⟨170,180⟩, ⟨180,434⟩]⟩, ⟨186, [⟨0,168⟩, ⟨168,180⟩, ⟨180,432⟩]⟩,
    ⟨192, [⟨0,168⟩, ⟨168,180⟩, ⟨180,192⟩, ⟨192,429⟩]⟩, ⟨198, [⟨0,168⟩, ⟨168,192⟩, ⟨192,427⟩]⟩,
    ⟨204, [⟨0,168⟩, ⟨168,192⟩, ⟨192,425⟩]⟩, ⟨209, [⟨0,144⟩, ⟨144,192⟩, ⟨192,422⟩]⟩,
    ⟨215, [⟨0,192⟩, ⟨192,240⟩, ⟨240,419⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,240⟩, ⟨240,417⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,240⟩, ⟨240,414⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,240⟩, ⟨240,411⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,240⟩, ⟨240,409⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,240⟩, ⟨240,406⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,240⟩, ⟨240,403⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,240⟩, ⟨240,400⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,240⟩, ⟨240,397⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,393⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,240⟩, ⟨240,390⟩]⟩, ⟨263, [⟨0,240⟩, ⟨240,387⟩]⟩,
    ⟨266, [⟨0,240⟩, ⟨240,384⟩]⟩, ⟨269, [⟨0,240⟩, ⟨240,380⟩]⟩,
    ⟨272, [⟨0,240⟩, ⟨240,377⟩]⟩, ⟨275, [⟨0,240⟩, ⟨240,336⟩, ⟨336,374⟩]⟩,
    ⟨278, [⟨0,240⟩, ⟨240,336⟩, ⟨336,370⟩]⟩, ⟨280, [⟨0,240⟩, ⟨240,288⟩, ⟨288,366⟩]⟩,
    ⟨282, [⟨0,240⟩, ⟨240,288⟩, ⟨288,363⟩]⟩, ⟨284, [⟨0,240⟩, ⟨240,288⟩, ⟨288,359⟩]⟩,
    ⟨286, [⟨0,192⟩, ⟨192,288⟩, ⟨288,355⟩]⟩,
    ⟨288, [⟨0,192⟩, ⟨192,288⟩, ⟨288,351⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row112 : Segment quarter 112 0 512 149272 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment112_000 segment112_032) (Segment.join segment112_064 segment112_096)) (Segment.join (Segment.join segment112_128 segment112_160) (Segment.join segment112_192 segment112_224))) (Segment.join (Segment.join (Segment.join segment112_256 segment112_288) (Segment.join segment112_320 segment112_352)) (Segment.join (Segment.join segment112_384 segment112_416) (Segment.join segment112_448 segment112_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment113_000 : Segment quarter 113 0 32 18747 :=
  Segment.checked 0 32 18747 [
    ⟨290, [⟨0,192⟩, ⟨192,288⟩, ⟨288,345⟩]⟩, ⟨291, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨292, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,332⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,327⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,323⟩]⟩,
    ⟨295, [⟨0,288⟩, ⟨288,317⟩]⟩, ⟨295, [⟨0,288⟩, ⟨288,311⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,302⟩]⟩, ⟨294, [⟨0,288⟩]⟩,
    ⟨293, [⟨0,281⟩]⟩, ⟨292, [⟨0,277⟩]⟩,
    ⟨291, [⟨0,274⟩]⟩, ⟨290, [⟨0,271⟩]⟩,
    ⟨288, [⟨0,269⟩]⟩, ⟨286, [⟨0,267⟩]⟩,
    ⟨285, [⟨0,264⟩]⟩, ⟨282, [⟨0,262⟩]⟩,
    ⟨280, [⟨0,259⟩, ⟨297,312⟩]⟩, ⟨278, [⟨0,257⟩, ⟨289,321⟩]⟩,
    ⟨275, [⟨0,254⟩, ⟨284,327⟩]⟩, ⟨272, [⟨0,252⟩, ⟨279,332⟩]⟩,
    ⟨269, [⟨0,249⟩, ⟨274,337⟩]⟩, ⟨266, [⟨0,246⟩, ⟨269,341⟩]⟩,
    ⟨263, [⟨0,242⟩, ⟨265,345⟩]⟩, ⟨259, [⟨0,239⟩, ⟨261,349⟩]⟩,
    ⟨256, [⟨0,235⟩, ⟨257,353⟩]⟩, ⟨252, [⟨0,232⟩, ⟨253,357⟩]⟩,
    ⟨248, [⟨0,228⟩, ⟨249,361⟩]⟩, ⟨243, [⟨0,223⟩, ⟨245,364⟩]⟩,
    ⟨239, [⟨0,219⟩, ⟨241,368⟩]⟩,
    ⟨234, [⟨0,215⟩, ⟨237,371⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment113_032 : Segment quarter 113 32 64 15164 :=
  Segment.checked 32 64 15164 [
    ⟨229, [⟨0,211⟩, ⟨233,375⟩]⟩, ⟨224, [⟨0,206⟩, ⟨229,378⟩]⟩,
    ⟨219, [⟨0,202⟩, ⟨225,381⟩]⟩, ⟨214, [⟨0,197⟩, ⟨221,384⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨217,387⟩]⟩, ⟨202, [⟨0,188⟩, ⟨213,390⟩]⟩,
    ⟨196, [⟨0,183⟩, ⟨208,393⟩]⟩, ⟨190, [⟨0,178⟩, ⟨204,395⟩]⟩,
    ⟨184, [⟨0,173⟩, ⟨199,398⟩]⟩, ⟨177, [⟨0,168⟩, ⟨194,401⟩]⟩,
    ⟨170, [⟨0,163⟩, ⟨190,403⟩]⟩, ⟨163, [⟨0,158⟩, ⟨185,406⟩]⟩,
    ⟨156, [⟨0,152⟩, ⟨179,408⟩]⟩, ⟨148, [⟨0,147⟩, ⟨174,410⟩]⟩,
    ⟨140, [⟨0,140⟩, ⟨169,412⟩]⟩, ⟨132, [⟨0,134⟩, ⟨164,415⟩]⟩,
    ⟨124, [⟨0,126⟩, ⟨159,417⟩]⟩, ⟨114, [⟨0,118⟩, ⟨154,419⟩]⟩,
    ⟨105, [⟨0,110⟩, ⟨149,421⟩]⟩, ⟨95, [⟨0,100⟩, ⟨144,422⟩]⟩,
    ⟨83, [⟨0,89⟩, ⟨139,424⟩]⟩, ⟨71, [⟨0,76⟩, ⟨134,426⟩]⟩,
    ⟨56, [⟨0,60⟩, ⟨130,428⟩]⟩, ⟨36, [⟨0,37⟩, ⟨125,429⟩]⟩,
    ⟨0, [⟨121,431⟩]⟩, ⟨0, [⟨116,432⟩]⟩,
    ⟨0, [⟨112,433⟩]⟩, ⟨0, [⟨108,435⟩]⟩,
    ⟨0, [⟨103,436⟩]⟩, ⟨0, [⟨99,437⟩]⟩,
    ⟨0, [⟨95,438⟩]⟩,
    ⟨0, [⟨91,439⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment113_064 : Segment quarter 113 64 96 12829 :=
  Segment.checked 64 96 12829 [
    ⟨0, [⟨87,440⟩]⟩, ⟨0, [⟨83,441⟩]⟩,
    ⟨0, [⟨79,441⟩]⟩, ⟨0, [⟨76,442⟩]⟩,
    ⟨0, [⟨72,442⟩]⟩, ⟨0, [⟨68,443⟩]⟩,
    ⟨0, [⟨64,443⟩]⟩, ⟨0, [⟨61,444⟩]⟩,
    ⟨0, [⟨57,444⟩]⟩, ⟨0, [⟨54,444⟩]⟩,
    ⟨0, [⟨51,444⟩]⟩, ⟨0, [⟨47,444⟩]⟩,
    ⟨0, [⟨44,444⟩]⟩, ⟨0, [⟨41,444⟩]⟩,
    ⟨0, [⟨38,443⟩]⟩, ⟨0, [⟨35,443⟩]⟩,
    ⟨0, [⟨32,442⟩]⟩, ⟨0, [⟨29,442⟩]⟩,
    ⟨0, [⟨27,441⟩]⟩, ⟨0, [⟨24,441⟩]⟩,
    ⟨0, [⟨22,440⟩]⟩, ⟨0, [⟨19,439⟩]⟩,
    ⟨0, [⟨17,438⟩]⟩, ⟨0, [⟨15,437⟩]⟩,
    ⟨0, [⟨14,436⟩]⟩, ⟨0, [⟨12,434⟩]⟩,
    ⟨0, [⟨11,433⟩]⟩, ⟨0, [⟨10,432⟩]⟩,
    ⟨0, [⟨9,430⟩]⟩, ⟨0, [⟨9,429⟩]⟩,
    ⟨0, [⟨8,427⟩]⟩,
    ⟨0, [⟨8,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment113_096 : Segment quarter 113 96 128 16751 :=
  Segment.checked 96 128 16751 [
    ⟨30, [⟨8,423⟩]⟩, ⟨49, [⟨8,421⟩]⟩,
    ⟨63, [⟨8,419⟩]⟩, ⟨74, [⟨7,417⟩]⟩,
    ⟨84, [⟨6,415⟩]⟩, ⟨93, [⟨4,412⟩]⟩,
    ⟨102, [⟨0,410⟩]⟩, ⟨109, [⟨0,408⟩]⟩,
    ⟨117, [⟨0,405⟩]⟩, ⟨123, [⟨0,402⟩]⟩,
    ⟨130, [⟨0,400⟩]⟩, ⟨136, [⟨0,397⟩]⟩,
    ⟨141, [⟨0,394⟩]⟩, ⟨147, [⟨0,391⟩]⟩,
    ⟨152, [⟨0,388⟩]⟩, ⟨157, [⟨0,385⟩]⟩,
    ⟨161, [⟨0,381⟩]⟩, ⟨166, [⟨0,378⟩]⟩,
    ⟨170, [⟨0,374⟩]⟩, ⟨173, [⟨0,371⟩]⟩,
    ⟨177, [⟨0,367⟩]⟩, ⟨180, [⟨0,363⟩]⟩,
    ⟨183, [⟨0,359⟩]⟩, ⟨186, [⟨0,356⟩]⟩,
    ⟨189, [⟨0,351⟩]⟩, ⟨191, [⟨0,347⟩]⟩,
    ⟨193, [⟨0,343⟩]⟩, ⟨195, [⟨0,339⟩]⟩,
    ⟨197, [⟨0,334⟩]⟩, ⟨198, [⟨0,330⟩]⟩,
    ⟨200, [⟨0,325⟩]⟩,
    ⟨201, [⟨0,320⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment113_128 : Segment quarter 113 128 160 11392 :=
  Segment.checked 128 160 11392 [
    ⟨201, [⟨0,315⟩]⟩, ⟨202, [⟨0,310⟩]⟩,
    ⟨202, [⟨0,305⟩]⟩, ⟨202, [⟨0,300⟩]⟩,
    ⟨201, [⟨0,294⟩]⟩, ⟨200, [⟨0,289⟩]⟩,
    ⟨199, [⟨0,283⟩]⟩, ⟨198, [⟨0,277⟩]⟩,
    ⟨196, [⟨0,271⟩]⟩, ⟨194, [⟨0,265⟩]⟩,
    ⟨192, [⟨0,259⟩]⟩, ⟨189, [⟨0,253⟩]⟩,
    ⟨186, [⟨0,246⟩]⟩, ⟨183, [⟨0,239⟩]⟩,
    ⟨179, [⟨0,232⟩]⟩, ⟨175, [⟨0,225⟩]⟩,
    ⟨171, [⟨0,217⟩]⟩, ⟨166, [⟨0,209⟩]⟩,
    ⟨161, [⟨0,201⟩]⟩, ⟨156, [⟨0,193⟩]⟩,
    ⟨150, [⟨0,184⟩]⟩, ⟨143, [⟨0,174⟩]⟩,
    ⟨136, [⟨0,164⟩]⟩, ⟨128, [⟨0,154⟩]⟩,
    ⟨120, [⟨0,143⟩]⟩, ⟨110, [⟨0,130⟩]⟩,
    ⟨100, [⟨0,117⟩]⟩, ⟨87, [⟨0,102⟩]⟩,
    ⟨73, [⟨0,84⟩]⟩, ⟨54, [⟨0,61⟩]⟩,
    ⟨21, [⟨0,21⟩]⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment113_160 : Segment quarter 113 160 192 0 :=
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
theorem segment113_192 : Segment quarter 113 192 224 0 :=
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
theorem segment113_224 : Segment quarter 113 224 256 0 :=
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
theorem segment113_256 : Segment quarter 113 256 288 14 :=
  Segment.checked 256 288 14 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨10, []⟩,
    ⟨4, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment113_288 : Segment quarter 113 288 320 0 :=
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
theorem segment113_320 : Segment quarter 113 320 352 0 :=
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
theorem segment113_352 : Segment quarter 113 352 384 5949 :=
  Segment.checked 352 384 5949 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨38, [⟨0,43⟩]⟩,
    ⟨63, [⟨0,73⟩]⟩, ⟨81, [⟨0,94⟩]⟩,
    ⟨95, [⟨0,111⟩]⟩, ⟨107, [⟨0,125⟩]⟩,
    ⟨118, [⟨0,139⟩]⟩, ⟨128, [⟨0,151⟩]⟩,
    ⟨136, [⟨0,162⟩]⟩, ⟨144, [⟨0,172⟩]⟩,
    ⟨152, [⟨0,182⟩]⟩, ⟨158, [⟨0,191⟩]⟩,
    ⟨165, [⟨0,200⟩]⟩, ⟨171, [⟨0,209⟩]⟩,
    ⟨176, [⟨0,217⟩]⟩, ⟨181, [⟨0,225⟩]⟩,
    ⟨186, [⟨0,233⟩]⟩, ⟨190, [⟨0,240⟩]⟩,
    ⟨194, [⟨0,247⟩]⟩,
    ⟨198, [⟨0,254⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment113_384 : Segment quarter 113 384 416 17616 :=
  Segment.checked 384 416 17616 [
    ⟨201, [⟨0,261⟩]⟩, ⟨204, [⟨0,268⟩]⟩,
    ⟨207, [⟨0,274⟩]⟩, ⟨210, [⟨0,280⟩]⟩,
    ⟨212, [⟨0,286⟩]⟩, ⟨214, [⟨0,292⟩]⟩,
    ⟨216, [⟨0,298⟩]⟩, ⟨217, [⟨0,304⟩]⟩,
    ⟨218, [⟨0,309⟩]⟩, ⟨219, [⟨0,315⟩]⟩,
    ⟨220, [⟨0,320⟩]⟩, ⟨220, [⟨0,325⟩]⟩,
    ⟨220, [⟨0,330⟩]⟩, ⟨220, [⟨0,335⟩]⟩,
    ⟨219, [⟨0,340⟩]⟩, ⟨219, [⟨0,345⟩]⟩,
    ⟨218, [⟨0,350⟩]⟩, ⟨216, [⟨0,354⟩]⟩,
    ⟨215, [⟨0,358⟩]⟩, ⟨213, [⟨0,363⟩]⟩,
    ⟨211, [⟨0,367⟩]⟩, ⟨209, [⟨0,371⟩]⟩,
    ⟨207, [⟨0,375⟩]⟩, ⟨204, [⟨0,379⟩]⟩,
    ⟨202, [⟨0,383⟩]⟩, ⟨199, [⟨0,387⟩]⟩,
    ⟨196, [⟨0,391⟩]⟩, ⟨192, [⟨0,394⟩]⟩,
    ⟨189, [⟨0,398⟩]⟩, ⟨185, [⟨0,401⟩]⟩,
    ⟨181, [⟨0,405⟩]⟩,
    ⟨177, [⟨0,408⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment113_416 : Segment quarter 113 416 448 16235 :=
  Segment.checked 416 448 16235 [
    ⟨172, [⟨0,411⟩]⟩, ⟨168, [⟨0,414⟩]⟩,
    ⟨163, [⟨0,417⟩]⟩, ⟨158, [⟨0,420⟩]⟩,
    ⟨152, [⟨0,423⟩]⟩, ⟨147, [⟨0,426⟩]⟩,
    ⟨141, [⟨0,428⟩]⟩, ⟨135, [⟨0,431⟩]⟩,
    ⟨129, [⟨0,433⟩]⟩, ⟨122, [⟨0,436⟩]⟩,
    ⟨115, [⟨0,438⟩]⟩, ⟨108, [⟨0,440⟩]⟩,
    ⟨100, [⟨0,442⟩]⟩, ⟨92, [⟨3,445⟩]⟩,
    ⟨84, [⟨7,447⟩]⟩, ⟨74, [⟨8,448⟩]⟩,
    ⟨63, [⟨9,450⟩]⟩, ⟨51, [⟨9,452⟩]⟩,
    ⟨35, [⟨9,454⟩]⟩, ⟨0, [⟨10,455⟩]⟩,
    ⟨0, [⟨10,457⟩]⟩, ⟨0, [⟨10,458⟩]⟩,
    ⟨0, [⟨10,459⟩]⟩, ⟨0, [⟨11,461⟩]⟩,
    ⟨0, [⟨12,462⟩]⟩, ⟨0, [⟨13,463⟩]⟩,
    ⟨0, [⟨15,464⟩]⟩, ⟨0, [⟨16,465⟩]⟩,
    ⟨0, [⟨18,465⟩]⟩, ⟨0, [⟨20,466⟩]⟩,
    ⟨0, [⟨23,467⟩]⟩,
    ⟨0, [⟨25,467⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment113_448 : Segment quarter 113 448 480 14366 :=
  Segment.checked 448 480 14366 [
    ⟨0, [⟨28,468⟩]⟩, ⟨0, [⟨31,468⟩]⟩,
    ⟨0, [⟨34,469⟩]⟩, ⟨0, [⟨37,469⟩]⟩,
    ⟨0, [⟨40,469⟩]⟩, ⟨0, [⟨43,469⟩]⟩,
    ⟨0, [⟨46,469⟩]⟩, ⟨0, [⟨50,469⟩]⟩,
    ⟨0, [⟨53,469⟩]⟩, ⟨0, [⟨57,468⟩]⟩,
    ⟨0, [⟨60,468⟩]⟩, ⟨0, [⟨64,467⟩]⟩,
    ⟨0, [⟨68,467⟩]⟩, ⟨0, [⟨72,466⟩]⟩,
    ⟨0, [⟨76,466⟩]⟩, ⟨0, [⟨80,465⟩]⟩,
    ⟨0, [⟨84,464⟩]⟩, ⟨0, [⟨89,463⟩]⟩,
    ⟨0, [⟨93,462⟩]⟩, ⟨15, [⟨98,461⟩]⟩,
    ⟨41, [⟨0,39⟩, ⟨103,460⟩]⟩, ⟨57, [⟨0,57⟩, ⟨108,459⟩]⟩,
    ⟨69, [⟨0,70⟩, ⟨113,457⟩]⟩, ⟨81, [⟨0,81⟩, ⟨118,456⟩]⟩,
    ⟨91, [⟨0,90⟩, ⟨124,455⟩]⟩, ⟨101, [⟨0,98⟩, ⟨129,453⟩]⟩,
    ⟨110, [⟨0,105⟩, ⟨135,452⟩]⟩, ⟨118, [⟨0,111⟩, ⟨140,450⟩]⟩,
    ⟨126, [⟨0,117⟩, ⟨145,448⟩]⟩, ⟨134, [⟨0,123⟩, ⟨150,446⟩]⟩,
    ⟨142, [⟨0,129⟩, ⟨155,445⟩]⟩,
    ⟨149, [⟨0,134⟩, ⟨159,443⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment113_480 : Segment quarter 113 480 512 20242 :=
  Segment.checked 480 512 20242 [
    ⟨156, [⟨0,140⟩, ⟨164,441⟩]⟩, ⟨163, [⟨0,145⟩, ⟨167,439⟩]⟩,
    ⟨170, [⟨0,151⟩, ⟨170,437⟩]⟩, ⟨177, [⟨0,157⟩, ⟨171,434⟩]⟩,
    ⟨183, [⟨0,165⟩, ⟨171,180⟩, ⟨180,432⟩]⟩, ⟨189, [⟨0,168⟩, ⟨168,180⟩, ⟨180,430⟩]⟩,
    ⟨195, [⟨0,168⟩, ⟨168,180⟩, ⟨180,192⟩, ⟨192,427⟩]⟩, ⟨201, [⟨0,168⟩, ⟨168,192⟩, ⟨192,425⟩]⟩,
    ⟨206, [⟨0,168⟩, ⟨168,192⟩, ⟨192,422⟩]⟩, ⟨212, [⟨0,144⟩, ⟨144,192⟩, ⟨192,240⟩, ⟨240,420⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,240⟩, ⟨240,417⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,216⟩, ⟨216,415⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,216⟩, ⟨216,412⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,240⟩, ⟨240,409⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,240⟩, ⟨240,406⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,240⟩, ⟨240,403⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,240⟩, ⟨240,400⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,240⟩, ⟨240,397⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,240⟩, ⟨240,394⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,240⟩, ⟨240,391⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,240⟩, ⟨240,388⟩]⟩, ⟨264, [⟨0,240⟩, ⟨240,384⟩]⟩,
    ⟨268, [⟨0,240⟩, ⟨240,381⟩]⟩, ⟨271, [⟨0,240⟩, ⟨240,378⟩]⟩,
    ⟨274, [⟨0,240⟩, ⟨240,360⟩, ⟨360,374⟩]⟩, ⟨276, [⟨0,240⟩, ⟨240,336⟩, ⟨336,371⟩]⟩,
    ⟨279, [⟨0,240⟩, ⟨240,288⟩, ⟨288,367⟩]⟩, ⟨281, [⟨0,240⟩, ⟨240,288⟩, ⟨288,364⟩]⟩,
    ⟨283, [⟨0,240⟩, ⟨240,288⟩, ⟨288,360⟩]⟩, ⟨285, [⟨0,240⟩, ⟨240,288⟩, ⟨288,356⟩]⟩,
    ⟨287, [⟨0,192⟩, ⟨192,288⟩, ⟨288,352⟩]⟩,
    ⟨289, [⟨0,192⟩, ⟨192,288⟩, ⟨288,348⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row113 : Segment quarter 113 0 512 149305 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment113_000 segment113_032) (Segment.join segment113_064 segment113_096)) (Segment.join (Segment.join segment113_128 segment113_160) (Segment.join segment113_192 segment113_224))) (Segment.join (Segment.join (Segment.join segment113_256 segment113_288) (Segment.join segment113_320 segment113_352)) (Segment.join (Segment.join segment113_384 segment113_416) (Segment.join segment113_448 segment113_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment114_000 : Segment quarter 114 0 32 18763 :=
  Segment.checked 0 32 18763 [
    ⟨291, [⟨0,192⟩, ⟨192,288⟩, ⟨288,341⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,337⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,333⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,328⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,324⟩]⟩, ⟨295, [⟨0,288⟩, ⟨288,318⟩]⟩,
    ⟨295, [⟨0,288⟩, ⟨288,312⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,304⟩]⟩,
    ⟨294, [⟨0,288⟩]⟩, ⟨293, [⟨0,281⟩]⟩,
    ⟨293, [⟨0,277⟩]⟩, ⟨292, [⟨0,274⟩]⟩,
    ⟨290, [⟨0,272⟩]⟩, ⟨289, [⟨0,269⟩]⟩,
    ⟨287, [⟨0,267⟩]⟩, ⟨286, [⟨0,265⟩]⟩,
    ⟨284, [⟨0,263⟩]⟩, ⟨281, [⟨0,261⟩, ⟨299,312⟩]⟩,
    ⟨279, [⟨0,258⟩, ⟨290,320⟩]⟩, ⟨277, [⟨0,256⟩, ⟨284,326⟩]⟩,
    ⟨274, [⟨0,253⟩, ⟨279,332⟩]⟩, ⟨271, [⟨0,251⟩, ⟨274,336⟩]⟩,
    ⟨268, [⟨0,248⟩, ⟨270,341⟩]⟩, ⟨265, [⟨0,244⟩, ⟨265,345⟩]⟩,
    ⟨261, [⟨0,241⟩, ⟨261,349⟩]⟩, ⟨258, [⟨0,238⟩, ⟨257,353⟩]⟩,
    ⟨254, [⟨0,234⟩, ⟨253,357⟩]⟩, ⟨250, [⟨0,230⟩, ⟨249,361⟩]⟩,
    ⟨246, [⟨0,226⟩, ⟨245,364⟩]⟩, ⟨241, [⟨0,221⟩, ⟨242,368⟩]⟩,
    ⟨237, [⟨0,217⟩, ⟨238,371⟩]⟩,
    ⟨232, [⟨0,213⟩, ⟨234,374⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment114_032 : Segment quarter 114 32 64 15131 :=
  Segment.checked 32 64 15131 [
    ⟨227, [⟨0,208⟩, ⟨230,378⟩]⟩, ⟨222, [⟨0,204⟩, ⟨227,381⟩]⟩,
    ⟨217, [⟨0,199⟩, ⟨223,384⟩]⟩, ⟨211, [⟨0,195⟩, ⟨218,387⟩]⟩,
    ⟨206, [⟨0,190⟩, ⟨214,390⟩]⟩, ⟨200, [⟨0,185⟩, ⟨210,392⟩]⟩,
    ⟨194, [⟨0,180⟩, ⟨206,395⟩]⟩, ⟨187, [⟨0,176⟩, ⟨201,398⟩]⟩,
    ⟨181, [⟨0,171⟩, ⟨196,401⟩]⟩, ⟨174, [⟨0,166⟩, ⟨192,403⟩]⟩,
    ⟨167, [⟨0,160⟩, ⟨187,406⟩]⟩, ⟨160, [⟨0,155⟩, ⟨182,408⟩]⟩,
    ⟨153, [⟨0,149⟩, ⟨177,410⟩]⟩, ⟨145, [⟨0,143⟩, ⟨171,412⟩]⟩,
    ⟨137, [⟨0,137⟩, ⟨166,415⟩]⟩, ⟨129, [⟨0,130⟩, ⟨161,417⟩]⟩,
    ⟨120, [⟨0,123⟩, ⟨156,419⟩]⟩, ⟨110, [⟨0,114⟩, ⟨151,421⟩]⟩,
    ⟨101, [⟨0,105⟩, ⟨146,423⟩]⟩, ⟨90, [⟨0,95⟩, ⟨141,424⟩]⟩,
    ⟨78, [⟨0,83⟩, ⟨136,426⟩]⟩, ⟨65, [⟨0,69⟩, ⟨131,428⟩]⟩,
    ⟨49, [⟨0,52⟩, ⟨127,429⟩]⟩, ⟨25, [⟨0,22⟩, ⟨122,431⟩]⟩,
    ⟨0, [⟨118,432⟩]⟩, ⟨0, [⟨114,434⟩]⟩,
    ⟨0, [⟨109,435⟩]⟩, ⟨0, [⟨105,436⟩]⟩,
    ⟨0, [⟨101,437⟩]⟩, ⟨0, [⟨97,438⟩]⟩,
    ⟨0, [⟨93,439⟩]⟩,
    ⟨0, [⟨89,440⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment114_064 : Segment quarter 114 64 96 12922 :=
  Segment.checked 64 96 12922 [
    ⟨0, [⟨85,441⟩]⟩, ⟨0, [⟨81,442⟩]⟩,
    ⟨0, [⟨77,443⟩]⟩, ⟨0, [⟨73,443⟩]⟩,
    ⟨0, [⟨69,444⟩]⟩, ⟨0, [⟨66,444⟩]⟩,
    ⟨0, [⟨62,445⟩]⟩, ⟨0, [⟨59,445⟩]⟩,
    ⟨0, [⟨55,445⟩]⟩, ⟨0, [⟨52,445⟩]⟩,
    ⟨0, [⟨48,445⟩]⟩, ⟨0, [⟨45,445⟩]⟩,
    ⟨0, [⟨42,445⟩]⟩, ⟨0, [⟨39,444⟩]⟩,
    ⟨0, [⟨36,444⟩]⟩, ⟨0, [⟨33,444⟩]⟩,
    ⟨0, [⟨30,443⟩]⟩, ⟨0, [⟨28,443⟩]⟩,
    ⟨0, [⟨25,442⟩]⟩, ⟨0, [⟨23,441⟩]⟩,
    ⟨0, [⟨20,440⟩]⟩, ⟨0, [⟨18,439⟩]⟩,
    ⟨0, [⟨16,438⟩]⟩, ⟨0, [⟨14,437⟩]⟩,
    ⟨0, [⟨13,436⟩]⟩, ⟨0, [⟨11,435⟩]⟩,
    ⟨0, [⟨10,433⟩]⟩, ⟨0, [⟨9,432⟩]⟩,
    ⟨0, [⟨9,430⟩]⟩, ⟨0, [⟨9,429⟩]⟩,
    ⟨0, [⟨8,427⟩]⟩,
    ⟨21, [⟨8,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment114_096 : Segment quarter 114 96 128 16852 :=
  Segment.checked 96 128 16852 [
    ⟨44, [⟨8,423⟩]⟩, ⟨59, [⟨8,421⟩]⟩,
    ⟨71, [⟨8,419⟩]⟩, ⟨81, [⟨7,417⟩]⟩,
    ⟨90, [⟨5,414⟩]⟩, ⟨99, [⟨0,412⟩]⟩,
    ⟨107, [⟨0,410⟩]⟩, ⟨114, [⟨0,407⟩]⟩,
    ⟨121, [⟨0,405⟩]⟩, ⟨128, [⟨0,402⟩]⟩,
    ⟨134, [⟨0,399⟩]⟩, ⟨140, [⟨0,396⟩]⟩,
    ⟨145, [⟨0,393⟩]⟩, ⟨150, [⟨0,390⟩]⟩,
    ⟨155, [⟨0,387⟩]⟩, ⟨160, [⟨0,384⟩]⟩,
    ⟨164, [⟨0,380⟩]⟩, ⟨168, [⟨0,377⟩]⟩,
    ⟨172, [⟨0,373⟩]⟩, ⟨176, [⟨0,370⟩]⟩,
    ⟨179, [⟨0,366⟩]⟩, ⟨183, [⟨0,362⟩]⟩,
    ⟨186, [⟨0,358⟩]⟩, ⟨188, [⟨0,354⟩]⟩,
    ⟨191, [⟨0,350⟩]⟩, ⟨193, [⟨0,346⟩]⟩,
    ⟨195, [⟨0,342⟩]⟩, ⟨197, [⟨0,337⟩]⟩,
    ⟨198, [⟨0,333⟩]⟩, ⟨200, [⟨0,328⟩]⟩,
    ⟨201, [⟨0,323⟩]⟩,
    ⟨202, [⟨0,319⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment114_128 : Segment quarter 114 128 160 11190 :=
  Segment.checked 128 160 11190 [
    ⟨202, [⟨0,314⟩]⟩, ⟨203, [⟨0,309⟩]⟩,
    ⟨202, [⟨0,303⟩]⟩, ⟨202, [⟨0,298⟩]⟩,
    ⟨201, [⟨0,293⟩]⟩, ⟨200, [⟨0,287⟩]⟩,
    ⟨199, [⟨0,281⟩]⟩, ⟨198, [⟨0,275⟩]⟩,
    ⟨196, [⟨0,269⟩]⟩, ⟨194, [⟨0,263⟩]⟩,
    ⟨191, [⟨0,257⟩]⟩, ⟨188, [⟨0,250⟩]⟩,
    ⟨185, [⟨0,243⟩]⟩, ⟨182, [⟨0,236⟩]⟩,
    ⟨178, [⟨0,229⟩]⟩, ⟨174, [⟨0,222⟩]⟩,
    ⟨170, [⟨0,214⟩]⟩, ⟨165, [⟨0,206⟩]⟩,
    ⟨159, [⟨0,198⟩]⟩, ⟨154, [⟨0,189⟩]⟩,
    ⟨148, [⟨0,180⟩]⟩, ⟨141, [⟨0,171⟩]⟩,
    ⟨133, [⟨0,160⟩]⟩, ⟨125, [⟨0,150⟩]⟩,
    ⟨116, [⟨0,138⟩]⟩, ⟨106, [⟨0,125⟩]⟩,
    ⟨95, [⟨0,111⟩]⟩, ⟨82, [⟨0,95⟩]⟩,
    ⟨66, [⟨0,76⟩]⟩, ⟨44, [⟨0,49⟩]⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment114_160 : Segment quarter 114 160 192 0 :=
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
theorem segment114_192 : Segment quarter 114 192 224 0 :=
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
theorem segment114_224 : Segment quarter 114 224 256 0 :=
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
theorem segment114_256 : Segment quarter 114 256 288 12 :=
  Segment.checked 256 288 12 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨5, []⟩, ⟨7, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment114_288 : Segment quarter 114 288 320 0 :=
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
theorem segment114_320 : Segment quarter 114 320 352 0 :=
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
theorem segment114_352 : Segment quarter 114 352 384 6107 :=
  Segment.checked 352 384 6107 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨50, [⟨0,57⟩]⟩,
    ⟨71, [⟨0,82⟩]⟩, ⟨87, [⟨0,101⟩]⟩,
    ⟨100, [⟨0,117⟩]⟩, ⟨112, [⟨0,131⟩]⟩,
    ⟨122, [⟨0,143⟩]⟩, ⟨131, [⟨0,155⟩]⟩,
    ⟨139, [⟨0,166⟩]⟩, ⟨147, [⟨0,176⟩]⟩,
    ⟨154, [⟨0,186⟩]⟩, ⟨161, [⟨0,195⟩]⟩,
    ⟨167, [⟨0,204⟩]⟩, ⟨173, [⟨0,212⟩]⟩,
    ⟨178, [⟨0,220⟩]⟩, ⟨183, [⟨0,228⟩]⟩,
    ⟨187, [⟨0,236⟩]⟩, ⟨192, [⟨0,243⟩]⟩,
    ⟨195, [⟨0,250⟩]⟩,
    ⟨199, [⟨0,257⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment114_384 : Segment quarter 114 384 416 17633 :=
  Segment.checked 384 416 17633 [
    ⟨202, [⟨0,263⟩]⟩, ⟨205, [⟨0,270⟩]⟩,
    ⟨208, [⟨0,276⟩]⟩, ⟨210, [⟨0,283⟩]⟩,
    ⟨212, [⟨0,289⟩]⟩, ⟨214, [⟨0,294⟩]⟩,
    ⟨216, [⟨0,300⟩]⟩, ⟨217, [⟨0,306⟩]⟩,
    ⟨218, [⟨0,311⟩]⟩, ⟨219, [⟨0,317⟩]⟩,
    ⟨219, [⟨0,322⟩]⟩, ⟨220, [⟨0,327⟩]⟩,
    ⟨219, [⟨0,332⟩]⟩, ⟨219, [⟨0,337⟩]⟩,
    ⟨218, [⟨0,342⟩]⟩, ⟨217, [⟨0,346⟩]⟩,
    ⟨216, [⟨0,351⟩]⟩, ⟨215, [⟨0,356⟩]⟩,
    ⟨213, [⟨0,360⟩]⟩, ⟨212, [⟨0,364⟩]⟩,
    ⟨210, [⟨0,368⟩]⟩, ⟨207, [⟨0,373⟩]⟩,
    ⟨205, [⟨0,377⟩]⟩, ⟨202, [⟨0,381⟩]⟩,
    ⟨200, [⟨0,384⟩]⟩, ⟨197, [⟨0,388⟩]⟩,
    ⟨193, [⟨0,392⟩]⟩, ⟨190, [⟨0,395⟩]⟩,
    ⟨186, [⟨0,399⟩]⟩, ⟨182, [⟨0,402⟩]⟩,
    ⟨178, [⟨0,406⟩]⟩,
    ⟨174, [⟨0,409⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment114_416 : Segment quarter 114 416 448 16122 :=
  Segment.checked 416 448 16122 [
    ⟨169, [⟨0,412⟩]⟩, ⟨165, [⟨0,415⟩]⟩,
    ⟨160, [⟨0,418⟩]⟩, ⟨154, [⟨0,421⟩]⟩,
    ⟨149, [⟨0,424⟩]⟩, ⟨143, [⟨0,426⟩]⟩,
    ⟨137, [⟨0,429⟩]⟩, ⟨131, [⟨0,431⟩]⟩,
    ⟨125, [⟨0,434⟩]⟩, ⟨118, [⟨0,436⟩]⟩,
    ⟨111, [⟨0,439⟩]⟩, ⟨103, [⟨0,441⟩]⟩,
    ⟨95, [⟨0,443⟩]⟩, ⟨87, [⟨6,445⟩]⟩,
    ⟨77, [⟨8,447⟩]⟩, ⟨67, [⟨9,449⟩]⟩,
    ⟨56, [⟨9,450⟩]⟩, ⟨41, [⟨9,452⟩]⟩,
    ⟨19, [⟨9,454⟩]⟩, ⟨0, [⟨10,455⟩]⟩,
    ⟨0, [⟨10,457⟩]⟩, ⟨0, [⟨10,458⟩]⟩,
    ⟨0, [⟨11,459⟩]⟩, ⟨0, [⟨11,460⟩]⟩,
    ⟨0, [⟨13,462⟩]⟩, ⟨0, [⟨14,463⟩]⟩,
    ⟨0, [⟨16,463⟩]⟩, ⟨0, [⟨18,464⟩]⟩,
    ⟨0, [⟨20,465⟩]⟩, ⟨0, [⟨22,466⟩]⟩,
    ⟨0, [⟨24,466⟩]⟩,
    ⟨0, [⟨27,467⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment114_448 : Segment quarter 114 448 480 14386 :=
  Segment.checked 448 480 14386 [
    ⟨0, [⟨30,467⟩]⟩, ⟨0, [⟨32,468⟩]⟩,
    ⟨0, [⟨35,468⟩]⟩, ⟨0, [⟨38,468⟩]⟩,
    ⟨0, [⟨42,468⟩]⟩, ⟨0, [⟨45,468⟩]⟩,
    ⟨0, [⟨48,468⟩]⟩, ⟨0, [⟨52,468⟩]⟩,
    ⟨0, [⟨55,468⟩]⟩, ⟨0, [⟨59,467⟩]⟩,
    ⟨0, [⟨63,467⟩]⟩, ⟨0, [⟨66,466⟩]⟩,
    ⟨0, [⟨70,466⟩]⟩, ⟨0, [⟨74,465⟩]⟩,
    ⟨0, [⟨78,464⟩]⟩, ⟨0, [⟨83,464⟩]⟩,
    ⟨0, [⟨87,463⟩]⟩, ⟨0, [⟨91,462⟩]⟩,
    ⟨0, [⟨96,461⟩]⟩, ⟨28, [⟨0,23⟩, ⟨101,460⟩]⟩,
    ⟨48, [⟨0,48⟩, ⟨105,458⟩]⟩, ⟨62, [⟨0,63⟩, ⟨110,457⟩]⟩,
    ⟨74, [⟨0,75⟩, ⟨116,456⟩]⟩, ⟨85, [⟨0,85⟩, ⟨121,455⟩]⟩,
    ⟨95, [⟨0,94⟩, ⟨127,453⟩]⟩, ⟨105, [⟨0,101⟩, ⟨132,452⟩]⟩,
    ⟨113, [⟨0,108⟩, ⟨137,450⟩]⟩, ⟨122, [⟨0,114⟩, ⟨143,448⟩]⟩,
    ⟨130, [⟨0,120⟩, ⟨148,446⟩]⟩, ⟨138, [⟨0,126⟩, ⟨153,445⟩]⟩,
    ⟨145, [⟨0,132⟩, ⟨158,443⟩]⟩,
    ⟨152, [⟨0,137⟩, ⟨162,441⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment114_480 : Segment quarter 114 480 512 20234 :=
  Segment.checked 480 512 20234 [
    ⟨160, [⟨0,143⟩, ⟨166,439⟩]⟩, ⟨166, [⟨0,148⟩, ⟨170,437⟩]⟩,
    ⟨173, [⟨0,154⟩, ⟨173,435⟩]⟩, ⟨179, [⟨0,160⟩, ⟨173,432⟩]⟩,
    ⟨186, [⟨0,169⟩, ⟨171,174⟩, ⟨174,180⟩, ⟨180,430⟩]⟩, ⟨192, [⟨0,168⟩, ⟨168,180⟩, ⟨180,192⟩, ⟨192,428⟩]⟩,
    ⟨198, [⟨0,168⟩, ⟨168,180⟩, ⟨180,192⟩, ⟨192,425⟩]⟩, ⟨203, [⟨0,168⟩, ⟨168,192⟩, ⟨192,423⟩]⟩,
    ⟨209, [⟨0,168⟩, ⟨168,192⟩, ⟨192,288⟩, ⟨288,420⟩]⟩, ⟨214, [⟨0,192⟩, ⟨192,240⟩, ⟨240,418⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,216⟩, ⟨216,415⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,216⟩, ⟨216,412⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,216⟩, ⟨216,410⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,216⟩, ⟨216,407⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,240⟩, ⟨240,404⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,240⟩, ⟨240,401⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,240⟩, ⟨240,398⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,240⟩, ⟨240,395⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,240⟩, ⟨240,392⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,240⟩, ⟨240,388⟩]⟩,
    ⟨263, [⟨0,240⟩, ⟨240,385⟩]⟩, ⟨266, [⟨0,240⟩, ⟨240,382⟩]⟩,
    ⟨269, [⟨0,240⟩, ⟨240,378⟩]⟩, ⟨272, [⟨0,240⟩, ⟨240,360⟩, ⟨360,375⟩]⟩,
    ⟨275, [⟨0,240⟩, ⟨240,336⟩, ⟨336,372⟩]⟩, ⟨277, [⟨0,240⟩, ⟨240,288⟩, ⟨288,368⟩]⟩,
    ⟨280, [⟨0,240⟩, ⟨240,288⟩, ⟨288,364⟩]⟩, ⟨282, [⟨0,240⟩, ⟨240,288⟩, ⟨288,361⟩]⟩,
    ⟨284, [⟨0,240⟩, ⟨240,288⟩, ⟨288,357⟩]⟩, ⟨286, [⟨0,240⟩, ⟨240,288⟩, ⟨288,353⟩]⟩,
    ⟨288, [⟨0,192⟩, ⟨192,288⟩, ⟨288,349⟩]⟩,
    ⟨289, [⟨0,192⟩, ⟨192,288⟩, ⟨288,345⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row114 : Segment quarter 114 0 512 149352 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment114_000 segment114_032) (Segment.join segment114_064 segment114_096)) (Segment.join (Segment.join segment114_128 segment114_160) (Segment.join segment114_192 segment114_224))) (Segment.join (Segment.join (Segment.join segment114_256 segment114_288) (Segment.join segment114_320 segment114_352)) (Segment.join (Segment.join segment114_384 segment114_416) (Segment.join segment114_448 segment114_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment115_000 : Segment quarter 115 0 32 18768 :=
  Segment.checked 0 32 18768 [
    ⟨291, [⟨0,192⟩, ⟨192,288⟩, ⟨288,338⟩]⟩, ⟨292, [⟨0,288⟩, ⟨288,334⟩]⟩,
    ⟨293, [⟨0,288⟩, ⟨288,329⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,325⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,319⟩]⟩, ⟨295, [⟨0,288⟩, ⟨288,313⟩]⟩,
    ⟨295, [⟨0,288⟩, ⟨288,305⟩]⟩, ⟨294, [⟨0,287⟩]⟩,
    ⟨294, [⟨0,280⟩]⟩, ⟨293, [⟨0,277⟩]⟩,
    ⟨292, [⟨0,274⟩]⟩, ⟨291, [⟨0,272⟩]⟩,
    ⟨290, [⟨0,270⟩]⟩, ⟨288, [⟨0,268⟩]⟩,
    ⟨287, [⟨0,266⟩]⟩, ⟨285, [⟨0,264⟩]⟩,
    ⟨283, [⟨0,262⟩, ⟨300,310⟩]⟩, ⟨280, [⟨0,260⟩, ⟨291,320⟩]⟩,
    ⟨278, [⟨0,257⟩, ⟨285,326⟩]⟩, ⟨275, [⟨0,255⟩, ⟨280,331⟩]⟩,
    ⟨273, [⟨0,252⟩, ⟨275,336⟩]⟩, ⟨270, [⟨0,250⟩, ⟨270,340⟩]⟩,
    ⟨266, [⟨0,247⟩, ⟨266,345⟩]⟩, ⟨263, [⟨0,243⟩, ⟨262,349⟩]⟩,
    ⟨260, [⟨0,240⟩, ⟨257,353⟩]⟩, ⟨256, [⟨0,236⟩, ⟨254,357⟩]⟩,
    ⟨252, [⟨0,232⟩, ⟨250,360⟩]⟩, ⟨248, [⟨0,228⟩, ⟨246,364⟩]⟩,
    ⟨244, [⟨0,224⟩, ⟨242,367⟩]⟩, ⟨239, [⟨0,219⟩, ⟨239,371⟩]⟩,
    ⟨235, [⟨0,215⟩, ⟨235,374⟩]⟩,
    ⟨230, [⟨0,210⟩, ⟨231,377⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment115_032 : Segment quarter 115 32 64 15077 :=
  Segment.checked 32 64 15077 [
    ⟨225, [⟨0,206⟩, ⟨228,380⟩]⟩, ⟨220, [⟨0,201⟩, ⟨224,384⟩]⟩,
    ⟨214, [⟨0,197⟩, ⟨220,387⟩]⟩, ⟨209, [⟨0,192⟩, ⟨216,389⟩]⟩,
    ⟨203, [⟨0,187⟩, ⟨212,392⟩]⟩, ⟨197, [⟨0,183⟩, ⟨207,395⟩]⟩,
    ⟨191, [⟨0,178⟩, ⟨203,398⟩]⟩, ⟨184, [⟨0,173⟩, ⟨198,400⟩]⟩,
    ⟨178, [⟨0,168⟩, ⟨194,403⟩]⟩, ⟨171, [⟨0,163⟩, ⟨189,406⟩]⟩,
    ⟨164, [⟨0,158⟩, ⟨184,408⟩]⟩, ⟨157, [⟨0,152⟩, ⟨179,410⟩]⟩,
    ⟨149, [⟨0,146⟩, ⟨174,413⟩]⟩, ⟨141, [⟨0,140⟩, ⟨169,415⟩]⟩,
    ⟨133, [⟨0,134⟩, ⟨163,417⟩]⟩, ⟨125, [⟨0,127⟩, ⟨158,419⟩]⟩,
    ⟨116, [⟨0,119⟩, ⟨153,421⟩]⟩, ⟨106, [⟨0,111⟩, ⟨148,423⟩]⟩,
    ⟨96, [⟨0,101⟩, ⟨143,425⟩]⟩, ⟨85, [⟨0,90⟩, ⟨138,426⟩]⟩,
    ⟨73, [⟨0,78⟩, ⟨133,428⟩]⟩, ⟨59, [⟨0,63⟩, ⟨129,430⟩]⟩,
    ⟨41, [⟨0,42⟩, ⟨124,431⟩]⟩, ⟨0, [⟨120,433⟩]⟩,
    ⟨0, [⟨115,434⟩]⟩, ⟨0, [⟨111,436⟩]⟩,
    ⟨0, [⟨107,437⟩]⟩, ⟨0, [⟨102,438⟩]⟩,
    ⟨0, [⟨98,439⟩]⟩, ⟨0, [⟨94,440⟩]⟩,
    ⟨0, [⟨90,441⟩]⟩,
    ⟨0, [⟨86,442⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment115_064 : Segment quarter 115 64 96 13010 :=
  Segment.checked 64 96 13010 [
    ⟨0, [⟨82,443⟩]⟩, ⟨0, [⟨78,443⟩]⟩,
    ⟨0, [⟨75,444⟩]⟩, ⟨0, [⟨71,444⟩]⟩,
    ⟨0, [⟨67,445⟩]⟩, ⟨0, [⟨63,445⟩]⟩,
    ⟨0, [⟨60,446⟩]⟩, ⟨0, [⟨56,446⟩]⟩,
    ⟨0, [⟨53,446⟩]⟩, ⟨0, [⟨50,446⟩]⟩,
    ⟨0, [⟨46,446⟩]⟩, ⟨0, [⟨43,446⟩]⟩,
    ⟨0, [⟨40,446⟩]⟩, ⟨0, [⟨37,445⟩]⟩,
    ⟨0, [⟨34,445⟩]⟩, ⟨0, [⟨31,444⟩]⟩,
    ⟨0, [⟨28,444⟩]⟩, ⟨0, [⟨26,443⟩]⟩,
    ⟨0, [⟨23,442⟩]⟩, ⟨0, [⟨21,442⟩]⟩,
    ⟨0, [⟨19,441⟩]⟩, ⟨0, [⟨17,440⟩]⟩,
    ⟨0, [⟨15,439⟩]⟩, ⟨0, [⟨13,437⟩]⟩,
    ⟨0, [⟨12,436⟩]⟩, ⟨0, [⟨11,435⟩]⟩,
    ⟨0, [⟨10,433⟩]⟩, ⟨0, [⟨9,432⟩]⟩,
    ⟨0, [⟨9,430⟩]⟩, ⟨0, [⟨8,429⟩]⟩,
    ⟨0, [⟨8,427⟩]⟩,
    ⟨38, [⟨8,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment115_096 : Segment quarter 115 96 128 16942 :=
  Segment.checked 96 128 16942 [
    ⟨54, [⟨8,423⟩]⟩, ⟨67, [⟨8,421⟩]⟩,
    ⟨78, [⟨7,419⟩]⟩, ⟨87, [⟨6,416⟩]⟩,
    ⟨96, [⟨2,414⟩]⟩, ⟨104, [⟨0,412⟩]⟩,
    ⟨112, [⟨0,409⟩]⟩, ⟨119, [⟨0,407⟩]⟩,
    ⟨125, [⟨0,404⟩]⟩, ⟨132, [⟨0,401⟩]⟩,
    ⟨138, [⟨0,398⟩]⟩, ⟨143, [⟨0,395⟩]⟩,
    ⟨149, [⟨0,392⟩]⟩, ⟨154, [⟨0,389⟩]⟩,
    ⟨158, [⟨0,386⟩]⟩, ⟨163, [⟨0,383⟩]⟩,
    ⟨167, [⟨0,379⟩]⟩, ⟨171, [⟨0,376⟩]⟩,
    ⟨175, [⟨0,372⟩]⟩, ⟨179, [⟨0,369⟩]⟩,
    ⟨182, [⟨0,365⟩]⟩, ⟨185, [⟨0,361⟩]⟩,
    ⟨188, [⟨0,357⟩]⟩, ⟨190, [⟨0,353⟩]⟩,
    ⟨193, [⟨0,349⟩]⟩, ⟨195, [⟨0,345⟩]⟩,
    ⟨197, [⟨0,340⟩]⟩, ⟨198, [⟨0,336⟩]⟩,
    ⟨200, [⟨0,331⟩]⟩, ⟨201, [⟨0,327⟩]⟩,
    ⟨202, [⟨0,322⟩]⟩,
    ⟨203, [⟨0,317⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment115_128 : Segment quarter 115 128 160 11016 :=
  Segment.checked 128 160 11016 [
    ⟨203, [⟨0,312⟩]⟩, ⟨203, [⟨0,307⟩]⟩,
    ⟨203, [⟨0,302⟩]⟩, ⟨202, [⟨0,296⟩]⟩,
    ⟨202, [⟨0,291⟩]⟩, ⟨201, [⟨0,285⟩]⟩,
    ⟨199, [⟨0,279⟩]⟩, ⟨197, [⟨0,273⟩]⟩,
    ⟨195, [⟨0,267⟩]⟩, ⟨193, [⟨0,261⟩]⟩,
    ⟨190, [⟨0,254⟩]⟩, ⟨188, [⟨0,248⟩]⟩,
    ⟨184, [⟨0,241⟩]⟩, ⟨181, [⟨0,234⟩]⟩,
    ⟨177, [⟨0,227⟩]⟩, ⟨173, [⟨0,219⟩]⟩,
    ⟨168, [⟨0,211⟩]⟩, ⟨163, [⟨0,203⟩]⟩,
    ⟨157, [⟨0,195⟩]⟩, ⟨152, [⟨0,186⟩]⟩,
    ⟨145, [⟨0,177⟩]⟩, ⟨138, [⟨0,167⟩]⟩,
    ⟨130, [⟨0,156⟩]⟩, ⟨122, [⟨0,145⟩]⟩,
    ⟨113, [⟨0,133⟩]⟩, ⟨102, [⟨0,120⟩]⟩,
    ⟨90, [⟨0,105⟩]⟩, ⟨76, [⟨0,88⟩]⟩,
    ⟨58, [⟨0,66⟩]⟩, ⟨30, [⟨0,33⟩]⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment115_160 : Segment quarter 115 160 192 0 :=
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
theorem segment115_192 : Segment quarter 115 192 224 0 :=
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
theorem segment115_224 : Segment quarter 115 224 256 0 :=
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
theorem segment115_256 : Segment quarter 115 256 288 8 :=
  Segment.checked 256 288 8 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨8, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment115_288 : Segment quarter 115 288 320 0 :=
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
theorem segment115_320 : Segment quarter 115 320 352 0 :=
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
theorem segment115_352 : Segment quarter 115 352 384 6312 :=
  Segment.checked 352 384 6312 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,34⟩]⟩, ⟨59, [⟨0,68⟩]⟩,
    ⟨78, [⟨0,90⟩]⟩, ⟨92, [⟨0,107⟩]⟩,
    ⟨105, [⟨0,122⟩]⟩, ⟨116, [⟨0,136⟩]⟩,
    ⟨125, [⟨0,148⟩]⟩, ⟨134, [⟨0,159⟩]⟩,
    ⟨142, [⟨0,170⟩]⟩, ⟨150, [⟨0,180⟩]⟩,
    ⟨157, [⟨0,189⟩]⟩, ⟨163, [⟨0,198⟩]⟩,
    ⟨169, [⟨0,207⟩]⟩, ⟨175, [⟨0,215⟩]⟩,
    ⟨180, [⟨0,223⟩]⟩, ⟨184, [⟨0,231⟩]⟩,
    ⟨189, [⟨0,238⟩]⟩, ⟨193, [⟨0,246⟩]⟩,
    ⟨197, [⟨0,253⟩]⟩,
    ⟨200, [⟨0,259⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment115_384 : Segment quarter 115 384 416 17653 :=
  Segment.checked 384 416 17653 [
    ⟨203, [⟨0,266⟩]⟩, ⟨206, [⟨0,272⟩]⟩,
    ⟨208, [⟨0,279⟩]⟩, ⟨211, [⟨0,285⟩]⟩,
    ⟨213, [⟨0,291⟩]⟩, ⟨214, [⟨0,297⟩]⟩,
    ⟨216, [⟨0,302⟩]⟩, ⟨217, [⟨0,308⟩]⟩,
    ⟨218, [⟨0,313⟩]⟩, ⟨219, [⟨0,319⟩]⟩,
    ⟨219, [⟨0,324⟩]⟩, ⟨219, [⟨0,329⟩]⟩,
    ⟨219, [⟨0,334⟩]⟩, ⟨218, [⟨0,339⟩]⟩,
    ⟨217, [⟨0,343⟩]⟩, ⟨216, [⟨0,348⟩]⟩,
    ⟨215, [⟨0,353⟩]⟩, ⟨214, [⟨0,357⟩]⟩,
    ⟨212, [⟨0,361⟩]⟩, ⟨210, [⟨0,366⟩]⟩,
    ⟨208, [⟨0,370⟩]⟩, ⟨206, [⟨0,374⟩]⟩,
    ⟨203, [⟨0,378⟩]⟩, ⟨200, [⟨0,382⟩]⟩,
    ⟨197, [⟨0,386⟩]⟩, ⟨194, [⟨0,389⟩]⟩,
    ⟨191, [⟨0,393⟩]⟩, ⟨187, [⟨0,396⟩]⟩,
    ⟨184, [⟨0,400⟩]⟩, ⟨180, [⟨0,403⟩]⟩,
    ⟨175, [⟨0,406⟩]⟩,
    ⟨171, [⟨0,410⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment115_416 : Segment quarter 115 416 448 15996 :=
  Segment.checked 416 448 15996 [
    ⟨166, [⟨0,413⟩]⟩, ⟨161, [⟨0,416⟩]⟩,
    ⟨156, [⟨0,419⟩]⟩, ⟨151, [⟨0,421⟩]⟩,
    ⟨145, [⟨0,424⟩]⟩, ⟨140, [⟨0,427⟩]⟩,
    ⟨133, [⟨0,429⟩]⟩, ⟨127, [⟨0,432⟩]⟩,
    ⟨120, [⟨0,434⟩]⟩, ⟨113, [⟨0,437⟩]⟩,
    ⟨106, [⟨0,439⟩]⟩, ⟨98, [⟨0,441⟩]⟩,
    ⟨90, [⟨5,443⟩]⟩, ⟨81, [⟨7,445⟩]⟩,
    ⟨71, [⟨8,447⟩]⟩, ⟨60, [⟨9,449⟩]⟩,
    ⟨47, [⟨9,451⟩]⟩, ⟨29, [⟨9,452⟩]⟩,
    ⟨0, [⟨9,454⟩]⟩, ⟨0, [⟨10,455⟩]⟩,
    ⟨0, [⟨10,457⟩]⟩, ⟨0, [⟨10,458⟩]⟩,
    ⟨0, [⟨11,459⟩]⟩, ⟨0, [⟨12,460⟩]⟩,
    ⟨0, [⟨13,461⟩]⟩, ⟨0, [⟨15,462⟩]⟩,
    ⟨0, [⟨17,463⟩]⟩, ⟨0, [⟨19,464⟩]⟩,
    ⟨0, [⟨21,465⟩]⟩, ⟨0, [⟨23,465⟩]⟩,
    ⟨0, [⟨26,466⟩]⟩,
    ⟨0, [⟨29,466⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment115_448 : Segment quarter 115 448 480 14383 :=
  Segment.checked 448 480 14383 [
    ⟨0, [⟨31,467⟩]⟩, ⟨0, [⟨34,467⟩]⟩,
    ⟨0, [⟨37,467⟩]⟩, ⟨0, [⟨40,467⟩]⟩,
    ⟨0, [⟨44,468⟩]⟩, ⟨0, [⟨47,467⟩]⟩,
    ⟨0, [⟨50,467⟩]⟩, ⟨0, [⟨54,467⟩]⟩,
    ⟨0, [⟨58,467⟩]⟩, ⟨0, [⟨61,466⟩]⟩,
    ⟨0, [⟨65,466⟩]⟩, ⟨0, [⟨69,465⟩]⟩,
    ⟨0, [⟨73,465⟩]⟩, ⟨0, [⟨77,464⟩]⟩,
    ⟨0, [⟨81,463⟩]⟩, ⟨0, [⟨85,462⟩]⟩,
    ⟨0, [⟨89,461⟩]⟩, ⟨0, [⟨94,460⟩]⟩,
    ⟨0, [⟨99,459⟩]⟩, ⟨37, [⟨0,36⟩, ⟨103,458⟩]⟩,
    ⟨54, [⟨0,55⟩, ⟨108,457⟩]⟩, ⟨68, [⟨0,69⟩, ⟨113,456⟩]⟩,
    ⟨79, [⟨0,80⟩, ⟨119,454⟩]⟩, ⟨90, [⟨0,89⟩, ⟨124,453⟩]⟩,
    ⟨99, [⟨0,97⟩, ⟨129,451⟩]⟩, ⟨108, [⟨0,105⟩, ⟨135,450⟩]⟩,
    ⟨117, [⟨0,111⟩, ⟨140,448⟩]⟩, ⟨125, [⟨0,118⟩, ⟨146,447⟩]⟩,
    ⟨133, [⟨0,123⟩, ⟨151,445⟩]⟩, ⟨141, [⟨0,129⟩, ⟨156,443⟩]⟩,
    ⟨148, [⟨0,135⟩, ⟨160,441⟩]⟩,
    ⟨156, [⟨0,140⟩, ⟨164,439⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment115_480 : Segment quarter 115 480 512 20220 :=
  Segment.checked 480 512 20220 [
    ⟨163, [⟨0,146⟩, ⟨168,437⟩]⟩, ⟨169, [⟨0,151⟩, ⟨172,435⟩]⟩,
    ⟨176, [⟨0,157⟩, ⟨175,433⟩]⟩, ⟨182, [⟨0,163⟩, ⟨175,430⟩]⟩,
    ⟨189, [⟨0,171⟩, ⟨171,174⟩, ⟨174,180⟩, ⟨180,428⟩]⟩, ⟨195, [⟨0,168⟩, ⟨168,180⟩, ⟨180,192⟩, ⟨192,426⟩]⟩,
    ⟨200, [⟨0,180⟩, ⟨180,192⟩, ⟨192,423⟩]⟩, ⟨206, [⟨0,168⟩, ⟨168,192⟩, ⟨192,421⟩]⟩,
    ⟨212, [⟨0,144⟩, ⟨144,192⟩, ⟨192,240⟩, ⟨240,418⟩]⟩, ⟨217, [⟨0,192⟩, ⟨192,216⟩, ⟨216,415⟩]⟩,
    ⟨222, [⟨0,192⟩, ⟨192,216⟩, ⟨216,413⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,216⟩, ⟨216,410⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,216⟩, ⟨216,407⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,216⟩, ⟨216,404⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,240⟩, ⟨240,401⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,240⟩, ⟨240,398⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,240⟩, ⟨240,395⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,240⟩, ⟨240,392⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,240⟩, ⟨240,389⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,240⟩, ⟨240,386⟩]⟩,
    ⟨264, [⟨0,240⟩, ⟨240,382⟩]⟩, ⟨267, [⟨0,240⟩, ⟨240,379⟩]⟩,
    ⟨271, [⟨0,240⟩, ⟨240,375⟩, ⟨375,376⟩]⟩, ⟨273, [⟨0,240⟩, ⟨240,336⟩, ⟨336,372⟩]⟩,
    ⟨276, [⟨0,240⟩, ⟨240,288⟩, ⟨288,369⟩]⟩, ⟨279, [⟨0,240⟩, ⟨240,288⟩, ⟨288,365⟩]⟩,
    ⟨281, [⟨0,240⟩, ⟨240,288⟩, ⟨288,361⟩]⟩, ⟨283, [⟨0,240⟩, ⟨240,288⟩, ⟨288,358⟩]⟩,
    ⟨285, [⟨0,240⟩, ⟨240,288⟩, ⟨288,354⟩]⟩, ⟨287, [⟨0,192⟩, ⟨192,288⟩, ⟨288,350⟩]⟩,
    ⟨289, [⟨0,192⟩, ⟨192,288⟩, ⟨288,346⟩]⟩,
    ⟨290, [⟨0,192⟩, ⟨192,288⟩, ⟨288,342⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row115 : Segment quarter 115 0 512 149385 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment115_000 segment115_032) (Segment.join segment115_064 segment115_096)) (Segment.join (Segment.join segment115_128 segment115_160) (Segment.join segment115_192 segment115_224))) (Segment.join (Segment.join (Segment.join segment115_256 segment115_288) (Segment.join segment115_320 segment115_352)) (Segment.join (Segment.join segment115_384 segment115_416) (Segment.join segment115_448 segment115_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment116_000 : Segment quarter 116 0 32 18788 :=
  Segment.checked 0 32 18788 [
    ⟨292, [⟨0,192⟩, ⟨192,288⟩, ⟨288,335⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,330⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,326⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,320⟩]⟩,
    ⟨295, [⟨0,288⟩, ⟨288,314⟩]⟩, ⟨295, [⟨0,288⟩, ⟨288,306⟩]⟩,
    ⟨295, [⟨0,286⟩]⟩, ⟨294, [⟨0,280⟩]⟩,
    ⟨293, [⟨0,277⟩]⟩, ⟨293, [⟨0,274⟩]⟩,
    ⟨292, [⟨0,272⟩]⟩, ⟨290, [⟨0,270⟩]⟩,
    ⟨289, [⟨0,268⟩]⟩, ⟨288, [⟨0,267⟩]⟩,
    ⟨286, [⟨0,265⟩]⟩, ⟨284, [⟨0,263⟩, ⟨302,309⟩]⟩,
    ⟨282, [⟨0,261⟩, ⟨292,319⟩]⟩, ⟨279, [⟨0,259⟩, ⟨286,326⟩]⟩,
    ⟨277, [⟨0,257⟩, ⟨280,331⟩]⟩, ⟨274, [⟨0,254⟩, ⟨276,336⟩]⟩,
    ⟨271, [⟨0,252⟩, ⟨271,340⟩]⟩, ⟨268, [⟨0,249⟩, ⟨266,344⟩]⟩,
    ⟨265, [⟨0,246⟩, ⟨262,349⟩]⟩, ⟨262, [⟨0,243⟩, ⟨258,352⟩]⟩,
    ⟨258, [⟨0,239⟩, ⟨254,356⟩]⟩, ⟨254, [⟨0,235⟩, ⟨250,360⟩]⟩,
    ⟨250, [⟨0,231⟩, ⟨246,364⟩]⟩, ⟨246, [⟨0,226⟩, ⟨243,367⟩]⟩,
    ⟨242, [⟨0,222⟩, ⟨239,370⟩]⟩, ⟨237, [⟨0,217⟩, ⟨236,374⟩]⟩,
    ⟨232, [⟨0,213⟩, ⟨232,377⟩]⟩,
    ⟨227, [⟨0,208⟩, ⟨229,380⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment116_032 : Segment quarter 116 32 64 15050 :=
  Segment.checked 32 64 15050 [
    ⟨222, [⟨0,204⟩, ⟨225,383⟩]⟩, ⟨217, [⟨0,199⟩, ⟨221,386⟩]⟩,
    ⟨212, [⟨0,194⟩, ⟨217,389⟩]⟩, ⟨206, [⟨0,189⟩, ⟨213,392⟩]⟩,
    ⟨200, [⟨0,185⟩, ⟨209,395⟩]⟩, ⟨194, [⟨0,180⟩, ⟨205,398⟩]⟩,
    ⟨188, [⟨0,175⟩, ⟨200,400⟩]⟩, ⟨182, [⟨0,170⟩, ⟨196,403⟩]⟩,
    ⟨175, [⟨0,165⟩, ⟨191,405⟩]⟩, ⟨168, [⟨0,160⟩, ⟨186,408⟩]⟩,
    ⟨161, [⟨0,155⟩, ⟨181,410⟩]⟩, ⟨154, [⟨0,149⟩, ⟨176,413⟩]⟩,
    ⟨146, [⟨0,143⟩, ⟨171,415⟩]⟩, ⟨138, [⟨0,137⟩, ⟨166,417⟩]⟩,
    ⟨130, [⟨0,130⟩, ⟨161,419⟩]⟩, ⟨121, [⟨0,123⟩, ⟨155,421⟩]⟩,
    ⟨112, [⟨0,115⟩, ⟨150,423⟩]⟩, ⟨102, [⟨0,106⟩, ⟨145,425⟩]⟩,
    ⟨92, [⟨0,97⟩, ⟨140,427⟩]⟩, ⟨80, [⟨0,85⟩, ⟨135,428⟩]⟩,
    ⟨67, [⟨0,72⟩, ⟨131,430⟩]⟩, ⟨52, [⟨0,55⟩, ⟨126,432⟩]⟩,
    ⟨31, [⟨0,30⟩, ⟨121,433⟩]⟩, ⟨0, [⟨117,435⟩]⟩,
    ⟨0, [⟨113,436⟩]⟩, ⟨0, [⟨108,437⟩]⟩,
    ⟨0, [⟨104,438⟩]⟩, ⟨0, [⟨100,439⟩]⟩,
    ⟨0, [⟨96,441⟩]⟩, ⟨0, [⟨92,442⟩]⟩,
    ⟨0, [⟨88,442⟩]⟩,
    ⟨0, [⟨84,443⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment116_064 : Segment quarter 116 64 96 13118 :=
  Segment.checked 64 96 13118 [
    ⟨0, [⟨80,444⟩]⟩, ⟨0, [⟨76,445⟩]⟩,
    ⟨0, [⟨72,445⟩]⟩, ⟨0, [⟨68,446⟩]⟩,
    ⟨0, [⟨65,446⟩]⟩, ⟨0, [⟨61,446⟩]⟩,
    ⟨0, [⟨58,447⟩]⟩, ⟨0, [⟨54,447⟩]⟩,
    ⟨0, [⟨51,447⟩]⟩, ⟨0, [⟨48,447⟩]⟩,
    ⟨0, [⟨44,447⟩]⟩, ⟨0, [⟨41,447⟩]⟩,
    ⟨0, [⟨38,446⟩]⟩, ⟨0, [⟨35,446⟩]⟩,
    ⟨0, [⟨32,445⟩]⟩, ⟨0, [⟨29,445⟩]⟩,
    ⟨0, [⟨27,444⟩]⟩, ⟨0, [⟨24,444⟩]⟩,
    ⟨0, [⟨22,443⟩]⟩, ⟨0, [⟨20,442⟩]⟩,
    ⟨0, [⟨17,441⟩]⟩, ⟨0, [⟨15,440⟩]⟩,
    ⟨0, [⟨14,439⟩]⟩, ⟨0, [⟨12,438⟩]⟩,
    ⟨0, [⟨11,436⟩]⟩, ⟨0, [⟨10,435⟩]⟩,
    ⟨0, [⟨9,433⟩]⟩, ⟨0, [⟨9,432⟩]⟩,
    ⟨0, [⟨9,430⟩]⟩, ⟨0, [⟨8,429⟩]⟩,
    ⟨30, [⟨8,427⟩]⟩,
    ⟨49, [⟨8,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment116_096 : Segment quarter 116 96 128 17025 :=
  Segment.checked 96 128 17025 [
    ⟨63, [⟨8,423⟩]⟩, ⟨74, [⟨7,421⟩]⟩,
    ⟨84, [⟨6,418⟩]⟩, ⟨93, [⟨4,416⟩]⟩,
    ⟨101, [⟨0,414⟩]⟩, ⟨109, [⟨0,411⟩]⟩,
    ⟨116, [⟨0,409⟩]⟩, ⟨123, [⟨0,406⟩]⟩,
    ⟨130, [⟨0,403⟩]⟩, ⟨136, [⟨0,401⟩]⟩,
    ⟨141, [⟨0,398⟩]⟩, ⟨147, [⟨0,395⟩]⟩,
    ⟨152, [⟨0,392⟩]⟩, ⟨157, [⟨0,389⟩]⟩,
    ⟨162, [⟨0,385⟩]⟩, ⟨166, [⟨0,382⟩]⟩,
    ⟨170, [⟨0,379⟩]⟩, ⟨174, [⟨0,375⟩]⟩,
    ⟨178, [⟨0,371⟩]⟩, ⟨181, [⟨0,368⟩]⟩,
    ⟨184, [⟨0,364⟩]⟩, ⟨187, [⟨0,360⟩]⟩,
    ⟨190, [⟨0,356⟩]⟩, ⟨192, [⟨0,352⟩]⟩,
    ⟨194, [⟨0,348⟩]⟩, ⟨196, [⟨0,343⟩]⟩,
    ⟨198, [⟨0,339⟩]⟩, ⟨200, [⟨0,334⟩]⟩,
    ⟨201, [⟨0,330⟩]⟩, ⟨202, [⟨0,325⟩]⟩,
    ⟨203, [⟨0,320⟩]⟩,
    ⟨204, [⟨0,315⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment116_128 : Segment quarter 116 128 160 10796 :=
  Segment.checked 128 160 10796 [
    ⟨204, [⟨0,310⟩]⟩, ⟨204, [⟨0,305⟩]⟩,
    ⟨203, [⟨0,300⟩]⟩, ⟨203, [⟨0,294⟩]⟩,
    ⟨202, [⟨0,289⟩]⟩, ⟨201, [⟨0,283⟩]⟩,
    ⟨199, [⟨0,277⟩]⟩, ⟨197, [⟨0,271⟩]⟩,
    ⟨195, [⟨0,265⟩]⟩, ⟨192, [⟨0,258⟩]⟩,
    ⟨190, [⟨0,252⟩]⟩, ⟨187, [⟨0,245⟩]⟩,
    ⟨183, [⟨0,238⟩]⟩, ⟨180, [⟨0,231⟩]⟩,
    ⟨176, [⟨0,224⟩]⟩, ⟨171, [⟨0,216⟩]⟩,
    ⟨166, [⟨0,208⟩]⟩, ⟨161, [⟨0,200⟩]⟩,
    ⟨155, [⟨0,191⟩]⟩, ⟨149, [⟨0,182⟩]⟩,
    ⟨143, [⟨0,173⟩]⟩, ⟨135, [⟨0,163⟩]⟩,
    ⟨127, [⟨0,152⟩]⟩, ⟨118, [⟨0,141⟩]⟩,
    ⟨109, [⟨0,128⟩]⟩, ⟨98, [⟨0,114⟩]⟩,
    ⟨85, [⟨0,99⟩]⟩, ⟨69, [⟨0,80⟩]⟩,
    ⟨49, [⟨0,56⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment116_160 : Segment quarter 116 160 192 0 :=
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
theorem segment116_192 : Segment quarter 116 192 224 0 :=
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
theorem segment116_224 : Segment quarter 116 224 256 0 :=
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
theorem segment116_256 : Segment quarter 116 256 288 2 :=
  Segment.checked 256 288 2 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨2, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment116_288 : Segment quarter 116 288 320 0 :=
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
theorem segment116_320 : Segment quarter 116 320 352 0 :=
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
theorem segment116_352 : Segment quarter 116 352 384 6478 :=
  Segment.checked 352 384 6478 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,50⟩]⟩, ⟨67, [⟨0,77⟩]⟩,
    ⟨84, [⟨0,97⟩]⟩, ⟨97, [⟨0,113⟩]⟩,
    ⟨109, [⟨0,128⟩]⟩, ⟨120, [⟨0,141⟩]⟩,
    ⟨129, [⟨0,153⟩]⟩, ⟨138, [⟨0,164⟩]⟩,
    ⟨145, [⟨0,174⟩]⟩, ⟨153, [⟨0,184⟩]⟩,
    ⟨159, [⟨0,193⟩]⟩, ⟨165, [⟨0,202⟩]⟩,
    ⟨171, [⟨0,210⟩]⟩, ⟨176, [⟨0,218⟩]⟩,
    ⟨181, [⟨0,226⟩]⟩, ⟨186, [⟨0,234⟩]⟩,
    ⟨190, [⟨0,241⟩]⟩, ⟨194, [⟨0,248⟩]⟩,
    ⟨198, [⟨0,255⟩]⟩,
    ⟨201, [⟨0,262⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment116_384 : Segment quarter 116 384 416 17663 :=
  Segment.checked 384 416 17663 [
    ⟨204, [⟨0,268⟩]⟩, ⟨207, [⟨0,275⟩]⟩,
    ⟨209, [⟨0,281⟩]⟩, ⟨211, [⟨0,287⟩]⟩,
    ⟨213, [⟨0,293⟩]⟩, ⟨215, [⟨0,299⟩]⟩,
    ⟨216, [⟨0,304⟩]⟩, ⟨217, [⟨0,310⟩]⟩,
    ⟨218, [⟨0,315⟩]⟩, ⟨218, [⟨0,320⟩]⟩,
    ⟨218, [⟨0,326⟩]⟩, ⟨218, [⟨0,331⟩]⟩,
    ⟨218, [⟨0,336⟩]⟩, ⟨217, [⟨0,340⟩]⟩,
    ⟨216, [⟨0,345⟩]⟩, ⟨215, [⟨0,350⟩]⟩,
    ⟨214, [⟨0,354⟩]⟩, ⟨212, [⟨0,359⟩]⟩,
    ⟨210, [⟨0,363⟩]⟩, ⟨208, [⟨0,367⟩]⟩,
    ⟨206, [⟨0,371⟩]⟩, ⟨204, [⟨0,375⟩]⟩,
    ⟨201, [⟨0,379⟩]⟩, ⟨198, [⟨0,383⟩]⟩,
    ⟨195, [⟨0,387⟩]⟩, ⟨192, [⟨0,390⟩]⟩,
    ⟨188, [⟨0,394⟩]⟩, ⟨185, [⟨0,397⟩]⟩,
    ⟨181, [⟨0,401⟩]⟩, ⟨177, [⟨0,404⟩]⟩,
    ⟨172, [⟨0,407⟩]⟩,
    ⟨168, [⟨0,411⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment116_416 : Segment quarter 116 416 448 15866 :=
  Segment.checked 416 448 15866 [
    ⟨163, [⟨0,414⟩]⟩, ⟨158, [⟨0,417⟩]⟩,
    ⟨153, [⟨0,419⟩]⟩, ⟨147, [⟨0,422⟩]⟩,
    ⟨142, [⟨0,425⟩]⟩, ⟨136, [⟨0,427⟩]⟩,
    ⟨129, [⟨0,430⟩]⟩, ⟨123, [⟨0,432⟩]⟩,
    ⟨116, [⟨0,435⟩]⟩, ⟨109, [⟨0,437⟩]⟩,
    ⟨101, [⟨0,439⟩]⟩, ⟨93, [⟨3,441⟩]⟩,
    ⟨84, [⟨6,443⟩]⟩, ⟨75, [⟨8,445⟩]⟩,
    ⟨64, [⟨9,447⟩]⟩, ⟨51, [⟨9,449⟩]⟩,
    ⟨36, [⟨9,451⟩]⟩, ⟨0, [⟨9,452⟩]⟩,
    ⟨0, [⟨9,454⟩]⟩, ⟨0, [⟨10,455⟩]⟩,
    ⟨0, [⟨10,457⟩]⟩, ⟨0, [⟨11,458⟩]⟩,
    ⟨0, [⟨12,459⟩]⟩, ⟨0, [⟨13,460⟩]⟩,
    ⟨0, [⟨14,461⟩]⟩, ⟨0, [⟨16,462⟩]⟩,
    ⟨0, [⟨18,463⟩]⟩, ⟨0, [⟨20,464⟩]⟩,
    ⟨0, [⟨23,464⟩]⟩, ⟨0, [⟨25,465⟩]⟩,
    ⟨0, [⟨28,465⟩]⟩,
    ⟨0, [⟨30,466⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment116_448 : Segment quarter 116 448 480 14418 :=
  Segment.checked 448 480 14418 [
    ⟨0, [⟨33,466⟩]⟩, ⟨0, [⟨36,466⟩]⟩,
    ⟨0, [⟨39,467⟩]⟩, ⟨0, [⟨42,467⟩]⟩,
    ⟨0, [⟨46,467⟩]⟩, ⟨0, [⟨49,467⟩]⟩,
    ⟨0, [⟨53,466⟩]⟩, ⟨0, [⟨56,466⟩]⟩,
    ⟨0, [⟨60,466⟩]⟩, ⟨0, [⟨63,465⟩]⟩,
    ⟨0, [⟨67,465⟩]⟩, ⟨0, [⟨71,464⟩]⟩,
    ⟨0, [⟨75,464⟩]⟩, ⟨0, [⟨79,463⟩]⟩,
    ⟨0, [⟨83,462⟩]⟩, ⟨0, [⟨88,461⟩]⟩,
    ⟨0, [⟨92,460⟩]⟩, ⟨0, [⟨97,459⟩]⟩,
    ⟨23, [⟨0,15⟩, ⟨101,458⟩]⟩, ⟨45, [⟨0,45⟩, ⟨106,457⟩]⟩,
    ⟨60, [⟨0,61⟩, ⟨111,456⟩]⟩, ⟨73, [⟨0,74⟩, ⟨116,454⟩]⟩,
    ⟨84, [⟨0,84⟩, ⟨121,453⟩]⟩, ⟨94, [⟨0,93⟩, ⟨127,451⟩]⟩,
    ⟨103, [⟨0,101⟩, ⟨132,450⟩]⟩, ⟨112, [⟨0,108⟩, ⟨138,448⟩]⟩,
    ⟨121, [⟨0,115⟩, ⟨143,447⟩]⟩, ⟨129, [⟨0,121⟩, ⟨148,445⟩]⟩,
    ⟨137, [⟨0,126⟩, ⟨153,443⟩]⟩, ⟨144, [⟨0,132⟩, ⟨158,441⟩]⟩,
    ⟨152, [⟨0,137⟩, ⟨163,439⟩]⟩,
    ⟨159, [⟨0,143⟩, ⟨167,437⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment116_480 : Segment quarter 116 480 512 20202 :=
  Segment.checked 480 512 20202 [
    ⟨166, [⟨0,148⟩, ⟨171,435⟩]⟩, ⟨172, [⟨0,154⟩, ⟨174,433⟩]⟩,
    ⟨179, [⟨0,160⟩, ⟨177,431⟩]⟩, ⟨185, [⟨0,166⟩, ⟨177,192⟩, ⟨192,428⟩]⟩,
    ⟨191, [⟨0,174⟩, ⟨174,180⟩, ⟨180,192⟩, ⟨192,426⟩]⟩, ⟨197, [⟨0,168⟩, ⟨168,180⟩, ⟨180,192⟩, ⟨192,423⟩]⟩,
    ⟨203, [⟨0,180⟩, ⟨180,192⟩, ⟨192,421⟩]⟩, ⟨209, [⟨0,168⟩, ⟨168,192⟩, ⟨192,240⟩, ⟨240,418⟩]⟩,
    ⟨214, [⟨0,192⟩, ⟨192,216⟩, ⟨216,416⟩]⟩, ⟨219, [⟨0,192⟩, ⟨192,216⟩, ⟨216,413⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,216⟩, ⟨216,410⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,216⟩, ⟨216,408⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,216⟩, ⟨216,405⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,216⟩, ⟨216,402⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,240⟩, ⟨240,399⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,240⟩, ⟨240,396⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,240⟩, ⟨240,393⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,240⟩, ⟨240,390⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,240⟩, ⟨240,386⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,240⟩, ⟨240,383⟩]⟩,
    ⟨266, [⟨0,240⟩, ⟨240,380⟩]⟩, ⟨269, [⟨0,240⟩, ⟨240,376⟩]⟩,
    ⟨272, [⟨0,240⟩, ⟨240,336⟩, ⟨336,373⟩]⟩, ⟨275, [⟨0,240⟩, ⟨240,288⟩, ⟨288,369⟩]⟩,
    ⟨277, [⟨0,240⟩, ⟨240,288⟩, ⟨288,366⟩]⟩, ⟨280, [⟨0,240⟩, ⟨240,288⟩, ⟨288,362⟩]⟩,
    ⟨282, [⟨0,240⟩, ⟨240,288⟩, ⟨288,359⟩]⟩, ⟨284, [⟨0,240⟩, ⟨240,288⟩, ⟨288,355⟩]⟩,
    ⟨286, [⟨0,240⟩, ⟨240,288⟩, ⟨288,351⟩]⟩, ⟨288, [⟨0,192⟩, ⟨192,288⟩, ⟨288,347⟩]⟩,
    ⟨289, [⟨0,192⟩, ⟨192,288⟩, ⟨288,343⟩]⟩,
    ⟨291, [⟨0,192⟩, ⟨192,288⟩, ⟨288,339⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row116 : Segment quarter 116 0 512 149406 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment116_000 segment116_032) (Segment.join segment116_064 segment116_096)) (Segment.join (Segment.join segment116_128 segment116_160) (Segment.join segment116_192 segment116_224))) (Segment.join (Segment.join (Segment.join segment116_256 segment116_288) (Segment.join segment116_320 segment116_352)) (Segment.join (Segment.join segment116_384 segment116_416) (Segment.join segment116_448 segment116_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment117_000 : Segment quarter 117 0 32 18825 :=
  Segment.checked 0 32 18825 [
    ⟨292, [⟨0,192⟩, ⟨192,288⟩, ⟨288,331⟩]⟩, ⟨293, [⟨0,288⟩, ⟨288,326⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,321⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,316⟩]⟩,
    ⟨295, [⟨0,288⟩, ⟨288,307⟩]⟩, ⟨295, [⟨0,285⟩]⟩,
    ⟨294, [⟨0,280⟩]⟩, ⟨294, [⟨0,277⟩]⟩,
    ⟨293, [⟨0,274⟩]⟩, ⟨292, [⟨0,273⟩]⟩,
    ⟨291, [⟨0,271⟩]⟩, ⟨290, [⟨0,269⟩]⟩,
    ⟨288, [⟨0,267⟩]⟩, ⟨287, [⟨0,266⟩]⟩,
    ⟨285, [⟨0,264⟩]⟩, ⟨283, [⟨0,262⟩, ⟨293,319⟩]⟩,
    ⟨281, [⟨0,260⟩, ⟨286,325⟩]⟩, ⟨278, [⟨0,258⟩, ⟨281,330⟩]⟩,
    ⟨276, [⟨0,257⟩, ⟨276,335⟩]⟩, ⟨273, [⟨0,254⟩, ⟨271,340⟩]⟩,
    ⟨270, [⟨0,252⟩, ⟨266,344⟩]⟩, ⟨267, [⟨0,249⟩, ⟨262,348⟩]⟩,
    ⟨263, [⟨0,246⟩, ⟨257,352⟩]⟩, ⟨260, [⟨0,243⟩, ⟨253,356⟩]⟩,
    ⟨256, [⟨0,239⟩, ⟨249,360⟩]⟩, ⟨252, [⟨0,235⟩, ⟨246,363⟩]⟩,
    ⟨248, [⟨0,230⟩, ⟨242,367⟩]⟩, ⟨244, [⟨0,225⟩, ⟨239,370⟩]⟩,
    ⟨240, [⟨0,220⟩, ⟨236,374⟩]⟩, ⟨235, [⟨0,215⟩, ⟨233,377⟩]⟩,
    ⟨230, [⟨0,211⟩, ⟨229,380⟩]⟩,
    ⟨225, [⟨0,206⟩, ⟨226,383⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment117_032 : Segment quarter 117 32 64 15010 :=
  Segment.checked 32 64 15010 [
    ⟨220, [⟨0,201⟩, ⟨222,386⟩]⟩, ⟨215, [⟨0,196⟩, ⟨218,389⟩]⟩,
    ⟨209, [⟨0,192⟩, ⟨215,392⟩]⟩, ⟨203, [⟨0,187⟩, ⟨211,395⟩]⟩,
    ⟨198, [⟨0,182⟩, ⟨206,398⟩]⟩, ⟨191, [⟨0,177⟩, ⟨202,400⟩]⟩,
    ⟨185, [⟨0,172⟩, ⟨198,403⟩]⟩, ⟨179, [⟨0,167⟩, ⟨193,405⟩]⟩,
    ⟨172, [⟨0,162⟩, ⟨188,408⟩]⟩, ⟨165, [⟨0,157⟩, ⟨183,410⟩]⟩,
    ⟨158, [⟨0,152⟩, ⟨178,413⟩]⟩, ⟨150, [⟨0,146⟩, ⟨173,415⟩]⟩,
    ⟨142, [⟨0,140⟩, ⟨168,417⟩]⟩, ⟨134, [⟨0,134⟩, ⟨163,419⟩]⟩,
    ⟨126, [⟨0,127⟩, ⟨158,421⟩]⟩, ⟨117, [⟨0,120⟩, ⟨152,423⟩]⟩,
    ⟨108, [⟨0,111⟩, ⟨147,425⟩]⟩, ⟨98, [⟨0,102⟩, ⟨142,427⟩]⟩,
    ⟨87, [⟨0,92⟩, ⟨137,429⟩]⟩, ⟨75, [⟨0,80⟩, ⟨133,430⟩]⟩,
    ⟨61, [⟨0,65⟩, ⟨128,432⟩]⟩, ⟨45, [⟨0,47⟩, ⟨123,433⟩]⟩,
    ⟨17, [⟨0,6⟩, ⟨119,435⟩]⟩, ⟨0, [⟨114,436⟩]⟩,
    ⟨0, [⟨110,438⟩]⟩, ⟨0, [⟨106,439⟩]⟩,
    ⟨0, [⟨101,440⟩]⟩, ⟨0, [⟨97,441⟩]⟩,
    ⟨0, [⟨93,442⟩]⟩, ⟨0, [⟨89,443⟩]⟩,
    ⟨0, [⟨85,444⟩]⟩,
    ⟨0, [⟨81,445⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment117_064 : Segment quarter 117 64 96 13227 :=
  Segment.checked 64 96 13227 [
    ⟨0, [⟨77,445⟩]⟩, ⟨0, [⟨74,446⟩]⟩,
    ⟨0, [⟨70,446⟩]⟩, ⟨0, [⟨66,447⟩]⟩,
    ⟨0, [⟨62,447⟩]⟩, ⟨0, [⟨59,448⟩]⟩,
    ⟨0, [⟨55,448⟩]⟩, ⟨0, [⟨52,448⟩]⟩,
    ⟨0, [⟨49,448⟩]⟩, ⟨0, [⟨45,448⟩]⟩,
    ⟨0, [⟨42,448⟩]⟩, ⟨0, [⟨39,447⟩]⟩,
    ⟨0, [⟨36,447⟩]⟩, ⟨0, [⟨33,447⟩]⟩,
    ⟨0, [⟨30,446⟩]⟩, ⟨0, [⟨28,446⟩]⟩,
    ⟨0, [⟨25,445⟩]⟩, ⟨0, [⟨23,444⟩]⟩,
    ⟨0, [⟨20,443⟩]⟩, ⟨0, [⟨18,442⟩]⟩,
    ⟨0, [⟨16,441⟩]⟩, ⟨0, [⟨14,440⟩]⟩,
    ⟨0, [⟨13,439⟩]⟩, ⟨0, [⟨11,438⟩]⟩,
    ⟨0, [⟨10,436⟩]⟩, ⟨0, [⟨9,435⟩]⟩,
    ⟨0, [⟨9,434⟩]⟩, ⟨0, [⟨9,432⟩]⟩,
    ⟨0, [⟨9,430⟩]⟩, ⟨21, [⟨8,428⟩]⟩,
    ⟨44, [⟨8,427⟩]⟩,
    ⟨58, [⟨8,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment117_096 : Segment quarter 117 96 128 17100 :=
  Segment.checked 96 128 17100 [
    ⟨70, [⟨8,423⟩]⟩, ⟨81, [⟨7,420⟩]⟩,
    ⟨90, [⟨5,418⟩]⟩, ⟨99, [⟨0,416⟩]⟩,
    ⟨107, [⟨0,413⟩]⟩, ⟨114, [⟨0,411⟩]⟩,
    ⟨121, [⟨0,408⟩]⟩, ⟨127, [⟨0,406⟩]⟩,
    ⟨134, [⟨0,403⟩]⟩, ⟨139, [⟨0,400⟩]⟩,
    ⟨145, [⟨0,397⟩]⟩, ⟨150, [⟨0,394⟩]⟩,
    ⟨155, [⟨0,391⟩]⟩, ⟨160, [⟨0,388⟩]⟩,
    ⟨165, [⟨0,384⟩]⟩, ⟨169, [⟨0,381⟩]⟩,
    ⟨173, [⟨0,378⟩]⟩, ⟨177, [⟨0,374⟩]⟩,
    ⟨180, [⟨0,370⟩]⟩, ⟨183, [⟨0,367⟩]⟩,
    ⟨186, [⟨0,363⟩]⟩, ⟨189, [⟨0,359⟩]⟩,
    ⟨192, [⟨0,355⟩]⟩, ⟨194, [⟨0,351⟩]⟩,
    ⟨196, [⟨0,346⟩]⟩, ⟨198, [⟨0,342⟩]⟩,
    ⟨200, [⟨0,337⟩]⟩, ⟨201, [⟨0,333⟩]⟩,
    ⟨202, [⟨0,328⟩]⟩, ⟨203, [⟨0,323⟩]⟩,
    ⟨204, [⟨0,319⟩]⟩,
    ⟨204, [⟨0,314⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment117_128 : Segment quarter 117 128 160 10631 :=
  Segment.checked 128 160 10631 [
    ⟨205, [⟨0,308⟩]⟩, ⟨204, [⟨0,303⟩]⟩,
    ⟨204, [⟨0,298⟩]⟩, ⟨203, [⟨0,292⟩]⟩,
    ⟨202, [⟨0,287⟩]⟩, ⟨200, [⟨0,281⟩]⟩,
    ⟨199, [⟨0,275⟩]⟩, ⟨197, [⟨0,269⟩]⟩,
    ⟨194, [⟨0,263⟩]⟩, ⟨192, [⟨0,256⟩]⟩,
    ⟨189, [⟨0,250⟩]⟩, ⟨186, [⟨0,243⟩]⟩,
    ⟨182, [⟨0,236⟩]⟩, ⟨178, [⟨0,228⟩]⟩,
    ⟨174, [⟨0,221⟩]⟩, ⟨170, [⟨0,213⟩]⟩,
    ⟨165, [⟨0,205⟩]⟩, ⟨159, [⟨0,197⟩]⟩,
    ⟨153, [⟨0,188⟩]⟩, ⟨147, [⟨0,179⟩]⟩,
    ⟨140, [⟨0,169⟩]⟩, ⟨132, [⟨0,159⟩]⟩,
    ⟨124, [⟨0,148⟩]⟩, ⟨115, [⟨0,136⟩]⟩,
    ⟨105, [⟨0,123⟩]⟩, ⟨93, [⟨0,108⟩]⟩,
    ⟨79, [⟨0,92⟩]⟩, ⟨62, [⟨0,71⟩]⟩,
    ⟨38, [⟨0,42⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment117_160 : Segment quarter 117 160 192 0 :=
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
theorem segment117_192 : Segment quarter 117 192 224 0 :=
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
theorem segment117_224 : Segment quarter 117 224 256 0 :=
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
theorem segment117_256 : Segment quarter 117 256 288 5 :=
  Segment.checked 256 288 5 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨5, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment117_288 : Segment quarter 117 288 320 0 :=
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
theorem segment117_320 : Segment quarter 117 320 352 0 :=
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
theorem segment117_352 : Segment quarter 117 352 384 6671 :=
  Segment.checked 352 384 6671 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨21, [⟨0,22⟩]⟩,
    ⟨55, [⟨0,63⟩]⟩, ⟨74, [⟨0,86⟩]⟩,
    ⟨89, [⟨0,104⟩]⟩, ⟨102, [⟨0,119⟩]⟩,
    ⟨113, [⟨0,133⟩]⟩, ⟨123, [⟨0,145⟩]⟩,
    ⟨132, [⟨0,157⟩]⟩, ⟨141, [⟨0,168⟩]⟩,
    ⟨148, [⟨0,178⟩]⟩, ⟨155, [⟨0,187⟩]⟩,
    ⟨162, [⟨0,196⟩]⟩, ⟨168, [⟨0,205⟩]⟩,
    ⟨173, [⟨0,213⟩]⟩, ⟨178, [⟨0,221⟩]⟩,
    ⟨183, [⟨0,229⟩]⟩, ⟨187, [⟨0,237⟩]⟩,
    ⟨191, [⟨0,244⟩]⟩, ⟨195, [⟨0,251⟩]⟩,
    ⟨199, [⟨0,258⟩]⟩,
    ⟨202, [⟨0,264⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment117_384 : Segment quarter 117 384 416 17672 :=
  Segment.checked 384 416 17672 [
    ⟨205, [⟨0,271⟩]⟩, ⟨207, [⟨0,277⟩]⟩,
    ⟨209, [⟨0,283⟩]⟩, ⟨211, [⟨0,289⟩]⟩,
    ⟨213, [⟨0,295⟩]⟩, ⟨215, [⟨0,301⟩]⟩,
    ⟨216, [⟨0,306⟩]⟩, ⟨217, [⟨0,312⟩]⟩,
    ⟨217, [⟨0,317⟩]⟩, ⟨218, [⟨0,322⟩]⟩,
    ⟨218, [⟨0,327⟩]⟩, ⟨217, [⟨0,332⟩]⟩,
    ⟨217, [⟨0,337⟩]⟩, ⟨216, [⟨0,342⟩]⟩,
    ⟨215, [⟨0,347⟩]⟩, ⟨214, [⟨0,351⟩]⟩,
    ⟨212, [⟨0,356⟩]⟩, ⟨211, [⟨0,360⟩]⟩,
    ⟨209, [⟨0,364⟩]⟩, ⟨207, [⟨0,368⟩]⟩,
    ⟨204, [⟨0,373⟩]⟩, ⟨202, [⟨0,377⟩]⟩,
    ⟨199, [⟨0,380⟩]⟩, ⟨196, [⟨0,384⟩]⟩,
    ⟨193, [⟨0,388⟩]⟩, ⟨190, [⟨0,392⟩]⟩,
    ⟨186, [⟨0,395⟩]⟩, ⟨182, [⟨0,398⟩]⟩,
    ⟨178, [⟨0,402⟩]⟩, ⟨174, [⟨0,405⟩]⟩,
    ⟨169, [⟨0,408⟩]⟩,
    ⟨165, [⟨0,411⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment117_416 : Segment quarter 117 416 448 15758 :=
  Segment.checked 416 448 15758 [
    ⟨160, [⟨0,414⟩]⟩, ⟨155, [⟨0,417⟩]⟩,
    ⟨149, [⟨0,420⟩]⟩, ⟨144, [⟨0,423⟩]⟩,
    ⟨138, [⟨0,425⟩]⟩, ⟨132, [⟨0,428⟩]⟩,
    ⟨125, [⟨0,431⟩]⟩, ⟨118, [⟨0,433⟩]⟩,
    ⟨111, [⟨0,435⟩]⟩, ⟨104, [⟨0,438⟩]⟩,
    ⟨96, [⟨0,440⟩]⟩, ⟨87, [⟨6,442⟩]⟩,
    ⟨78, [⟨7,444⟩]⟩, ⟨68, [⟨8,446⟩]⟩,
    ⟨56, [⟨9,447⟩]⟩, ⟨42, [⟨9,449⟩]⟩,
    ⟨20, [⟨9,451⟩]⟩, ⟨0, [⟨9,452⟩]⟩,
    ⟨0, [⟨10,454⟩]⟩, ⟨0, [⟨10,455⟩]⟩,
    ⟨0, [⟨10,457⟩]⟩, ⟨0, [⟨11,458⟩]⟩,
    ⟨0, [⟨12,459⟩]⟩, ⟨0, [⟨14,460⟩]⟩,
    ⟨0, [⟨15,461⟩]⟩, ⟨0, [⟨17,462⟩]⟩,
    ⟨0, [⟨19,462⟩]⟩, ⟨0, [⟨22,463⟩]⟩,
    ⟨0, [⟨24,464⟩]⟩, ⟨0, [⟨27,464⟩]⟩,
    ⟨0, [⟨29,465⟩]⟩,
    ⟨0, [⟨32,465⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment117_448 : Segment quarter 117 448 480 14424 :=
  Segment.checked 448 480 14424 [
    ⟨0, [⟨35,466⟩]⟩, ⟨0, [⟨38,466⟩]⟩,
    ⟨0, [⟨41,466⟩]⟩, ⟨0, [⟨44,466⟩]⟩,
    ⟨0, [⟨48,466⟩]⟩, ⟨0, [⟨51,466⟩]⟩,
    ⟨0, [⟨55,465⟩]⟩, ⟨0, [⟨58,465⟩]⟩,
    ⟨0, [⟨62,465⟩]⟩, ⟨0, [⟨66,464⟩]⟩,
    ⟨0, [⟨70,464⟩]⟩, ⟨0, [⟨74,463⟩]⟩,
    ⟨0, [⟨78,462⟩]⟩, ⟨0, [⟨82,462⟩]⟩,
    ⟨0, [⟨86,461⟩]⟩, ⟨0, [⟨90,460⟩]⟩,
    ⟨0, [⟨95,459⟩]⟩, ⟨0, [⟨99,458⟩]⟩,
    ⟨33, [⟨0,31⟩, ⟨104,457⟩]⟩, ⟨52, [⟨0,52⟩, ⟨109,455⟩]⟩,
    ⟨65, [⟨0,67⟩, ⟨114,454⟩]⟩, ⟨77, [⟨0,79⟩, ⟨119,453⟩]⟩,
    ⟨88, [⟨0,89⟩, ⟨124,451⟩]⟩, ⟨98, [⟨0,97⟩, ⟨130,450⟩]⟩,
    ⟨107, [⟨0,105⟩, ⟨135,448⟩]⟩, ⟨116, [⟨0,111⟩, ⟨141,447⟩]⟩,
    ⟨124, [⟨0,118⟩, ⟨146,445⟩]⟩, ⟨133, [⟨0,124⟩, ⟨151,443⟩]⟩,
    ⟨140, [⟨0,129⟩, ⟨156,441⟩]⟩, ⟨148, [⟨0,135⟩, ⟨161,439⟩]⟩,
    ⟨155, [⟨0,140⟩, ⟨165,437⟩]⟩,
    ⟨162, [⟨0,146⟩, ⟨169,435⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment117_480 : Segment quarter 117 480 512 20186 :=
  Segment.checked 480 512 20186 [
    ⟨169, [⟨0,151⟩, ⟨173,433⟩]⟩, ⟨175, [⟨0,157⟩, ⟨176,431⟩]⟩,
    ⟨182, [⟨0,163⟩, ⟨179,429⟩]⟩, ⟨188, [⟨0,169⟩, ⟨179,192⟩, ⟨192,426⟩]⟩,
    ⟨194, [⟨0,174⟩, ⟨174,180⟩, ⟨180,192⟩, ⟨192,424⟩]⟩, ⟨200, [⟨0,180⟩, ⟨180,192⟩, ⟨192,421⟩]⟩,
    ⟨206, [⟨0,168⟩, ⟨168,192⟩, ⟨192,288⟩, ⟨288,419⟩]⟩, ⟨211, [⟨0,96⟩, ⟨96,192⟩, ⟨192,216⟩, ⟨216,416⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,216⟩, ⟨216,414⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,216⟩, ⟨216,411⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,216⟩, ⟨216,408⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,216⟩, ⟨216,405⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,216⟩, ⟨216,402⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,240⟩, ⟨240,399⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,240⟩, ⟨240,396⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,240⟩, ⟨240,393⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,240⟩, ⟨240,390⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,240⟩, ⟨240,387⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,240⟩, ⟨240,384⟩]⟩, ⟨264, [⟨0,240⟩, ⟨240,380⟩]⟩,
    ⟨267, [⟨0,240⟩, ⟨240,377⟩]⟩, ⟨270, [⟨0,240⟩, ⟨240,336⟩, ⟨336,374⟩]⟩,
    ⟨273, [⟨0,240⟩, ⟨240,288⟩, ⟨288,370⟩]⟩, ⟨276, [⟨0,240⟩, ⟨240,288⟩, ⟨288,367⟩]⟩,
    ⟨279, [⟨0,240⟩, ⟨240,288⟩, ⟨288,363⟩]⟩, ⟨281, [⟨0,240⟩, ⟨240,288⟩, ⟨288,359⟩]⟩,
    ⟨283, [⟨0,240⟩, ⟨240,288⟩, ⟨288,356⟩]⟩, ⟨285, [⟨0,240⟩, ⟨240,288⟩, ⟨288,352⟩]⟩,
    ⟨287, [⟨0,240⟩, ⟨240,288⟩, ⟨288,348⟩]⟩, ⟨289, [⟨0,192⟩, ⟨192,288⟩, ⟨288,344⟩]⟩,
    ⟨290, [⟨0,192⟩, ⟨192,288⟩, ⟨288,340⟩]⟩,
    ⟨291, [⟨0,192⟩, ⟨192,288⟩, ⟨288,335⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row117 : Segment quarter 117 0 512 149509 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment117_000 segment117_032) (Segment.join segment117_064 segment117_096)) (Segment.join (Segment.join segment117_128 segment117_160) (Segment.join segment117_192 segment117_224))) (Segment.join (Segment.join (Segment.join segment117_256 segment117_288) (Segment.join segment117_320 segment117_352)) (Segment.join (Segment.join segment117_384 segment117_416) (Segment.join segment117_448 segment117_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment118_000 : Segment quarter 118 0 32 18924 :=
  Segment.checked 0 32 18924 [
    ⟨293, [⟨0,192⟩, ⟨192,288⟩, ⟨288,327⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,322⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,316⟩]⟩, ⟨295, [⟨0,288⟩, ⟨288,309⟩]⟩,
    ⟨295, [⟨0,285⟩]⟩, ⟨295, [⟨0,279⟩]⟩,
    ⟨294, [⟨0,277⟩]⟩, ⟨294, [⟨0,274⟩]⟩,
    ⟨293, [⟨0,273⟩]⟩, ⟨292, [⟨0,271⟩]⟩,
    ⟨291, [⟨0,270⟩]⟩, ⟨289, [⟨0,268⟩]⟩,
    ⟨288, [⟨0,267⟩]⟩, ⟨286, [⟨0,265⟩]⟩,
    ⟨284, [⟨0,264⟩, ⟨294,318⟩]⟩, ⟨282, [⟨0,262⟩, ⟨287,325⟩]⟩,
    ⟨280, [⟨0,260⟩, ⟨281,330⟩]⟩, ⟨277, [⟨0,258⟩, ⟨276,335⟩]⟩,
    ⟨274, [⟨0,257⟩, ⟨271,339⟩]⟩, ⟨271, [⟨0,255⟩, ⟨266,344⟩]⟩,
    ⟨268, [⟨0,252⟩, ⟨252,253⟩, ⟨253,255⟩, ⟨261,348⟩]⟩, ⟨265, [⟨0,246⟩, ⟨246,253⟩, ⟨253,255⟩, ⟨255,352⟩]⟩,
    ⟨262, [⟨0,240⟩, ⟨240,246⟩, ⟨246,252⟩, ⟨252,356⟩]⟩, ⟨258, [⟨0,240⟩, ⟨240,246⟩, ⟨246,252⟩, ⟨252,359⟩]⟩,
    ⟨254, [⟨0,228⟩, ⟨228,240⟩, ⟨240,246⟩, ⟨246,363⟩]⟩, ⟨250, [⟨0,234⟩, ⟨234,235⟩, ⟨235,237⟩, ⟨237,240⟩, ⟨240,288⟩, ⟨288,366⟩]⟩,
    ⟨246, [⟨0,230⟩, ⟨235,237⟩, ⟨237,370⟩]⟩, ⟨242, [⟨0,224⟩, ⟨235,373⟩]⟩,
    ⟨237, [⟨0,218⟩, ⟨233,377⟩]⟩, ⟨233, [⟨0,213⟩, ⟨230,380⟩]⟩,
    ⟨228, [⟨0,208⟩, ⟨226,383⟩]⟩,
    ⟨223, [⟨0,204⟩, ⟨223,386⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment118_032 : Segment quarter 118 32 64 14971 :=
  Segment.checked 32 64 14971 [
    ⟨218, [⟨0,199⟩, ⟨219,389⟩]⟩, ⟨212, [⟨0,194⟩, ⟨216,392⟩]⟩,
    ⟨207, [⟨0,189⟩, ⟨212,395⟩]⟩, ⟨201, [⟨0,184⟩, ⟨208,397⟩]⟩,
    ⟨195, [⟨0,179⟩, ⟨204,400⟩]⟩, ⟨189, [⟨0,175⟩, ⟨199,403⟩]⟩,
    ⟨182, [⟨0,170⟩, ⟨195,405⟩]⟩, ⟨176, [⟨0,165⟩, ⟨190,408⟩]⟩,
    ⟨169, [⟨0,160⟩, ⟨186,410⟩]⟩, ⟨162, [⟨0,154⟩, ⟨181,413⟩]⟩,
    ⟨154, [⟨0,149⟩, ⟨176,415⟩]⟩, ⟨147, [⟨0,143⟩, ⟨171,417⟩]⟩,
    ⟨139, [⟨0,137⟩, ⟨165,419⟩]⟩, ⟨131, [⟨0,131⟩, ⟨160,421⟩]⟩,
    ⟨122, [⟨0,124⟩, ⟨155,423⟩]⟩, ⟨113, [⟨0,116⟩, ⟨150,425⟩]⟩,
    ⟨104, [⟨0,107⟩, ⟨144,427⟩]⟩, ⟨93, [⟨0,98⟩, ⟨139,429⟩]⟩,
    ⟨82, [⟨0,87⟩, ⟨135,431⟩]⟩, ⟨70, [⟨0,74⟩, ⟨130,432⟩]⟩,
    ⟨55, [⟨0,58⟩, ⟨125,434⟩]⟩, ⟨36, [⟨0,36⟩, ⟨121,435⟩]⟩,
    ⟨0, [⟨116,437⟩]⟩, ⟨0, [⟨112,438⟩]⟩,
    ⟨0, [⟨107,439⟩]⟩, ⟨0, [⟨103,440⟩]⟩,
    ⟨0, [⟨99,442⟩]⟩, ⟨0, [⟨95,443⟩]⟩,
    ⟨0, [⟨91,444⟩]⟩, ⟨0, [⟨87,444⟩]⟩,
    ⟨0, [⟨83,445⟩]⟩,
    ⟨0, [⟨79,446⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment118_064 : Segment quarter 118 64 96 13322 :=
  Segment.checked 64 96 13322 [
    ⟨0, [⟨75,447⟩]⟩, ⟨0, [⟨71,447⟩]⟩,
    ⟨0, [⟨67,448⟩]⟩, ⟨0, [⟨64,448⟩]⟩,
    ⟨0, [⟨60,448⟩]⟩, ⟨0, [⟨57,449⟩]⟩,
    ⟨0, [⟨53,449⟩]⟩, ⟨0, [⟨50,449⟩]⟩,
    ⟨0, [⟨47,449⟩]⟩, ⟨0, [⟨43,449⟩]⟩,
    ⟨0, [⟨40,448⟩]⟩, ⟨0, [⟨37,448⟩]⟩,
    ⟨0, [⟨34,448⟩]⟩, ⟨0, [⟨31,447⟩]⟩,
    ⟨0, [⟨29,447⟩]⟩, ⟨0, [⟨26,446⟩]⟩,
    ⟨0, [⟨24,445⟩]⟩, ⟨0, [⟨21,445⟩]⟩,
    ⟨0, [⟨19,444⟩]⟩, ⟨0, [⟨17,443⟩]⟩,
    ⟨0, [⟨15,442⟩]⟩, ⟨0, [⟨13,441⟩]⟩,
    ⟨0, [⟨12,439⟩]⟩, ⟨0, [⟨11,438⟩]⟩,
    ⟨0, [⟨10,437⟩]⟩, ⟨0, [⟨9,435⟩]⟩,
    ⟨0, [⟨9,434⟩]⟩, ⟨0, [⟨9,432⟩]⟩,
    ⟨0, [⟨9,430⟩]⟩, ⟨37, [⟨8,428⟩]⟩,
    ⟨54, [⟨8,426⟩]⟩,
    ⟨67, [⟨8,424⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment118_096 : Segment quarter 118 96 128 17169 :=
  Segment.checked 96 128 17169 [
    ⟨77, [⟨7,422⟩]⟩, ⟨87, [⟨6,420⟩]⟩,
    ⟨96, [⟨2,418⟩]⟩, ⟨104, [⟨0,415⟩]⟩,
    ⟨111, [⟨0,413⟩]⟩, ⟨119, [⟨0,410⟩]⟩,
    ⟨125, [⟨0,408⟩]⟩, ⟨132, [⟨0,405⟩]⟩,
    ⟨138, [⟨0,402⟩]⟩, ⟨143, [⟨0,399⟩]⟩,
    ⟨149, [⟨0,396⟩]⟩, ⟨154, [⟨0,393⟩]⟩,
    ⟨159, [⟨0,390⟩]⟩, ⟨163, [⟨0,387⟩]⟩,
    ⟨167, [⟨0,384⟩]⟩, ⟨172, [⟨0,380⟩]⟩,
    ⟨175, [⟨0,377⟩]⟩, ⟨179, [⟨0,373⟩]⟩,
    ⟨182, [⟨0,369⟩]⟩, ⟨186, [⟨0,365⟩]⟩,
    ⟨188, [⟨0,362⟩]⟩, ⟨191, [⟨0,358⟩]⟩,
    ⟨194, [⟨0,353⟩]⟩, ⟨196, [⟨0,349⟩]⟩,
    ⟨198, [⟨0,345⟩]⟩, ⟨200, [⟨0,341⟩]⟩,
    ⟨201, [⟨0,336⟩]⟩, ⟨202, [⟨0,331⟩]⟩,
    ⟨203, [⟨0,327⟩]⟩, ⟨204, [⟨0,322⟩]⟩,
    ⟨205, [⟨0,317⟩]⟩,
    ⟨205, [⟨0,312⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment118_128 : Segment quarter 118 128 160 10439 :=
  Segment.checked 128 160 10439 [
    ⟨205, [⟨0,307⟩]⟩, ⟨205, [⟨0,301⟩]⟩,
    ⟨204, [⟨0,296⟩]⟩, ⟨203, [⟨0,290⟩]⟩,
    ⟨202, [⟨0,285⟩]⟩, ⟨200, [⟨0,279⟩]⟩,
    ⟨198, [⟨0,273⟩]⟩, ⟨196, [⟨0,267⟩]⟩,
    ⟨194, [⟨0,260⟩]⟩, ⟨191, [⟨0,254⟩]⟩,
    ⟨188, [⟨0,247⟩]⟩, ⟨185, [⟨0,240⟩]⟩,
    ⟨181, [⟨0,233⟩]⟩, ⟨177, [⟨0,226⟩]⟩,
    ⟨173, [⟨0,218⟩]⟩, ⟨168, [⟨0,210⟩]⟩,
    ⟨163, [⟨0,202⟩]⟩, ⟨157, [⟨0,193⟩]⟩,
    ⟨151, [⟨0,184⟩]⟩, ⟨144, [⟨0,175⟩]⟩,
    ⟨137, [⟨0,165⟩]⟩, ⟨129, [⟨0,155⟩]⟩,
    ⟨121, [⟨0,143⟩]⟩, ⟨111, [⟨0,131⟩]⟩,
    ⟨100, [⟨0,117⟩]⟩, ⟨88, [⟨0,102⟩]⟩,
    ⟨73, [⟨0,84⟩]⟩, ⟨54, [⟨0,61⟩]⟩,
    ⟨21, [⟨0,22⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment118_160 : Segment quarter 118 160 192 0 :=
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
theorem segment118_192 : Segment quarter 118 192 224 0 :=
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
theorem segment118_224 : Segment quarter 118 224 256 0 :=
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
theorem segment118_256 : Segment quarter 118 256 288 0 :=
  Segment.checked 256 288 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment118_288 : Segment quarter 118 288 320 0 :=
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
theorem segment118_320 : Segment quarter 118 320 352 0 :=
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
theorem segment118_352 : Segment quarter 118 352 384 6854 :=
  Segment.checked 352 384 6854 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨38, [⟨0,43⟩]⟩,
    ⟨63, [⟨0,73⟩]⟩, ⟨81, [⟨0,93⟩]⟩,
    ⟨95, [⟨0,110⟩]⟩, ⟨107, [⟨0,125⟩]⟩,
    ⟨117, [⟨0,138⟩]⟩, ⟨127, [⟨0,150⟩]⟩,
    ⟨136, [⟨0,161⟩]⟩, ⟨144, [⟨0,172⟩]⟩,
    ⟨151, [⟨0,181⟩]⟩, ⟨158, [⟨0,191⟩]⟩,
    ⟨164, [⟨0,200⟩]⟩, ⟨170, [⟨0,208⟩]⟩,
    ⟨175, [⟨0,216⟩]⟩, ⟨180, [⟨0,224⟩]⟩,
    ⟨184, [⟨0,232⟩]⟩, ⟨189, [⟨0,239⟩]⟩,
    ⟨193, [⟨0,247⟩]⟩, ⟨196, [⟨0,253⟩]⟩,
    ⟨200, [⟨0,260⟩]⟩,
    ⟨203, [⟨0,267⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment118_384 : Segment quarter 118 384 416 17681 :=
  Segment.checked 384 416 17681 [
    ⟨205, [⟨0,273⟩]⟩, ⟨208, [⟨0,279⟩]⟩,
    ⟨210, [⟨0,285⟩]⟩, ⟨212, [⟨0,291⟩]⟩,
    ⟨213, [⟨0,297⟩]⟩, ⟨215, [⟨0,303⟩]⟩,
    ⟨216, [⟨0,308⟩]⟩, ⟨216, [⟨0,314⟩]⟩,
    ⟨217, [⟨0,319⟩]⟩, ⟨217, [⟨0,324⟩]⟩,
    ⟨217, [⟨0,329⟩]⟩, ⟨217, [⟨0,334⟩]⟩,
    ⟨216, [⟨0,339⟩]⟩, ⟨215, [⟨0,344⟩]⟩,
    ⟨214, [⟨0,348⟩]⟩, ⟨213, [⟨0,353⟩]⟩,
    ⟨211, [⟨0,357⟩]⟩, ⟨209, [⟨0,361⟩]⟩,
    ⟨207, [⟨0,366⟩]⟩, ⟨205, [⟨0,370⟩]⟩,
    ⟨203, [⟨0,374⟩]⟩, ⟨200, [⟨0,378⟩]⟩,
    ⟨197, [⟨0,382⟩]⟩, ⟨194, [⟨0,385⟩]⟩,
    ⟨191, [⟨0,389⟩]⟩, ⟨187, [⟨0,393⟩]⟩,
    ⟨183, [⟨0,396⟩]⟩, ⟨179, [⟨0,399⟩]⟩,
    ⟨175, [⟨0,403⟩]⟩, ⟨171, [⟨0,406⟩]⟩,
    ⟨166, [⟨0,409⟩]⟩,
    ⟨162, [⟨0,412⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment118_416 : Segment quarter 118 416 448 15626 :=
  Segment.checked 416 448 15626 [
    ⟨156, [⟨0,415⟩]⟩, ⟨151, [⟨0,418⟩]⟩,
    ⟨146, [⟨0,421⟩]⟩, ⟨140, [⟨0,423⟩]⟩,
    ⟨134, [⟨0,426⟩]⟩, ⟨128, [⟨0,429⟩]⟩,
    ⟨121, [⟨0,431⟩]⟩, ⟨114, [⟨0,433⟩]⟩,
    ⟨107, [⟨0,436⟩]⟩, ⟨99, [⟨0,438⟩]⟩,
    ⟨90, [⟨5,440⟩]⟩, ⟨81, [⟨7,442⟩]⟩,
    ⟨71, [⟨8,444⟩]⟩, ⟨60, [⟨9,446⟩]⟩,
    ⟨47, [⟨9,448⟩]⟩, ⟨29, [⟨9,449⟩]⟩,
    ⟨0, [⟨9,451⟩]⟩, ⟨0, [⟨9,452⟩]⟩,
    ⟨0, [⟨10,454⟩]⟩, ⟨0, [⟨10,455⟩]⟩,
    ⟨0, [⟨11,456⟩]⟩, ⟨0, [⟨12,458⟩]⟩,
    ⟨0, [⟨13,459⟩]⟩, ⟨0, [⟨15,460⟩]⟩,
    ⟨0, [⟨17,461⟩]⟩, ⟨0, [⟨19,461⟩]⟩,
    ⟨0, [⟨21,462⟩]⟩, ⟨0, [⟨23,463⟩]⟩,
    ⟨0, [⟨26,463⟩]⟩, ⟨0, [⟨28,464⟩]⟩,
    ⟨0, [⟨31,464⟩]⟩,
    ⟨0, [⟨34,465⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment118_448 : Segment quarter 118 448 480 14437 :=
  Segment.checked 448 480 14437 [
    ⟨0, [⟨37,465⟩]⟩, ⟨0, [⟨40,465⟩]⟩,
    ⟨0, [⟨43,465⟩]⟩, ⟨0, [⟨47,465⟩]⟩,
    ⟨0, [⟨50,465⟩]⟩, ⟨0, [⟨53,465⟩]⟩,
    ⟨0, [⟨57,465⟩]⟩, ⟨0, [⟨61,464⟩]⟩,
    ⟨0, [⟨64,464⟩]⟩, ⟨0, [⟨68,463⟩]⟩,
    ⟨0, [⟨72,463⟩]⟩, ⟨0, [⟨76,462⟩]⟩,
    ⟨0, [⟨80,461⟩]⟩, ⟨0, [⟨84,460⟩]⟩,
    ⟨0, [⟨88,459⟩]⟩, ⟨0, [⟨93,459⟩]⟩,
    ⟨0, [⟨97,457⟩]⟩, ⟨16, [⟨102,456⟩]⟩,
    ⟨42, [⟨0,41⟩, ⟨107,455⟩]⟩, ⟨58, [⟨0,59⟩, ⟨111,454⟩]⟩,
    ⟨71, [⟨0,72⟩, ⟨116,453⟩]⟩, ⟨82, [⟨0,83⟩, ⟨122,451⟩]⟩,
    ⟨92, [⟨0,93⟩, ⟨127,450⟩]⟩, ⟨102, [⟨0,101⟩, ⟨133,448⟩]⟩,
    ⟨111, [⟨0,108⟩, ⟨138,446⟩]⟩, ⟨120, [⟨0,115⟩, ⟨143,445⟩]⟩,
    ⟨128, [⟨0,121⟩, ⟨149,443⟩]⟩, ⟨136, [⟨0,127⟩, ⟨154,441⟩]⟩,
    ⟨144, [⟨0,132⟩, ⟨159,439⟩]⟩, ⟨151, [⟨0,138⟩, ⟨163,437⟩]⟩,
    ⟨158, [⟨0,143⟩, ⟨168,435⟩]⟩,
    ⟨165, [⟨0,149⟩, ⟨172,433⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment118_480 : Segment quarter 118 480 512 20166 :=
  Segment.checked 480 512 20166 [
    ⟨172, [⟨0,154⟩, ⟨176,431⟩]⟩, ⟨178, [⟨0,160⟩, ⟨179,429⟩]⟩,
    ⟨185, [⟨0,166⟩, ⟨181,426⟩]⟩, ⟨191, [⟨0,172⟩, ⟨181,192⟩, ⟨192,424⟩]⟩,
    ⟨197, [⟨0,180⟩, ⟨180,192⟩, ⟨192,422⟩]⟩, ⟨203, [⟨0,180⟩, ⟨180,192⟩, ⟨192,419⟩]⟩,
    ⟨208, [⟨0,168⟩, ⟨168,192⟩, ⟨192,216⟩, ⟨216,417⟩]⟩, ⟨214, [⟨0,192⟩, ⟨192,216⟩, ⟨216,414⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,216⟩, ⟨216,411⟩]⟩, ⟨224, [⟨0,192⟩, ⟨192,216⟩, ⟨216,409⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,216⟩, ⟨216,406⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,216⟩, ⟨216,403⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,216⟩, ⟨216,288⟩, ⟨288,400⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,240⟩, ⟨240,397⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,240⟩, ⟨240,394⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,240⟩, ⟨240,391⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,240⟩, ⟨240,388⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,240⟩, ⟨240,384⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,240⟩, ⟨240,381⟩]⟩, ⟨266, [⟨0,240⟩, ⟨240,378⟩]⟩,
    ⟨269, [⟨0,240⟩, ⟨240,336⟩, ⟨336,374⟩]⟩, ⟨272, [⟨0,240⟩, ⟨240,288⟩, ⟨288,371⟩]⟩,
    ⟨275, [⟨0,240⟩, ⟨240,288⟩, ⟨288,367⟩]⟩, ⟨277, [⟨0,240⟩, ⟨240,288⟩, ⟨288,364⟩]⟩,
    ⟨280, [⟨0,240⟩, ⟨240,288⟩, ⟨288,360⟩]⟩, ⟨282, [⟨0,240⟩, ⟨240,288⟩, ⟨288,356⟩]⟩,
    ⟨284, [⟨0,240⟩, ⟨240,288⟩, ⟨288,352⟩]⟩, ⟨286, [⟨0,240⟩, ⟨240,288⟩, ⟨288,349⟩]⟩,
    ⟨288, [⟨0,192⟩, ⟨192,288⟩, ⟨288,345⟩]⟩, ⟨289, [⟨0,192⟩, ⟨192,288⟩, ⟨288,341⟩]⟩,
    ⟨291, [⟨0,192⟩, ⟨192,288⟩, ⟨288,336⟩]⟩,
    ⟨292, [⟨0,192⟩, ⟨192,288⟩, ⟨288,332⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row118 : Segment quarter 118 0 512 149589 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment118_000 segment118_032) (Segment.join segment118_064 segment118_096)) (Segment.join (Segment.join segment118_128 segment118_160) (Segment.join segment118_192 segment118_224))) (Segment.join (Segment.join (Segment.join segment118_256 segment118_288) (Segment.join segment118_320 segment118_352)) (Segment.join (Segment.join segment118_384 segment118_416) (Segment.join segment118_448 segment118_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment119_000 : Segment quarter 119 0 32 18982 :=
  Segment.checked 0 32 18982 [
    ⟨293, [⟨0,192⟩, ⟨192,288⟩, ⟨288,323⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,318⟩]⟩,
    ⟨294, [⟨0,288⟩, ⟨288,310⟩]⟩, ⟨295, [⟨0,284⟩]⟩,
    ⟨295, [⟨0,279⟩]⟩, ⟨294, [⟨0,276⟩]⟩,
    ⟨294, [⟨0,274⟩]⟩, ⟨293, [⟨0,273⟩]⟩,
    ⟨292, [⟨0,271⟩]⟩, ⟨291, [⟨0,270⟩]⟩,
    ⟨290, [⟨0,269⟩]⟩, ⟨289, [⟨0,267⟩]⟩,
    ⟨287, [⟨0,266⟩]⟩, ⟨285, [⟨0,265⟩, ⟨295,317⟩]⟩,
    ⟨283, [⟨0,264⟩, ⟨287,324⟩]⟩, ⟨281, [⟨0,262⟩, ⟨282,329⟩]⟩,
    ⟨278, [⟨0,261⟩, ⟨276,334⟩]⟩, ⟨276, [⟨0,260⟩, ⟨271,339⟩]⟩,
    ⟨273, [⟨0,252⟩, ⟨252,260⟩, ⟨265,343⟩]⟩, ⟨270, [⟨0,252⟩, ⟨252,258⟩, ⟨258,264⟩, ⟨264,347⟩]⟩,
    ⟨267, [⟨0,240⟩, ⟨240,252⟩, ⟨252,258⟩, ⟨258,351⟩]⟩, ⟨264, [⟨0,240⟩, ⟨240,252⟩, ⟨252,355⟩]⟩,
    ⟨260, [⟨0,240⟩, ⟨240,252⟩, ⟨252,359⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,252⟩, ⟨252,363⟩]⟩,
    ⟨253, [⟨0,228⟩, ⟨228,240⟩, ⟨240,252⟩, ⟨252,366⟩]⟩, ⟨249, [⟨0,228⟩, ⟨228,234⟩, ⟨234,240⟩, ⟨240,370⟩]⟩,
    ⟨244, [⟨0,216⟩, ⟨216,228⟩, ⟨228,231⟩, ⟨231,240⟩, ⟨240,373⟩]⟩, ⟨240, [⟨0,223⟩, ⟨223,224⟩, ⟨229,231⟩, ⟨231,376⟩]⟩,
    ⟨235, [⟨0,216⟩, ⟨229,379⟩]⟩, ⟨231, [⟨0,211⟩, ⟨227,383⟩]⟩,
    ⟨226, [⟨0,206⟩, ⟨223,386⟩]⟩,
    ⟨221, [⟨0,201⟩, ⟨220,389⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment119_032 : Segment quarter 119 32 64 14943 :=
  Segment.checked 32 64 14943 [
    ⟨215, [⟨0,196⟩, ⟨217,392⟩]⟩, ⟨210, [⟨0,191⟩, ⟨213,394⟩]⟩,
    ⟨204, [⟨0,187⟩, ⟨209,397⟩]⟩, ⟨198, [⟨0,182⟩, ⟨205,400⟩]⟩,
    ⟨192, [⟨0,177⟩, ⟨201,403⟩]⟩, ⟨186, [⟨0,172⟩, ⟨197,405⟩]⟩,
    ⟨179, [⟨0,167⟩, ⟨192,408⟩]⟩, ⟨173, [⟨0,162⟩, ⟨188,410⟩]⟩,
    ⟨166, [⟨0,157⟩, ⟨183,413⟩]⟩, ⟨159, [⟨0,151⟩, ⟨178,415⟩]⟩,
    ⟨151, [⟨0,146⟩, ⟨173,417⟩]⟩, ⟨143, [⟨0,140⟩, ⟨168,419⟩]⟩,
    ⟨135, [⟨0,134⟩, ⟨162,421⟩]⟩, ⟨127, [⟨0,127⟩, ⟨157,423⟩]⟩,
    ⟨118, [⟨0,120⟩, ⟨152,425⟩]⟩, ⟨109, [⟨0,112⟩, ⟨147,427⟩]⟩,
    ⟨99, [⟨0,103⟩, ⟨142,429⟩]⟩, ⟨89, [⟨0,93⟩, ⟨137,431⟩]⟩,
    ⟨77, [⟨0,82⟩, ⟨132,432⟩]⟩, ⟨64, [⟨0,68⟩, ⟨127,434⟩]⟩,
    ⟨48, [⟨0,50⟩, ⟨122,436⟩]⟩, ⟨25, [⟨0,21⟩, ⟨118,437⟩]⟩,
    ⟨0, [⟨113,438⟩]⟩, ⟨0, [⟨109,440⟩]⟩,
    ⟨0, [⟨105,441⟩]⟩, ⟨0, [⟨100,442⟩]⟩,
    ⟨0, [⟨96,443⟩]⟩, ⟨0, [⟨92,444⟩]⟩,
    ⟨0, [⟨88,445⟩]⟩, ⟨0, [⟨84,446⟩]⟩,
    ⟨0, [⟨80,447⟩]⟩,
    ⟨0, [⟨76,447⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment119_064 : Segment quarter 119 64 96 13436 :=
  Segment.checked 64 96 13436 [
    ⟨0, [⟨73,448⟩]⟩, ⟨0, [⟨69,448⟩]⟩,
    ⟨0, [⟨65,449⟩]⟩, ⟨0, [⟨62,449⟩]⟩,
    ⟨0, [⟨58,449⟩]⟩, ⟨0, [⟨55,450⟩]⟩,
    ⟨0, [⟨51,450⟩]⟩, ⟨0, [⟨48,450⟩]⟩,
    ⟨0, [⟨45,450⟩]⟩, ⟨0, [⟨41,450⟩]⟩,
    ⟨0, [⟨38,449⟩]⟩, ⟨0, [⟨35,449⟩]⟩,
    ⟨0, [⟨32,448⟩]⟩, ⟨0, [⟨30,448⟩]⟩,
    ⟨0, [⟨27,447⟩]⟩, ⟨0, [⟨24,447⟩]⟩,
    ⟨0, [⟨22,446⟩]⟩, ⟨0, [⟨20,445⟩]⟩,
    ⟨0, [⟨18,444⟩]⟩, ⟨0, [⟨16,443⟩]⟩,
    ⟨0, [⟨14,442⟩]⟩, ⟨0, [⟨12,441⟩]⟩,
    ⟨0, [⟨11,440⟩]⟩, ⟨0, [⟨10,438⟩]⟩,
    ⟨0, [⟨9,437⟩]⟩, ⟨0, [⟨9,435⟩]⟩,
    ⟨0, [⟨9,434⟩]⟩, ⟨0, [⟨9,432⟩]⟩,
    ⟨30, [⟨9,430⟩]⟩, ⟨49, [⟨8,428⟩]⟩,
    ⟨62, [⟨8,426⟩]⟩,
    ⟨74, [⟨8,424⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment119_096 : Segment quarter 119 96 128 17236 :=
  Segment.checked 96 128 17236 [
    ⟨84, [⟨6,422⟩]⟩, ⟨93, [⟨4,420⟩]⟩,
    ⟨101, [⟨0,417⟩]⟩, ⟨109, [⟨0,415⟩]⟩,
    ⟨116, [⟨0,413⟩]⟩, ⟨123, [⟨0,410⟩]⟩,
    ⟨129, [⟨0,407⟩]⟩, ⟨136, [⟨0,404⟩]⟩,
    ⟨141, [⟨0,402⟩]⟩, ⟨147, [⟨0,399⟩]⟩,
    ⟨152, [⟨0,396⟩]⟩, ⟨157, [⟨0,393⟩]⟩,
    ⟨162, [⟨0,389⟩]⟩, ⟨166, [⟨0,386⟩]⟩,
    ⟨170, [⟨0,383⟩]⟩, ⟨174, [⟨0,379⟩]⟩,
    ⟨178, [⟨0,376⟩]⟩, ⟨181, [⟨0,372⟩]⟩,
    ⟨185, [⟨0,368⟩]⟩, ⟨188, [⟨0,364⟩]⟩,
    ⟨191, [⟨0,360⟩]⟩, ⟨193, [⟨0,356⟩]⟩,
    ⟨195, [⟨0,352⟩]⟩, ⟨198, [⟨0,348⟩]⟩,
    ⟨199, [⟨0,344⟩]⟩, ⟨201, [⟨0,339⟩]⟩,
    ⟨202, [⟨0,335⟩]⟩, ⟨204, [⟨0,330⟩]⟩,
    ⟨205, [⟨0,325⟩]⟩, ⟨205, [⟨0,320⟩]⟩,
    ⟨206, [⟨0,315⟩]⟩,
    ⟨206, [⟨0,310⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment119_128 : Segment quarter 119 128 160 10239 :=
  Segment.checked 128 160 10239 [
    ⟨206, [⟨0,305⟩]⟩, ⟨205, [⟨0,299⟩]⟩,
    ⟨204, [⟨0,294⟩]⟩, ⟨203, [⟨0,288⟩]⟩,
    ⟨202, [⟨0,283⟩]⟩, ⟨200, [⟨0,277⟩]⟩,
    ⟨198, [⟨0,271⟩]⟩, ⟨196, [⟨0,264⟩]⟩,
    ⟨193, [⟨0,258⟩]⟩, ⟨190, [⟨0,251⟩]⟩,
    ⟨187, [⟨0,245⟩]⟩, ⟨184, [⟨0,238⟩]⟩,
    ⟨180, [⟨0,230⟩]⟩, ⟨176, [⟨0,223⟩]⟩,
    ⟨171, [⟨0,215⟩]⟩, ⟨166, [⟨0,207⟩]⟩,
    ⟨161, [⟨0,199⟩]⟩, ⟨155, [⟨0,190⟩]⟩,
    ⟨149, [⟨0,181⟩]⟩, ⟨142, [⟨0,171⟩]⟩,
    ⟨134, [⟨0,161⟩]⟩, ⟨126, [⟨0,150⟩]⟩,
    ⟨117, [⟨0,139⟩]⟩, ⟨107, [⟨0,126⟩]⟩,
    ⟨96, [⟨0,112⟩]⟩, ⟨82, [⟨0,96⟩]⟩,
    ⟨66, [⟨0,76⟩]⟩, ⟨44, [⟨0,50⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment119_160 : Segment quarter 119 160 192 0 :=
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
theorem segment119_192 : Segment quarter 119 192 224 0 :=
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
theorem segment119_224 : Segment quarter 119 224 256 0 :=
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
theorem segment119_256 : Segment quarter 119 256 288 0 :=
  Segment.checked 256 288 0 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment119_288 : Segment quarter 119 288 320 0 :=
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
theorem segment119_320 : Segment quarter 119 320 352 0 :=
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
theorem segment119_352 : Segment quarter 119 352 384 7011 :=
  Segment.checked 352 384 7011 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨50, [⟨0,57⟩]⟩,
    ⟨71, [⟨0,81⟩]⟩, ⟨87, [⟨0,100⟩]⟩,
    ⟨100, [⟨0,116⟩]⟩, ⟨111, [⟨0,130⟩]⟩,
    ⟨121, [⟨0,143⟩]⟩, ⟨130, [⟨0,155⟩]⟩,
    ⟨139, [⟨0,165⟩]⟩, ⟨146, [⟨0,176⟩]⟩,
    ⟨153, [⟨0,185⟩]⟩, ⟨160, [⟨0,194⟩]⟩,
    ⟨166, [⟨0,203⟩]⟩, ⟨172, [⟨0,211⟩]⟩,
    ⟨177, [⟨0,220⟩]⟩, ⟨181, [⟨0,227⟩]⟩,
    ⟨186, [⟨0,235⟩]⟩, ⟨190, [⟨0,242⟩]⟩,
    ⟨194, [⟨0,249⟩]⟩, ⟨197, [⟨0,256⟩]⟩,
    ⟨200, [⟨0,263⟩]⟩,
    ⟨203, [⟨0,269⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment119_384 : Segment quarter 119 384 416 17689 :=
  Segment.checked 384 416 17689 [
    ⟨206, [⟨0,275⟩]⟩, ⟨208, [⟨0,282⟩]⟩,
    ⟨210, [⟨0,288⟩]⟩, ⟨212, [⟨0,293⟩]⟩,
    ⟨213, [⟨0,299⟩]⟩, ⟨215, [⟨0,305⟩]⟩,
    ⟨215, [⟨0,310⟩]⟩, ⟨216, [⟨0,316⟩]⟩,
    ⟨217, [⟨0,321⟩]⟩, ⟨217, [⟨0,326⟩]⟩,
    ⟨216, [⟨0,331⟩]⟩, ⟨216, [⟨0,336⟩]⟩,
    ⟨215, [⟨0,341⟩]⟩, ⟨214, [⟨0,345⟩]⟩,
    ⟨213, [⟨0,350⟩]⟩, ⟨211, [⟨0,354⟩]⟩,
    ⟨210, [⟨0,359⟩]⟩, ⟨208, [⟨0,363⟩]⟩,
    ⟨205, [⟨0,367⟩]⟩, ⟨203, [⟨0,371⟩]⟩,
    ⟨201, [⟨0,375⟩]⟩, ⟨198, [⟨0,379⟩]⟩,
    ⟨195, [⟨0,383⟩]⟩, ⟨192, [⟨0,387⟩]⟩,
    ⟨188, [⟨0,390⟩]⟩, ⟨185, [⟨0,394⟩]⟩,
    ⟨181, [⟨0,397⟩]⟩, ⟨177, [⟨0,400⟩]⟩,
    ⟨172, [⟨0,404⟩]⟩, ⟨168, [⟨0,407⟩]⟩,
    ⟨163, [⟨0,410⟩]⟩,
    ⟨158, [⟨0,413⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment119_416 : Segment quarter 119 416 448 15493 :=
  Segment.checked 416 448 15493 [
    ⟨153, [⟨0,416⟩]⟩, ⟨148, [⟨0,419⟩]⟩,
    ⟨142, [⟨0,421⟩]⟩, ⟨136, [⟨0,424⟩]⟩,
    ⟨130, [⟨0,427⟩]⟩, ⟨123, [⟨0,429⟩]⟩,
    ⟨116, [⟨0,432⟩]⟩, ⟨109, [⟨0,434⟩]⟩,
    ⟨102, [⟨0,436⟩]⟩, ⟨93, [⟨3,438⟩]⟩,
    ⟨85, [⟨6,440⟩]⟩, ⟨75, [⟨8,442⟩]⟩,
    ⟨64, [⟨9,444⟩]⟩, ⟨52, [⟨9,446⟩]⟩,
    ⟨36, [⟨9,448⟩]⟩, ⟨0, [⟨9,449⟩]⟩,
    ⟨0, [⟨9,451⟩]⟩, ⟨0, [⟨9,452⟩]⟩,
    ⟨0, [⟨10,454⟩]⟩, ⟨0, [⟨11,455⟩]⟩,
    ⟨0, [⟨11,456⟩]⟩, ⟨0, [⟨13,457⟩]⟩,
    ⟨0, [⟨14,458⟩]⟩, ⟨0, [⟨16,459⟩]⟩,
    ⟨0, [⟨18,460⟩]⟩, ⟨0, [⟨20,461⟩]⟩,
    ⟨0, [⟨22,462⟩]⟩, ⟨0, [⟨25,462⟩]⟩,
    ⟨0, [⟨27,463⟩]⟩, ⟨0, [⟨30,463⟩]⟩,
    ⟨0, [⟨33,464⟩]⟩,
    ⟨0, [⟨36,464⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment119_448 : Segment quarter 119 448 480 14465 :=
  Segment.checked 448 480 14465 [
    ⟨0, [⟨39,464⟩]⟩, ⟨0, [⟨42,464⟩]⟩,
    ⟨0, [⟨45,464⟩]⟩, ⟨0, [⟨49,464⟩]⟩,
    ⟨0, [⟨52,464⟩]⟩, ⟨0, [⟨56,464⟩]⟩,
    ⟨0, [⟨59,464⟩]⟩, ⟨0, [⟨63,463⟩]⟩,
    ⟨0, [⟨67,463⟩]⟩, ⟨0, [⟨70,462⟩]⟩,
    ⟨0, [⟨74,461⟩]⟩, ⟨0, [⟨78,461⟩]⟩,
    ⟨0, [⟨82,460⟩]⟩, ⟨0, [⟨87,459⟩]⟩,
    ⟨0, [⟨91,458⟩]⟩, ⟨0, [⟨95,457⟩]⟩,
    ⟨0, [⟨100,456⟩]⟩, ⟨29, [⟨0,25⟩, ⟨104,455⟩]⟩,
    ⟨49, [⟨0,49⟩, ⟨109,454⟩]⟩, ⟨63, [⟨0,65⟩, ⟨114,452⟩]⟩,
    ⟨76, [⟨0,77⟩, ⟨119,451⟩]⟩, ⟨87, [⟨0,88⟩, ⟨125,450⟩]⟩,
    ⟨97, [⟨0,97⟩, ⟨130,448⟩]⟩, ⟨106, [⟨0,104⟩, ⟨135,446⟩]⟩,
    ⟨115, [⟨0,111⟩, ⟨141,445⟩]⟩, ⟨123, [⟨0,118⟩, ⟨146,443⟩]⟩,
    ⟨132, [⟨0,124⟩, ⟨151,441⟩]⟩, ⟨139, [⟨0,130⟩, ⟨156,439⟩]⟩,
    ⟨147, [⟨0,135⟩, ⟨161,437⟩]⟩, ⟨154, [⟨0,141⟩, ⟨166,435⟩]⟩,
    ⟨161, [⟨0,146⟩, ⟨170,433⟩]⟩,
    ⟨168, [⟨0,151⟩, ⟨174,431⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment119_480 : Segment quarter 119 480 512 20133 :=
  Segment.checked 480 512 20133 [
    ⟨175, [⟨0,157⟩, ⟨178,429⟩]⟩, ⟨181, [⟨0,162⟩, ⟨181,427⟩]⟩,
    ⟨188, [⟨0,168⟩, ⟨182,424⟩]⟩, ⟨194, [⟨0,176⟩, ⟨182,192⟩, ⟨192,422⟩]⟩,
    ⟨200, [⟨0,180⟩, ⟨180,192⟩, ⟨192,419⟩]⟩, ⟨205, [⟨0,180⟩, ⟨180,192⟩, ⟨192,240⟩, ⟨240,417⟩]⟩,
    ⟨211, [⟨0,96⟩, ⟨96,192⟩, ⟨192,216⟩, ⟨216,414⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,216⟩, ⟨216,412⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,216⟩, ⟨216,409⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,216⟩, ⟨216,406⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,216⟩, ⟨216,403⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,216⟩, ⟨216,400⟩]⟩,
    ⟨240, [⟨0,216⟩, ⟨216,288⟩, ⟨288,397⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,240⟩, ⟨240,394⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,240⟩, ⟨240,391⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,240⟩, ⟨240,388⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,240⟩, ⟨240,385⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,240⟩, ⟨240,382⟩]⟩,
    ⟨264, [⟨0,240⟩, ⟨240,378⟩]⟩, ⟨267, [⟨0,240⟩, ⟨240,360⟩, ⟨360,375⟩]⟩,
    ⟨270, [⟨0,240⟩, ⟨240,288⟩, ⟨288,371⟩]⟩, ⟨273, [⟨0,240⟩, ⟨240,288⟩, ⟨288,368⟩]⟩,
    ⟨276, [⟨0,240⟩, ⟨240,288⟩, ⟨288,364⟩]⟩, ⟨278, [⟨0,240⟩, ⟨240,288⟩, ⟨288,361⟩]⟩,
    ⟨281, [⟨0,240⟩, ⟨240,288⟩, ⟨288,357⟩]⟩, ⟨283, [⟨0,240⟩, ⟨240,288⟩, ⟨288,353⟩]⟩,
    ⟨285, [⟨0,240⟩, ⟨240,288⟩, ⟨288,349⟩]⟩, ⟨287, [⟨0,240⟩, ⟨240,288⟩, ⟨288,345⟩]⟩,
    ⟨289, [⟨0,192⟩, ⟨192,288⟩, ⟨288,341⟩]⟩, ⟨290, [⟨0,192⟩, ⟨192,288⟩, ⟨288,337⟩]⟩,
    ⟨291, [⟨0,192⟩, ⟨192,288⟩, ⟨288,333⟩]⟩,
    ⟨292, [⟨0,192⟩, ⟨192,288⟩, ⟨288,328⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row119 : Segment quarter 119 0 512 149627 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment119_000 segment119_032) (Segment.join segment119_064 segment119_096)) (Segment.join (Segment.join segment119_128 segment119_160) (Segment.join segment119_192 segment119_224))) (Segment.join (Segment.join (Segment.join segment119_256 segment119_288) (Segment.join segment119_320 segment119_352)) (Segment.join (Segment.join segment119_384 segment119_416) (Segment.join segment119_448 segment119_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(112:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+112
  have hk0 : 112 ≤ k := by dsimp [k]; omega
  have hk1 : k < 120 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row112,by decide⟩
    · exact ⟨_,row113,by decide⟩
    · exact ⟨_,row114,by decide⟩
    · exact ⟨_,row115,by decide⟩
    · exact ⟨_,row116,by decide⟩
    · exact ⟨_,row117,by decide⟩
    · exact ⟨_,row118,by decide⟩
    · exact ⟨_,row119,by decide⟩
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

