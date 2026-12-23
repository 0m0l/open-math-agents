import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
theorem segment000_000 : Segment quarter 0 0 32 18725 :=
  Segment.checked 0 32 18725 [
    ⟨0, [⟨44,511⟩]⟩, ⟨3, [⟨45,511⟩]⟩,
    ⟨12, [⟨45,511⟩]⟩, ⟨20, [⟨46,511⟩]⟩,
    ⟨27, [⟨47,510⟩]⟩, ⟨34, [⟨47,510⟩]⟩,
    ⟨41, [⟨47,509⟩]⟩, ⟨48, [⟨47,509⟩]⟩,
    ⟨55, [⟨46,508⟩]⟩, ⟨62, [⟨43,507⟩]⟩,
    ⟨69, [⟨0,36⟩, ⟨36,96⟩, ⟨96,506⟩]⟩, ⟨76, [⟨0,48⟩, ⟨48,505⟩]⟩,
    ⟨82, [⟨0,48⟩, ⟨48,504⟩]⟩, ⟨89, [⟨0,48⟩, ⟨48,503⟩]⟩,
    ⟨96, [⟨0,96⟩, ⟨96,502⟩]⟩, ⟨102, [⟨0,96⟩, ⟨96,501⟩]⟩,
    ⟨109, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨115, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨121, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨128, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨134, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨140, [⟨0,96⟩, ⟨96,492⟩]⟩,
    ⟨146, [⟨0,96⟩, ⟨96,490⟩]⟩, ⟨152, [⟨0,96⟩, ⟨96,488⟩]⟩,
    ⟨158, [⟨0,192⟩, ⟨192,487⟩]⟩, ⟨163, [⟨0,192⟩, ⟨192,485⟩]⟩,
    ⟨169, [⟨0,192⟩, ⟨192,483⟩]⟩, ⟨175, [⟨0,192⟩, ⟨192,480⟩]⟩,
    ⟨180, [⟨0,192⟩, ⟨192,478⟩]⟩, ⟨185, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨190, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨195, [⟨0,192⟩, ⟨192,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment000_032 : Segment quarter 0 32 64 21388 :=
  Segment.checked 32 64 21388 [
    ⟨200, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨205, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨210, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨214, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,427⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,419⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,408⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,404⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,400⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,396⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,392⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,388⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,384⟩]⟩,
    ⟨273, [⟨0,336⟩, ⟨336,380⟩]⟩, ⟨273, [⟨0,336⟩, ⟨336,375⟩]⟩,
    ⟨274, [⟨0,336⟩, ⟨336,371⟩]⟩, ⟨274, [⟨0,360⟩, ⟨360,366⟩]⟩,
    ⟨273, [⟨0,361⟩, ⟨361,362⟩]⟩,
    ⟨273, [⟨0,357⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment000_064 : Segment quarter 0 64 96 15379 :=
  Segment.checked 64 96 15379 [
    ⟨272, [⟨0,353⟩]⟩, ⟨271, [⟨0,348⟩]⟩,
    ⟨269, [⟨0,343⟩]⟩, ⟨268, [⟨0,338⟩]⟩,
    ⟨266, [⟨0,333⟩]⟩, ⟨264, [⟨0,328⟩]⟩,
    ⟨262, [⟨0,323⟩]⟩, ⟨260, [⟨0,317⟩]⟩,
    ⟨257, [⟨0,312⟩]⟩, ⟨254, [⟨0,306⟩]⟩,
    ⟨251, [⟨0,301⟩]⟩, ⟨248, [⟨0,295⟩]⟩,
    ⟨244, [⟨0,289⟩]⟩, ⟨241, [⟨0,283⟩]⟩,
    ⟨237, [⟨0,277⟩]⟩, ⟨233, [⟨0,271⟩]⟩,
    ⟨228, [⟨0,265⟩]⟩, ⟨224, [⟨0,258⟩]⟩,
    ⟨219, [⟨0,252⟩]⟩, ⟨214, [⟨0,245⟩]⟩,
    ⟨208, [⟨0,238⟩]⟩, ⟨202, [⟨0,231⟩]⟩,
    ⟨196, [⟨0,224⟩]⟩, ⟨190, [⟨0,216⟩]⟩,
    ⟨183, [⟨0,208⟩]⟩, ⟨176, [⟨0,200⟩]⟩,
    ⟨169, [⟨0,191⟩]⟩, ⟨161, [⟨0,182⟩]⟩,
    ⟨153, [⟨0,173⟩]⟩, ⟨144, [⟨0,163⟩]⟩,
    ⟨135, [⟨0,152⟩]⟩,
    ⟨124, [⟨0,141⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment000_096 : Segment quarter 0 96 128 902 :=
  Segment.checked 96 128 902 [
    ⟨113, [⟨0,129⟩]⟩, ⟨101, [⟨0,115⟩]⟩,
    ⟨87, [⟨0,99⟩]⟩, ⟨71, [⟨0,81⟩]⟩,
    ⟨50, [⟨0,56⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment000_128 : Segment quarter 0 128 160 5846 :=
  Segment.checked 128 160 5846 [
    ⟨0, []⟩, ⟨0, [⟨183,233⟩]⟩,
    ⟨0, [⟨170,242⟩]⟩, ⟨0, [⟨159,249⟩]⟩,
    ⟨0, [⟨150,255⟩]⟩, ⟨0, [⟨142,259⟩]⟩,
    ⟨0, [⟨135,263⟩]⟩, ⟨0, [⟨128,267⟩]⟩,
    ⟨0, [⟨122,270⟩]⟩, ⟨0, [⟨116,272⟩]⟩,
    ⟨0, [⟨110,275⟩]⟩, ⟨0, [⟨104,277⟩]⟩,
    ⟨0, [⟨99,278⟩]⟩, ⟨0, [⟨93,280⟩]⟩,
    ⟨0, [⟨88,281⟩]⟩, ⟨0, [⟨83,282⟩]⟩,
    ⟨0, [⟨79,283⟩]⟩, ⟨0, [⟨74,284⟩]⟩,
    ⟨0, [⟨70,284⟩]⟩, ⟨0, [⟨65,285⟩]⟩,
    ⟨0, [⟨61,285⟩]⟩, ⟨0, [⟨57,285⟩]⟩,
    ⟨0, [⟨53,285⟩]⟩, ⟨0, [⟨49,285⟩]⟩,
    ⟨0, [⟨46,284⟩]⟩, ⟨0, [⟨42,284⟩]⟩,
    ⟨0, [⟨39,283⟩]⟩, ⟨0, [⟨35,282⟩]⟩,
    ⟨0, [⟨32,281⟩]⟩, ⟨0, [⟨29,280⟩]⟩,
    ⟨0, [⟨26,279⟩]⟩,
    ⟨0, [⟨24,277⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment000_160 : Segment quarter 0 160 192 9129 :=
  Segment.checked 160 192 9129 [
    ⟨0, [⟨21,276⟩]⟩, ⟨0, [⟨19,274⟩]⟩,
    ⟨0, [⟨16,273⟩]⟩, ⟨0, [⟨14,271⟩]⟩,
    ⟨0, [⟨13,269⟩]⟩, ⟨0, [⟨11,267⟩]⟩,
    ⟨0, [⟨10,264⟩]⟩, ⟨0, [⟨10,262⟩]⟩,
    ⟨0, [⟨9,260⟩]⟩, ⟨0, [⟨9,257⟩]⟩,
    ⟨0, [⟨9,254⟩]⟩, ⟨20, [⟨9,251⟩]⟩,
    ⟨42, [⟨9,248⟩]⟩, ⟨55, [⟨9,245⟩]⟩,
    ⟨65, [⟨8,242⟩]⟩, ⟨74, [⟨8,239⟩]⟩,
    ⟨81, [⟨6,235⟩]⟩, ⟨87, [⟨4,231⟩]⟩,
    ⟨92, [⟨0,227⟩]⟩, ⟨97, [⟨0,223⟩]⟩,
    ⟨101, [⟨0,219⟩]⟩, ⟨104, [⟨0,215⟩]⟩,
    ⟨107, [⟨0,211⟩]⟩, ⟨110, [⟨0,206⟩]⟩,
    ⟨112, [⟨0,201⟩]⟩, ⟨113, [⟨0,196⟩]⟩,
    ⟨115, [⟨0,191⟩]⟩, ⟨115, [⟨0,186⟩]⟩,
    ⟨115, [⟨0,180⟩]⟩, ⟨115, [⟨0,174⟩]⟩,
    ⟨114, [⟨0,168⟩]⟩,
    ⟨112, [⟨0,162⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment000_192 : Segment quarter 0 192 224 2207 :=
  Segment.checked 192 224 2207 [
    ⟨110, [⟨0,155⟩]⟩, ⟨108, [⟨0,148⟩]⟩,
    ⟨104, [⟨0,141⟩]⟩, ⟨101, [⟨0,133⟩]⟩,
    ⟨96, [⟨0,124⟩]⟩, ⟨91, [⟨0,115⟩]⟩,
    ⟨85, [⟨0,106⟩]⟩, ⟨78, [⟨0,95⟩]⟩,
    ⟨69, [⟨0,83⟩]⟩, ⟨59, [⟨0,68⟩]⟩,
    ⟨45, [⟨0,50⟩]⟩, ⟨24, [⟨0,19⟩]⟩,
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
theorem segment000_224 : Segment quarter 0 224 256 0 :=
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
theorem segment000_256 : Segment quarter 0 256 288 0 :=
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
theorem segment000_288 : Segment quarter 0 288 320 2298 :=
  Segment.checked 288 320 2298 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨34, [⟨0,35⟩]⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨63, [⟨0,74⟩]⟩, ⟨73, [⟨0,87⟩]⟩,
    ⟨80, [⟨0,99⟩]⟩, ⟨87, [⟨0,109⟩]⟩,
    ⟨93, [⟨0,119⟩]⟩, ⟨98, [⟨0,127⟩]⟩,
    ⟨102, [⟨0,135⟩]⟩, ⟨105, [⟨0,143⟩]⟩,
    ⟨108, [⟨0,150⟩]⟩,
    ⟨111, [⟨0,157⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment000_320 : Segment quarter 0 320 352 9043 :=
  Segment.checked 320 352 9043 [
    ⟨112, [⟨0,164⟩]⟩, ⟨114, [⟨0,170⟩]⟩,
    ⟨114, [⟨0,176⟩]⟩, ⟨115, [⟨0,182⟩]⟩,
    ⟨114, [⟨0,187⟩]⟩, ⟨113, [⟨0,192⟩]⟩,
    ⟨112, [⟨0,197⟩]⟩, ⟨110, [⟨0,202⟩]⟩,
    ⟨108, [⟨0,207⟩]⟩, ⟨105, [⟨0,212⟩]⟩,
    ⟨102, [⟨0,216⟩]⟩, ⟨98, [⟨0,220⟩]⟩,
    ⟨93, [⟨0,224⟩]⟩, ⟨88, [⟨0,228⟩]⟩,
    ⟨82, [⟨6,232⟩]⟩, ⟨76, [⟨7,235⟩]⟩,
    ⟨68, [⟨8,239⟩]⟩, ⟨58, [⟨9,242⟩]⟩,
    ⟨46, [⟨9,246⟩]⟩, ⟨29, [⟨9,249⟩]⟩,
    ⟨0, [⟨9,252⟩]⟩, ⟨0, [⟨9,254⟩]⟩,
    ⟨0, [⟨9,257⟩]⟩, ⟨0, [⟨9,260⟩]⟩,
    ⟨0, [⟨10,262⟩]⟩, ⟨0, [⟨11,264⟩]⟩,
    ⟨0, [⟨12,266⟩]⟩, ⟨0, [⟨14,268⟩]⟩,
    ⟨0, [⟨16,270⟩]⟩, ⟨0, [⟨18,272⟩]⟩,
    ⟨0, [⟨20,274⟩]⟩,
    ⟨0, [⟨23,275⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment000_352 : Segment quarter 0 352 384 5576 :=
  Segment.checked 352 384 5576 [
    ⟨0, [⟨25,276⟩]⟩, ⟨0, [⟨28,278⟩]⟩,
    ⟨0, [⟨31,279⟩]⟩, ⟨0, [⟨34,280⟩]⟩,
    ⟨0, [⟨38,281⟩]⟩, ⟨0, [⟨41,282⟩]⟩,
    ⟨0, [⟨45,282⟩]⟩, ⟨0, [⟨48,283⟩]⟩,
    ⟨0, [⟨52,283⟩]⟩, ⟨0, [⟨56,283⟩]⟩,
    ⟨0, [⟨60,283⟩]⟩, ⟨0, [⟨64,283⟩]⟩,
    ⟨0, [⟨68,283⟩]⟩, ⟨0, [⟨73,282⟩]⟩,
    ⟨0, [⟨78,281⟩]⟩, ⟨0, [⟨82,281⟩]⟩,
    ⟨0, [⟨87,279⟩]⟩, ⟨0, [⟨92,278⟩]⟩,
    ⟨0, [⟨97,277⟩]⟩, ⟨0, [⟨103,275⟩]⟩,
    ⟨0, [⟨109,273⟩]⟩, ⟨0, [⟨114,271⟩]⟩,
    ⟨0, [⟨121,268⟩]⟩, ⟨0, [⟨127,265⟩]⟩,
    ⟨0, [⟨134,262⟩]⟩, ⟨0, [⟨141,258⟩]⟩,
    ⟨0, [⟨149,254⟩]⟩, ⟨0, [⟨158,248⟩]⟩,
    ⟨0, [⟨168,241⟩]⟩, ⟨0, [⟨181,231⟩]⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment000_384 : Segment quarter 0 384 416 1036 :=
  Segment.checked 384 416 1036 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,34⟩]⟩, ⟨59, [⟨0,67⟩]⟩,
    ⟨78, [⟨0,89⟩]⟩, ⟨93, [⟨0,106⟩]⟩,
    ⟨106, [⟨0,121⟩]⟩,
    ⟨118, [⟨0,134⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment000_416 : Segment quarter 0 416 448 15531 :=
  Segment.checked 416 448 15531 [
    ⟨129, [⟨0,146⟩]⟩, ⟨138, [⟨0,157⟩]⟩,
    ⟨148, [⟨0,167⟩]⟩, ⟨156, [⟨0,177⟩]⟩,
    ⟨164, [⟨0,186⟩]⟩, ⟨172, [⟨0,195⟩]⟩,
    ⟨179, [⟨0,203⟩]⟩, ⟨186, [⟨0,211⟩]⟩,
    ⟨193, [⟨0,219⟩]⟩, ⟨199, [⟨0,227⟩]⟩,
    ⟨205, [⟨0,234⟩]⟩, ⟨210, [⟨0,241⟩]⟩,
    ⟨216, [⟨0,248⟩]⟩, ⟨221, [⟨0,255⟩]⟩,
    ⟨225, [⟨0,261⟩]⟩, ⟨230, [⟨0,268⟩]⟩,
    ⟨234, [⟨0,274⟩]⟩, ⟨238, [⟨0,280⟩]⟩,
    ⟨242, [⟨0,286⟩]⟩, ⟨246, [⟨0,292⟩]⟩,
    ⟨249, [⟨0,298⟩]⟩, ⟨252, [⟨0,303⟩]⟩,
    ⟨255, [⟨0,309⟩]⟩, ⟨258, [⟨0,314⟩]⟩,
    ⟨260, [⟨0,320⟩]⟩, ⟨263, [⟨0,325⟩]⟩,
    ⟨265, [⟨0,330⟩]⟩, ⟨266, [⟨0,335⟩]⟩,
    ⟨268, [⟨0,340⟩]⟩, ⟨270, [⟨0,345⟩]⟩,
    ⟨271, [⟨0,350⟩]⟩,
    ⟨272, [⟨0,355⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment000_448 : Segment quarter 0 448 480 21398 :=
  Segment.checked 448 480 21398 [
    ⟨273, [⟨0,359⟩]⟩, ⟨273, [⟨0,360⟩, ⟨360,364⟩]⟩,
    ⟨273, [⟨0,360⟩, ⟨360,369⟩]⟩, ⟨273, [⟨0,360⟩, ⟨360,373⟩]⟩,
    ⟨273, [⟨0,336⟩, ⟨336,377⟩]⟩, ⟨272, [⟨0,336⟩, ⟨336,382⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,386⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,390⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,394⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,398⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,402⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,406⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,410⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,418⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨212, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨207, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨202, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨198, [⟨0,192⟩, ⟨192,470⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment000_480 : Segment quarter 0 480 512 18622 :=
  Segment.checked 480 512 18622 [
    ⟨193, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨188, [⟨0,192⟩, ⟨192,475⟩]⟩,
    ⟨182, [⟨0,192⟩, ⟨192,477⟩]⟩, ⟨177, [⟨0,192⟩, ⟨192,479⟩]⟩,
    ⟨172, [⟨0,192⟩, ⟨192,481⟩]⟩, ⟨166, [⟨0,192⟩, ⟨192,484⟩]⟩,
    ⟨160, [⟨0,192⟩, ⟨192,486⟩]⟩, ⟨155, [⟨0,96⟩, ⟨96,488⟩]⟩,
    ⟨149, [⟨0,96⟩, ⟨96,489⟩]⟩, ⟨143, [⟨0,96⟩, ⟨96,491⟩]⟩,
    ⟨137, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨131, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨124, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨118, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨112, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨105, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨99, [⟨0,96⟩, ⟨96,502⟩]⟩, ⟨92, [⟨0,96⟩, ⟨96,503⟩]⟩,
    ⟨85, [⟨0,48⟩, ⟨48,504⟩]⟩, ⟨79, [⟨0,48⟩, ⟨48,505⟩]⟩,
    ⟨72, [⟨0,48⟩, ⟨48,506⟩]⟩, ⟨65, [⟨0,13⟩, ⟨39,507⟩]⟩,
    ⟨58, [⟨44,508⟩]⟩, ⟨51, [⟨46,508⟩]⟩,
    ⟨44, [⟨46,509⟩]⟩, ⟨37, [⟨46,510⟩]⟩,
    ⟨30, [⟨46,510⟩]⟩, ⟨23, [⟨46,510⟩]⟩,
    ⟨16, [⟨45,511⟩]⟩, ⟨8, [⟨45,511⟩]⟩,
    ⟨0, [⟨44,511⟩]⟩,
    ⟨0, [⟨44,511⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row000 : Segment quarter 0 0 512 147080 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment000_000 segment000_032) (Segment.join segment000_064 segment000_096)) (Segment.join (Segment.join segment000_128 segment000_160) (Segment.join segment000_192 segment000_224))) (Segment.join (Segment.join (Segment.join segment000_256 segment000_288) (Segment.join segment000_320 segment000_352)) (Segment.join (Segment.join segment000_384 segment000_416) (Segment.join segment000_448 segment000_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment001_000 : Segment quarter 1 0 32 18830 :=
  Segment.checked 0 32 18830 [
    ⟨0, [⟨45,511⟩]⟩, ⟨8, [⟨45,511⟩]⟩,
    ⟨16, [⟨46,511⟩]⟩, ⟨24, [⟨47,510⟩]⟩,
    ⟨31, [⟨48,510⟩]⟩, ⟨38, [⟨48,510⟩]⟩,
    ⟨45, [⟨48,509⟩]⟩, ⟨52, [⟨47,508⟩]⟩,
    ⟨59, [⟨46,508⟩]⟩, ⟨66, [⟨0,18⟩, ⟨41,507⟩]⟩,
    ⟨72, [⟨0,48⟩, ⟨48,506⟩]⟩, ⟨79, [⟨0,48⟩, ⟨48,505⟩]⟩,
    ⟨86, [⟨0,48⟩, ⟨48,504⟩]⟩, ⟨93, [⟨0,96⟩, ⟨96,503⟩]⟩,
    ⟨99, [⟨0,96⟩, ⟨96,502⟩]⟩, ⟨106, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨112, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨119, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨125, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨131, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨137, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨143, [⟨0,96⟩, ⟨96,491⟩]⟩,
    ⟨149, [⟨0,96⟩, ⟨96,489⟩]⟩, ⟨155, [⟨0,96⟩, ⟨96,488⟩]⟩,
    ⟨161, [⟨0,192⟩, ⟨192,486⟩]⟩, ⟨167, [⟨0,192⟩, ⟨192,484⟩]⟩,
    ⟨172, [⟨0,192⟩, ⟨192,481⟩]⟩, ⟨178, [⟨0,192⟩, ⟨192,479⟩]⟩,
    ⟨183, [⟨0,192⟩, ⟨192,477⟩]⟩, ⟨188, [⟨0,192⟩, ⟨192,475⟩]⟩,
    ⟨193, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨198, [⟨0,192⟩, ⟨192,470⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment001_032 : Segment quarter 1 32 64 21380 :=
  Segment.checked 32 64 21380 [
    ⟨203, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨208, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨212, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨217, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,418⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,410⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,406⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,403⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,395⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,390⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,386⟩]⟩, ⟨273, [⟨0,336⟩, ⟨336,382⟩]⟩,
    ⟨274, [⟨0,336⟩, ⟨336,378⟩]⟩, ⟨274, [⟨0,336⟩, ⟨336,373⟩]⟩,
    ⟨274, [⟨0,336⟩, ⟨336,369⟩]⟩, ⟨274, [⟨0,336⟩, ⟨336,364⟩]⟩,
    ⟨273, [⟨0,360⟩]⟩,
    ⟨272, [⟨0,355⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment001_064 : Segment quarter 1 64 96 15223 :=
  Segment.checked 64 96 15223 [
    ⟨271, [⟨0,350⟩]⟩, ⟨270, [⟨0,345⟩]⟩,
    ⟨269, [⟨0,341⟩]⟩, ⟨267, [⟨0,336⟩]⟩,
    ⟨265, [⟨0,331⟩]⟩, ⟨263, [⟨0,325⟩]⟩,
    ⟨261, [⟨0,320⟩]⟩, ⟨259, [⟨0,315⟩]⟩,
    ⟨256, [⟨0,309⟩]⟩, ⟨253, [⟨0,304⟩]⟩,
    ⟨250, [⟨0,298⟩]⟩, ⟨247, [⟨0,293⟩]⟩,
    ⟨243, [⟨0,287⟩]⟩, ⟨239, [⟨0,281⟩]⟩,
    ⟨235, [⟨0,275⟩]⟩, ⟨231, [⟨0,268⟩]⟩,
    ⟨226, [⟨0,262⟩]⟩, ⟨222, [⟨0,256⟩]⟩,
    ⟨217, [⟨0,249⟩]⟩, ⟨211, [⟨0,242⟩]⟩,
    ⟨206, [⟨0,235⟩]⟩, ⟨200, [⟨0,228⟩]⟩,
    ⟨194, [⟨0,220⟩]⟩, ⟨187, [⟨0,213⟩]⟩,
    ⟨181, [⟨0,205⟩]⟩, ⟨173, [⟨0,196⟩]⟩,
    ⟨166, [⟨0,188⟩]⟩, ⟨158, [⟨0,179⟩]⟩,
    ⟨149, [⟨0,169⟩]⟩, ⟨140, [⟨0,159⟩]⟩,
    ⟨131, [⟨0,148⟩]⟩,
    ⟨120, [⟨0,136⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment001_096 : Segment quarter 1 96 128 825 :=
  Segment.checked 96 128 825 [
    ⟨109, [⟨0,123⟩]⟩, ⟨96, [⟨0,109⟩]⟩,
    ⟨81, [⟨0,92⟩]⟩, ⟨63, [⟨0,72⟩]⟩,
    ⟨38, [⟨0,42⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment001_128 : Segment quarter 1 128 160 6120 :=
  Segment.checked 128 160 6120 [
    ⟨0, [⟨184,234⟩]⟩, ⟨0, [⟨171,244⟩]⟩,
    ⟨0, [⟨161,251⟩]⟩, ⟨0, [⟨152,256⟩]⟩,
    ⟨0, [⟨144,261⟩]⟩, ⟨0, [⟨136,265⟩]⟩,
    ⟨0, [⟨130,268⟩]⟩, ⟨0, [⟨123,271⟩]⟩,
    ⟨0, [⟨117,274⟩]⟩, ⟨0, [⟨111,276⟩]⟩,
    ⟨0, [⟨105,278⟩]⟩, ⟨0, [⟨100,280⟩]⟩,
    ⟨0, [⟨95,281⟩]⟩, ⟨0, [⟨90,283⟩]⟩,
    ⟨0, [⟨85,284⟩]⟩, ⟨0, [⟨80,285⟩]⟩,
    ⟨0, [⟨75,286⟩]⟩, ⟨0, [⟨71,286⟩]⟩,
    ⟨0, [⟨67,287⟩]⟩, ⟨0, [⟨62,287⟩]⟩,
    ⟨0, [⟨58,287⟩]⟩, ⟨0, [⟨54,287⟩]⟩,
    ⟨0, [⟨50,287⟩]⟩, ⟨0, [⟨47,286⟩]⟩,
    ⟨0, [⟨43,286⟩]⟩, ⟨0, [⟨40,285⟩]⟩,
    ⟨0, [⟨36,284⟩]⟩, ⟨0, [⟨33,283⟩]⟩,
    ⟨0, [⟨30,282⟩]⟩, ⟨0, [⟨27,281⟩]⟩,
    ⟨0, [⟨24,280⟩]⟩,
    ⟨0, [⟨22,278⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment001_160 : Segment quarter 1 160 192 9201 :=
  Segment.checked 160 192 9201 [
    ⟨0, [⟨19,277⟩]⟩, ⟨0, [⟨17,275⟩]⟩,
    ⟨0, [⟨15,273⟩]⟩, ⟨0, [⟨13,271⟩]⟩,
    ⟨0, [⟨12,269⟩]⟩, ⟨0, [⟨11,267⟩]⟩,
    ⟨0, [⟨10,265⟩]⟩, ⟨0, [⟨9,262⟩]⟩,
    ⟨0, [⟨9,260⟩]⟩, ⟨0, [⟨9,257⟩]⟩,
    ⟨0, [⟨9,254⟩]⟩, ⟨36, [⟨9,251⟩]⟩,
    ⟨51, [⟨9,248⟩]⟩, ⟨62, [⟨9,245⟩]⟩,
    ⟨71, [⟨8,242⟩]⟩, ⟨79, [⟨7,238⟩]⟩,
    ⟨85, [⟨5,234⟩]⟩, ⟨91, [⟨0,231⟩]⟩,
    ⟨96, [⟨0,227⟩]⟩, ⟨100, [⟨0,223⟩]⟩,
    ⟨104, [⟨0,218⟩]⟩, ⟨107, [⟨0,214⟩]⟩,
    ⟨110, [⟨0,209⟩]⟩, ⟨112, [⟨0,205⟩]⟩,
    ⟨114, [⟨0,200⟩]⟩, ⟨115, [⟨0,195⟩]⟩,
    ⟨116, [⟨0,189⟩]⟩, ⟨116, [⟨0,184⟩]⟩,
    ⟨116, [⟨0,178⟩]⟩, ⟨115, [⟨0,172⟩]⟩,
    ⟨114, [⟨0,166⟩]⟩,
    ⟨112, [⟨0,160⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment001_192 : Segment quarter 1 192 224 2093 :=
  Segment.checked 192 224 2093 [
    ⟨110, [⟨0,153⟩]⟩, ⟨107, [⟨0,146⟩]⟩,
    ⟨103, [⟨0,138⟩]⟩, ⟨99, [⟨0,130⟩]⟩,
    ⟨95, [⟨0,121⟩]⟩, ⟨89, [⟨0,112⟩]⟩,
    ⟨83, [⟨0,102⟩]⟩, ⟨75, [⟨0,91⟩]⟩,
    ⟨66, [⟨0,78⟩]⟩, ⟨54, [⟨0,62⟩]⟩,
    ⟨38, [⟨0,41⟩]⟩, ⟨0, []⟩,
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
theorem segment001_224 : Segment quarter 1 224 256 0 :=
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
theorem segment001_256 : Segment quarter 1 256 288 0 :=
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
theorem segment001_288 : Segment quarter 1 288 320 2396 :=
  Segment.checked 288 320 2396 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨16, []⟩,
    ⟨42, [⟨0,45⟩]⟩, ⟨56, [⟨0,65⟩]⟩,
    ⟨67, [⟨0,79⟩]⟩, ⟨76, [⟨0,92⟩]⟩,
    ⟨83, [⟨0,103⟩]⟩, ⟨89, [⟨0,113⟩]⟩,
    ⟨94, [⟨0,122⟩]⟩, ⟨99, [⟨0,130⟩]⟩,
    ⟨103, [⟨0,138⟩]⟩, ⟨106, [⟨0,146⟩]⟩,
    ⟨109, [⟨0,153⟩]⟩,
    ⟨111, [⟨0,159⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment001_320 : Segment quarter 1 320 352 8953 :=
  Segment.checked 320 352 8953 [
    ⟨112, [⟨0,166⟩]⟩, ⟨113, [⟨0,172⟩]⟩,
    ⟨114, [⟨0,178⟩]⟩, ⟨114, [⟨0,183⟩]⟩,
    ⟨113, [⟨0,189⟩]⟩, ⟨112, [⟨0,194⟩]⟩,
    ⟨110, [⟨0,199⟩]⟩, ⟨108, [⟨0,203⟩]⟩,
    ⟨105, [⟨0,208⟩]⟩, ⟨102, [⟨0,213⟩]⟩,
    ⟨99, [⟨0,217⟩]⟩, ⟨95, [⟨0,221⟩]⟩,
    ⟨90, [⟨0,225⟩]⟩, ⟨84, [⟨5,229⟩]⟩,
    ⟨78, [⟨7,232⟩]⟩, ⟨70, [⟨8,236⟩]⟩,
    ⟨62, [⟨9,239⟩]⟩, ⟨51, [⟨9,243⟩]⟩,
    ⟨36, [⟨9,246⟩]⟩, ⟨0, [⟨9,249⟩]⟩,
    ⟨0, [⟨9,252⟩]⟩, ⟨0, [⟨9,254⟩]⟩,
    ⟨0, [⟨9,257⟩]⟩, ⟨0, [⟨10,259⟩]⟩,
    ⟨0, [⟨11,262⟩]⟩, ⟨0, [⟨12,264⟩]⟩,
    ⟨0, [⟨13,266⟩]⟩, ⟨0, [⟨15,268⟩]⟩,
    ⟨0, [⟨17,270⟩]⟩, ⟨0, [⟨19,271⟩]⟩,
    ⟨0, [⟨22,273⟩]⟩,
    ⟨0, [⟨25,274⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment001_352 : Segment quarter 1 352 384 5308 :=
  Segment.checked 352 384 5308 [
    ⟨0, [⟨27,276⟩]⟩, ⟨0, [⟨30,277⟩]⟩,
    ⟨0, [⟨33,278⟩]⟩, ⟨0, [⟨37,279⟩]⟩,
    ⟨0, [⟨40,279⟩]⟩, ⟨0, [⟨44,280⟩]⟩,
    ⟨0, [⟨47,281⟩]⟩, ⟨0, [⟨51,281⟩]⟩,
    ⟨0, [⟨55,281⟩]⟩, ⟨0, [⟨59,281⟩]⟩,
    ⟨0, [⟨63,281⟩]⟩, ⟨0, [⟨67,281⟩]⟩,
    ⟨0, [⟨72,280⟩]⟩, ⟨0, [⟨76,280⟩]⟩,
    ⟨0, [⟨81,279⟩]⟩, ⟨0, [⟨86,278⟩]⟩,
    ⟨0, [⟨91,277⟩]⟩, ⟨0, [⟨96,275⟩]⟩,
    ⟨0, [⟨102,273⟩]⟩, ⟨0, [⟨107,271⟩]⟩,
    ⟨0, [⟨113,269⟩]⟩, ⟨0, [⟨119,267⟩]⟩,
    ⟨0, [⟨126,264⟩]⟩, ⟨0, [⟨133,261⟩]⟩,
    ⟨0, [⟨140,257⟩]⟩, ⟨0, [⟨148,252⟩]⟩,
    ⟨0, [⟨157,247⟩]⟩, ⟨0, [⟨167,240⟩]⟩,
    ⟨0, [⟨180,230⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment001_384 : Segment quarter 1 384 416 1126 :=
  Segment.checked 384 416 1126 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨44, [⟨0,50⟩]⟩, ⟨67, [⟨0,76⟩]⟩,
    ⟨84, [⟨0,96⟩]⟩, ⟨99, [⟨0,112⟩]⟩,
    ⟨111, [⟨0,126⟩]⟩,
    ⟨122, [⟨0,139⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment001_416 : Segment quarter 1 416 448 15682 :=
  Segment.checked 416 448 15682 [
    ⟨133, [⟨0,150⟩]⟩, ⟨142, [⟨0,161⟩]⟩,
    ⟨151, [⟨0,171⟩]⟩, ⟨160, [⟨0,181⟩]⟩,
    ⟨167, [⟨0,190⟩]⟩, ⟨175, [⟨0,199⟩]⟩,
    ⟨182, [⟨0,207⟩]⟩, ⟨189, [⟨0,215⟩]⟩,
    ⟨195, [⟨0,223⟩]⟩, ⟨201, [⟨0,230⟩]⟩,
    ⟨207, [⟨0,237⟩]⟩, ⟨212, [⟨0,244⟩]⟩,
    ⟨218, [⟨0,251⟩]⟩, ⟨223, [⟨0,258⟩]⟩,
    ⟨227, [⟨0,264⟩]⟩, ⟨232, [⟨0,270⟩]⟩,
    ⟨236, [⟨0,277⟩]⟩, ⟨240, [⟨0,283⟩]⟩,
    ⟨244, [⟨0,289⟩]⟩, ⟨247, [⟨0,295⟩]⟩,
    ⟨250, [⟨0,300⟩]⟩, ⟨253, [⟨0,306⟩]⟩,
    ⟨256, [⟨0,311⟩]⟩, ⟨259, [⟨0,317⟩]⟩,
    ⟨261, [⟨0,322⟩]⟩, ⟨263, [⟨0,327⟩]⟩,
    ⟨265, [⟨0,332⟩]⟩, ⟨267, [⟨0,338⟩]⟩,
    ⟨268, [⟨0,342⟩]⟩, ⟨270, [⟨0,347⟩]⟩,
    ⟨271, [⟨0,352⟩]⟩,
    ⟨272, [⟨0,357⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment001_448 : Segment quarter 1 448 480 21401 :=
  Segment.checked 448 480 21401 [
    ⟨272, [⟨0,362⟩]⟩, ⟨273, [⟨0,360⟩, ⟨360,366⟩]⟩,
    ⟨273, [⟨0,360⟩, ⟨360,371⟩]⟩, ⟨273, [⟨0,360⟩, ⟨360,375⟩]⟩,
    ⟨272, [⟨0,360⟩, ⟨360,380⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,384⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,388⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,392⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,396⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,400⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,404⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,408⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,419⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨214, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨209, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨205, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨200, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨195, [⟨0,192⟩, ⟨192,471⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment001_480 : Segment quarter 1 480 512 18520 :=
  Segment.checked 480 512 18520 [
    ⟨190, [⟨0,192⟩, ⟨192,474⟩]⟩, ⟨185, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨179, [⟨0,192⟩, ⟨192,478⟩]⟩, ⟨174, [⟨0,192⟩, ⟨192,480⟩]⟩,
    ⟨169, [⟨0,192⟩, ⟨192,483⟩]⟩, ⟨163, [⟨0,192⟩, ⟨192,485⟩]⟩,
    ⟨157, [⟨0,192⟩, ⟨192,487⟩]⟩, ⟨151, [⟨0,96⟩, ⟨96,488⟩]⟩,
    ⟨146, [⟨0,96⟩, ⟨96,490⟩]⟩, ⟨140, [⟨0,96⟩, ⟨96,492⟩]⟩,
    ⟨133, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨127, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨121, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨115, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨108, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨102, [⟨0,96⟩, ⟨96,501⟩]⟩,
    ⟨95, [⟨0,96⟩, ⟨96,502⟩]⟩, ⟨88, [⟨0,96⟩, ⟨96,503⟩]⟩,
    ⟨82, [⟨0,48⟩, ⟨48,504⟩]⟩, ⟨75, [⟨0,48⟩, ⟨48,505⟩]⟩,
    ⟨68, [⟨0,24⟩, ⟨24,48⟩, ⟨48,506⟩]⟩, ⟨61, [⟨41,507⟩]⟩,
    ⟨54, [⟨44,508⟩]⟩, ⟨48, [⟨45,509⟩]⟩,
    ⟨41, [⟨46,509⟩]⟩, ⟨33, [⟨46,510⟩]⟩,
    ⟨26, [⟨46,510⟩]⟩, ⟨19, [⟨45,511⟩]⟩,
    ⟨12, [⟨45,511⟩]⟩, ⟨2, [⟨44,511⟩]⟩,
    ⟨0, [⟨44,511⟩]⟩,
    ⟨0, [⟨44,511⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row001 : Segment quarter 1 0 512 147058 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment001_000 segment001_032) (Segment.join segment001_064 segment001_096)) (Segment.join (Segment.join segment001_128 segment001_160) (Segment.join segment001_192 segment001_224))) (Segment.join (Segment.join (Segment.join segment001_256 segment001_288) (Segment.join segment001_320 segment001_352)) (Segment.join (Segment.join segment001_384 segment001_416) (Segment.join segment001_448 segment001_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_000 : Segment quarter 2 0 32 18929 :=
  Segment.checked 0 32 18929 [
    ⟨4, [⟨45,511⟩]⟩, ⟨13, [⟨46,511⟩]⟩,
    ⟨20, [⟨47,511⟩]⟩, ⟨27, [⟨48,510⟩]⟩,
    ⟨34, [⟨48,510⟩]⟩, ⟨41, [⟨49,509⟩]⟩,
    ⟨48, [⟨49,509⟩]⟩, ⟨55, [⟨48,508⟩]⟩,
    ⟨62, [⟨45,507⟩]⟩, ⟨69, [⟨0,36⟩, ⟨36,96⟩, ⟨96,506⟩]⟩,
    ⟨76, [⟨0,48⟩, ⟨48,505⟩]⟩, ⟨83, [⟨0,48⟩, ⟨48,504⟩]⟩,
    ⟨89, [⟨0,48⟩, ⟨48,192⟩, ⟨192,503⟩]⟩, ⟨96, [⟨0,96⟩, ⟨96,502⟩]⟩,
    ⟨103, [⟨0,96⟩, ⟨96,501⟩]⟩, ⟨109, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨116, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨122, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨128, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨134, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨141, [⟨0,96⟩, ⟨96,492⟩]⟩, ⟨147, [⟨0,96⟩, ⟨96,490⟩]⟩,
    ⟨152, [⟨0,96⟩, ⟨96,488⟩]⟩, ⟨158, [⟨0,96⟩, ⟨96,487⟩]⟩,
    ⟨164, [⟨0,192⟩, ⟨192,485⟩]⟩, ⟨170, [⟨0,192⟩, ⟨192,483⟩]⟩,
    ⟨175, [⟨0,192⟩, ⟨192,480⟩]⟩, ⟨180, [⟨0,192⟩, ⟨192,478⟩]⟩,
    ⟨186, [⟨0,192⟩, ⟨192,476⟩]⟩, ⟨191, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨196, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨201, [⟨0,192⟩, ⟨192,469⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_032 : Segment quarter 2 32 64 21366 :=
  Segment.checked 32 64 21366 [
    ⟨206, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨210, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨215, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨219, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,423⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,420⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,408⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,405⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,401⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,397⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,393⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,388⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,384⟩]⟩, ⟨274, [⟨0,336⟩, ⟨336,380⟩]⟩,
    ⟨274, [⟨0,336⟩, ⟨336,376⟩]⟩, ⟨274, [⟨0,336⟩, ⟨336,371⟩]⟩,
    ⟨274, [⟨0,336⟩, ⟨336,367⟩]⟩, ⟨274, [⟨0,336⟩, ⟨336,362⟩]⟩,
    ⟨273, [⟨0,358⟩]⟩,
    ⟨272, [⟨0,353⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_064 : Segment quarter 2 64 96 15063 :=
  Segment.checked 64 96 15063 [
    ⟨271, [⟨0,348⟩]⟩, ⟨270, [⟨0,343⟩]⟩,
    ⟨268, [⟨0,338⟩]⟩, ⟨267, [⟨0,333⟩]⟩,
    ⟨265, [⟨0,328⟩]⟩, ⟨263, [⟨0,323⟩]⟩,
    ⟨260, [⟨0,318⟩]⟩, ⟨258, [⟨0,312⟩]⟩,
    ⟨255, [⟨0,307⟩]⟩, ⟨252, [⟨0,301⟩]⟩,
    ⟨249, [⟨0,296⟩]⟩, ⟨245, [⟨0,290⟩]⟩,
    ⟨242, [⟨0,284⟩]⟩, ⟨238, [⟨0,278⟩]⟩,
    ⟨234, [⟨0,272⟩]⟩, ⟨229, [⟨0,266⟩]⟩,
    ⟨225, [⟨0,259⟩]⟩, ⟨220, [⟨0,253⟩]⟩,
    ⟨215, [⟨0,246⟩]⟩, ⟨209, [⟨0,239⟩]⟩,
    ⟨203, [⟨0,232⟩]⟩, ⟨197, [⟨0,225⟩]⟩,
    ⟨191, [⟨0,217⟩]⟩, ⟨185, [⟨0,209⟩]⟩,
    ⟨178, [⟨0,201⟩]⟩, ⟨170, [⟨0,193⟩]⟩,
    ⟨163, [⟨0,184⟩]⟩, ⟨154, [⟨0,175⟩]⟩,
    ⟨146, [⟨0,165⟩]⟩, ⟨136, [⟨0,154⟩]⟩,
    ⟨126, [⟨0,143⟩]⟩,
    ⟨116, [⟨0,131⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_096 : Segment quarter 2 96 128 782 :=
  Segment.checked 96 128 782 [
    ⟨104, [⟨0,118⟩]⟩, ⟨90, [⟨0,102⟩]⟩,
    ⟨74, [⟨0,84⟩]⟩, ⟨55, [⟨0,62⟩]⟩,
    ⟨21, [⟨0,22⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨0, [⟨185,235⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_128 : Segment quarter 2 128 160 6346 :=
  Segment.checked 128 160 6346 [
    ⟨0, [⟨172,245⟩]⟩, ⟨0, [⟨162,252⟩]⟩,
    ⟨0, [⟨153,258⟩]⟩, ⟨0, [⟨145,262⟩]⟩,
    ⟨0, [⟨138,266⟩]⟩, ⟨0, [⟨131,270⟩]⟩,
    ⟨0, [⟨124,273⟩]⟩, ⟨0, [⟨118,275⟩]⟩,
    ⟨0, [⟨112,278⟩]⟩, ⟨0, [⟨107,280⟩]⟩,
    ⟨0, [⟨101,281⟩]⟩, ⟨0, [⟨96,283⟩]⟩,
    ⟨0, [⟨91,284⟩]⟩, ⟨0, [⟨86,285⟩]⟩,
    ⟨0, [⟨81,286⟩]⟩, ⟨0, [⟨77,287⟩]⟩,
    ⟨0, [⟨72,288⟩]⟩, ⟨0, [⟨68,288⟩]⟩,
    ⟨0, [⟨63,289⟩]⟩, ⟨0, [⟨59,289⟩]⟩,
    ⟨0, [⟨55,289⟩]⟩, ⟨0, [⟨51,289⟩]⟩,
    ⟨0, [⟨48,288⟩]⟩, ⟨0, [⟨44,288⟩]⟩,
    ⟨0, [⟨41,287⟩]⟩, ⟨0, [⟨37,286⟩]⟩,
    ⟨0, [⟨34,285⟩]⟩, ⟨0, [⟨31,284⟩]⟩,
    ⟨0, [⟨28,283⟩]⟩, ⟨0, [⟨25,282⟩]⟩,
    ⟨0, [⟨23,280⟩]⟩,
    ⟨0, [⟨20,279⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_160 : Segment quarter 2 160 192 9287 :=
  Segment.checked 160 192 9287 [
    ⟨0, [⟨18,277⟩]⟩, ⟨0, [⟨16,276⟩]⟩,
    ⟨0, [⟨14,274⟩]⟩, ⟨0, [⟨12,272⟩]⟩,
    ⟨0, [⟨11,270⟩]⟩, ⟨0, [⟨10,267⟩]⟩,
    ⟨0, [⟨9,265⟩]⟩, ⟨0, [⟨9,262⟩]⟩,
    ⟨0, [⟨9,260⟩]⟩, ⟨0, [⟨9,257⟩]⟩,
    ⟨29, [⟨9,254⟩]⟩, ⟨47, [⟨9,251⟩]⟩,
    ⟨59, [⟨9,248⟩]⟩, ⟨68, [⟨8,245⟩]⟩,
    ⟨76, [⟨7,241⟩]⟩, ⟨83, [⟨6,237⟩]⟩,
    ⟨89, [⟨0,234⟩]⟩, ⟨94, [⟨0,230⟩]⟩,
    ⟨99, [⟨0,226⟩]⟩, ⟨103, [⟨0,222⟩]⟩,
    ⟨106, [⟨0,217⟩]⟩, ⟨109, [⟨0,213⟩]⟩,
    ⟨112, [⟨0,208⟩]⟩, ⟨114, [⟨0,204⟩]⟩,
    ⟨115, [⟨0,199⟩]⟩, ⟨116, [⟨0,193⟩]⟩,
    ⟨117, [⟨0,188⟩]⟩, ⟨117, [⟨0,182⟩]⟩,
    ⟨117, [⟨0,177⟩]⟩, ⟨116, [⟨0,170⟩]⟩,
    ⟨114, [⟨0,164⟩]⟩,
    ⟨112, [⟨0,157⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_192 : Segment quarter 2 192 224 2009 :=
  Segment.checked 192 224 2009 [
    ⟨109, [⟨0,150⟩]⟩, ⟨106, [⟨0,143⟩]⟩,
    ⟨102, [⟨0,135⟩]⟩, ⟨98, [⟨0,127⟩]⟩,
    ⟨93, [⟨0,118⟩]⟩, ⟨87, [⟨0,108⟩]⟩,
    ⟨80, [⟨0,98⟩]⟩, ⟨72, [⟨0,86⟩]⟩,
    ⟨62, [⟨0,72⟩]⟩, ⟨49, [⟨0,55⟩]⟩,
    ⟨30, [⟨0,29⟩]⟩, ⟨0, []⟩,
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
theorem segment002_224 : Segment quarter 2 224 256 0 :=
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
theorem segment002_256 : Segment quarter 2 256 288 0 :=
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
theorem segment002_288 : Segment quarter 2 288 320 2506 :=
  Segment.checked 288 320 2506 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨29, [⟨0,28⟩]⟩,
    ⟨48, [⟨0,54⟩]⟩, ⟨61, [⟨0,71⟩]⟩,
    ⟨70, [⟨0,84⟩]⟩, ⟨78, [⟨0,96⟩]⟩,
    ⟨85, [⟨0,107⟩]⟩, ⟨91, [⟨0,116⟩]⟩,
    ⟨96, [⟨0,125⟩]⟩, ⟨100, [⟨0,133⟩]⟩,
    ⟨103, [⟨0,141⟩]⟩, ⟨106, [⟨0,148⟩]⟩,
    ⟨109, [⟨0,155⟩]⟩,
    ⟨111, [⟨0,161⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_320 : Segment quarter 2 320 352 8866 :=
  Segment.checked 320 352 8866 [
    ⟨112, [⟨0,167⟩]⟩, ⟨113, [⟨0,173⟩]⟩,
    ⟨113, [⟨0,179⟩]⟩, ⟨112, [⟨0,185⟩]⟩,
    ⟨111, [⟨0,190⟩]⟩, ⟨110, [⟨0,195⟩]⟩,
    ⟨108, [⟨0,200⟩]⟩, ⟨106, [⟨0,205⟩]⟩,
    ⟨103, [⟨0,209⟩]⟩, ⟨99, [⟨0,213⟩]⟩,
    ⟨96, [⟨0,218⟩]⟩, ⟨91, [⟨0,222⟩]⟩,
    ⟨86, [⟨4,226⟩]⟩, ⟨80, [⟨7,229⟩]⟩,
    ⟨73, [⟨8,233⟩]⟩, ⟨65, [⟨9,236⟩]⟩,
    ⟨54, [⟨9,240⟩]⟩, ⟨41, [⟨9,243⟩]⟩,
    ⟨20, [⟨9,246⟩]⟩, ⟨0, [⟨9,249⟩]⟩,
    ⟨0, [⟨9,252⟩]⟩, ⟨0, [⟨9,254⟩]⟩,
    ⟨0, [⟨10,257⟩]⟩, ⟨0, [⟨10,259⟩]⟩,
    ⟨0, [⟨11,261⟩]⟩, ⟨0, [⟨13,263⟩]⟩,
    ⟨0, [⟨15,265⟩]⟩, ⟨0, [⟨17,267⟩]⟩,
    ⟨0, [⟨19,269⟩]⟩, ⟨0, [⟨21,271⟩]⟩,
    ⟨0, [⟨24,272⟩]⟩,
    ⟨0, [⟨26,273⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_352 : Segment quarter 2 352 384 5043 :=
  Segment.checked 352 384 5043 [
    ⟨0, [⟨29,275⟩]⟩, ⟨0, [⟨32,276⟩]⟩,
    ⟨0, [⟨36,277⟩]⟩, ⟨0, [⟨39,277⟩]⟩,
    ⟨0, [⟨42,278⟩]⟩, ⟨0, [⟨46,279⟩]⟩,
    ⟨0, [⟨50,279⟩]⟩, ⟨0, [⟨54,279⟩]⟩,
    ⟨0, [⟨58,280⟩]⟩, ⟨0, [⟨62,279⟩]⟩,
    ⟨0, [⟨66,279⟩]⟩, ⟨0, [⟨71,279⟩]⟩,
    ⟨0, [⟨75,278⟩]⟩, ⟨0, [⟨80,277⟩]⟩,
    ⟨0, [⟨85,276⟩]⟩, ⟨0, [⟨90,275⟩]⟩,
    ⟨0, [⟨95,273⟩]⟩, ⟨0, [⟨100,272⟩]⟩,
    ⟨0, [⟨106,270⟩]⟩, ⟨0, [⟨112,268⟩]⟩,
    ⟨0, [⟨118,265⟩]⟩, ⟨0, [⟨124,262⟩]⟩,
    ⟨0, [⟨131,259⟩]⟩, ⟨0, [⟨139,255⟩]⟩,
    ⟨0, [⟨147,251⟩]⟩, ⟨0, [⟨155,245⟩]⟩,
    ⟨0, [⟨166,238⟩]⟩, ⟨0, [⟨179,229⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_384 : Segment quarter 2 384 416 1254 :=
  Segment.checked 384 416 1254 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨21, [⟨0,22⟩]⟩,
    ⟨55, [⟨0,62⟩]⟩, ⟨75, [⟨0,85⟩]⟩,
    ⟨90, [⟨0,103⟩]⟩, ⟨104, [⟨0,118⟩]⟩,
    ⟨116, [⟨0,132⟩]⟩,
    ⟨127, [⟨0,144⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_416 : Segment quarter 2 416 448 15830 :=
  Segment.checked 416 448 15830 [
    ⟨137, [⟨0,155⟩]⟩, ⟨146, [⟨0,165⟩]⟩,
    ⟨155, [⟨0,175⟩]⟩, ⟨163, [⟨0,185⟩]⟩,
    ⟨171, [⟨0,194⟩]⟩, ⟨178, [⟨0,202⟩]⟩,
    ⟨185, [⟨0,210⟩]⟩, ⟨191, [⟨0,218⟩]⟩,
    ⟨198, [⟨0,226⟩]⟩, ⟨204, [⟨0,233⟩]⟩,
    ⟨209, [⟨0,240⟩]⟩, ⟨215, [⟨0,247⟩]⟩,
    ⟨220, [⟨0,254⟩]⟩, ⟨224, [⟨0,261⟩]⟩,
    ⟨229, [⟨0,267⟩]⟩, ⟨233, [⟨0,273⟩]⟩,
    ⟨237, [⟨0,279⟩]⟩, ⟨241, [⟨0,285⟩]⟩,
    ⟨245, [⟨0,291⟩]⟩, ⟨248, [⟨0,297⟩]⟩,
    ⟨251, [⟨0,303⟩]⟩, ⟨254, [⟨0,308⟩]⟩,
    ⟨257, [⟨0,314⟩]⟩, ⟨260, [⟨0,319⟩]⟩,
    ⟨262, [⟨0,324⟩]⟩, ⟨264, [⟨0,330⟩]⟩,
    ⟨266, [⟨0,335⟩]⟩, ⟨267, [⟨0,340⟩]⟩,
    ⟨269, [⟨0,345⟩]⟩, ⟨270, [⟨0,350⟩]⟩,
    ⟨271, [⟨0,354⟩]⟩,
    ⟨272, [⟨0,359⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_448 : Segment quarter 2 448 480 21409 :=
  Segment.checked 448 480 21409 [
    ⟨272, [⟨0,364⟩]⟩, ⟨273, [⟨0,360⟩, ⟨360,368⟩]⟩,
    ⟨273, [⟨0,360⟩, ⟨360,373⟩]⟩, ⟨272, [⟨0,360⟩, ⟨360,377⟩]⟩,
    ⟨272, [⟨0,360⟩, ⟨360,382⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,386⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,390⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,394⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,398⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,402⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,406⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,410⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,414⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,417⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,421⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,457⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨211, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨207, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨202, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨197, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨192,472⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment002_480 : Segment quarter 2 480 512 18407 :=
  Segment.checked 480 512 18407 [
    ⟨187, [⟨0,192⟩, ⟨192,475⟩]⟩, ⟨182, [⟨0,192⟩, ⟨192,477⟩]⟩,
    ⟨177, [⟨0,192⟩, ⟨192,479⟩]⟩, ⟨171, [⟨0,192⟩, ⟨192,481⟩]⟩,
    ⟨166, [⟨0,192⟩, ⟨192,484⟩]⟩, ⟨160, [⟨0,192⟩, ⟨192,486⟩]⟩,
    ⟨154, [⟨0,192⟩, ⟨192,487⟩]⟩, ⟨148, [⟨0,96⟩, ⟨96,489⟩]⟩,
    ⟨142, [⟨0,96⟩, ⟨96,491⟩]⟩, ⟨136, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨130, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨124, [⟨0,96⟩, ⟨96,496⟩]⟩,
    ⟨118, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨111, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨105, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨98, [⟨0,96⟩, ⟨96,502⟩]⟩,
    ⟨92, [⟨0,96⟩, ⟨96,503⟩]⟩, ⟨85, [⟨0,48⟩, ⟨48,504⟩]⟩,
    ⟨78, [⟨0,48⟩, ⟨48,505⟩]⟩, ⟨71, [⟨0,48⟩, ⟨48,506⟩]⟩,
    ⟨65, [⟨36,507⟩]⟩, ⟨58, [⟨42,508⟩]⟩,
    ⟨51, [⟨44,508⟩]⟩, ⟨44, [⟨45,509⟩]⟩,
    ⟨37, [⟨45,510⟩]⟩, ⟨30, [⟨45,510⟩]⟩,
    ⟨22, [⟨45,510⟩]⟩, ⟨15, [⟨44,511⟩]⟩,
    ⟨7, [⟨44,511⟩]⟩, ⟨0, [⟨44,511⟩]⟩,
    ⟨0, [⟨44,511⟩]⟩,
    ⟨0, [⟨45,511⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row002 : Segment quarter 2 0 512 147097 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment002_000 segment002_032) (Segment.join segment002_064 segment002_096)) (Segment.join (Segment.join segment002_128 segment002_160) (Segment.join segment002_192 segment002_224))) (Segment.join (Segment.join (Segment.join segment002_256 segment002_288) (Segment.join segment002_320 segment002_352)) (Segment.join (Segment.join segment002_384 segment002_416) (Segment.join segment002_448 segment002_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_000 : Segment quarter 3 0 32 19037 :=
  Segment.checked 0 32 19037 [
    ⟨9, [⟨46,511⟩]⟩, ⟨17, [⟨47,511⟩]⟩,
    ⟨24, [⟨48,510⟩]⟩, ⟨31, [⟨49,510⟩]⟩,
    ⟨38, [⟨49,509⟩]⟩, ⟨45, [⟨49,509⟩]⟩,
    ⟨52, [⟨49,508⟩]⟩, ⟨59, [⟨48,508⟩]⟩,
    ⟨66, [⟨0,22⟩, ⟨44,507⟩]⟩, ⟨73, [⟨0,48⟩, ⟨48,506⟩]⟩,
    ⟨80, [⟨0,48⟩, ⟨48,505⟩]⟩, ⟨86, [⟨0,48⟩, ⟨48,192⟩, ⟨192,504⟩]⟩,
    ⟨93, [⟨0,48⟩, ⟨48,192⟩, ⟨192,503⟩]⟩, ⟨100, [⟨0,96⟩, ⟨96,502⟩]⟩,
    ⟨106, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨113, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨119, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨125, [⟨0,96⟩, ⟨96,496⟩]⟩,
    ⟨132, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨138, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨144, [⟨0,96⟩, ⟨96,491⟩]⟩, ⟨150, [⟨0,96⟩, ⟨96,489⟩]⟩,
    ⟨156, [⟨0,96⟩, ⟨96,487⟩]⟩, ⟨161, [⟨0,96⟩, ⟨96,486⟩]⟩,
    ⟨167, [⟨0,192⟩, ⟨192,484⟩]⟩, ⟨173, [⟨0,192⟩, ⟨192,481⟩]⟩,
    ⟨178, [⟨0,192⟩, ⟨192,479⟩]⟩, ⟨183, [⟨0,192⟩, ⟨192,477⟩]⟩,
    ⟨189, [⟨0,192⟩, ⟨192,475⟩]⟩, ⟨194, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨199, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨203, [⟨0,192⟩, ⟨192,467⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_032 : Segment quarter 3 32 64 21356 :=
  Segment.checked 32 64 21356 [
    ⟨208, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,457⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,421⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,418⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,414⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,410⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,407⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,403⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,399⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,395⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,391⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,386⟩]⟩,
    ⟨274, [⟨0,336⟩, ⟨336,382⟩]⟩, ⟨274, [⟨0,336⟩, ⟨336,378⟩]⟩,
    ⟨275, [⟨0,336⟩, ⟨336,374⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,369⟩]⟩,
    ⟨274, [⟨0,336⟩, ⟨336,365⟩]⟩, ⟨274, [⟨0,336⟩, ⟨336,360⟩]⟩,
    ⟨273, [⟨0,355⟩]⟩,
    ⟨272, [⟨0,351⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_064 : Segment quarter 3 64 96 14900 :=
  Segment.checked 64 96 14900 [
    ⟨271, [⟨0,346⟩]⟩, ⟨270, [⟨0,341⟩]⟩,
    ⟨268, [⟨0,336⟩]⟩, ⟨266, [⟨0,331⟩]⟩,
    ⟨264, [⟨0,326⟩]⟩, ⟨262, [⟨0,321⟩]⟩,
    ⟨259, [⟨0,315⟩]⟩, ⟨257, [⟨0,310⟩]⟩,
    ⟨254, [⟨0,304⟩]⟩, ⟨251, [⟨0,299⟩]⟩,
    ⟨248, [⟨0,293⟩]⟩, ⟨244, [⟨0,287⟩]⟩,
    ⟨240, [⟨0,281⟩]⟩, ⟨236, [⟨0,275⟩]⟩,
    ⟨232, [⟨0,269⟩]⟩, ⟨227, [⟨0,263⟩]⟩,
    ⟨223, [⟨0,256⟩]⟩, ⟨218, [⟨0,250⟩]⟩,
    ⟨212, [⟨0,243⟩]⟩, ⟨207, [⟨0,236⟩]⟩,
    ⟨201, [⟨0,229⟩]⟩, ⟨195, [⟨0,221⟩]⟩,
    ⟨189, [⟨0,214⟩]⟩, ⟨182, [⟨0,206⟩]⟩,
    ⟨175, [⟨0,198⟩]⟩, ⟨167, [⟨0,189⟩]⟩,
    ⟨159, [⟨0,180⟩]⟩, ⟨151, [⟨0,171⟩]⟩,
    ⟨142, [⟨0,161⟩]⟩, ⟨132, [⟨0,150⟩]⟩,
    ⟨122, [⟨0,138⟩]⟩,
    ⟨111, [⟨0,126⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_096 : Segment quarter 3 96 128 750 :=
  Segment.checked 96 128 750 [
    ⟨98, [⟨0,112⟩]⟩, ⟨84, [⟨0,96⟩]⟩,
    ⟨67, [⟨0,76⟩]⟩, ⟨44, [⟨0,50⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨186,236⟩]⟩,
    ⟨0, [⟨173,246⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_128 : Segment quarter 3 128 160 6554 :=
  Segment.checked 128 160 6554 [
    ⟨0, [⟨163,253⟩]⟩, ⟨0, [⟨154,259⟩]⟩,
    ⟨0, [⟨146,264⟩]⟩, ⟨0, [⟨139,268⟩]⟩,
    ⟨0, [⟨132,271⟩]⟩, ⟨0, [⟨126,274⟩]⟩,
    ⟨0, [⟨120,277⟩]⟩, ⟨0, [⟨114,279⟩]⟩,
    ⟨0, [⟨108,281⟩]⟩, ⟨0, [⟨103,283⟩]⟩,
    ⟨0, [⟨97,285⟩]⟩, ⟨0, [⟨92,286⟩]⟩,
    ⟨0, [⟨87,287⟩]⟩, ⟨0, [⟨82,288⟩]⟩,
    ⟨0, [⟨78,289⟩]⟩, ⟨0, [⟨73,290⟩]⟩,
    ⟨0, [⟨69,290⟩]⟩, ⟨0, [⟨65,290⟩]⟩,
    ⟨0, [⟨60,291⟩]⟩, ⟨0, [⟨56,291⟩]⟩,
    ⟨0, [⟨53,290⟩]⟩, ⟨0, [⟨49,290⟩]⟩,
    ⟨0, [⟨45,290⟩]⟩, ⟨0, [⟨42,289⟩]⟩,
    ⟨0, [⟨38,288⟩]⟩, ⟨0, [⟨35,287⟩]⟩,
    ⟨0, [⟨32,286⟩]⟩, ⟨0, [⟨29,285⟩]⟩,
    ⟨0, [⟨26,284⟩]⟩, ⟨0, [⟨23,283⟩]⟩,
    ⟨0, [⟨21,281⟩]⟩,
    ⟨0, [⟨18,280⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_160 : Segment quarter 3 160 192 9370 :=
  Segment.checked 160 192 9370 [
    ⟨0, [⟨16,278⟩]⟩, ⟨0, [⟨14,276⟩]⟩,
    ⟨0, [⟨13,274⟩]⟩, ⟨0, [⟨11,272⟩]⟩,
    ⟨0, [⟨10,270⟩]⟩, ⟨0, [⟨9,268⟩]⟩,
    ⟨0, [⟨9,265⟩]⟩, ⟨0, [⟨9,263⟩]⟩,
    ⟨0, [⟨9,260⟩]⟩, ⟨20, [⟨9,257⟩]⟩,
    ⟨42, [⟨9,254⟩]⟩, ⟨55, [⟨9,251⟩]⟩,
    ⟨66, [⟨8,247⟩]⟩, ⟨74, [⟨8,244⟩]⟩,
    ⟨81, [⟨6,241⟩]⟩, ⟨88, [⟨3,237⟩]⟩,
    ⟨93, [⟨0,233⟩]⟩, ⟨98, [⟨0,229⟩]⟩,
    ⟨102, [⟨0,225⟩]⟩, ⟨106, [⟨0,221⟩]⟩,
    ⟨109, [⟨0,216⟩]⟩, ⟨111, [⟨0,212⟩]⟩,
    ⟨114, [⟨0,207⟩]⟩, ⟨115, [⟨0,202⟩]⟩,
    ⟨117, [⟨0,197⟩]⟩, ⟨118, [⟨0,192⟩]⟩,
    ⟨118, [⟨0,186⟩]⟩, ⟨118, [⟨0,181⟩]⟩,
    ⟨117, [⟨0,175⟩]⟩, ⟨116, [⟨0,168⟩]⟩,
    ⟨114, [⟨0,162⟩]⟩,
    ⟨112, [⟨0,155⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_192 : Segment quarter 3 192 224 1898 :=
  Segment.checked 192 224 1898 [
    ⟨109, [⟨0,148⟩]⟩, ⟨105, [⟨0,140⟩]⟩,
    ⟨101, [⟨0,132⟩]⟩, ⟨96, [⟨0,124⟩]⟩,
    ⟨91, [⟨0,115⟩]⟩, ⟨85, [⟨0,105⟩]⟩,
    ⟨77, [⟨0,94⟩]⟩, ⟨68, [⟨0,81⟩]⟩,
    ⟨57, [⟨0,66⟩]⟩, ⟨42, [⟨0,46⟩]⟩,
    ⟨16, []⟩, ⟨0, []⟩,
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
theorem segment003_224 : Segment quarter 3 224 256 0 :=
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
theorem segment003_256 : Segment quarter 3 256 288 0 :=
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
theorem segment003_288 : Segment quarter 3 288 320 2589 :=
  Segment.checked 288 320 2589 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨38, [⟨0,40⟩]⟩,
    ⟨53, [⟨0,61⟩]⟩, ⟨64, [⟨0,76⟩]⟩,
    ⟨73, [⟨0,89⟩]⟩, ⟨81, [⟨0,100⟩]⟩,
    ⟨87, [⟨0,110⟩]⟩, ⟨92, [⟨0,119⟩]⟩,
    ⟨97, [⟨0,128⟩]⟩, ⟨101, [⟨0,136⟩]⟩,
    ⟨104, [⟨0,143⟩]⟩, ⟨107, [⟨0,150⟩]⟩,
    ⟨109, [⟨0,157⟩]⟩,
    ⟨111, [⟨0,163⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_320 : Segment quarter 3 320 352 8771 :=
  Segment.checked 320 352 8771 [
    ⟨112, [⟨0,169⟩]⟩, ⟨112, [⟨0,175⟩]⟩,
    ⟨112, [⟨0,181⟩]⟩, ⟨111, [⟨0,186⟩]⟩,
    ⟨110, [⟨0,191⟩]⟩, ⟨108, [⟨0,196⟩]⟩,
    ⟨106, [⟨0,201⟩]⟩, ⟨103, [⟨0,206⟩]⟩,
    ⟨100, [⟨0,210⟩]⟩, ⟨97, [⟨0,214⟩]⟩,
    ⟨92, [⟨0,218⟩]⟩, ⟨87, [⟨2,222⟩]⟩,
    ⟨82, [⟨6,226⟩]⟩, ⟨75, [⟨8,230⟩]⟩,
    ⟨67, [⟨9,233⟩]⟩, ⟨58, [⟨9,237⟩]⟩,
    ⟨46, [⟨9,240⟩]⟩, ⟨29, [⟨9,243⟩]⟩,
    ⟨0, [⟨9,246⟩]⟩, ⟨0, [⟨9,249⟩]⟩,
    ⟨0, [⟨9,252⟩]⟩, ⟨0, [⟨9,254⟩]⟩,
    ⟨0, [⟨10,256⟩]⟩, ⟨0, [⟨11,259⟩]⟩,
    ⟨0, [⟨12,261⟩]⟩, ⟨0, [⟨14,263⟩]⟩,
    ⟨0, [⟨16,265⟩]⟩, ⟨0, [⟨18,267⟩]⟩,
    ⟨0, [⟨20,268⟩]⟩, ⟨0, [⟨23,270⟩]⟩,
    ⟨0, [⟨26,271⟩]⟩,
    ⟨0, [⟨29,272⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_352 : Segment quarter 3 352 384 4782 :=
  Segment.checked 352 384 4782 [
    ⟨0, [⟨32,273⟩]⟩, ⟨0, [⟨35,274⟩]⟩,
    ⟨0, [⟨38,275⟩]⟩, ⟨0, [⟨41,276⟩]⟩,
    ⟨0, [⟨45,277⟩]⟩, ⟨0, [⟨49,277⟩]⟩,
    ⟨0, [⟨53,277⟩]⟩, ⟨0, [⟨57,278⟩]⟩,
    ⟨0, [⟨61,278⟩]⟩, ⟨0, [⟨65,277⟩]⟩,
    ⟨0, [⟨69,277⟩]⟩, ⟨0, [⟨74,276⟩]⟩,
    ⟨0, [⟨79,275⟩]⟩, ⟨0, [⟨83,274⟩]⟩,
    ⟨0, [⟨88,273⟩]⟩, ⟨0, [⟨94,272⟩]⟩,
    ⟨0, [⟨99,270⟩]⟩, ⟨0, [⟨105,268⟩]⟩,
    ⟨0, [⟨111,266⟩]⟩, ⟨0, [⟨117,264⟩]⟩,
    ⟨0, [⟨123,261⟩]⟩, ⟨0, [⟨130,258⟩]⟩,
    ⟨0, [⟨137,254⟩]⟩, ⟨0, [⟨145,249⟩]⟩,
    ⟨0, [⟨154,244⟩]⟩, ⟨0, [⟨164,237⟩]⟩,
    ⟨0, [⟨177,227⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_384 : Segment quarter 3 384 416 1364 :=
  Segment.checked 384 416 1364 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨38, [⟨0,43⟩]⟩,
    ⟨63, [⟨0,72⟩]⟩, ⟨81, [⟨0,93⟩]⟩,
    ⟨96, [⟨0,109⟩]⟩, ⟨109, [⟨0,124⟩]⟩,
    ⟨120, [⟨0,137⟩]⟩,
    ⟨131, [⟨0,148⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_416 : Segment quarter 3 416 448 15974 :=
  Segment.checked 416 448 15974 [
    ⟨141, [⟨0,159⟩]⟩, ⟨150, [⟨0,170⟩]⟩,
    ⟨158, [⟨0,179⟩]⟩, ⟨166, [⟨0,188⟩]⟩,
    ⟨174, [⟨0,197⟩]⟩, ⟨181, [⟨0,206⟩]⟩,
    ⟨187, [⟨0,214⟩]⟩, ⟨194, [⟨0,221⟩]⟩,
    ⟨200, [⟨0,229⟩]⟩, ⟨206, [⟨0,236⟩]⟩,
    ⟨211, [⟨0,243⟩]⟩, ⟨217, [⟨0,250⟩]⟩,
    ⟨222, [⟨0,257⟩]⟩, ⟨226, [⟨0,263⟩]⟩,
    ⟨231, [⟨0,270⟩]⟩, ⟨235, [⟨0,276⟩]⟩,
    ⟨239, [⟨0,282⟩]⟩, ⟨243, [⟨0,288⟩]⟩,
    ⟨246, [⟨0,294⟩]⟩, ⟨249, [⟨0,300⟩]⟩,
    ⟨252, [⟨0,305⟩]⟩, ⟨255, [⟨0,311⟩]⟩,
    ⟨258, [⟨0,316⟩]⟩, ⟨260, [⟨0,322⟩]⟩,
    ⟨262, [⟨0,327⟩]⟩, ⟨264, [⟨0,332⟩]⟩,
    ⟨266, [⟨0,337⟩]⟩, ⟨268, [⟨0,342⟩]⟩,
    ⟨269, [⟨0,347⟩]⟩, ⟨270, [⟨0,352⟩]⟩,
    ⟨271, [⟨0,357⟩]⟩,
    ⟨272, [⟨0,361⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_448 : Segment quarter 3 448 480 21408 :=
  Segment.checked 448 480 21408 [
    ⟨272, [⟨0,366⟩]⟩, ⟨272, [⟨0,366⟩, ⟨366,370⟩]⟩,
    ⟨272, [⟨0,360⟩, ⟨360,375⟩]⟩, ⟨272, [⟨0,360⟩, ⟨360,379⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,384⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,388⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,392⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,396⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,400⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,404⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,408⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,419⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,423⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,426⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨244, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨222, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨217, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨209, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨204, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨199, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨194, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨189, [⟨0,192⟩, ⟨192,474⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment003_480 : Segment quarter 3 480 512 18318 :=
  Segment.checked 480 512 18318 [
    ⟨184, [⟨0,192⟩, ⟨192,476⟩]⟩, ⟨179, [⟨0,192⟩, ⟨192,478⟩]⟩,
    ⟨174, [⟨0,192⟩, ⟨192,480⟩]⟩, ⟨168, [⟨0,192⟩, ⟨192,482⟩]⟩,
    ⟨162, [⟨0,192⟩, ⟨192,485⟩]⟩, ⟨157, [⟨0,192⟩, ⟨192,487⟩]⟩,
    ⟨151, [⟨0,192⟩, ⟨192,488⟩]⟩, ⟨145, [⟨0,96⟩, ⟨96,490⟩]⟩,
    ⟨139, [⟨0,96⟩, ⟨96,492⟩]⟩, ⟨133, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨127, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨120, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨114, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨108, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨101, [⟨0,96⟩, ⟨96,501⟩]⟩, ⟨95, [⟨0,96⟩, ⟨96,502⟩]⟩,
    ⟨88, [⟨0,96⟩, ⟨96,503⟩]⟩, ⟨81, [⟨0,48⟩, ⟨48,504⟩]⟩,
    ⟨74, [⟨0,48⟩, ⟨48,505⟩]⟩, ⟨68, [⟨0,24⟩, ⟨24,48⟩, ⟨48,506⟩]⟩,
    ⟨61, [⟨39,507⟩]⟩, ⟨54, [⟨42,508⟩]⟩,
    ⟨47, [⟨44,509⟩]⟩, ⟨40, [⟨44,509⟩]⟩,
    ⟨33, [⟨44,510⟩]⟩, ⟨26, [⟨44,510⟩]⟩,
    ⟨18, [⟨44,511⟩]⟩, ⟨11, [⟨44,511⟩]⟩,
    ⟨0, [⟨44,511⟩]⟩, ⟨0, [⟨44,511⟩]⟩,
    ⟨0, [⟨44,511⟩]⟩,
    ⟨0, [⟨45,511⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row003 : Segment quarter 3 0 512 147071 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment003_000 segment003_032) (Segment.join segment003_064 segment003_096)) (Segment.join (Segment.join segment003_128 segment003_160) (Segment.join segment003_192 segment003_224))) (Segment.join (Segment.join (Segment.join segment003_256 segment003_288) (Segment.join segment003_320 segment003_352)) (Segment.join (Segment.join segment003_384 segment003_416) (Segment.join segment003_448 segment003_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_000 : Segment quarter 4 0 32 19145 :=
  Segment.checked 0 32 19145 [
    ⟨13, [⟨47,511⟩]⟩, ⟨20, [⟨48,511⟩]⟩,
    ⟨28, [⟨49,510⟩]⟩, ⟨35, [⟨50,510⟩]⟩,
    ⟨42, [⟨50,509⟩]⟩, ⟨49, [⟨50,509⟩]⟩,
    ⟨56, [⟨50,508⟩]⟩, ⟨63, [⟨0,10⟩, ⟨47,507⟩]⟩,
    ⟨70, [⟨0,36⟩, ⟨36,48⟩, ⟨48,506⟩]⟩, ⟨76, [⟨0,48⟩, ⟨48,505⟩]⟩,
    ⟨83, [⟨0,48⟩, ⟨48,192⟩, ⟨192,504⟩]⟩, ⟨90, [⟨0,48⟩, ⟨48,192⟩, ⟨192,503⟩]⟩,
    ⟨96, [⟨0,96⟩, ⟨96,502⟩]⟩, ⟨103, [⟨0,96⟩, ⟨96,501⟩]⟩,
    ⟨110, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨116, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨122, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨129, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨135, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨141, [⟨0,96⟩, ⟨96,492⟩]⟩,
    ⟨147, [⟨0,96⟩, ⟨96,490⟩]⟩, ⟨153, [⟨0,96⟩, ⟨96,488⟩]⟩,
    ⟨159, [⟨0,96⟩, ⟨96,487⟩]⟩, ⟨164, [⟨0,192⟩, ⟨192,485⟩]⟩,
    ⟨170, [⟨0,192⟩, ⟨192,483⟩]⟩, ⟨176, [⟨0,192⟩, ⟨192,480⟩]⟩,
    ⟨181, [⟨0,192⟩, ⟨192,478⟩]⟩, ⟨186, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨191, [⟨0,192⟩, ⟨192,474⟩]⟩, ⟨196, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨201, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨206, [⟨0,192⟩, ⟨192,466⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_032 : Segment quarter 4 32 64 21338 :=
  Segment.checked 32 64 21338 [
    ⟨211, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨215, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨224, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,427⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,409⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,405⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,397⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,393⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,389⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,384⟩]⟩,
    ⟨274, [⟨0,336⟩, ⟨336,380⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,376⟩]⟩,
    ⟨275, [⟨0,336⟩, ⟨336,371⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,367⟩]⟩,
    ⟨274, [⟨0,336⟩, ⟨336,362⟩]⟩, ⟨274, [⟨0,354⟩, ⟨354,358⟩]⟩,
    ⟨273, [⟨0,353⟩]⟩,
    ⟨272, [⟨0,348⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_064 : Segment quarter 4 64 96 14735 :=
  Segment.checked 64 96 14735 [
    ⟨271, [⟨0,344⟩]⟩, ⟨269, [⟨0,339⟩]⟩,
    ⟨267, [⟨0,334⟩]⟩, ⟨266, [⟨0,329⟩]⟩,
    ⟨263, [⟨0,323⟩]⟩, ⟨261, [⟨0,318⟩]⟩,
    ⟨259, [⟨0,313⟩]⟩, ⟨256, [⟨0,307⟩]⟩,
    ⟨253, [⟨0,302⟩]⟩, ⟨250, [⟨0,296⟩]⟩,
    ⟨246, [⟨0,291⟩]⟩, ⟨243, [⟨0,285⟩]⟩,
    ⟨239, [⟨0,279⟩]⟩, ⟨235, [⟨0,273⟩]⟩,
    ⟨230, [⟨0,266⟩]⟩, ⟨226, [⟨0,260⟩]⟩,
    ⟨221, [⟨0,254⟩]⟩, ⟨216, [⟨0,247⟩]⟩,
    ⟨210, [⟨0,240⟩]⟩, ⟨205, [⟨0,233⟩]⟩,
    ⟨199, [⟨0,226⟩]⟩, ⟨192, [⟨0,218⟩]⟩,
    ⟨186, [⟨0,210⟩]⟩, ⟨179, [⟨0,202⟩]⟩,
    ⟨172, [⟨0,194⟩]⟩, ⟨164, [⟨0,185⟩]⟩,
    ⟨156, [⟨0,176⟩]⟩, ⟨147, [⟨0,166⟩]⟩,
    ⟨138, [⟨0,156⟩]⟩, ⟨128, [⟨0,145⟩]⟩,
    ⟨118, [⟨0,133⟩]⟩,
    ⟨106, [⟨0,120⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_096 : Segment quarter 4 96 128 769 :=
  Segment.checked 96 128 769 [
    ⟨93, [⟨0,105⟩]⟩, ⟨78, [⟨0,88⟩]⟩,
    ⟨59, [⟨0,67⟩]⟩, ⟨31, [⟨0,34⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨188,238⟩]⟩,
    ⟨0, [⟨175,248⟩]⟩,
    ⟨0, [⟨164,255⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_128 : Segment quarter 4 128 160 6743 :=
  Segment.checked 128 160 6743 [
    ⟨0, [⟨156,260⟩]⟩, ⟨0, [⟨148,265⟩]⟩,
    ⟨0, [⟨140,269⟩]⟩, ⟨0, [⟨133,272⟩]⟩,
    ⟨0, [⟨127,275⟩]⟩, ⟨0, [⟨121,278⟩]⟩,
    ⟨0, [⟨115,280⟩]⟩, ⟨0, [⟨109,283⟩]⟩,
    ⟨0, [⟨104,284⟩]⟩, ⟨0, [⟨98,286⟩]⟩,
    ⟨0, [⟨93,287⟩]⟩, ⟨0, [⟨88,289⟩]⟩,
    ⟨0, [⟨84,290⟩]⟩, ⟨0, [⟨79,291⟩]⟩,
    ⟨0, [⟨74,291⟩]⟩, ⟨0, [⟨70,292⟩]⟩,
    ⟨0, [⟨66,292⟩]⟩, ⟨0, [⟨62,292⟩]⟩,
    ⟨0, [⟨58,293⟩]⟩, ⟨0, [⟨54,292⟩]⟩,
    ⟨0, [⟨50,292⟩]⟩, ⟨0, [⟨46,292⟩]⟩,
    ⟨0, [⟨43,291⟩]⟩, ⟨0, [⟨39,290⟩]⟩,
    ⟨0, [⟨36,289⟩]⟩, ⟨0, [⟨33,289⟩]⟩,
    ⟨0, [⟨30,287⟩]⟩, ⟨0, [⟨27,286⟩]⟩,
    ⟨0, [⟨24,285⟩]⟩, ⟨0, [⟨22,284⟩]⟩,
    ⟨0, [⟨19,282⟩]⟩,
    ⟨0, [⟨17,280⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_160 : Segment quarter 4 160 192 9432 :=
  Segment.checked 160 192 9432 [
    ⟨0, [⟨15,278⟩]⟩, ⟨0, [⟨13,277⟩]⟩,
    ⟨0, [⟨12,275⟩]⟩, ⟨0, [⟨10,272⟩]⟩,
    ⟨0, [⟨10,270⟩]⟩, ⟨0, [⟨9,268⟩]⟩,
    ⟨0, [⟨9,265⟩]⟩, ⟨0, [⟨9,263⟩]⟩,
    ⟨0, [⟨9,260⟩]⟩, ⟨36, [⟨9,257⟩]⟩,
    ⟨51, [⟨9,254⟩]⟩, ⟨63, [⟨8,250⟩]⟩,
    ⟨72, [⟨8,247⟩]⟩, ⟨79, [⟨7,244⟩]⟩,
    ⟨86, [⟨5,240⟩]⟩, ⟨92, [⟨0,236⟩]⟩,
    ⟨97, [⟨0,232⟩]⟩, ⟨101, [⟨0,228⟩]⟩,
    ⟨105, [⟨0,224⟩]⟩, ⟨108, [⟨0,220⟩]⟩,
    ⟨111, [⟨0,215⟩]⟩, ⟨114, [⟨0,211⟩]⟩,
    ⟨115, [⟨0,206⟩]⟩, ⟨117, [⟨0,201⟩]⟩,
    ⟨118, [⟨0,196⟩]⟩, ⟨119, [⟨0,190⟩]⟩,
    ⟨119, [⟨0,185⟩]⟩, ⟨118, [⟨0,179⟩]⟩,
    ⟨117, [⟨0,173⟩]⟩, ⟨116, [⟨0,166⟩]⟩,
    ⟨114, [⟨0,160⟩]⟩,
    ⟨111, [⟨0,153⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_192 : Segment quarter 4 192 224 1810 :=
  Segment.checked 192 224 1810 [
    ⟨108, [⟨0,146⟩]⟩, ⟨104, [⟨0,138⟩]⟩,
    ⟨100, [⟨0,130⟩]⟩, ⟨95, [⟨0,121⟩]⟩,
    ⟨89, [⟨0,111⟩]⟩, ⟨82, [⟨0,101⟩]⟩,
    ⟨74, [⟨0,89⟩]⟩, ⟨64, [⟨0,76⟩]⟩,
    ⟨52, [⟨0,59⟩]⟩, ⟨35, [⟨0,36⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment004_224 : Segment quarter 4 224 256 0 :=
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
theorem segment004_256 : Segment quarter 4 256 288 0 :=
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
theorem segment004_288 : Segment quarter 4 288 320 2703 :=
  Segment.checked 288 320 2703 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨23, [⟨0,18⟩]⟩, ⟨45, [⟨0,49⟩]⟩,
    ⟨58, [⟨0,67⟩]⟩, ⟨68, [⟨0,81⟩]⟩,
    ⟨76, [⟨0,93⟩]⟩, ⟨83, [⟨0,104⟩]⟩,
    ⟨89, [⟨0,113⟩]⟩, ⟨94, [⟨0,122⟩]⟩,
    ⟨98, [⟨0,130⟩]⟩, ⟨102, [⟨0,138⟩]⟩,
    ⟨105, [⟨0,145⟩]⟩, ⟨107, [⟨0,152⟩]⟩,
    ⟨109, [⟨0,159⟩]⟩,
    ⟨110, [⟨0,165⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_320 : Segment quarter 4 320 352 8667 :=
  Segment.checked 320 352 8667 [
    ⟨111, [⟨0,171⟩]⟩, ⟨111, [⟨0,177⟩]⟩,
    ⟨111, [⟨0,182⟩]⟩, ⟨110, [⟨0,187⟩]⟩,
    ⟨108, [⟨0,193⟩]⟩, ⟨106, [⟨0,197⟩]⟩,
    ⟨104, [⟨0,202⟩]⟩, ⟨101, [⟨0,207⟩]⟩,
    ⟨97, [⟨0,211⟩]⟩, ⟨93, [⟨0,215⟩]⟩,
    ⟨89, [⟨0,219⟩]⟩, ⟨83, [⟨5,223⟩]⟩,
    ⟨77, [⟨7,227⟩]⟩, ⟨70, [⟨8,230⟩]⟩,
    ⟨61, [⟨9,234⟩]⟩, ⟨50, [⟨9,237⟩]⟩,
    ⟨35, [⟨9,240⟩]⟩, ⟨0, [⟨9,243⟩]⟩,
    ⟨0, [⟨9,246⟩]⟩, ⟨0, [⟨9,249⟩]⟩,
    ⟨0, [⟨9,251⟩]⟩, ⟨0, [⟨10,254⟩]⟩,
    ⟨0, [⟨11,256⟩]⟩, ⟨0, [⟨12,258⟩]⟩,
    ⟨0, [⟨14,260⟩]⟩, ⟨0, [⟨15,262⟩]⟩,
    ⟨0, [⟨17,264⟩]⟩, ⟨0, [⟨20,266⟩]⟩,
    ⟨0, [⟨22,267⟩]⟩, ⟨0, [⟨25,269⟩]⟩,
    ⟨0, [⟨28,270⟩]⟩,
    ⟨0, [⟨31,271⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_352 : Segment quarter 4 352 384 4531 :=
  Segment.checked 352 384 4531 [
    ⟨0, [⟨34,272⟩]⟩, ⟨0, [⟨37,273⟩]⟩,
    ⟨0, [⟨40,274⟩]⟩, ⟨0, [⟨44,275⟩]⟩,
    ⟨0, [⟨48,275⟩]⟩, ⟨0, [⟨52,275⟩]⟩,
    ⟨0, [⟨55,276⟩]⟩, ⟨0, [⟨60,276⟩]⟩,
    ⟨0, [⟨64,275⟩]⟩, ⟨0, [⟨68,275⟩]⟩,
    ⟨0, [⟨73,274⟩]⟩, ⟨0, [⟨77,274⟩]⟩,
    ⟨0, [⟨82,273⟩]⟩, ⟨0, [⟨87,272⟩]⟩,
    ⟨0, [⟨92,270⟩]⟩, ⟨0, [⟨98,269⟩]⟩,
    ⟨0, [⟨103,267⟩]⟩, ⟨0, [⟨109,265⟩]⟩,
    ⟨0, [⟨115,262⟩]⟩, ⟨0, [⟨122,259⟩]⟩,
    ⟨0, [⟨129,256⟩]⟩, ⟨0, [⟨136,252⟩]⟩,
    ⟨0, [⟨144,248⟩]⟩, ⟨0, [⟨153,243⟩]⟩,
    ⟨0, [⟨163,236⟩]⟩, ⟨0, [⟨176,226⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_384 : Segment quarter 4 384 416 1460 :=
  Segment.checked 384 416 1460 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨50, [⟨0,56⟩]⟩,
    ⟨71, [⟨0,81⟩]⟩, ⟨88, [⟨0,100⟩]⟩,
    ⟨101, [⟨0,115⟩]⟩, ⟨114, [⟨0,129⟩]⟩,
    ⟨125, [⟨0,142⟩]⟩,
    ⟨135, [⟨0,153⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_416 : Segment quarter 4 416 448 16111 :=
  Segment.checked 416 448 16111 [
    ⟨144, [⟨0,164⟩]⟩, ⟨153, [⟨0,174⟩]⟩,
    ⟨161, [⟨0,183⟩]⟩, ⟨169, [⟨0,192⟩]⟩,
    ⟨176, [⟨0,201⟩]⟩, ⟨183, [⟨0,209⟩]⟩,
    ⟨190, [⟨0,217⟩]⟩, ⟨196, [⟨0,225⟩]⟩,
    ⟨202, [⟨0,232⟩]⟩, ⟨208, [⟨0,239⟩]⟩,
    ⟨213, [⟨0,246⟩]⟩, ⟨219, [⟨0,253⟩]⟩,
    ⟨223, [⟨0,260⟩]⟩, ⟨228, [⟨0,266⟩]⟩,
    ⟨232, [⟨0,272⟩]⟩, ⟨236, [⟨0,279⟩]⟩,
    ⟨240, [⟨0,285⟩]⟩, ⟨244, [⟨0,291⟩]⟩,
    ⟨247, [⟨0,296⟩]⟩, ⟨251, [⟨0,302⟩]⟩,
    ⟨254, [⟨0,308⟩]⟩, ⟨256, [⟨0,313⟩]⟩,
    ⟨259, [⟨0,319⟩]⟩, ⟨261, [⟨0,324⟩]⟩,
    ⟨263, [⟨0,329⟩]⟩, ⟨265, [⟨0,334⟩]⟩,
    ⟨267, [⟨0,339⟩]⟩, ⟨268, [⟨0,344⟩]⟩,
    ⟨269, [⟨0,349⟩]⟩, ⟨270, [⟨0,354⟩]⟩,
    ⟨271, [⟨0,359⟩]⟩,
    ⟨272, [⟨0,363⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_448 : Segment quarter 4 448 480 21413 :=
  Segment.checked 448 480 21413 [
    ⟨272, [⟨0,368⟩]⟩, ⟨272, [⟨0,360⟩, ⟨360,372⟩]⟩,
    ⟨272, [⟨0,360⟩, ⟨360,377⟩]⟩, ⟨271, [⟨0,360⟩, ⟨360,381⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,386⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,390⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,394⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,398⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,402⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,406⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,410⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,417⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨215, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨211, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨206, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨201, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨197, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨187, [⟨0,192⟩, ⟨192,475⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment004_480 : Segment quarter 4 480 512 18206 :=
  Segment.checked 480 512 18206 [
    ⟨181, [⟨0,192⟩, ⟨192,477⟩]⟩, ⟨176, [⟨0,192⟩, ⟨192,479⟩]⟩,
    ⟨171, [⟨0,192⟩, ⟨192,481⟩]⟩, ⟨165, [⟨0,192⟩, ⟨192,483⟩]⟩,
    ⟨159, [⟨0,192⟩, ⟨192,485⟩]⟩, ⟨154, [⟨0,192⟩, ⟨192,487⟩]⟩,
    ⟨148, [⟨0,192⟩, ⟨192,489⟩]⟩, ⟨142, [⟨0,96⟩, ⟨96,491⟩]⟩,
    ⟨136, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨130, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨123, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨117, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨111, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨104, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨98, [⟨0,96⟩, ⟨96,502⟩]⟩, ⟨91, [⟨0,96⟩, ⟨96,503⟩]⟩,
    ⟨84, [⟨0,96⟩, ⟨96,504⟩]⟩, ⟨78, [⟨0,48⟩, ⟨48,505⟩]⟩,
    ⟨71, [⟨0,48⟩, ⟨48,506⟩]⟩, ⟨64, [⟨34,507⟩]⟩,
    ⟨57, [⟨40,508⟩]⟩, ⟨50, [⟨42,508⟩]⟩,
    ⟨43, [⟨43,509⟩]⟩, ⟨36, [⟨44,509⟩]⟩,
    ⟨29, [⟨44,510⟩]⟩, ⟨22, [⟨44,510⟩]⟩,
    ⟨14, [⟨43,511⟩]⟩, ⟨5, [⟨43,511⟩]⟩,
    ⟨0, [⟨43,511⟩]⟩, ⟨0, [⟨44,511⟩]⟩,
    ⟨0, [⟨45,511⟩]⟩,
    ⟨3, [⟨46,511⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row004 : Segment quarter 4 0 512 147063 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment004_000 segment004_032) (Segment.join segment004_064 segment004_096)) (Segment.join (Segment.join segment004_128 segment004_160) (Segment.join segment004_192 segment004_224))) (Segment.join (Segment.join (Segment.join segment004_256 segment004_288) (Segment.join segment004_320 segment004_352)) (Segment.join (Segment.join segment004_384 segment004_416) (Segment.join segment004_448 segment004_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_000 : Segment quarter 5 0 32 19231 :=
  Segment.checked 0 32 19231 [
    ⟨17, [⟨48,511⟩]⟩, ⟨24, [⟨49,510⟩]⟩,
    ⟨31, [⟨50,510⟩]⟩, ⟨38, [⟨51,509⟩]⟩,
    ⟨46, [⟨51,509⟩]⟩, ⟨53, [⟨51,508⟩]⟩,
    ⟨59, [⟨50,507⟩]⟩, ⟨66, [⟨0,24⟩, ⟨46,507⟩]⟩,
    ⟨73, [⟨0,48⟩, ⟨48,506⟩]⟩, ⟨80, [⟨0,48⟩, ⟨48,192⟩, ⟨192,505⟩]⟩,
    ⟨87, [⟨0,48⟩, ⟨48,192⟩, ⟨192,504⟩]⟩, ⟨93, [⟨0,48⟩, ⟨48,96⟩, ⟨96,503⟩]⟩,
    ⟨100, [⟨0,96⟩, ⟨96,501⟩]⟩, ⟨107, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨113, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨119, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨126, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨132, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨138, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨144, [⟨0,96⟩, ⟨96,491⟩]⟩,
    ⟨150, [⟨0,96⟩, ⟨96,489⟩]⟩, ⟨156, [⟨0,96⟩, ⟨96,487⟩]⟩,
    ⟨162, [⟨0,96⟩, ⟨96,486⟩]⟩, ⟨167, [⟨0,192⟩, ⟨192,484⟩]⟩,
    ⟨173, [⟨0,192⟩, ⟨192,481⟩]⟩, ⟨178, [⟨0,192⟩, ⟨192,479⟩]⟩,
    ⟨184, [⟨0,192⟩, ⟨192,477⟩]⟩, ⟨189, [⟨0,192⟩, ⟨192,475⟩]⟩,
    ⟨194, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨199, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨204, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨209, [⟨0,192⟩, ⟨192,465⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_032 : Segment quarter 5 32 64 21322 :=
  Segment.checked 32 64 21322 [
    ⟨213, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨222, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,439⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,418⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,410⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,407⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,403⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,395⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,391⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,387⟩]⟩, ⟨274, [⟨0,336⟩, ⟨336,382⟩]⟩,
    ⟨275, [⟨0,336⟩, ⟨336,378⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,374⟩]⟩,
    ⟨275, [⟨0,336⟩, ⟨336,369⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,365⟩]⟩,
    ⟨275, [⟨0,336⟩, ⟨336,360⟩]⟩, ⟨274, [⟨0,354⟩, ⟨354,356⟩]⟩,
    ⟨273, [⟨0,351⟩]⟩,
    ⟨272, [⟨0,346⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_064 : Segment quarter 5 64 96 14563 :=
  Segment.checked 64 96 14563 [
    ⟨270, [⟨0,341⟩]⟩, ⟨269, [⟨0,336⟩]⟩,
    ⟨267, [⟨0,331⟩]⟩, ⟨265, [⟨0,326⟩]⟩,
    ⟨263, [⟨0,321⟩]⟩, ⟨260, [⟨0,316⟩]⟩,
    ⟨258, [⟨0,310⟩]⟩, ⟨255, [⟨0,305⟩]⟩,
    ⟨252, [⟨0,299⟩]⟩, ⟨248, [⟨0,294⟩]⟩,
    ⟨245, [⟨0,288⟩]⟩, ⟨241, [⟨0,282⟩]⟩,
    ⟨237, [⟨0,276⟩]⟩, ⟨233, [⟨0,270⟩]⟩,
    ⟨228, [⟨0,264⟩]⟩, ⟨224, [⟨0,257⟩]⟩,
    ⟨219, [⟨0,251⟩]⟩, ⟨214, [⟨0,244⟩]⟩,
    ⟨208, [⟨0,237⟩]⟩, ⟨202, [⟨0,230⟩]⟩,
    ⟨196, [⟨0,223⟩]⟩, ⟨190, [⟨0,215⟩]⟩,
    ⟨183, [⟨0,207⟩]⟩, ⟨176, [⟨0,199⟩]⟩,
    ⟨169, [⟨0,190⟩]⟩, ⟨161, [⟨0,182⟩]⟩,
    ⟨152, [⟨0,172⟩]⟩, ⟨144, [⟨0,162⟩]⟩,
    ⟨134, [⟨0,152⟩]⟩, ⟨124, [⟨0,140⟩]⟩,
    ⟨113, [⟨0,128⟩]⟩,
    ⟨101, [⟨0,114⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_096 : Segment quarter 5 96 128 761 :=
  Segment.checked 96 128 761 [
    ⟨87, [⟨0,99⟩]⟩, ⟨71, [⟨0,80⟩]⟩,
    ⟨50, [⟨0,56⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨189,239⟩]⟩, ⟨0, [⟨176,249⟩]⟩,
    ⟨0, [⟨166,256⟩]⟩,
    ⟨0, [⟨157,262⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_128 : Segment quarter 5 128 160 6925 :=
  Segment.checked 128 160 6925 [
    ⟨0, [⟨149,266⟩]⟩, ⟨0, [⟨142,270⟩]⟩,
    ⟨0, [⟨135,274⟩]⟩, ⟨0, [⟨128,277⟩]⟩,
    ⟨0, [⟨122,280⟩]⟩, ⟨0, [⟨116,282⟩]⟩,
    ⟨0, [⟨111,284⟩]⟩, ⟨0, [⟨105,286⟩]⟩,
    ⟨0, [⟨100,288⟩]⟩, ⟨0, [⟨95,289⟩]⟩,
    ⟨0, [⟨90,290⟩]⟩, ⟨0, [⟨85,291⟩]⟩,
    ⟨0, [⟨80,292⟩]⟩, ⟨0, [⟨76,293⟩]⟩,
    ⟨0, [⟨71,294⟩]⟩, ⟨0, [⟨67,294⟩]⟩,
    ⟨0, [⟨63,294⟩]⟩, ⟨0, [⟨59,294⟩]⟩,
    ⟨0, [⟨55,294⟩]⟩, ⟨0, [⟨51,294⟩]⟩,
    ⟨0, [⟨47,294⟩]⟩, ⟨0, [⟨44,293⟩]⟩,
    ⟨0, [⟨40,292⟩]⟩, ⟨0, [⟨37,292⟩]⟩,
    ⟨0, [⟨34,291⟩]⟩, ⟨0, [⟨31,290⟩]⟩,
    ⟨0, [⟨28,288⟩]⟩, ⟨0, [⟨25,287⟩]⟩,
    ⟨0, [⟨22,286⟩]⟩, ⟨0, [⟨20,284⟩]⟩,
    ⟨0, [⟨18,283⟩]⟩,
    ⟨0, [⟨16,281⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_160 : Segment quarter 5 160 192 9511 :=
  Segment.checked 160 192 9511 [
    ⟨0, [⟨14,279⟩]⟩, ⟨0, [⟨12,277⟩]⟩,
    ⟨0, [⟨11,275⟩]⟩, ⟨0, [⟨10,273⟩]⟩,
    ⟨0, [⟨9,270⟩]⟩, ⟨0, [⟨9,268⟩]⟩,
    ⟨0, [⟨9,265⟩]⟩, ⟨0, [⟨9,262⟩]⟩,
    ⟨30, [⟨9,260⟩]⟩, ⟨47, [⟨9,257⟩]⟩,
    ⟨59, [⟨9,253⟩]⟩, ⟨69, [⟨8,250⟩]⟩,
    ⟨77, [⟨7,247⟩]⟩, ⟨84, [⟨6,243⟩]⟩,
    ⟨90, [⟨0,239⟩]⟩, ⟨96, [⟨0,236⟩]⟩,
    ⟨100, [⟨0,232⟩]⟩, ⟨104, [⟨0,228⟩]⟩,
    ⟨108, [⟨0,223⟩]⟩, ⟨111, [⟨0,219⟩]⟩,
    ⟨113, [⟨0,214⟩]⟩, ⟨115, [⟨0,210⟩]⟩,
    ⟨117, [⟨0,205⟩]⟩, ⟨118, [⟨0,200⟩]⟩,
    ⟨119, [⟨0,194⟩]⟩, ⟨120, [⟨0,189⟩]⟩,
    ⟨119, [⟨0,183⟩]⟩, ⟨119, [⟨0,177⟩]⟩,
    ⟨117, [⟨0,171⟩]⟩, ⟨116, [⟨0,164⟩]⟩,
    ⟨113, [⟨0,158⟩]⟩,
    ⟨110, [⟨0,150⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_192 : Segment quarter 5 192 224 1719 :=
  Segment.checked 192 224 1719 [
    ⟨107, [⟨0,143⟩]⟩, ⟨103, [⟨0,135⟩]⟩,
    ⟨98, [⟨0,126⟩]⟩, ⟨93, [⟨0,117⟩]⟩,
    ⟨87, [⟨0,107⟩]⟩, ⟨79, [⟨0,97⟩]⟩,
    ⟨71, [⟨0,84⟩]⟩, ⟨60, [⟨0,70⟩]⟩,
    ⟨46, [⟨0,51⟩]⟩, ⟨24, [⟨0,21⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment005_224 : Segment quarter 5 224 256 0 :=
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
theorem segment005_256 : Segment quarter 5 256 288 0 :=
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
theorem segment005_288 : Segment quarter 5 288 320 2798 :=
  Segment.checked 288 320 2798 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨33, [⟨0,34⟩]⟩, ⟨50, [⟨0,57⟩]⟩,
    ⟨62, [⟨0,73⟩]⟩, ⟨71, [⟨0,86⟩]⟩,
    ⟨79, [⟨0,97⟩]⟩, ⟨85, [⟨0,107⟩]⟩,
    ⟨91, [⟨0,117⟩]⟩, ⟨95, [⟨0,125⟩]⟩,
    ⟨99, [⟨0,133⟩]⟩, ⟨102, [⟨0,141⟩]⟩,
    ⟨105, [⟨0,148⟩]⟩, ⟨107, [⟨0,154⟩]⟩,
    ⟨109, [⟨0,161⟩]⟩,
    ⟨110, [⟨0,167⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_320 : Segment quarter 5 320 352 8581 :=
  Segment.checked 320 352 8581 [
    ⟨110, [⟨0,173⟩]⟩, ⟨110, [⟨0,178⟩]⟩,
    ⟨109, [⟨0,184⟩]⟩, ⟨108, [⟨0,189⟩]⟩,
    ⟨106, [⟨0,194⟩]⟩, ⟨104, [⟨0,199⟩]⟩,
    ⟨101, [⟨0,203⟩]⟩, ⟨98, [⟨0,208⟩]⟩,
    ⟨94, [⟨0,212⟩]⟩, ⟨90, [⟨0,216⟩]⟩,
    ⟨85, [⟨4,220⟩]⟩, ⟨79, [⟨7,224⟩]⟩,
    ⟨72, [⟨8,227⟩]⟩, ⟨64, [⟨9,231⟩]⟩,
    ⟨54, [⟨9,234⟩]⟩, ⟨41, [⟨9,237⟩]⟩,
    ⟨20, [⟨9,240⟩]⟩, ⟨0, [⟨9,243⟩]⟩,
    ⟨0, [⟨9,246⟩]⟩, ⟨0, [⟨9,249⟩]⟩,
    ⟨0, [⟨10,251⟩]⟩, ⟨0, [⟨11,254⟩]⟩,
    ⟨0, [⟨12,256⟩]⟩, ⟨0, [⟨13,258⟩]⟩,
    ⟨0, [⟨15,260⟩]⟩, ⟨0, [⟨17,262⟩]⟩,
    ⟨0, [⟨19,263⟩]⟩, ⟨0, [⟨21,265⟩]⟩,
    ⟨0, [⟨24,267⟩]⟩, ⟨0, [⟨27,268⟩]⟩,
    ⟨0, [⟨30,269⟩]⟩,
    ⟨0, [⟨33,270⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_352 : Segment quarter 5 352 384 4284 :=
  Segment.checked 352 384 4284 [
    ⟨0, [⟨36,271⟩]⟩, ⟨0, [⟨39,272⟩]⟩,
    ⟨0, [⟨43,273⟩]⟩, ⟨0, [⟨47,273⟩]⟩,
    ⟨0, [⟨50,274⟩]⟩, ⟨0, [⟨54,274⟩]⟩,
    ⟨0, [⟨58,274⟩]⟩, ⟨0, [⟨63,274⟩]⟩,
    ⟨0, [⟨67,273⟩]⟩, ⟨0, [⟨71,273⟩]⟩,
    ⟨0, [⟨76,272⟩]⟩, ⟨0, [⟨81,271⟩]⟩,
    ⟨0, [⟨86,270⟩]⟩, ⟨0, [⟨91,269⟩]⟩,
    ⟨0, [⟨97,267⟩]⟩, ⟨0, [⟨102,265⟩]⟩,
    ⟨0, [⟨108,263⟩]⟩, ⟨0, [⟨114,261⟩]⟩,
    ⟨0, [⟨120,258⟩]⟩, ⟨0, [⟨127,255⟩]⟩,
    ⟨0, [⟨135,251⟩]⟩, ⟨0, [⟨143,247⟩]⟩,
    ⟨0, [⟨151,241⟩]⟩, ⟨0, [⟨162,234⟩]⟩,
    ⟨0, [⟨175,225⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_384 : Segment quarter 5 384 416 1609 :=
  Segment.checked 384 416 1609 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,34⟩]⟩, ⟨59, [⟨0,67⟩]⟩,
    ⟨78, [⟨0,89⟩]⟩, ⟨93, [⟨0,106⟩]⟩,
    ⟨107, [⟨0,121⟩]⟩, ⟨118, [⟨0,134⟩]⟩,
    ⟨129, [⟨0,146⟩]⟩,
    ⟨139, [⟨0,158⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_416 : Segment quarter 5 416 448 16253 :=
  Segment.checked 416 448 16253 [
    ⟨148, [⟨0,168⟩]⟩, ⟨156, [⟨0,178⟩]⟩,
    ⟨165, [⟨0,187⟩]⟩, ⟨172, [⟨0,196⟩]⟩,
    ⟨179, [⟨0,204⟩]⟩, ⟨186, [⟨0,212⟩]⟩,
    ⟨193, [⟨0,220⟩]⟩, ⟨199, [⟨0,228⟩]⟩,
    ⟨205, [⟨0,235⟩]⟩, ⟨210, [⟨0,242⟩]⟩,
    ⟨215, [⟨0,249⟩]⟩, ⟨220, [⟨0,256⟩]⟩,
    ⟨225, [⟨0,263⟩]⟩, ⟨230, [⟨0,269⟩]⟩,
    ⟨234, [⟨0,275⟩]⟩, ⟨238, [⟨0,281⟩]⟩,
    ⟨242, [⟨0,287⟩]⟩, ⟨245, [⟨0,293⟩]⟩,
    ⟨249, [⟨0,299⟩]⟩, ⟨252, [⟨0,305⟩]⟩,
    ⟨254, [⟨0,310⟩]⟩, ⟨257, [⟨0,316⟩]⟩,
    ⟨260, [⟨0,321⟩]⟩, ⟨262, [⟨0,326⟩]⟩,
    ⟨264, [⟨0,332⟩]⟩, ⟨265, [⟨0,337⟩]⟩,
    ⟨267, [⟨0,342⟩]⟩, ⟨268, [⟨0,347⟩]⟩,
    ⟨269, [⟨0,351⟩]⟩, ⟨270, [⟨0,356⟩]⟩,
    ⟨271, [⟨0,361⟩]⟩,
    ⟨271, [⟨0,366⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_448 : Segment quarter 5 448 480 21409 :=
  Segment.checked 448 480 21409 [
    ⟨272, [⟨0,370⟩]⟩, ⟨271, [⟨0,360⟩, ⟨360,375⟩]⟩,
    ⟨271, [⟨0,360⟩, ⟨360,379⟩]⟩, ⟨271, [⟨0,360⟩, ⟨360,383⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,388⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,392⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,396⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,400⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,404⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,408⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,415⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,419⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨203, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨199, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨194, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨189, [⟨0,192⟩, ⟨192,473⟩]⟩,
    ⟨184, [⟨0,192⟩, ⟨192,476⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment005_480 : Segment quarter 5 480 512 18121 :=
  Segment.checked 480 512 18121 [
    ⟨178, [⟨0,192⟩, ⟨192,478⟩]⟩, ⟨173, [⟨0,192⟩, ⟨192,480⟩]⟩,
    ⟨168, [⟨0,192⟩, ⟨192,482⟩]⟩, ⟨162, [⟨0,192⟩, ⟨192,484⟩]⟩,
    ⟨156, [⟨0,192⟩, ⟨192,486⟩]⟩, ⟨150, [⟨0,192⟩, ⟨192,488⟩]⟩,
    ⟨144, [⟨0,192⟩, ⟨192,490⟩]⟩, ⟨138, [⟨0,96⟩, ⟨96,492⟩]⟩,
    ⟨132, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨126, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨120, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨114, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨107, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨101, [⟨0,96⟩, ⟨96,501⟩]⟩,
    ⟨94, [⟨0,96⟩, ⟨96,502⟩]⟩, ⟨87, [⟨0,96⟩, ⟨96,503⟩]⟩,
    ⟨81, [⟨0,96⟩, ⟨96,504⟩]⟩, ⟨74, [⟨0,48⟩, ⟨48,505⟩]⟩,
    ⟨67, [⟨0,24⟩, ⟨24,96⟩, ⟨96,506⟩]⟩, ⟨60, [⟨37,507⟩]⟩,
    ⟨53, [⟨40,508⟩]⟩, ⟨46, [⟨42,509⟩]⟩,
    ⟨39, [⟨43,509⟩]⟩, ⟨32, [⟨43,510⟩]⟩,
    ⟨25, [⟨43,510⟩]⟩, ⟨17, [⟨43,511⟩]⟩,
    ⟨9, [⟨43,511⟩]⟩, ⟨0, [⟨43,511⟩]⟩,
    ⟨0, [⟨43,511⟩]⟩, ⟨0, [⟨44,511⟩]⟩,
    ⟨0, [⟨45,511⟩]⟩,
    ⟨8, [⟨46,511⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row005 : Segment quarter 5 0 512 147087 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment005_000 segment005_032) (Segment.join segment005_064 segment005_096)) (Segment.join (Segment.join segment005_128 segment005_160) (Segment.join segment005_192 segment005_224))) (Segment.join (Segment.join (Segment.join segment005_256 segment005_288) (Segment.join segment005_320 segment005_352)) (Segment.join (Segment.join segment005_384 segment005_416) (Segment.join segment005_448 segment005_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_000 : Segment quarter 6 0 32 19343 :=
  Segment.checked 0 32 19343 [
    ⟨20, [⟨49,511⟩]⟩, ⟨28, [⟨50,510⟩]⟩,
    ⟨35, [⟨51,510⟩]⟩, ⟨42, [⟨52,509⟩]⟩,
    ⟨49, [⟨52,508⟩]⟩, ⟨56, [⟨51,508⟩]⟩,
    ⟨63, [⟨0,15⟩, ⟨50,507⟩]⟩, ⟨70, [⟨0,36⟩, ⟨36,42⟩, ⟨42,96⟩, ⟨96,506⟩]⟩,
    ⟨77, [⟨0,48⟩, ⟨48,192⟩, ⟨192,505⟩]⟩, ⟨84, [⟨0,48⟩, ⟨48,96⟩, ⟨96,504⟩]⟩,
    ⟨90, [⟨0,48⟩, ⟨48,96⟩, ⟨96,503⟩]⟩, ⟨97, [⟨0,96⟩, ⟨96,502⟩]⟩,
    ⟨103, [⟨0,96⟩, ⟨96,501⟩]⟩, ⟨110, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨116, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨123, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨129, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨135, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨141, [⟨0,96⟩, ⟨96,492⟩]⟩, ⟨147, [⟨0,96⟩, ⟨96,490⟩]⟩,
    ⟨153, [⟨0,96⟩, ⟨96,488⟩]⟩, ⟨159, [⟨0,96⟩, ⟨96,486⟩]⟩,
    ⟨165, [⟨0,96⟩, ⟨96,484⟩]⟩, ⟨170, [⟨0,192⟩, ⟨192,482⟩]⟩,
    ⟨176, [⟨0,192⟩, ⟨192,480⟩]⟩, ⟨181, [⟨0,192⟩, ⟨192,478⟩]⟩,
    ⟨187, [⟨0,192⟩, ⟨192,476⟩]⟩, ⟨192, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨197, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨202, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨207, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨211, [⟨0,192⟩, ⟨192,464⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_032 : Segment quarter 6 32 64 21298 :=
  Segment.checked 32 64 21298 [
    ⟨216, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,423⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,420⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,409⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,405⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,401⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,397⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,393⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,389⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,385⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,380⟩]⟩,
    ⟨275, [⟨0,336⟩, ⟨336,376⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,372⟩]⟩,
    ⟨275, [⟨0,336⟩, ⟨336,367⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,363⟩]⟩,
    ⟨275, [⟨0,348⟩, ⟨348,358⟩]⟩, ⟨274, [⟨0,353⟩]⟩,
    ⟨273, [⟨0,349⟩]⟩,
    ⟨271, [⟨0,344⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_064 : Segment quarter 6 64 96 14386 :=
  Segment.checked 64 96 14386 [
    ⟨270, [⟨0,339⟩]⟩, ⟨268, [⟨0,334⟩]⟩,
    ⟨266, [⟨0,329⟩]⟩, ⟨264, [⟨0,324⟩]⟩,
    ⟨262, [⟨0,319⟩]⟩, ⟨259, [⟨0,313⟩]⟩,
    ⟨257, [⟨0,308⟩]⟩, ⟨254, [⟨0,302⟩]⟩,
    ⟨250, [⟨0,297⟩]⟩, ⟨247, [⟨0,291⟩]⟩,
    ⟨243, [⟨0,285⟩]⟩, ⟨240, [⟨0,279⟩]⟩,
    ⟨235, [⟨0,273⟩]⟩, ⟨231, [⟨0,267⟩]⟩,
    ⟨227, [⟨0,261⟩]⟩, ⟨222, [⟨0,254⟩]⟩,
    ⟨217, [⟨0,248⟩]⟩, ⟨211, [⟨0,241⟩]⟩,
    ⟨206, [⟨0,234⟩]⟩, ⟨200, [⟨0,227⟩]⟩,
    ⟨194, [⟨0,219⟩]⟩, ⟨187, [⟨0,212⟩]⟩,
    ⟨180, [⟨0,204⟩]⟩, ⟨173, [⟨0,195⟩]⟩,
    ⟨165, [⟨0,187⟩]⟩, ⟨157, [⟨0,178⟩]⟩,
    ⟨149, [⟨0,168⟩]⟩, ⟨140, [⟨0,158⟩]⟩,
    ⟨130, [⟨0,147⟩]⟩, ⟨120, [⟨0,135⟩]⟩,
    ⟨108, [⟨0,123⟩]⟩,
    ⟨95, [⟨0,108⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_096 : Segment quarter 6 96 128 823 :=
  Segment.checked 96 128 823 [
    ⟨81, [⟨0,92⟩]⟩, ⟨63, [⟨0,71⟩]⟩,
    ⟨38, [⟨0,42⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨190,240⟩]⟩,
    ⟨0, [⟨177,250⟩]⟩, ⟨0, [⟨167,257⟩]⟩,
    ⟨0, [⟨158,263⟩]⟩,
    ⟨0, [⟨150,268⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_128 : Segment quarter 6 128 160 7101 :=
  Segment.checked 128 160 7101 [
    ⟨0, [⟨143,272⟩]⟩, ⟨0, [⟨136,275⟩]⟩,
    ⟨0, [⟨130,278⟩]⟩, ⟨0, [⟨123,281⟩]⟩,
    ⟨0, [⟨117,283⟩]⟩, ⟨0, [⟨112,286⟩]⟩,
    ⟨0, [⟨106,287⟩]⟩, ⟨0, [⟨101,289⟩]⟩,
    ⟨0, [⟨96,291⟩]⟩, ⟨0, [⟨91,292⟩]⟩,
    ⟨0, [⟨86,293⟩]⟩, ⟨0, [⟨81,294⟩]⟩,
    ⟨0, [⟨77,295⟩]⟩, ⟨0, [⟨72,295⟩]⟩,
    ⟨0, [⟨68,296⟩]⟩, ⟨0, [⟨64,296⟩]⟩,
    ⟨0, [⟨60,296⟩]⟩, ⟨0, [⟨56,296⟩]⟩,
    ⟨0, [⟨52,296⟩]⟩, ⟨0, [⟨48,295⟩]⟩,
    ⟨0, [⟨45,295⟩]⟩, ⟨0, [⟨41,294⟩]⟩,
    ⟨0, [⟨38,294⟩]⟩, ⟨0, [⟨35,293⟩]⟩,
    ⟨0, [⟨32,292⟩]⟩, ⟨0, [⟨29,291⟩]⟩,
    ⟨0, [⟨26,289⟩]⟩, ⟨0, [⟨23,288⟩]⟩,
    ⟨0, [⟨21,287⟩]⟩, ⟨0, [⟨18,285⟩]⟩,
    ⟨0, [⟨16,283⟩]⟩,
    ⟨0, [⟨14,281⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_160 : Segment quarter 6 160 192 9580 :=
  Segment.checked 160 192 9580 [
    ⟨0, [⟨13,279⟩]⟩, ⟨0, [⟨11,277⟩]⟩,
    ⟨0, [⟨10,275⟩]⟩, ⟨0, [⟨9,273⟩]⟩,
    ⟨0, [⟨9,270⟩]⟩, ⟨0, [⟨9,268⟩]⟩,
    ⟨0, [⟨9,265⟩]⟩, ⟨20, [⟨9,262⟩]⟩,
    ⟨42, [⟨9,259⟩]⟩, ⟨56, [⟨9,256⟩]⟩,
    ⟨66, [⟨8,253⟩]⟩, ⟨75, [⟨8,250⟩]⟩,
    ⟨82, [⟨6,246⟩]⟩, ⟨89, [⟨3,243⟩]⟩,
    ⟨94, [⟨0,239⟩]⟩, ⟨99, [⟨0,235⟩]⟩,
    ⟨103, [⟨0,231⟩]⟩, ⟨107, [⟨0,227⟩]⟩,
    ⟨110, [⟨0,222⟩]⟩, ⟨113, [⟨0,218⟩]⟩,
    ⟨115, [⟨0,213⟩]⟩, ⟨117, [⟨0,208⟩]⟩,
    ⟨119, [⟨0,203⟩]⟩, ⟨120, [⟨0,198⟩]⟩,
    ⟨120, [⟨0,193⟩]⟩, ⟨121, [⟨0,187⟩]⟩,
    ⟨120, [⟨0,181⟩]⟩, ⟨119, [⟨0,175⟩]⟩,
    ⟨117, [⟨0,169⟩]⟩, ⟨115, [⟨0,162⟩]⟩,
    ⟨113, [⟨0,155⟩]⟩,
    ⟨110, [⟨0,148⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_192 : Segment quarter 6 192 224 1606 :=
  Segment.checked 192 224 1606 [
    ⟨106, [⟨0,140⟩]⟩, ⟨102, [⟨0,132⟩]⟩,
    ⟨97, [⟨0,123⟩]⟩, ⟨91, [⟨0,114⟩]⟩,
    ⟨84, [⟨0,104⟩]⟩, ⟨76, [⟨0,92⟩]⟩,
    ⟨67, [⟨0,79⟩]⟩, ⟨55, [⟨0,63⟩]⟩,
    ⟨39, [⟨0,42⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment006_224 : Segment quarter 6 224 256 0 :=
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
theorem segment006_256 : Segment quarter 6 256 288 0 :=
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
theorem segment006_288 : Segment quarter 6 288 320 2893 :=
  Segment.checked 288 320 2893 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨16, []⟩,
    ⟨41, [⟨0,44⟩]⟩, ⟨55, [⟨0,63⟩]⟩,
    ⟨66, [⟨0,78⟩]⟩, ⟨74, [⟨0,90⟩]⟩,
    ⟨81, [⟨0,101⟩]⟩, ⟨87, [⟨0,111⟩]⟩,
    ⟨92, [⟨0,120⟩]⟩, ⟨96, [⟨0,128⟩]⟩,
    ⟨100, [⟨0,136⟩]⟩, ⟨103, [⟨0,143⟩]⟩,
    ⟨105, [⟨0,150⟩]⟩, ⟨107, [⟨0,156⟩]⟩,
    ⟨109, [⟨0,163⟩]⟩,
    ⟨109, [⟨0,169⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_320 : Segment quarter 6 320 352 8479 :=
  Segment.checked 320 352 8479 [
    ⟨109, [⟨0,174⟩]⟩, ⟨109, [⟨0,180⟩]⟩,
    ⟨108, [⟨0,185⟩]⟩, ⟨106, [⟨0,190⟩]⟩,
    ⟨104, [⟨0,195⟩]⟩, ⟨102, [⟨0,200⟩]⟩,
    ⟨99, [⟨0,204⟩]⟩, ⟨95, [⟨0,208⟩]⟩,
    ⟨91, [⟨0,213⟩]⟩, ⟨86, [⟨2,217⟩]⟩,
    ⟨81, [⟨6,220⟩]⟩, ⟨74, [⟨8,224⟩]⟩,
    ⟨67, [⟨9,228⟩]⟩, ⟨57, [⟨9,231⟩]⟩,
    ⟨46, [⟨9,234⟩]⟩, ⟨29, [⟨9,238⟩]⟩,
    ⟨0, [⟨9,241⟩]⟩, ⟨0, [⟨9,243⟩]⟩,
    ⟨0, [⟨9,246⟩]⟩, ⟨0, [⟨10,249⟩]⟩,
    ⟨0, [⟨10,251⟩]⟩, ⟨0, [⟨11,253⟩]⟩,
    ⟨0, [⟨13,255⟩]⟩, ⟨0, [⟨14,257⟩]⟩,
    ⟨0, [⟨16,259⟩]⟩, ⟨0, [⟨18,261⟩]⟩,
    ⟨0, [⟨21,263⟩]⟩, ⟨0, [⟨23,264⟩]⟩,
    ⟨0, [⟨26,266⟩]⟩, ⟨0, [⟨29,267⟩]⟩,
    ⟨0, [⟨32,268⟩]⟩,
    ⟨0, [⟨35,269⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_352 : Segment quarter 6 352 384 4035 :=
  Segment.checked 352 384 4035 [
    ⟨0, [⟨38,270⟩]⟩, ⟨0, [⟨42,271⟩]⟩,
    ⟨0, [⟨46,271⟩]⟩, ⟨0, [⟨49,272⟩]⟩,
    ⟨0, [⟨53,272⟩]⟩, ⟨0, [⟨57,272⟩]⟩,
    ⟨0, [⟨61,272⟩]⟩, ⟨0, [⟨66,271⟩]⟩,
    ⟨0, [⟨70,271⟩]⟩, ⟨0, [⟨75,270⟩]⟩,
    ⟨0, [⟨80,269⟩]⟩, ⟨0, [⟨85,268⟩]⟩,
    ⟨0, [⟨90,267⟩]⟩, ⟨0, [⟨95,265⟩]⟩,
    ⟨0, [⟨101,264⟩]⟩, ⟨0, [⟨107,262⟩]⟩,
    ⟨0, [⟨113,259⟩]⟩, ⟨0, [⟨119,256⟩]⟩,
    ⟨0, [⟨126,253⟩]⟩, ⟨0, [⟨133,249⟩]⟩,
    ⟨0, [⟨141,245⟩]⟩, ⟨0, [⟨150,240⟩]⟩,
    ⟨0, [⟨160,233⟩]⟩, ⟨0, [⟨173,223⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_384 : Segment quarter 6 384 416 1722 :=
  Segment.checked 384 416 1722 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,50⟩]⟩, ⟨68, [⟨0,77⟩]⟩,
    ⟨85, [⟨0,96⟩]⟩, ⟨99, [⟨0,113⟩]⟩,
    ⟨111, [⟨0,127⟩]⟩, ⟨123, [⟨0,139⟩]⟩,
    ⟨133, [⟨0,151⟩]⟩,
    ⟨143, [⟨0,162⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_416 : Segment quarter 6 416 448 16391 :=
  Segment.checked 416 448 16391 [
    ⟨151, [⟨0,172⟩]⟩, ⟨160, [⟨0,182⟩]⟩,
    ⟨168, [⟨0,191⟩]⟩, ⟨175, [⟨0,199⟩]⟩,
    ⟨182, [⟨0,208⟩]⟩, ⟨189, [⟨0,216⟩]⟩,
    ⟨195, [⟨0,224⟩]⟩, ⟨201, [⟨0,231⟩]⟩,
    ⟨207, [⟨0,238⟩]⟩, ⟨212, [⟨0,245⟩]⟩,
    ⟨217, [⟨0,252⟩]⟩, ⟨222, [⟨0,259⟩]⟩,
    ⟨227, [⟨0,265⟩]⟩, ⟨231, [⟨0,272⟩]⟩,
    ⟨236, [⟨0,278⟩]⟩, ⟨239, [⟨0,284⟩]⟩,
    ⟨243, [⟨0,290⟩]⟩, ⟨246, [⟨0,296⟩]⟩,
    ⟨250, [⟨0,302⟩]⟩, ⟨253, [⟨0,307⟩]⟩,
    ⟨255, [⟨0,313⟩]⟩, ⟨258, [⟨0,318⟩]⟩,
    ⟨260, [⟨0,324⟩]⟩, ⟨262, [⟨0,329⟩]⟩,
    ⟨264, [⟨0,334⟩]⟩, ⟨266, [⟨0,339⟩]⟩,
    ⟨267, [⟨0,344⟩]⟩, ⟨269, [⟨0,349⟩]⟩,
    ⟨270, [⟨0,354⟩]⟩, ⟨270, [⟨0,358⟩]⟩,
    ⟨271, [⟨0,363⟩]⟩,
    ⟨271, [⟨0,368⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_448 : Segment quarter 6 448 480 21404 :=
  Segment.checked 448 480 21404 [
    ⟨271, [⟨0,372⟩]⟩, ⟨271, [⟨0,360⟩, ⟨360,377⟩]⟩,
    ⟨271, [⟨0,360⟩, ⟨360,381⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,385⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,389⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,394⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,398⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,402⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,406⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,410⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,413⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,417⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,421⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,424⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨244, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,453⟩]⟩, ⟨219, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨214, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨210, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨206, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨201, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨196, [⟨0,192⟩, ⟨192,470⟩]⟩, ⟨191, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨186, [⟨0,192⟩, ⟨192,475⟩]⟩,
    ⟨181, [⟨0,192⟩, ⟨192,477⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment006_480 : Segment quarter 6 480 512 18008 :=
  Segment.checked 480 512 18008 [
    ⟨175, [⟨0,192⟩, ⟨192,479⟩]⟩, ⟨170, [⟨0,192⟩, ⟨192,481⟩]⟩,
    ⟨164, [⟨0,192⟩, ⟨192,483⟩]⟩, ⟨159, [⟨0,192⟩, ⟨192,485⟩]⟩,
    ⟨153, [⟨0,192⟩, ⟨192,487⟩]⟩, ⟨147, [⟨0,192⟩, ⟨192,489⟩]⟩,
    ⟨141, [⟨0,192⟩, ⟨192,491⟩]⟩, ⟨135, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨129, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨123, [⟨0,96⟩, ⟨96,496⟩]⟩,
    ⟨116, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨110, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨104, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨97, [⟨0,96⟩, ⟨96,501⟩]⟩,
    ⟨90, [⟨0,96⟩, ⟨96,503⟩]⟩, ⟨84, [⟨0,96⟩, ⟨96,504⟩]⟩,
    ⟨77, [⟨0,48⟩, ⟨48,505⟩]⟩, ⟨70, [⟨0,48⟩, ⟨48,506⟩]⟩,
    ⟨63, [⟨33,507⟩]⟩, ⟨56, [⟨38,507⟩]⟩,
    ⟨49, [⟨40,508⟩]⟩, ⟨42, [⟨42,509⟩]⟩,
    ⟨35, [⟨42,509⟩]⟩, ⟨28, [⟨42,510⟩]⟩,
    ⟨21, [⟨42,510⟩]⟩, ⟨13, [⟨42,511⟩]⟩,
    ⟨1, [⟨43,511⟩]⟩, ⟨0, [⟨43,511⟩]⟩,
    ⟨0, [⟨44,511⟩]⟩, ⟨0, [⟨45,511⟩]⟩,
    ⟨2, [⟨46,511⟩]⟩,
    ⟨13, [⟨47,511⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row006 : Segment quarter 6 0 512 147069 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment006_000 segment006_032) (Segment.join segment006_064 segment006_096)) (Segment.join (Segment.join segment006_128 segment006_160) (Segment.join segment006_192 segment006_224))) (Segment.join (Segment.join (Segment.join segment006_256 segment006_288) (Segment.join segment006_320 segment006_352)) (Segment.join (Segment.join segment006_384 segment006_416) (Segment.join segment006_448 segment006_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_000 : Segment quarter 7 0 32 19430 :=
  Segment.checked 0 32 19430 [
    ⟨24, [⟨50,510⟩]⟩, ⟨31, [⟨51,510⟩]⟩,
    ⟨39, [⟨52,509⟩]⟩, ⟨46, [⟨52,509⟩]⟩,
    ⟨53, [⟨52,508⟩]⟩, ⟨60, [⟨52,507⟩]⟩,
    ⟨67, [⟨0,26⟩, ⟨49,507⟩]⟩, ⟨74, [⟨0,48⟩, ⟨48,506⟩]⟩,
    ⟨80, [⟨0,48⟩, ⟨48,96⟩, ⟨96,505⟩]⟩, ⟨87, [⟨0,48⟩, ⟨48,96⟩, ⟨96,504⟩]⟩,
    ⟨94, [⟨0,48⟩, ⟨48,96⟩, ⟨96,503⟩]⟩, ⟨100, [⟨0,96⟩, ⟨96,501⟩]⟩,
    ⟨107, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨113, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨120, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨126, [⟨0,96⟩, ⟨96,496⟩]⟩,
    ⟨132, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨139, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨145, [⟨0,96⟩, ⟨96,491⟩]⟩, ⟨151, [⟨0,96⟩, ⟨96,489⟩]⟩,
    ⟨156, [⟨0,96⟩, ⟨96,487⟩]⟩, ⟨162, [⟨0,96⟩, ⟨96,485⟩]⟩,
    ⟨168, [⟨0,96⟩, ⟨96,483⟩]⟩, ⟨173, [⟨0,192⟩, ⟨192,481⟩]⟩,
    ⟨179, [⟨0,192⟩, ⟨192,479⟩]⟩, ⟨184, [⟨0,192⟩, ⟨192,477⟩]⟩,
    ⟨189, [⟨0,192⟩, ⟨192,475⟩]⟩, ⟨195, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨200, [⟨0,192⟩, ⟨192,470⟩]⟩, ⟨204, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨209, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨214, [⟨0,192⟩, ⟨192,462⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_032 : Segment quarter 7 32 64 21277 :=
  Segment.checked 32 64 21277 [
    ⟨218, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,457⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,429⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,422⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,418⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,414⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,411⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,407⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,403⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,399⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,395⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,391⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,387⟩]⟩,
    ⟨275, [⟨0,336⟩, ⟨336,383⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,378⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,374⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,369⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,365⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,360⟩]⟩,
    ⟨274, [⟨0,348⟩, ⟨348,356⟩]⟩, ⟨274, [⟨0,351⟩]⟩,
    ⟨272, [⟨0,346⟩]⟩,
    ⟨271, [⟨0,342⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_064 : Segment quarter 7 64 96 14208 :=
  Segment.checked 64 96 14208 [
    ⟨269, [⟨0,337⟩]⟩, ⟨268, [⟨0,332⟩]⟩,
    ⟨266, [⟨0,327⟩]⟩, ⟨263, [⟨0,321⟩]⟩,
    ⟨261, [⟨0,316⟩]⟩, ⟨258, [⟨0,311⟩]⟩,
    ⟨256, [⟨0,305⟩]⟩, ⟨252, [⟨0,300⟩]⟩,
    ⟨249, [⟨0,294⟩]⟩, ⟨246, [⟨0,288⟩]⟩,
    ⟨242, [⟨0,283⟩]⟩, ⟨238, [⟨0,277⟩]⟩,
    ⟨234, [⟨0,271⟩]⟩, ⟨229, [⟨0,264⟩]⟩,
    ⟨225, [⟨0,258⟩]⟩, ⟨220, [⟨0,251⟩]⟩,
    ⟨215, [⟨0,245⟩]⟩, ⟨209, [⟨0,238⟩]⟩,
    ⟨203, [⟨0,231⟩]⟩, ⟨197, [⟨0,224⟩]⟩,
    ⟨191, [⟨0,216⟩]⟩, ⟨184, [⟨0,208⟩]⟩,
    ⟨177, [⟨0,200⟩]⟩, ⟨170, [⟨0,192⟩]⟩,
    ⟨162, [⟨0,183⟩]⟩, ⟨154, [⟨0,174⟩]⟩,
    ⟨145, [⟨0,164⟩]⟩, ⟨136, [⟨0,154⟩]⟩,
    ⟨126, [⟨0,142⟩]⟩, ⟨115, [⟨0,130⟩]⟩,
    ⟨103, [⟨0,117⟩]⟩,
    ⟨90, [⟨0,102⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_096 : Segment quarter 7 96 128 878 :=
  Segment.checked 96 128 878 [
    ⟨74, [⟨0,84⟩]⟩, ⟨54, [⟨0,61⟩]⟩,
    ⟨21, [⟨0,22⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨191,241⟩]⟩, ⟨0, [⟨179,251⟩]⟩,
    ⟨0, [⟨168,258⟩]⟩, ⟨0, [⟨160,264⟩]⟩,
    ⟨0, [⟨152,269⟩]⟩,
    ⟨0, [⟨144,273⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_128 : Segment quarter 7 128 160 7264 :=
  Segment.checked 128 160 7264 [
    ⟨0, [⟨137,276⟩]⟩, ⟨0, [⟨131,280⟩]⟩,
    ⟨0, [⟨125,282⟩]⟩, ⟨0, [⟨119,285⟩]⟩,
    ⟨0, [⟨113,287⟩]⟩, ⟨0, [⟨108,289⟩]⟩,
    ⟨0, [⟨102,291⟩]⟩, ⟨0, [⟨97,292⟩]⟩,
    ⟨0, [⟨92,293⟩]⟩, ⟨0, [⟨87,295⟩]⟩,
    ⟨0, [⟨83,296⟩]⟩, ⟨0, [⟨78,296⟩]⟩,
    ⟨0, [⟨74,297⟩]⟩, ⟨0, [⟨69,297⟩]⟩,
    ⟨0, [⟨65,298⟩]⟩, ⟨0, [⟨61,298⟩]⟩,
    ⟨0, [⟨57,298⟩]⟩, ⟨0, [⟨53,298⟩]⟩,
    ⟨0, [⟨49,297⟩]⟩, ⟨0, [⟨46,297⟩]⟩,
    ⟨0, [⟨42,296⟩]⟩, ⟨0, [⟨39,296⟩]⟩,
    ⟨0, [⟨36,295⟩]⟩, ⟨0, [⟨33,294⟩]⟩,
    ⟨0, [⟨30,293⟩]⟩, ⟨0, [⟨27,292⟩]⟩,
    ⟨0, [⟨24,290⟩]⟩, ⟨0, [⟨21,289⟩]⟩,
    ⟨0, [⟨19,287⟩]⟩, ⟨0, [⟨17,286⟩]⟩,
    ⟨0, [⟨15,284⟩]⟩,
    ⟨0, [⟨13,282⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_160 : Segment quarter 7 160 192 9641 :=
  Segment.checked 160 192 9641 [
    ⟨0, [⟨12,280⟩]⟩, ⟨0, [⟨10,278⟩]⟩,
    ⟨0, [⟨9,275⟩]⟩, ⟨0, [⟨9,273⟩]⟩,
    ⟨0, [⟨9,271⟩]⟩, ⟨0, [⟨9,268⟩]⟩,
    ⟨0, [⟨9,265⟩]⟩, ⟨37, [⟨9,262⟩]⟩,
    ⟨52, [⟨9,259⟩]⟩, ⟨63, [⟨8,256⟩]⟩,
    ⟨72, [⟨8,253⟩]⟩, ⟨80, [⟨7,249⟩]⟩,
    ⟨87, [⟨4,246⟩]⟩, ⟨93, [⟨0,242⟩]⟩,
    ⟨98, [⟨0,238⟩]⟩, ⟨102, [⟨0,234⟩]⟩,
    ⟨106, [⟨0,230⟩]⟩, ⟨110, [⟨0,226⟩]⟩,
    ⟨113, [⟨0,221⟩]⟩, ⟨115, [⟨0,217⟩]⟩,
    ⟨117, [⟨0,212⟩]⟩, ⟨119, [⟨0,207⟩]⟩,
    ⟨120, [⟨0,202⟩]⟩, ⟨121, [⟨0,197⟩]⟩,
    ⟨121, [⟨0,191⟩]⟩, ⟨121, [⟨0,185⟩]⟩,
    ⟨120, [⟨0,179⟩]⟩, ⟨119, [⟨0,173⟩]⟩,
    ⟨117, [⟨0,167⟩]⟩, ⟨115, [⟨0,160⟩]⟩,
    ⟨112, [⟨0,153⟩]⟩,
    ⟨109, [⟨0,145⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_192 : Segment quarter 7 192 224 1528 :=
  Segment.checked 192 224 1528 [
    ⟨105, [⟨0,137⟩]⟩, ⟨100, [⟨0,129⟩]⟩,
    ⟨95, [⟨0,120⟩]⟩, ⟨89, [⟨0,110⟩]⟩,
    ⟨82, [⟨0,99⟩]⟩, ⟨73, [⟨0,87⟩]⟩,
    ⟨63, [⟨0,73⟩]⟩, ⟨50, [⟨0,56⟩]⟩,
    ⟨30, [⟨0,30⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment007_224 : Segment quarter 7 224 256 0 :=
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
theorem segment007_256 : Segment quarter 7 256 288 0 :=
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
theorem segment007_288 : Segment quarter 7 288 320 3001 :=
  Segment.checked 288 320 3001 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨29, [⟨0,26⟩]⟩,
    ⟨47, [⟨0,52⟩]⟩, ⟨59, [⟨0,69⟩]⟩,
    ⟨69, [⟨0,83⟩]⟩, ⟨77, [⟨0,94⟩]⟩,
    ⟨83, [⟨0,105⟩]⟩, ⟨89, [⟨0,114⟩]⟩,
    ⟨93, [⟨0,123⟩]⟩, ⟨97, [⟨0,131⟩]⟩,
    ⟨101, [⟨0,138⟩]⟩, ⟨103, [⟨0,145⟩]⟩,
    ⟨106, [⟨0,152⟩]⟩, ⟨107, [⟨0,158⟩]⟩,
    ⟨108, [⟨0,164⟩]⟩,
    ⟨109, [⟨0,170⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_320 : Segment quarter 7 320 352 8370 :=
  Segment.checked 320 352 8370 [
    ⟨108, [⟨0,176⟩]⟩, ⟨107, [⟨0,181⟩]⟩,
    ⟨106, [⟨0,186⟩]⟩, ⟨104, [⟨0,191⟩]⟩,
    ⟨102, [⟨0,196⟩]⟩, ⟨99, [⟨0,201⟩]⟩,
    ⟨96, [⟨0,205⟩]⟩, ⟨92, [⟨0,209⟩]⟩,
    ⟨88, [⟨0,213⟩]⟩, ⟨82, [⟨6,217⟩]⟩,
    ⟨76, [⟨7,221⟩]⟩, ⟨69, [⟨8,225⟩]⟩,
    ⟨60, [⟨9,228⟩]⟩, ⟨50, [⟨9,231⟩]⟩,
    ⟨35, [⟨9,235⟩]⟩, ⟨0, [⟨9,238⟩]⟩,
    ⟨0, [⟨9,241⟩]⟩, ⟨0, [⟨9,243⟩]⟩,
    ⟨0, [⟨9,246⟩]⟩, ⟨0, [⟨10,248⟩]⟩,
    ⟨0, [⟨11,251⟩]⟩, ⟨0, [⟨12,253⟩]⟩,
    ⟨0, [⟨14,255⟩]⟩, ⟨0, [⟨15,257⟩]⟩,
    ⟨0, [⟨18,259⟩]⟩, ⟨0, [⟨20,260⟩]⟩,
    ⟨0, [⟨22,262⟩]⟩, ⟨0, [⟨25,263⟩]⟩,
    ⟨0, [⟨28,265⟩]⟩, ⟨0, [⟨31,266⟩]⟩,
    ⟨0, [⟨34,267⟩]⟩,
    ⟨0, [⟨37,268⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_352 : Segment quarter 7 352 384 3793 :=
  Segment.checked 352 384 3793 [
    ⟨0, [⟨41,268⟩]⟩, ⟨0, [⟨44,269⟩]⟩,
    ⟨0, [⟨48,269⟩]⟩, ⟨0, [⟨52,270⟩]⟩,
    ⟨0, [⟨56,270⟩]⟩, ⟨0, [⟨60,270⟩]⟩,
    ⟨0, [⟨65,270⟩]⟩, ⟨0, [⟨69,269⟩]⟩,
    ⟨0, [⟨74,268⟩]⟩, ⟨0, [⟨79,268⟩]⟩,
    ⟨0, [⟨83,267⟩]⟩, ⟨0, [⟨89,265⟩]⟩,
    ⟨0, [⟨94,264⟩]⟩, ⟨0, [⟨100,262⟩]⟩,
    ⟨0, [⟨105,260⟩]⟩, ⟨0, [⟨111,258⟩]⟩,
    ⟨0, [⟨118,255⟩]⟩, ⟨0, [⟨125,252⟩]⟩,
    ⟨0, [⟨132,248⟩]⟩, ⟨0, [⟨140,244⟩]⟩,
    ⟨0, [⟨149,238⟩]⟩, ⟨0, [⟨159,232⟩]⟩,
    ⟨0, [⟨172,222⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_384 : Segment quarter 7 384 416 1861 :=
  Segment.checked 384 416 1861 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨21, [⟨0,22⟩]⟩,
    ⟨55, [⟨0,62⟩]⟩, ⟨75, [⟨0,85⟩]⟩,
    ⟨91, [⟨0,103⟩]⟩, ⟨104, [⟨0,119⟩]⟩,
    ⟨116, [⟨0,132⟩]⟩, ⟨127, [⟨0,144⟩]⟩,
    ⟨137, [⟨0,156⟩]⟩,
    ⟨146, [⟨0,166⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_416 : Segment quarter 7 416 448 16526 :=
  Segment.checked 416 448 16526 [
    ⟨155, [⟨0,176⟩]⟩, ⟨163, [⟨0,185⟩]⟩,
    ⟨171, [⟨0,194⟩]⟩, ⟨178, [⟨0,203⟩]⟩,
    ⟨185, [⟨0,211⟩]⟩, ⟨191, [⟨0,219⟩]⟩,
    ⟨198, [⟨0,227⟩]⟩, ⟨204, [⟨0,234⟩]⟩,
    ⟨209, [⟨0,241⟩]⟩, ⟨214, [⟨0,248⟩]⟩,
    ⟨219, [⟨0,255⟩]⟩, ⟨224, [⟨0,262⟩]⟩,
    ⟨229, [⟨0,268⟩]⟩, ⟨233, [⟨0,274⟩]⟩,
    ⟨237, [⟨0,281⟩]⟩, ⟨241, [⟨0,287⟩]⟩,
    ⟨244, [⟨0,293⟩]⟩, ⟨248, [⟨0,298⟩]⟩,
    ⟨251, [⟨0,304⟩]⟩, ⟨254, [⟨0,310⟩]⟩,
    ⟨256, [⟨0,315⟩]⟩, ⟨259, [⟨0,321⟩]⟩,
    ⟨261, [⟨0,326⟩]⟩, ⟨263, [⟨0,331⟩]⟩,
    ⟨265, [⟨0,336⟩]⟩, ⟨266, [⟨0,341⟩]⟩,
    ⟨268, [⟨0,346⟩]⟩, ⟨269, [⟨0,351⟩]⟩,
    ⟨270, [⟨0,356⟩]⟩, ⟨270, [⟨0,361⟩]⟩,
    ⟨271, [⟨0,365⟩]⟩,
    ⟨271, [⟨0,370⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_448 : Segment quarter 7 448 480 21398 :=
  Segment.checked 448 480 21398 [
    ⟨271, [⟨0,373⟩, ⟨373,374⟩]⟩, ⟨270, [⟨0,372⟩, ⟨372,379⟩]⟩,
    ⟨270, [⟨0,360⟩, ⟨360,383⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,387⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,391⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,396⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,400⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,404⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,408⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,411⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,415⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,419⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,422⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,426⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨212, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨208, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨203, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨198, [⟨0,192⟩, ⟨192,468⟩]⟩,
    ⟨193, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨188, [⟨0,192⟩, ⟨192,473⟩]⟩,
    ⟨183, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨178, [⟨0,192⟩, ⟨192,478⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment007_480 : Segment quarter 7 480 512 17914 :=
  Segment.checked 480 512 17914 [
    ⟨172, [⟨0,192⟩, ⟨192,480⟩]⟩, ⟨167, [⟨0,192⟩, ⟨192,482⟩]⟩,
    ⟨161, [⟨0,192⟩, ⟨192,484⟩]⟩, ⟨156, [⟨0,192⟩, ⟨192,486⟩]⟩,
    ⟨150, [⟨0,192⟩, ⟨192,488⟩]⟩, ⟨144, [⟨0,192⟩, ⟨192,490⟩]⟩,
    ⟨138, [⟨0,192⟩, ⟨192,492⟩]⟩, ⟨132, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨126, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨119, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨113, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨107, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨100, [⟨0,96⟩, ⟨96,501⟩]⟩, ⟨93, [⟨0,96⟩, ⟨96,502⟩]⟩,
    ⟨87, [⟨0,96⟩, ⟨96,503⟩]⟩, ⟨80, [⟨0,96⟩, ⟨96,504⟩]⟩,
    ⟨73, [⟨0,48⟩, ⟨48,505⟩]⟩, ⟨66, [⟨24,506⟩]⟩,
    ⟨60, [⟨35,507⟩]⟩, ⟨53, [⟨39,508⟩]⟩,
    ⟨46, [⟨40,508⟩]⟩, ⟨38, [⟨41,509⟩]⟩,
    ⟨31, [⟨42,510⟩]⟩, ⟨24, [⟨42,510⟩]⟩,
    ⟨16, [⟨42,511⟩]⟩, ⟨7, [⟨42,511⟩]⟩,
    ⟨0, [⟨42,511⟩]⟩, ⟨0, [⟨43,511⟩]⟩,
    ⟨0, [⟨44,511⟩]⟩, ⟨0, [⟨45,511⟩]⟩,
    ⟨8, [⟨47,511⟩]⟩,
    ⟨17, [⟨48,511⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row007 : Segment quarter 7 0 512 147089 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment007_000 segment007_032) (Segment.join segment007_064 segment007_096)) (Segment.join (Segment.join segment007_128 segment007_160) (Segment.join segment007_192 segment007_224))) (Segment.join (Segment.join (Segment.join segment007_256 segment007_288) (Segment.join segment007_320 segment007_352)) (Segment.join (Segment.join segment007_384 segment007_416) (Segment.join segment007_448 segment007_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(0:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+0
  have hk0 : 0 ≤ k := by dsimp [k]; omega
  have hk1 : k < 8 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row000,by decide⟩
    · exact ⟨_,row001,by decide⟩
    · exact ⟨_,row002,by decide⟩
    · exact ⟨_,row003,by decide⟩
    · exact ⟨_,row004,by decide⟩
    · exact ⟨_,row005,by decide⟩
    · exact ⟨_,row006,by decide⟩
    · exact ⟨_,row007,by decide⟩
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

