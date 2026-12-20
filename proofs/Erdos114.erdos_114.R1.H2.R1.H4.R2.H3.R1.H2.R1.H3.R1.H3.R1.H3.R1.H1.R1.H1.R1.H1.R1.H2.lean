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
theorem segment008_000 : Segment quarter 8 0 32 19531 :=
  Segment.checked 0 32 19531 [
    ⟨28, [⟨51,510⟩]⟩, ⟨35, [⟨52,510⟩]⟩,
    ⟨42, [⟨53,509⟩]⟩, ⟨49, [⟨53,508⟩]⟩,
    ⟨56, [⟨53,508⟩]⟩, ⟨63, [⟨0,18⟩, ⟨52,507⟩]⟩,
    ⟨70, [⟨0,37⟩, ⟨46,96⟩, ⟨96,506⟩]⟩, ⟨77, [⟨0,48⟩, ⟨48,96⟩, ⟨96,505⟩]⟩,
    ⟨84, [⟨0,48⟩, ⟨48,96⟩, ⟨96,504⟩]⟩, ⟨91, [⟨0,48⟩, ⟨48,96⟩, ⟨96,503⟩]⟩,
    ⟨97, [⟨0,96⟩, ⟨96,502⟩]⟩, ⟨104, [⟨0,96⟩, ⟨96,501⟩]⟩,
    ⟨110, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨117, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨123, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨129, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨136, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨142, [⟨0,96⟩, ⟨96,492⟩]⟩,
    ⟨148, [⟨0,96⟩, ⟨96,490⟩]⟩, ⟨154, [⟨0,96⟩, ⟨96,488⟩]⟩,
    ⟨160, [⟨0,96⟩, ⟨96,486⟩]⟩, ⟨165, [⟨0,96⟩, ⟨96,484⟩]⟩,
    ⟨171, [⟨0,192⟩, ⟨192,482⟩]⟩, ⟨176, [⟨0,192⟩, ⟨192,480⟩]⟩,
    ⟨182, [⟨0,192⟩, ⟨192,478⟩]⟩, ⟨187, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨192,473⟩]⟩, ⟨197, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨202, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨207, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨212, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,461⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment008_032 : Segment quarter 8 32 64 21251 :=
  Segment.checked 32 64 21251 [
    ⟨221, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨244, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,427⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,409⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,405⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,397⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,393⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,389⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,385⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,380⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,376⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,372⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,367⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,363⟩]⟩, ⟨275, [⟨0,348⟩, ⟨348,358⟩]⟩,
    ⟨274, [⟨0,348⟩, ⟨348,354⟩]⟩, ⟨273, [⟨0,349⟩]⟩,
    ⟨272, [⟨0,344⟩]⟩,
    ⟨271, [⟨0,339⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment008_064 : Segment quarter 8 64 96 14026 :=
  Segment.checked 64 96 14026 [
    ⟨269, [⟨0,334⟩]⟩, ⟨267, [⟨0,329⟩]⟩,
    ⟨265, [⟨0,324⟩]⟩, ⟨263, [⟨0,319⟩]⟩,
    ⟨260, [⟨0,314⟩]⟩, ⟨257, [⟨0,308⟩]⟩,
    ⟨254, [⟨0,303⟩]⟩, ⟨251, [⟨0,297⟩]⟩,
    ⟨248, [⟨0,292⟩]⟩, ⟨244, [⟨0,286⟩]⟩,
    ⟨240, [⟨0,280⟩]⟩, ⟨236, [⟨0,274⟩]⟩,
    ⟨232, [⟨0,268⟩]⟩, ⟨228, [⟨0,261⟩]⟩,
    ⟨223, [⟨0,255⟩]⟩, ⟨218, [⟨0,248⟩]⟩,
    ⟨212, [⟨0,242⟩]⟩, ⟨207, [⟨0,235⟩]⟩,
    ⟨201, [⟨0,228⟩]⟩, ⟨195, [⟨0,220⟩]⟩,
    ⟨188, [⟨0,213⟩]⟩, ⟨182, [⟨0,205⟩]⟩,
    ⟨174, [⟨0,197⟩]⟩, ⟨167, [⟨0,188⟩]⟩,
    ⟨159, [⟨0,179⟩]⟩, ⟨151, [⟨0,170⟩]⟩,
    ⟨142, [⟨0,160⟩]⟩, ⟨132, [⟨0,149⟩]⟩,
    ⟨122, [⟨0,138⟩]⟩, ⟨110, [⟨0,125⟩]⟩,
    ⟨98, [⟨0,111⟩]⟩,
    ⟨84, [⟨0,95⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment008_096 : Segment quarter 8 96 128 937 :=
  Segment.checked 96 128 937 [
    ⟨67, [⟨0,76⟩]⟩, ⟨44, [⟨0,49⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨193,243⟩]⟩,
    ⟨0, [⟨180,253⟩]⟩, ⟨0, [⟨170,260⟩]⟩,
    ⟨0, [⟨161,265⟩]⟩, ⟨0, [⟨153,270⟩]⟩,
    ⟨0, [⟨146,274⟩]⟩,
    ⟨0, [⟨139,278⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment008_128 : Segment quarter 8 128 160 7421 :=
  Segment.checked 128 160 7421 [
    ⟨0, [⟨132,281⟩]⟩, ⟨0, [⟨126,284⟩]⟩,
    ⟨0, [⟨120,286⟩]⟩, ⟨0, [⟨114,288⟩]⟩,
    ⟨0, [⟨109,290⟩]⟩, ⟨0, [⟨104,292⟩]⟩,
    ⟨0, [⟨98,294⟩]⟩, ⟨0, [⟨93,295⟩]⟩,
    ⟨0, [⟨89,296⟩]⟩, ⟨0, [⟨84,297⟩]⟩,
    ⟨0, [⟨79,298⟩]⟩, ⟨0, [⟨75,299⟩]⟩,
    ⟨0, [⟨70,299⟩]⟩, ⟨0, [⟨66,300⟩]⟩,
    ⟨0, [⟨62,300⟩]⟩, ⟨0, [⟨58,300⟩]⟩,
    ⟨0, [⟨54,300⟩]⟩, ⟨0, [⟨50,299⟩]⟩,
    ⟨0, [⟨47,299⟩]⟩, ⟨0, [⟨43,298⟩]⟩,
    ⟨0, [⟨40,298⟩]⟩, ⟨0, [⟨37,297⟩]⟩,
    ⟨0, [⟨33,296⟩]⟩, ⟨0, [⟨30,295⟩]⟩,
    ⟨0, [⟨28,294⟩]⟩, ⟨0, [⟨25,292⟩]⟩,
    ⟨0, [⟨22,291⟩]⟩, ⟨0, [⟨20,289⟩]⟩,
    ⟨0, [⟨17,288⟩]⟩, ⟨0, [⟨15,286⟩]⟩,
    ⟨0, [⟨14,284⟩]⟩,
    ⟨0, [⟨12,282⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment008_160 : Segment quarter 8 160 192 9717 :=
  Segment.checked 160 192 9717 [
    ⟨0, [⟨11,280⟩]⟩, ⟨0, [⟨10,278⟩]⟩,
    ⟨0, [⟨9,276⟩]⟩, ⟨0, [⟨9,273⟩]⟩,
    ⟨0, [⟨9,271⟩]⟩, ⟨0, [⟨9,268⟩]⟩,
    ⟨30, [⟨9,265⟩]⟩, ⟨47, [⟨9,262⟩]⟩,
    ⟨60, [⟨8,259⟩]⟩, ⟨70, [⟨8,256⟩]⟩,
    ⟨78, [⟨7,252⟩]⟩, ⟨85, [⟨5,249⟩]⟩,
    ⟨91, [⟨0,245⟩]⟩, ⟨97, [⟨0,241⟩]⟩,
    ⟨101, [⟨0,237⟩]⟩, ⟨105, [⟨0,233⟩]⟩,
    ⟨109, [⟨0,229⟩]⟩, ⟨112, [⟨0,225⟩]⟩,
    ⟨115, [⟨0,220⟩]⟩, ⟨117, [⟨0,216⟩]⟩,
    ⟨119, [⟨0,211⟩]⟩, ⟨121, [⟨0,206⟩]⟩,
    ⟨122, [⟨0,200⟩]⟩, ⟨122, [⟨0,195⟩]⟩,
    ⟨122, [⟨0,189⟩]⟩, ⟨122, [⟨0,184⟩]⟩,
    ⟨121, [⟨0,178⟩]⟩, ⟨119, [⟨0,171⟩]⟩,
    ⟨117, [⟨0,165⟩]⟩, ⟨114, [⟨0,158⟩]⟩,
    ⟨111, [⟨0,150⟩]⟩,
    ⟨108, [⟨0,143⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment008_192 : Segment quarter 8 192 224 1428 :=
  Segment.checked 192 224 1428 [
    ⟨103, [⟨0,135⟩]⟩, ⟨99, [⟨0,126⟩]⟩,
    ⟨93, [⟨0,117⟩]⟩, ⟨86, [⟨0,106⟩]⟩,
    ⟨79, [⟨0,95⟩]⟩, ⟨69, [⟨0,82⟩]⟩,
    ⟨58, [⟨0,67⟩]⟩, ⟨43, [⟨0,48⟩]⟩,
    ⟨17, [⟨0,5⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment008_224 : Segment quarter 8 224 256 0 :=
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
theorem segment008_256 : Segment quarter 8 256 288 0 :=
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
theorem segment008_288 : Segment quarter 8 288 320 3084 :=
  Segment.checked 288 320 3084 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨37, [⟨0,38⟩]⟩,
    ⟨52, [⟨0,59⟩]⟩, ⟨63, [⟨0,75⟩]⟩,
    ⟨72, [⟨0,87⟩]⟩, ⟨79, [⟨0,98⟩]⟩,
    ⟨85, [⟨0,108⟩]⟩, ⟨90, [⟨0,117⟩]⟩,
    ⟨95, [⟨0,125⟩]⟩, ⟨98, [⟨0,133⟩]⟩,
    ⟨101, [⟨0,140⟩]⟩, ⟨104, [⟨0,147⟩]⟩,
    ⟨106, [⟨0,154⟩]⟩, ⟨107, [⟨0,160⟩]⟩,
    ⟨108, [⟨0,166⟩]⟩,
    ⟨108, [⟨0,172⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment008_320 : Segment quarter 8 320 352 8275 :=
  Segment.checked 320 352 8275 [
    ⟨107, [⟨0,177⟩]⟩, ⟨106, [⟨0,183⟩]⟩,
    ⟨104, [⟨0,188⟩]⟩, ⟨102, [⟨0,192⟩]⟩,
    ⟨100, [⟨0,197⟩]⟩, ⟨97, [⟨0,202⟩]⟩,
    ⟨93, [⟨0,206⟩]⟩, ⟨89, [⟨0,210⟩]⟩,
    ⟨84, [⟨5,214⟩]⟩, ⟨78, [⟨7,218⟩]⟩,
    ⟨71, [⟨8,222⟩]⟩, ⟨63, [⟨9,225⟩]⟩,
    ⟨53, [⟨9,228⟩]⟩, ⟨41, [⟨9,232⟩]⟩,
    ⟨20, [⟨9,235⟩]⟩, ⟨0, [⟨9,238⟩]⟩,
    ⟨0, [⟨9,241⟩]⟩, ⟨0, [⟨9,243⟩]⟩,
    ⟨0, [⟨10,246⟩]⟩, ⟨0, [⟨11,248⟩]⟩,
    ⟨0, [⟨12,250⟩]⟩, ⟨0, [⟨13,252⟩]⟩,
    ⟨0, [⟨15,254⟩]⟩, ⟨0, [⟨17,256⟩]⟩,
    ⟨0, [⟨19,258⟩]⟩, ⟨0, [⟨22,260⟩]⟩,
    ⟨0, [⟨24,261⟩]⟩, ⟨0, [⟨27,262⟩]⟩,
    ⟨0, [⟨30,264⟩]⟩, ⟨0, [⟨33,265⟩]⟩,
    ⟨0, [⟨36,266⟩]⟩,
    ⟨0, [⟨40,266⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment008_352 : Segment quarter 8 352 384 3555 :=
  Segment.checked 352 384 3555 [
    ⟨0, [⟨43,267⟩]⟩, ⟨0, [⟨47,267⟩]⟩,
    ⟨0, [⟨51,268⟩]⟩, ⟨0, [⟨55,268⟩]⟩,
    ⟨0, [⟨59,268⟩]⟩, ⟨0, [⟨63,268⟩]⟩,
    ⟨0, [⟨68,267⟩]⟩, ⟨0, [⟨73,267⟩]⟩,
    ⟨0, [⟨77,266⟩]⟩, ⟨0, [⟨82,265⟩]⟩,
    ⟨0, [⟨87,264⟩]⟩, ⟨0, [⟨93,262⟩]⟩,
    ⟨0, [⟨98,260⟩]⟩, ⟨0, [⟨104,258⟩]⟩,
    ⟨0, [⟨110,256⟩]⟩, ⟨0, [⟨117,253⟩]⟩,
    ⟨0, [⟨123,250⟩]⟩, ⟨0, [⟨131,247⟩]⟩,
    ⟨0, [⟨139,242⟩]⟩, ⟨0, [⟨147,237⟩]⟩,
    ⟨0, [⟨158,230⟩]⟩, ⟨0, [⟨171,221⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment008_384 : Segment quarter 8 384 416 1990 :=
  Segment.checked 384 416 1990 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨64, [⟨0,72⟩]⟩, ⟨82, [⟨0,93⟩]⟩,
    ⟨96, [⟨0,110⟩]⟩, ⟨109, [⟨0,124⟩]⟩,
    ⟨121, [⟨0,137⟩]⟩, ⟨131, [⟨0,149⟩]⟩,
    ⟨141, [⟨0,160⟩]⟩,
    ⟨150, [⟨0,170⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment008_416 : Segment quarter 8 416 448 16654 :=
  Segment.checked 416 448 16654 [
    ⟨158, [⟨0,180⟩]⟩, ⟨166, [⟨0,189⟩]⟩,
    ⟨174, [⟨0,198⟩]⟩, ⟨181, [⟨0,206⟩]⟩,
    ⟨188, [⟨0,215⟩]⟩, ⟨194, [⟨0,222⟩]⟩,
    ⟨200, [⟨0,230⟩]⟩, ⟨206, [⟨0,237⟩]⟩,
    ⟨211, [⟨0,244⟩]⟩, ⟨216, [⟨0,251⟩]⟩,
    ⟨221, [⟨0,258⟩]⟩, ⟨226, [⟨0,265⟩]⟩,
    ⟨230, [⟨0,271⟩]⟩, ⟨235, [⟨0,277⟩]⟩,
    ⟨238, [⟨0,283⟩]⟩, ⟨242, [⟨0,289⟩]⟩,
    ⟨246, [⟨0,295⟩]⟩, ⟨249, [⟨0,301⟩]⟩,
    ⟨252, [⟨0,307⟩]⟩, ⟨255, [⟨0,312⟩]⟩,
    ⟨257, [⟨0,318⟩]⟩, ⟨259, [⟨0,323⟩]⟩,
    ⟨262, [⟨0,328⟩]⟩, ⟨263, [⟨0,333⟩]⟩,
    ⟨265, [⟨0,338⟩]⟩, ⟨267, [⟨0,343⟩]⟩,
    ⟨268, [⟨0,348⟩]⟩, ⟨269, [⟨0,353⟩]⟩,
    ⟨270, [⟨0,358⟩]⟩, ⟨270, [⟨0,363⟩]⟩,
    ⟨271, [⟨0,367⟩]⟩,
    ⟨271, [⟨0,372⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment008_448 : Segment quarter 8 448 480 21382 :=
  Segment.checked 448 480 21382 [
    ⟨270, [⟨0,375⟩, ⟨375,376⟩]⟩, ⟨270, [⟨0,372⟩, ⟨372,381⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,385⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,389⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,393⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,397⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,401⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,405⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,409⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,413⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,417⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,424⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,444⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,447⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,456⟩]⟩, ⟨214, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨209, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨205, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨200, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨195, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨190, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨185, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨180, [⟨0,192⟩, ⟨192,477⟩]⟩,
    ⟨175, [⟨0,192⟩, ⟨192,479⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment008_480 : Segment quarter 8 480 512 17823 :=
  Segment.checked 480 512 17823 [
    ⟨169, [⟨0,192⟩, ⟨192,481⟩]⟩, ⟨164, [⟨0,192⟩, ⟨192,483⟩]⟩,
    ⟨158, [⟨0,192⟩, ⟨192,485⟩]⟩, ⟨152, [⟨0,192⟩, ⟨192,487⟩]⟩,
    ⟨147, [⟨0,192⟩, ⟨192,489⟩]⟩, ⟨141, [⟨0,192⟩, ⟨192,491⟩]⟩,
    ⟨135, [⟨0,192⟩, ⟨192,493⟩]⟩, ⟨128, [⟨0,192⟩, ⟨192,494⟩]⟩,
    ⟨122, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨116, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨109, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨103, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨96, [⟨0,96⟩, ⟨96,501⟩]⟩, ⟨90, [⟨0,96⟩, ⟨96,503⟩]⟩,
    ⟨83, [⟨0,96⟩, ⟨96,504⟩]⟩, ⟨76, [⟨0,96⟩, ⟨96,505⟩]⟩,
    ⟨70, [⟨0,48⟩, ⟨48,506⟩]⟩, ⟨63, [⟨32,507⟩]⟩,
    ⟨56, [⟨37,507⟩]⟩, ⟨49, [⟨39,508⟩]⟩,
    ⟨42, [⟨40,509⟩]⟩, ⟨34, [⟨41,509⟩]⟩,
    ⟨27, [⟨41,510⟩]⟩, ⟨19, [⟨41,510⟩]⟩,
    ⟨11, [⟨42,511⟩]⟩, ⟨0, [⟨42,511⟩]⟩,
    ⟨0, [⟨43,511⟩]⟩, ⟨0, [⟨44,511⟩]⟩,
    ⟨0, [⟨45,511⟩]⟩, ⟨0, [⟨46,511⟩]⟩,
    ⟨12, [⟨48,511⟩]⟩,
    ⟨20, [⟨49,510⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row008 : Segment quarter 8 0 512 147074 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment008_000 segment008_032) (Segment.join segment008_064 segment008_096)) (Segment.join (Segment.join segment008_128 segment008_160) (Segment.join segment008_192 segment008_224))) (Segment.join (Segment.join (Segment.join segment008_256 segment008_288) (Segment.join segment008_320 segment008_352)) (Segment.join (Segment.join segment008_384 segment008_416) (Segment.join segment008_448 segment008_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_000 : Segment quarter 9 0 32 19633 :=
  Segment.checked 0 32 19633 [
    ⟨32, [⟨52,510⟩]⟩, ⟨39, [⟨53,509⟩]⟩,
    ⟨46, [⟨54,509⟩]⟩, ⟨53, [⟨54,508⟩]⟩,
    ⟨60, [⟨0,7⟩, ⟨54,507⟩]⟩, ⟨67, [⟨0,27⟩, ⟨51,506⟩]⟩,
    ⟨74, [⟨0,48⟩, ⟨48,96⟩, ⟨96,506⟩]⟩, ⟨81, [⟨0,48⟩, ⟨48,96⟩, ⟨96,505⟩]⟩,
    ⟨87, [⟨0,48⟩, ⟨48,96⟩, ⟨96,504⟩]⟩, ⟨94, [⟨0,48⟩, ⟨48,96⟩, ⟨96,502⟩]⟩,
    ⟨101, [⟨0,96⟩, ⟨96,501⟩]⟩, ⟨107, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨114, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨120, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨127, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨133, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨139, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨145, [⟨0,96⟩, ⟨96,491⟩]⟩,
    ⟨151, [⟨0,96⟩, ⟨96,489⟩]⟩, ⟨157, [⟨0,96⟩, ⟨96,487⟩]⟩,
    ⟨163, [⟨0,96⟩, ⟨96,485⟩]⟩, ⟨168, [⟨0,96⟩, ⟨96,483⟩]⟩,
    ⟨174, [⟨0,192⟩, ⟨192,481⟩]⟩, ⟨179, [⟨0,192⟩, ⟨192,479⟩]⟩,
    ⟨185, [⟨0,192⟩, ⟨192,477⟩]⟩, ⟨190, [⟨0,192⟩, ⟨192,475⟩]⟩,
    ⟨195, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨200, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨205, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨210, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨214, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,459⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_032 : Segment quarter 9 32 64 21230 :=
  Segment.checked 32 64 21230 [
    ⟨223, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,422⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,418⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,411⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,407⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,403⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,395⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,391⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,387⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,383⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,378⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,374⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,370⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,365⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,361⟩]⟩, ⟨275, [⟨0,348⟩, ⟨348,356⟩]⟩,
    ⟨274, [⟨0,348⟩, ⟨348,351⟩]⟩, ⟨273, [⟨0,347⟩]⟩,
    ⟨272, [⟨0,342⟩]⟩,
    ⟨270, [⟨0,337⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_064 : Segment quarter 9 64 96 13837 :=
  Segment.checked 64 96 13837 [
    ⟨268, [⟨0,332⟩]⟩, ⟨266, [⟨0,327⟩]⟩,
    ⟨264, [⟨0,322⟩]⟩, ⟨262, [⟨0,316⟩]⟩,
    ⟨259, [⟨0,311⟩]⟩, ⟨256, [⟨0,306⟩]⟩,
    ⟨253, [⟨0,300⟩]⟩, ⟨250, [⟨0,295⟩]⟩,
    ⟨247, [⟨0,289⟩]⟩, ⟨243, [⟨0,283⟩]⟩,
    ⟨239, [⟨0,277⟩]⟩, ⟨235, [⟨0,271⟩]⟩,
    ⟨230, [⟨0,265⟩]⟩, ⟨226, [⟨0,259⟩]⟩,
    ⟨221, [⟨0,252⟩]⟩, ⟨216, [⟨0,246⟩]⟩,
    ⟨210, [⟨0,239⟩]⟩, ⟨204, [⟨0,232⟩]⟩,
    ⟨198, [⟨0,225⟩]⟩, ⟨192, [⟨0,217⟩]⟩,
    ⟨186, [⟨0,209⟩]⟩, ⟨179, [⟨0,201⟩]⟩,
    ⟨171, [⟨0,193⟩]⟩, ⟨164, [⟨0,184⟩]⟩,
    ⟨156, [⟨0,175⟩]⟩, ⟨147, [⟨0,166⟩]⟩,
    ⟨138, [⟨0,155⟩]⟩, ⟨128, [⟨0,144⟩]⟩,
    ⟨117, [⟨0,133⟩]⟩, ⟨106, [⟨0,119⟩]⟩,
    ⟨93, [⟨0,105⟩]⟩,
    ⟨77, [⟨0,88⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_096 : Segment quarter 9 96 128 1041 :=
  Segment.checked 96 128 1041 [
    ⟨59, [⟨0,66⟩]⟩, ⟨31, [⟨0,33⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨194,244⟩]⟩, ⟨0, [⟨181,254⟩]⟩,
    ⟨0, [⟨171,261⟩]⟩, ⟨0, [⟨162,267⟩]⟩,
    ⟨0, [⟨154,271⟩]⟩, ⟨0, [⟨147,276⟩]⟩,
    ⟨0, [⟨140,279⟩]⟩,
    ⟨0, [⟨133,282⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_128 : Segment quarter 9 128 160 7573 :=
  Segment.checked 128 160 7573 [
    ⟨0, [⟨127,285⟩]⟩, ⟨0, [⟨121,288⟩]⟩,
    ⟨0, [⟨116,290⟩]⟩, ⟨0, [⟨110,292⟩]⟩,
    ⟨0, [⟨105,294⟩]⟩, ⟨0, [⟨100,295⟩]⟩,
    ⟨0, [⟨95,297⟩]⟩, ⟨0, [⟨90,298⟩]⟩,
    ⟨0, [⟨85,299⟩]⟩, ⟨0, [⟨80,300⟩]⟩,
    ⟨0, [⟨76,300⟩]⟩, ⟨0, [⟨72,301⟩]⟩,
    ⟨0, [⟨67,301⟩]⟩, ⟨0, [⟨63,302⟩]⟩,
    ⟨0, [⟨59,302⟩]⟩, ⟨0, [⟨55,301⟩]⟩,
    ⟨0, [⟨52,301⟩]⟩, ⟨0, [⟨48,301⟩]⟩,
    ⟨0, [⟨44,300⟩]⟩, ⟨0, [⟨41,300⟩]⟩,
    ⟨0, [⟨38,299⟩]⟩, ⟨0, [⟨34,298⟩]⟩,
    ⟨0, [⟨31,297⟩]⟩, ⟨0, [⟨28,296⟩]⟩,
    ⟨0, [⟨26,295⟩]⟩, ⟨0, [⟨23,293⟩]⟩,
    ⟨0, [⟨20,292⟩]⟩, ⟨0, [⟨18,290⟩]⟩,
    ⟨0, [⟨16,288⟩]⟩, ⟨0, [⟨14,287⟩]⟩,
    ⟨0, [⟨12,285⟩]⟩,
    ⟨0, [⟨11,283⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_160 : Segment quarter 9 160 192 9781 :=
  Segment.checked 160 192 9781 [
    ⟨0, [⟨10,280⟩]⟩, ⟨0, [⟨9,278⟩]⟩,
    ⟨0, [⟨9,276⟩]⟩, ⟨0, [⟨9,273⟩]⟩,
    ⟨0, [⟨9,271⟩]⟩, ⟨21, [⟨9,268⟩]⟩,
    ⟨43, [⟨9,265⟩]⟩, ⟨56, [⟨8,262⟩]⟩,
    ⟨67, [⟨8,258⟩]⟩, ⟨75, [⟨7,255⟩]⟩,
    ⟨83, [⟨6,252⟩]⟩, ⟨89, [⟨3,248⟩]⟩,
    ⟨95, [⟨0,244⟩]⟩, ⟨100, [⟨0,241⟩]⟩,
    ⟨105, [⟨0,237⟩]⟩, ⟨108, [⟨0,232⟩]⟩,
    ⟨112, [⟨0,228⟩]⟩, ⟨115, [⟨0,224⟩]⟩,
    ⟨117, [⟨0,219⟩]⟩, ⟨119, [⟨0,214⟩]⟩,
    ⟨121, [⟨0,209⟩]⟩, ⟨122, [⟨0,204⟩]⟩,
    ⟨123, [⟨0,199⟩]⟩, ⟨123, [⟨0,193⟩]⟩,
    ⟨123, [⟨0,188⟩]⟩, ⟨122, [⟨0,182⟩]⟩,
    ⟨121, [⟨0,176⟩]⟩, ⟨119, [⟨0,169⟩]⟩,
    ⟨117, [⟨0,162⟩]⟩, ⟨114, [⟨0,155⟩]⟩,
    ⟨110, [⟨0,148⟩]⟩,
    ⟨107, [⟨0,140⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_192 : Segment quarter 9 192 224 1337 :=
  Segment.checked 192 224 1337 [
    ⟨102, [⟨0,132⟩]⟩, ⟨97, [⟨0,123⟩]⟩,
    ⟨91, [⟨0,113⟩]⟩, ⟨84, [⟨0,102⟩]⟩,
    ⟨75, [⟨0,91⟩]⟩, ⟨65, [⟨0,77⟩]⟩,
    ⟨53, [⟨0,60⟩]⟩, ⟨35, [⟨0,37⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment009_224 : Segment quarter 9 224 256 0 :=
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
theorem segment009_256 : Segment quarter 9 256 288 0 :=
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
theorem segment009_288 : Segment quarter 9 288 320 3200 :=
  Segment.checked 288 320 3200 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨23, [⟨0,16⟩]⟩, ⟨44, [⟨0,48⟩]⟩,
    ⟨57, [⟨0,66⟩]⟩, ⟨67, [⟨0,79⟩]⟩,
    ⟨75, [⟨0,91⟩]⟩, ⟨81, [⟨0,102⟩]⟩,
    ⟨87, [⟨0,111⟩]⟩, ⟨92, [⟨0,120⟩]⟩,
    ⟨96, [⟨0,128⟩]⟩, ⟨99, [⟨0,136⟩]⟩,
    ⟨102, [⟨0,143⟩]⟩, ⟨104, [⟨0,149⟩]⟩,
    ⟨105, [⟨0,156⟩]⟩, ⟨106, [⟨0,162⟩]⟩,
    ⟨107, [⟨0,168⟩]⟩,
    ⟨107, [⟨0,173⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_320 : Segment quarter 9 320 352 8167 :=
  Segment.checked 320 352 8167 [
    ⟨106, [⟨0,179⟩]⟩, ⟨104, [⟨0,184⟩]⟩,
    ⟨102, [⟨0,189⟩]⟩, ⟨100, [⟨0,194⟩]⟩,
    ⟨97, [⟨0,198⟩]⟩, ⟨94, [⟨0,203⟩]⟩,
    ⟨90, [⟨0,207⟩]⟩, ⟨85, [⟨3,211⟩]⟩,
    ⟨80, [⟨6,215⟩]⟩, ⟨73, [⟨8,218⟩]⟩,
    ⟨66, [⟨9,222⟩]⟩, ⟨57, [⟨9,225⟩]⟩,
    ⟨45, [⟨9,229⟩]⟩, ⟨28, [⟨9,232⟩]⟩,
    ⟨0, [⟨9,235⟩]⟩, ⟨0, [⟨9,238⟩]⟩,
    ⟨0, [⟨9,241⟩]⟩, ⟨0, [⟨10,243⟩]⟩,
    ⟨0, [⟨10,245⟩]⟩, ⟨0, [⟨11,248⟩]⟩,
    ⟨0, [⟨13,250⟩]⟩, ⟨0, [⟨14,252⟩]⟩,
    ⟨0, [⟨16,254⟩]⟩, ⟨0, [⟨18,256⟩]⟩,
    ⟨0, [⟨21,257⟩]⟩, ⟨0, [⟨23,259⟩]⟩,
    ⟨0, [⟨26,260⟩]⟩, ⟨0, [⟨29,261⟩]⟩,
    ⟨0, [⟨32,262⟩]⟩, ⟨0, [⟨35,263⟩]⟩,
    ⟨0, [⟨39,264⟩]⟩,
    ⟨0, [⟨42,265⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_352 : Segment quarter 9 352 384 3323 :=
  Segment.checked 352 384 3323 [
    ⟨0, [⟨46,265⟩]⟩, ⟨0, [⟨50,266⟩]⟩,
    ⟨0, [⟨54,266⟩]⟩, ⟨0, [⟨58,266⟩]⟩,
    ⟨0, [⟨62,266⟩]⟩, ⟨0, [⟨67,265⟩]⟩,
    ⟨0, [⟨71,265⟩]⟩, ⟨0, [⟨76,264⟩]⟩,
    ⟨0, [⟨81,263⟩]⟩, ⟨0, [⟨86,262⟩]⟩,
    ⟨0, [⟨91,260⟩]⟩, ⟨0, [⟨97,259⟩]⟩,
    ⟨0, [⟨103,257⟩]⟩, ⟨0, [⟨109,254⟩]⟩,
    ⟨0, [⟨115,252⟩]⟩, ⟨0, [⟨122,249⟩]⟩,
    ⟨0, [⟨129,245⟩]⟩, ⟨0, [⟨137,241⟩]⟩,
    ⟨0, [⟨146,235⟩]⟩, ⟨0, [⟨156,229⟩]⟩,
    ⟨0, [⟨169,219⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_384 : Segment quarter 9 384 416 2101 :=
  Segment.checked 384 416 2101 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨71, [⟨0,81⟩]⟩, ⟨88, [⟨0,100⟩]⟩,
    ⟨102, [⟨0,116⟩]⟩, ⟨114, [⟨0,130⟩]⟩,
    ⟨125, [⟨0,142⟩]⟩, ⟨135, [⟨0,154⟩]⟩,
    ⟨145, [⟨0,164⟩]⟩,
    ⟨153, [⟨0,174⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_416 : Segment quarter 9 416 448 16784 :=
  Segment.checked 416 448 16784 [
    ⟨162, [⟨0,184⟩]⟩, ⟨169, [⟨0,193⟩]⟩,
    ⟨177, [⟨0,202⟩]⟩, ⟨184, [⟨0,210⟩]⟩,
    ⟨190, [⟨0,218⟩]⟩, ⟨196, [⟨0,226⟩]⟩,
    ⟨202, [⟨0,233⟩]⟩, ⟨208, [⟨0,240⟩]⟩,
    ⟨213, [⟨0,247⟩]⟩, ⟨218, [⟨0,254⟩]⟩,
    ⟨223, [⟨0,261⟩]⟩, ⟨228, [⟨0,267⟩]⟩,
    ⟨232, [⟨0,274⟩]⟩, ⟨236, [⟨0,280⟩]⟩,
    ⟨240, [⟨0,286⟩]⟩, ⟨243, [⟨0,292⟩]⟩,
    ⟨247, [⟨0,298⟩]⟩, ⟨250, [⟨0,303⟩]⟩,
    ⟨253, [⟨0,309⟩]⟩, ⟨255, [⟨0,315⟩]⟩,
    ⟨258, [⟨0,320⟩]⟩, ⟨260, [⟨0,325⟩]⟩,
    ⟨262, [⟨0,331⟩]⟩, ⟨264, [⟨0,336⟩]⟩,
    ⟨265, [⟨0,341⟩]⟩, ⟨267, [⟨0,346⟩]⟩,
    ⟨268, [⟨0,351⟩]⟩, ⟨269, [⟨0,355⟩]⟩,
    ⟨270, [⟨0,360⟩]⟩, ⟨270, [⟨0,365⟩]⟩,
    ⟨270, [⟨0,369⟩]⟩,
    ⟨270, [⟨0,374⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_448 : Segment quarter 9 448 480 21381 :=
  Segment.checked 448 480 21381 [
    ⟨270, [⟨0,372⟩, ⟨372,378⟩]⟩, ⟨269, [⟨0,372⟩, ⟨372,383⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,387⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,391⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,395⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,403⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,407⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,411⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,415⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,419⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,422⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,439⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨211, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨207, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨202, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨198, [⟨0,192⟩, ⟨192,468⟩]⟩, ⟨193, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨188, [⟨0,192⟩, ⟨192,473⟩]⟩, ⟨183, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨177, [⟨0,192⟩, ⟨192,478⟩]⟩,
    ⟨172, [⟨0,192⟩, ⟨192,480⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment009_480 : Segment quarter 9 480 512 17726 :=
  Segment.checked 480 512 17726 [
    ⟨166, [⟨0,192⟩, ⟨192,482⟩]⟩, ⟨161, [⟨0,192⟩, ⟨192,484⟩]⟩,
    ⟨155, [⟨0,192⟩, ⟨192,486⟩]⟩, ⟨149, [⟨0,192⟩, ⟨192,488⟩]⟩,
    ⟨143, [⟨0,192⟩, ⟨192,490⟩]⟩, ⟨137, [⟨0,192⟩, ⟨192,492⟩]⟩,
    ⟨131, [⟨0,192⟩, ⟨192,493⟩]⟩, ⟨125, [⟨0,192⟩, ⟨192,495⟩]⟩,
    ⟨119, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨112, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨106, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨99, [⟨0,96⟩, ⟨96,501⟩]⟩,
    ⟨93, [⟨0,96⟩, ⟨96,502⟩]⟩, ⟨86, [⟨0,96⟩, ⟨96,503⟩]⟩,
    ⟨79, [⟨0,96⟩, ⟨96,504⟩]⟩, ⟨73, [⟨0,96⟩, ⟨96,505⟩]⟩,
    ⟨66, [⟨25,506⟩]⟩, ⟨59, [⟨34,507⟩]⟩,
    ⟨52, [⟨37,508⟩]⟩, ⟨45, [⟨39,508⟩]⟩,
    ⟨38, [⟨40,509⟩]⟩, ⟨30, [⟨40,510⟩]⟩,
    ⟨23, [⟨41,510⟩]⟩, ⟨15, [⟨41,510⟩]⟩,
    ⟨3, [⟨41,511⟩]⟩, ⟨0, [⟨42,511⟩]⟩,
    ⟨0, [⟨43,511⟩]⟩, ⟨0, [⟨44,511⟩]⟩,
    ⟨0, [⟨46,511⟩]⟩, ⟨7, [⟨47,511⟩]⟩,
    ⟨16, [⟨49,511⟩]⟩,
    ⟨24, [⟨51,510⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row009 : Segment quarter 9 0 512 147114 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment009_000 segment009_032) (Segment.join segment009_064 segment009_096)) (Segment.join (Segment.join segment009_128 segment009_160) (Segment.join segment009_192 segment009_224))) (Segment.join (Segment.join (Segment.join segment009_256 segment009_288) (Segment.join segment009_320 segment009_352)) (Segment.join (Segment.join segment009_384 segment009_416) (Segment.join segment009_448 segment009_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment010_000 : Segment quarter 10 0 32 19724 :=
  Segment.checked 0 32 19724 [
    ⟨35, [⟨53,509⟩]⟩, ⟨42, [⟨54,509⟩]⟩,
    ⟨50, [⟨55,508⟩]⟩, ⟨57, [⟨55,508⟩]⟩,
    ⟨64, [⟨0,20⟩, ⟨54,507⟩]⟩, ⟨70, [⟨0,36⟩, ⟨50,506⟩]⟩,
    ⟨77, [⟨0,48⟩, ⟨48,96⟩, ⟨96,505⟩]⟩, ⟨84, [⟨0,48⟩, ⟨48,96⟩, ⟨96,504⟩]⟩,
    ⟨91, [⟨0,48⟩, ⟨48,96⟩, ⟨96,503⟩]⟩, ⟨98, [⟨0,48⟩, ⟨48,96⟩, ⟨96,502⟩]⟩,
    ⟨104, [⟨0,96⟩, ⟨96,501⟩]⟩, ⟨111, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨117, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨124, [⟨0,96⟩, ⟨96,496⟩]⟩,
    ⟨130, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨136, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨142, [⟨0,96⟩, ⟨96,492⟩]⟩, ⟨148, [⟨0,96⟩, ⟨96,490⟩]⟩,
    ⟨154, [⟨0,96⟩, ⟨96,488⟩]⟩, ⟨160, [⟨0,96⟩, ⟨96,486⟩]⟩,
    ⟨166, [⟨0,96⟩, ⟨96,484⟩]⟩, ⟨171, [⟨0,96⟩, ⟨96,482⟩]⟩,
    ⟨177, [⟨0,192⟩, ⟨192,480⟩]⟩, ⟨182, [⟨0,192⟩, ⟨192,478⟩]⟩,
    ⟨188, [⟨0,192⟩, ⟨192,476⟩]⟩, ⟨193, [⟨0,192⟩, ⟨192,473⟩]⟩,
    ⟨198, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨203, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨207, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨212, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,458⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment010_032 : Segment quarter 10 32 64 21196 :=
  Segment.checked 32 64 21196 [
    ⟨225, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,423⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,420⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,409⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,405⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,401⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,397⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,393⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,389⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,385⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,381⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,376⟩]⟩, ⟨277, [⟨0,336⟩, ⟨336,372⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,367⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,363⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,358⟩]⟩, ⟨275, [⟨0,348⟩, ⟨348,354⟩]⟩,
    ⟨274, [⟨0,349⟩]⟩, ⟨273, [⟨0,344⟩]⟩,
    ⟨271, [⟨0,339⟩]⟩,
    ⟨270, [⟨0,335⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment010_064 : Segment quarter 10 64 96 13641 :=
  Segment.checked 64 96 13641 [
    ⟨268, [⟨0,330⟩]⟩, ⟨266, [⟨0,324⟩]⟩,
    ⟨263, [⟨0,319⟩]⟩, ⟨261, [⟨0,314⟩]⟩,
    ⟨258, [⟨0,309⟩]⟩, ⟨255, [⟨0,303⟩]⟩,
    ⟨252, [⟨0,298⟩]⟩, ⟨249, [⟨0,292⟩]⟩,
    ⟨245, [⟨0,286⟩]⟩, ⟨241, [⟨0,280⟩]⟩,
    ⟨237, [⟨0,274⟩]⟩, ⟨233, [⟨0,268⟩]⟩,
    ⟨228, [⟨0,262⟩]⟩, ⟨224, [⟨0,256⟩]⟩,
    ⟨219, [⟨0,249⟩]⟩, ⟨213, [⟨0,243⟩]⟩,
    ⟨208, [⟨0,236⟩]⟩, ⟨202, [⟨0,229⟩]⟩,
    ⟨196, [⟨0,221⟩]⟩, ⟨190, [⟨0,214⟩]⟩,
    ⟨183, [⟨0,206⟩]⟩, ⟨176, [⟨0,198⟩]⟩,
    ⟨168, [⟨0,189⟩]⟩, ⟨160, [⟨0,181⟩]⟩,
    ⟨152, [⟨0,171⟩]⟩, ⟨143, [⟨0,161⟩]⟩,
    ⟨134, [⟨0,151⟩]⟩, ⟨124, [⟨0,140⟩]⟩,
    ⟨113, [⟨0,127⟩]⟩, ⟨100, [⟨0,114⟩]⟩,
    ⟨87, [⟨0,98⟩]⟩,
    ⟨70, [⟨0,80⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment010_096 : Segment quarter 10 96 128 1114 :=
  Segment.checked 96 128 1114 [
    ⟨49, [⟨0,55⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨195,245⟩]⟩,
    ⟨0, [⟨182,255⟩]⟩, ⟨0, [⟨172,262⟩]⟩,
    ⟨0, [⟨163,268⟩]⟩, ⟨0, [⟨155,273⟩]⟩,
    ⟨0, [⟨148,277⟩]⟩, ⟨0, [⟨141,280⟩]⟩,
    ⟨0, [⟨135,284⟩]⟩,
    ⟨0, [⟨129,286⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment010_128 : Segment quarter 10 128 160 7709 :=
  Segment.checked 128 160 7709 [
    ⟨0, [⟨123,289⟩]⟩, ⟨0, [⟨117,291⟩]⟩,
    ⟨0, [⟨111,293⟩]⟩, ⟨0, [⟨106,295⟩]⟩,
    ⟨0, [⟨101,297⟩]⟩, ⟨0, [⟨96,298⟩]⟩,
    ⟨0, [⟨91,299⟩]⟩, ⟨0, [⟨86,300⟩]⟩,
    ⟨0, [⟨82,301⟩]⟩, ⟨0, [⟨77,302⟩]⟩,
    ⟨0, [⟨73,303⟩]⟩, ⟨0, [⟨69,303⟩]⟩,
    ⟨0, [⟨64,303⟩]⟩, ⟨0, [⟨60,303⟩]⟩,
    ⟨0, [⟨56,303⟩]⟩, ⟨0, [⟨53,303⟩]⟩,
    ⟨0, [⟨49,303⟩]⟩, ⟨0, [⟨45,302⟩]⟩,
    ⟨0, [⟨42,302⟩]⟩, ⟨0, [⟨39,301⟩]⟩,
    ⟨0, [⟨35,300⟩]⟩, ⟨0, [⟨32,299⟩]⟩,
    ⟨0, [⟨29,298⟩]⟩, ⟨0, [⟨26,297⟩]⟩,
    ⟨0, [⟨24,295⟩]⟩, ⟨0, [⟨21,294⟩]⟩,
    ⟨0, [⟨19,292⟩]⟩, ⟨0, [⟨17,291⟩]⟩,
    ⟨0, [⟨15,289⟩]⟩, ⟨0, [⟨13,287⟩]⟩,
    ⟨0, [⟨11,285⟩]⟩,
    ⟨0, [⟨10,283⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment010_160 : Segment quarter 10 160 192 9830 :=
  Segment.checked 160 192 9830 [
    ⟨0, [⟨9,281⟩]⟩, ⟨0, [⟨9,278⟩]⟩,
    ⟨0, [⟨9,276⟩]⟩, ⟨0, [⟨9,273⟩]⟩,
    ⟨0, [⟨9,270⟩]⟩, ⟨37, [⟨9,268⟩]⟩,
    ⟨52, [⟨8,265⟩]⟩, ⟨64, [⟨8,261⟩]⟩,
    ⟨73, [⟨8,258⟩]⟩, ⟨81, [⟨7,255⟩]⟩,
    ⟨88, [⟨4,251⟩]⟩, ⟨94, [⟨0,247⟩]⟩,
    ⟨99, [⟨0,244⟩]⟩, ⟨103, [⟨0,240⟩]⟩,
    ⟨108, [⟨0,236⟩]⟩, ⟨111, [⟨0,231⟩]⟩,
    ⟨114, [⟨0,227⟩]⟩, ⟨117, [⟨0,223⟩]⟩,
    ⟨119, [⟨0,218⟩]⟩, ⟨121, [⟨0,213⟩]⟩,
    ⟨122, [⟨0,208⟩]⟩, ⟨123, [⟨0,203⟩]⟩,
    ⟨124, [⟨0,197⟩]⟩, ⟨124, [⟨0,192⟩]⟩,
    ⟨123, [⟨0,186⟩]⟩, ⟨122, [⟨0,180⟩]⟩,
    ⟨121, [⟨0,174⟩]⟩, ⟨119, [⟨0,167⟩]⟩,
    ⟨116, [⟨0,160⟩]⟩, ⟨113, [⟨0,153⟩]⟩,
    ⟨109, [⟨0,145⟩]⟩,
    ⟨105, [⟨0,137⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment010_192 : Segment quarter 10 192 224 1256 :=
  Segment.checked 192 224 1256 [
    ⟨100, [⟨0,129⟩]⟩, ⟨95, [⟨0,119⟩]⟩,
    ⟨88, [⟨0,109⟩]⟩, ⟨81, [⟨0,98⟩]⟩,
    ⟨72, [⟨0,86⟩]⟩, ⟨61, [⟨0,71⟩]⟩,
    ⟨47, [⟨0,53⟩]⟩, ⟨25, [⟨0,22⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment010_224 : Segment quarter 10 224 256 0 :=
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
theorem segment010_256 : Segment quarter 10 256 288 0 :=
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
theorem segment010_288 : Segment quarter 10 288 320 3288 :=
  Segment.checked 288 320 3288 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨33, [⟨0,32⟩]⟩, ⟨49, [⟨0,55⟩]⟩,
    ⟨61, [⟨0,71⟩]⟩, ⟨70, [⟨0,84⟩]⟩,
    ⟨77, [⟨0,95⟩]⟩, ⟨83, [⟨0,105⟩]⟩,
    ⟨88, [⟨0,114⟩]⟩, ⟨93, [⟨0,123⟩]⟩,
    ⟨96, [⟨0,131⟩]⟩, ⟨100, [⟨0,138⟩]⟩,
    ⟨102, [⟨0,145⟩]⟩, ⟨104, [⟨0,151⟩]⟩,
    ⟨105, [⟨0,158⟩]⟩, ⟨106, [⟨0,164⟩]⟩,
    ⟨106, [⟨0,169⟩]⟩,
    ⟨105, [⟨0,175⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment010_320 : Segment quarter 10 320 352 8043 :=
  Segment.checked 320 352 8043 [
    ⟨104, [⟨0,180⟩]⟩, ⟨102, [⟨0,185⟩]⟩,
    ⟨100, [⟨0,190⟩]⟩, ⟨98, [⟨0,195⟩]⟩,
    ⟨95, [⟨0,199⟩]⟩, ⟨91, [⟨0,203⟩]⟩,
    ⟨86, [⟨0,208⟩]⟩, ⟨81, [⟨6,211⟩]⟩,
    ⟨75, [⟨8,215⟩]⟩, ⟨68, [⟨9,219⟩]⟩,
    ⟨60, [⟨9,222⟩]⟩, ⟨49, [⟨9,226⟩]⟩,
    ⟨35, [⟨9,229⟩]⟩, ⟨0, [⟨9,232⟩]⟩,
    ⟨0, [⟨9,235⟩]⟩, ⟨0, [⟨9,238⟩]⟩,
    ⟨0, [⟨10,240⟩]⟩, ⟨0, [⟨10,243⟩]⟩,
    ⟨0, [⟨11,245⟩]⟩, ⟨0, [⟨12,247⟩]⟩,
    ⟨0, [⟨14,249⟩]⟩, ⟨0, [⟨16,251⟩]⟩,
    ⟨0, [⟨18,253⟩]⟩, ⟨0, [⟨20,255⟩]⟩,
    ⟨0, [⟨23,256⟩]⟩, ⟨0, [⟨25,258⟩]⟩,
    ⟨0, [⟨28,259⟩]⟩, ⟨0, [⟨31,260⟩]⟩,
    ⟨0, [⟨34,261⟩]⟩, ⟨0, [⟨38,262⟩]⟩,
    ⟨0, [⟨41,263⟩]⟩,
    ⟨0, [⟨45,263⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment010_352 : Segment quarter 10 352 384 3091 :=
  Segment.checked 352 384 3091 [
    ⟨0, [⟨49,264⟩]⟩, ⟨0, [⟨53,264⟩]⟩,
    ⟨0, [⟨57,264⟩]⟩, ⟨0, [⟨61,264⟩]⟩,
    ⟨0, [⟨66,264⟩]⟩, ⟨0, [⟨70,263⟩]⟩,
    ⟨0, [⟨75,262⟩]⟩, ⟨0, [⟨80,261⟩]⟩,
    ⟨0, [⟨85,260⟩]⟩, ⟨0, [⟨90,259⟩]⟩,
    ⟨0, [⟨96,257⟩]⟩, ⟨0, [⟨101,255⟩]⟩,
    ⟨0, [⟨108,253⟩]⟩, ⟨0, [⟨114,250⟩]⟩,
    ⟨0, [⟨121,247⟩]⟩, ⟨0, [⟨128,244⟩]⟩,
    ⟨0, [⟨136,239⟩]⟩, ⟨0, [⟨145,234⟩]⟩,
    ⟨0, [⟨155,227⟩]⟩, ⟨0, [⟨168,218⟩]⟩,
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
theorem segment010_384 : Segment quarter 10 384 416 2269 :=
  Segment.checked 384 416 2269 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,34⟩]⟩, ⟨60, [⟨0,68⟩]⟩,
    ⟨78, [⟨0,89⟩]⟩, ⟨94, [⟨0,107⟩]⟩,
    ⟨107, [⟨0,122⟩]⟩, ⟨119, [⟨0,135⟩]⟩,
    ⟨129, [⟨0,147⟩]⟩, ⟨139, [⟨0,158⟩]⟩,
    ⟨148, [⟨0,169⟩]⟩,
    ⟨157, [⟨0,178⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment010_416 : Segment quarter 10 416 448 16910 :=
  Segment.checked 416 448 16910 [
    ⟨165, [⟨0,188⟩]⟩, ⟨172, [⟨0,197⟩]⟩,
    ⟨179, [⟨0,205⟩]⟩, ⟨186, [⟨0,213⟩]⟩,
    ⟨193, [⟨0,221⟩]⟩, ⟨199, [⟨0,229⟩]⟩,
    ⟨205, [⟨0,236⟩]⟩, ⟨210, [⟨0,243⟩]⟩,
    ⟨215, [⟨0,250⟩]⟩, ⟨220, [⟨0,257⟩]⟩,
    ⟨225, [⟨0,264⟩]⟩, ⟨229, [⟨0,270⟩]⟩,
    ⟨234, [⟨0,276⟩]⟩, ⟨238, [⟨0,283⟩]⟩,
    ⟨241, [⟨0,289⟩]⟩, ⟨245, [⟨0,294⟩]⟩,
    ⟨248, [⟨0,300⟩]⟩, ⟨251, [⟨0,306⟩]⟩,
    ⟨254, [⟨0,312⟩]⟩, ⟨256, [⟨0,317⟩]⟩,
    ⟨259, [⟨0,322⟩]⟩, ⟨261, [⟨0,328⟩]⟩,
    ⟨263, [⟨0,333⟩]⟩, ⟨264, [⟨0,338⟩]⟩,
    ⟨266, [⟨0,343⟩]⟩, ⟨267, [⟨0,348⟩]⟩,
    ⟨268, [⟨0,353⟩]⟩, ⟨269, [⟨0,358⟩]⟩,
    ⟨269, [⟨0,362⟩]⟩, ⟨270, [⟨0,367⟩]⟩,
    ⟨270, [⟨0,371⟩]⟩,
    ⟨270, [⟨0,376⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment010_448 : Segment quarter 10 448 480 21366 :=
  Segment.checked 448 480 21366 [
    ⟨269, [⟨0,379⟩, ⟨379,380⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,385⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,389⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,393⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,397⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,405⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,409⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,413⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,417⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,424⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,427⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨222, [⟨0,192⟩, ⟨192,453⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨209, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨204, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨200, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨195, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨190, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨185, [⟨0,192⟩, ⟨192,474⟩]⟩, ⟨180, [⟨0,192⟩, ⟨192,477⟩]⟩,
    ⟨174, [⟨0,192⟩, ⟨192,479⟩]⟩,
    ⟨169, [⟨0,192⟩, ⟨192,481⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment010_480 : Segment quarter 10 480 512 17653 :=
  Segment.checked 480 512 17653 [
    ⟨163, [⟨0,192⟩, ⟨192,483⟩]⟩, ⟨158, [⟨0,192⟩, ⟨192,485⟩]⟩,
    ⟨152, [⟨0,192⟩, ⟨192,487⟩]⟩, ⟨146, [⟨0,192⟩, ⟨192,489⟩]⟩,
    ⟨140, [⟨0,192⟩, ⟨192,491⟩]⟩, ⟨134, [⟨0,192⟩, ⟨192,493⟩]⟩,
    ⟨128, [⟨0,192⟩, ⟨192,494⟩]⟩, ⟨122, [⟨0,192⟩, ⟨192,496⟩]⟩,
    ⟨115, [⟨0,192⟩, ⟨192,497⟩]⟩, ⟨109, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨102, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨96, [⟨0,96⟩, ⟨96,501⟩]⟩,
    ⟨89, [⟨0,96⟩, ⟨96,502⟩]⟩, ⟨82, [⟨0,96⟩, ⟨96,504⟩]⟩,
    ⟨76, [⟨0,96⟩, ⟨96,505⟩]⟩, ⟨69, [⟨0,96⟩, ⟨96,506⟩]⟩,
    ⟨62, [⟨30,506⟩]⟩, ⟨55, [⟨35,507⟩]⟩,
    ⟨48, [⟨37,508⟩]⟩, ⟨41, [⟨39,509⟩]⟩,
    ⟨33, [⟨39,509⟩]⟩, ⟨26, [⟨40,510⟩]⟩,
    ⟨18, [⟨40,510⟩]⟩, ⟨9, [⟨41,511⟩]⟩,
    ⟨0, [⟨41,511⟩]⟩, ⟨0, [⟨42,511⟩]⟩,
    ⟨0, [⟨43,511⟩]⟩, ⟨0, [⟨45,511⟩]⟩,
    ⟨0, [⟨46,511⟩]⟩, ⟨12, [⟨48,511⟩]⟩,
    ⟨20, [⟨50,510⟩]⟩,
    ⟨28, [⟨52,510⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row010 : Segment quarter 10 0 512 147090 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment010_000 segment010_032) (Segment.join segment010_064 segment010_096)) (Segment.join (Segment.join segment010_128 segment010_160) (Segment.join segment010_192 segment010_224))) (Segment.join (Segment.join (Segment.join segment010_256 segment010_288) (Segment.join segment010_320 segment010_352)) (Segment.join (Segment.join segment010_384 segment010_416) (Segment.join segment010_448 segment010_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment011_000 : Segment quarter 11 0 32 19820 :=
  Segment.checked 0 32 19820 [
    ⟨39, [⟨55,509⟩]⟩, ⟨46, [⟨56,509⟩]⟩,
    ⟨53, [⟨56,508⟩]⟩, ⟨60, [⟨0,12⟩, ⟨56,507⟩]⟩,
    ⟨67, [⟨0,28⟩, ⟨54,506⟩]⟩, ⟨74, [⟨0,48⟩, ⟨48,96⟩, ⟨96,505⟩]⟩,
    ⟨81, [⟨0,48⟩, ⟨48,96⟩, ⟨96,504⟩]⟩, ⟨88, [⟨0,48⟩, ⟨48,96⟩, ⟨96,503⟩]⟩,
    ⟨94, [⟨0,48⟩, ⟨48,96⟩, ⟨96,502⟩]⟩, ⟨101, [⟨0,96⟩, ⟨96,501⟩]⟩,
    ⟨108, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨114, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨121, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨127, [⟨0,96⟩, ⟨96,496⟩]⟩,
    ⟨133, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨139, [⟨0,96⟩, ⟨96,492⟩]⟩,
    ⟨145, [⟨0,96⟩, ⟨96,491⟩]⟩, ⟨151, [⟨0,96⟩, ⟨96,489⟩]⟩,
    ⟨157, [⟨0,96⟩, ⟨96,487⟩]⟩, ⟨163, [⟨0,96⟩, ⟨96,485⟩]⟩,
    ⟨169, [⟨0,96⟩, ⟨96,483⟩]⟩, ⟨174, [⟨0,192⟩, ⟨192,481⟩]⟩,
    ⟨180, [⟨0,192⟩, ⟨192,479⟩]⟩, ⟨185, [⟨0,192⟩, ⟨192,477⟩]⟩,
    ⟨190, [⟨0,192⟩, ⟨192,475⟩]⟩, ⟨195, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨200, [⟨0,192⟩, ⟨192,470⟩]⟩, ⟨205, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨210, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨215, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,457⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment011_032 : Segment quarter 11 32 64 21163 :=
  Segment.checked 32 64 21163 [
    ⟨227, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,422⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,418⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,414⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,411⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,407⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,403⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,399⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,395⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,391⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,387⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,383⟩]⟩, ⟨277, [⟨0,336⟩, ⟨336,378⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,374⟩]⟩, ⟨277, [⟨0,336⟩, ⟨336,370⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,365⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,361⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,356⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,352⟩]⟩,
    ⟨274, [⟨0,347⟩]⟩, ⟨272, [⟨0,342⟩]⟩,
    ⟨271, [⟨0,337⟩]⟩,
    ⟨269, [⟨0,332⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment011_064 : Segment quarter 11 64 96 13447 :=
  Segment.checked 64 96 13447 [
    ⟨267, [⟨0,327⟩]⟩, ⟨265, [⟨0,322⟩]⟩,
    ⟨263, [⟨0,317⟩]⟩, ⟨260, [⟨0,312⟩]⟩,
    ⟨257, [⟨0,306⟩]⟩, ⟨254, [⟨0,301⟩]⟩,
    ⟨251, [⟨0,295⟩]⟩, ⟨247, [⟨0,289⟩]⟩,
    ⟨244, [⟨0,284⟩]⟩, ⟨240, [⟨0,278⟩]⟩,
    ⟨236, [⟨0,272⟩]⟩, ⟨231, [⟨0,266⟩]⟩,
    ⟨227, [⟨0,259⟩]⟩, ⟨222, [⟨0,253⟩]⟩,
    ⟨217, [⟨0,246⟩]⟩, ⟨211, [⟨0,240⟩]⟩,
    ⟨206, [⟨0,233⟩]⟩, ⟨200, [⟨0,225⟩]⟩,
    ⟨193, [⟨0,218⟩]⟩, ⟨187, [⟨0,210⟩]⟩,
    ⟨180, [⟨0,203⟩]⟩, ⟨173, [⟨0,194⟩]⟩,
    ⟨165, [⟨0,186⟩]⟩, ⟨157, [⟨0,177⟩]⟩,
    ⟨149, [⟨0,167⟩]⟩, ⟨140, [⟨0,157⟩]⟩,
    ⟨130, [⟨0,146⟩]⟩, ⟨119, [⟨0,135⟩]⟩,
    ⟨108, [⟨0,122⟩]⟩, ⟨95, [⟨0,108⟩]⟩,
    ⟨80, [⟨0,91⟩]⟩,
    ⟨63, [⟨0,71⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment011_096 : Segment quarter 11 96 128 1254 :=
  Segment.checked 96 128 1254 [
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
    ⟨0, [⟨196,246⟩]⟩, ⟨0, [⟨184,256⟩]⟩,
    ⟨0, [⟨173,263⟩]⟩, ⟨0, [⟨165,269⟩]⟩,
    ⟨0, [⟨157,274⟩]⟩, ⟨0, [⟨149,278⟩]⟩,
    ⟨0, [⟨143,282⟩]⟩, ⟨0, [⟨136,285⟩]⟩,
    ⟨0, [⟨130,288⟩]⟩,
    ⟨0, [⟨124,290⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment011_128 : Segment quarter 11 128 160 7846 :=
  Segment.checked 128 160 7846 [
    ⟨0, [⟨118,293⟩]⟩, ⟨0, [⟨113,295⟩]⟩,
    ⟨0, [⟨107,297⟩]⟩, ⟨0, [⟨102,298⟩]⟩,
    ⟨0, [⟨97,300⟩]⟩, ⟨0, [⟨92,301⟩]⟩,
    ⟨0, [⟨88,302⟩]⟩, ⟨0, [⟨83,303⟩]⟩,
    ⟨0, [⟨78,304⟩]⟩, ⟨0, [⟨74,304⟩]⟩,
    ⟨0, [⟨70,305⟩]⟩, ⟨0, [⟨66,305⟩]⟩,
    ⟨0, [⟨62,305⟩]⟩, ⟨0, [⟨58,305⟩]⟩,
    ⟨0, [⟨54,305⟩]⟩, ⟨0, [⟨50,305⟩]⟩,
    ⟨0, [⟨46,304⟩]⟩, ⟨0, [⟨43,304⟩]⟩,
    ⟨0, [⟨40,303⟩]⟩, ⟨0, [⟨36,302⟩]⟩,
    ⟨0, [⟨33,301⟩]⟩, ⟨0, [⟨30,300⟩]⟩,
    ⟨0, [⟨27,299⟩]⟩, ⟨0, [⟨25,298⟩]⟩,
    ⟨0, [⟨22,296⟩]⟩, ⟨0, [⟨20,295⟩]⟩,
    ⟨0, [⟨17,293⟩]⟩, ⟨0, [⟨15,291⟩]⟩,
    ⟨0, [⟨13,289⟩]⟩, ⟨0, [⟨12,288⟩]⟩,
    ⟨0, [⟨11,285⟩]⟩,
    ⟨0, [⟨10,283⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment011_160 : Segment quarter 11 160 192 9897 :=
  Segment.checked 160 192 9897 [
    ⟨0, [⟨9,281⟩]⟩, ⟨0, [⟨9,278⟩]⟩,
    ⟨0, [⟨8,276⟩]⟩, ⟨0, [⟨9,273⟩]⟩,
    ⟨30, [⟨9,270⟩]⟩, ⟨48, [⟨8,267⟩]⟩,
    ⟨60, [⟨8,264⟩]⟩, ⟨70, [⟨8,261⟩]⟩,
    ⟨79, [⟨7,258⟩]⟩, ⟨86, [⟨5,254⟩]⟩,
    ⟨92, [⟨0,251⟩]⟩, ⟨98, [⟨0,247⟩]⟩,
    ⟨102, [⟨0,243⟩]⟩, ⟨107, [⟨0,239⟩]⟩,
    ⟨110, [⟨0,235⟩]⟩, ⟨114, [⟨0,230⟩]⟩,
    ⟨117, [⟨0,226⟩]⟩, ⟨119, [⟨0,221⟩]⟩,
    ⟨121, [⟨0,217⟩]⟩, ⟨123, [⟨0,212⟩]⟩,
    ⟨124, [⟨0,207⟩]⟩, ⟨124, [⟨0,201⟩]⟩,
    ⟨125, [⟨0,196⟩]⟩, ⟨124, [⟨0,190⟩]⟩,
    ⟨124, [⟨0,184⟩]⟩, ⟨122, [⟨0,178⟩]⟩,
    ⟨121, [⟨0,172⟩]⟩, ⟨118, [⟨0,165⟩]⟩,
    ⟨115, [⟨0,158⟩]⟩, ⟨112, [⟨0,150⟩]⟩,
    ⟨108, [⟨0,142⟩]⟩,
    ⟨104, [⟨0,134⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment011_192 : Segment quarter 11 192 224 1147 :=
  Segment.checked 192 224 1147 [
    ⟨99, [⟨0,125⟩]⟩, ⟨93, [⟨0,116⟩]⟩,
    ⟨86, [⟨0,105⟩]⟩, ⟨78, [⟨0,94⟩]⟩,
    ⟨68, [⟨0,80⟩]⟩, ⟨56, [⟨0,64⟩]⟩,
    ⟨40, [⟨0,43⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment011_224 : Segment quarter 11 224 256 0 :=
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
theorem segment011_256 : Segment quarter 11 256 288 0 :=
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
theorem segment011_288 : Segment quarter 11 288 320 3379 :=
  Segment.checked 288 320 3379 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨15, []⟩,
    ⟨40, [⟨0,43⟩]⟩, ⟨54, [⟨0,62⟩]⟩,
    ⟨64, [⟨0,76⟩]⟩, ⟨72, [⟨0,88⟩]⟩,
    ⟨79, [⟨0,99⟩]⟩, ⟨85, [⟨0,109⟩]⟩,
    ⟨90, [⟨0,117⟩]⟩, ⟨94, [⟨0,125⟩]⟩,
    ⟨97, [⟨0,133⟩]⟩, ⟨100, [⟨0,140⟩]⟩,
    ⟨102, [⟨0,147⟩]⟩, ⟨104, [⟨0,153⟩]⟩,
    ⟨105, [⟨0,160⟩]⟩, ⟨105, [⟨0,165⟩]⟩,
    ⟨105, [⟨0,171⟩]⟩,
    ⟨104, [⟨0,176⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment011_320 : Segment quarter 11 320 352 7945 :=
  Segment.checked 320 352 7945 [
    ⟨102, [⟨0,181⟩]⟩, ⟨101, [⟨0,186⟩]⟩,
    ⟨98, [⟨0,191⟩]⟩, ⟨95, [⟨0,196⟩]⟩,
    ⟨92, [⟨0,200⟩]⟩, ⟨88, [⟨0,204⟩]⟩,
    ⟨83, [⟨5,208⟩]⟩, ⟨77, [⟨7,212⟩]⟩,
    ⟨70, [⟨8,216⟩]⟩, ⟨63, [⟨9,219⟩]⟩,
    ⟨53, [⟨9,223⟩]⟩, ⟨40, [⟨9,226⟩]⟩,
    ⟨19, [⟨9,229⟩]⟩, ⟨0, [⟨9,232⟩]⟩,
    ⟨0, [⟨9,235⟩]⟩, ⟨0, [⟨10,238⟩]⟩,
    ⟨0, [⟨10,240⟩]⟩, ⟨0, [⟨11,243⟩]⟩,
    ⟨0, [⟨12,245⟩]⟩, ⟨0, [⟨13,247⟩]⟩,
    ⟨0, [⟨15,249⟩]⟩, ⟨0, [⟨17,251⟩]⟩,
    ⟨0, [⟨19,252⟩]⟩, ⟨0, [⟨22,254⟩]⟩,
    ⟨0, [⟨24,256⟩]⟩, ⟨0, [⟨27,257⟩]⟩,
    ⟨0, [⟨30,258⟩]⟩, ⟨0, [⟨34,259⟩]⟩,
    ⟨0, [⟨37,260⟩]⟩, ⟨0, [⟨40,261⟩]⟩,
    ⟨0, [⟨44,261⟩]⟩,
    ⟨0, [⟨48,262⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment011_352 : Segment quarter 11 352 384 2868 :=
  Segment.checked 352 384 2868 [
    ⟨0, [⟨52,262⟩]⟩, ⟨0, [⟨56,262⟩]⟩,
    ⟨0, [⟨60,262⟩]⟩, ⟨0, [⟨64,262⟩]⟩,
    ⟨0, [⟨69,261⟩]⟩, ⟨0, [⟨74,260⟩]⟩,
    ⟨0, [⟨79,260⟩]⟩, ⟨0, [⟨84,258⟩]⟩,
    ⟨0, [⟨89,257⟩]⟩, ⟨0, [⟨94,255⟩]⟩,
    ⟨0, [⟨100,253⟩]⟩, ⟨0, [⟨106,251⟩]⟩,
    ⟨0, [⟨113,249⟩]⟩, ⟨0, [⟨119,246⟩]⟩,
    ⟨0, [⟨127,242⟩]⟩, ⟨0, [⟨135,238⟩]⟩,
    ⟨0, [⟨143,233⟩]⟩, ⟨0, [⟨154,226⟩]⟩,
    ⟨0, [⟨167,216⟩]⟩, ⟨0, []⟩,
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
theorem segment011_384 : Segment quarter 11 384 416 2394 :=
  Segment.checked 384 416 2394 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨85, [⟨0,97⟩]⟩, ⟨99, [⟨0,113⟩]⟩,
    ⟨112, [⟨0,127⟩]⟩, ⟨123, [⟨0,140⟩]⟩,
    ⟨133, [⟨0,152⟩]⟩, ⟨143, [⟨0,163⟩]⟩,
    ⟨152, [⟨0,173⟩]⟩,
    ⟨160, [⟨0,182⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment011_416 : Segment quarter 11 416 448 17029 :=
  Segment.checked 416 448 17029 [
    ⟨168, [⟨0,192⟩]⟩, ⟨175, [⟨0,200⟩]⟩,
    ⟨182, [⟨0,209⟩]⟩, ⟨189, [⟨0,217⟩]⟩,
    ⟨195, [⟨0,224⟩]⟩, ⟨201, [⟨0,232⟩]⟩,
    ⟨207, [⟨0,239⟩]⟩, ⟨212, [⟨0,246⟩]⟩,
    ⟨217, [⟨0,253⟩]⟩, ⟨222, [⟨0,260⟩]⟩,
    ⟨227, [⟨0,266⟩]⟩, ⟨231, [⟨0,273⟩]⟩,
    ⟨235, [⟨0,279⟩]⟩, ⟨239, [⟨0,285⟩]⟩,
    ⟨243, [⟨0,291⟩]⟩, ⟨246, [⟨0,297⟩]⟩,
    ⟨249, [⟨0,303⟩]⟩, ⟨252, [⟨0,308⟩]⟩,
    ⟨255, [⟨0,314⟩]⟩, ⟨257, [⟨0,319⟩]⟩,
    ⟨259, [⟨0,325⟩]⟩, ⟨261, [⟨0,330⟩]⟩,
    ⟨263, [⟨0,335⟩]⟩, ⟨265, [⟨0,340⟩]⟩,
    ⟨266, [⟨0,345⟩]⟩, ⟨267, [⟨0,350⟩]⟩,
    ⟨268, [⟨0,355⟩]⟩, ⟨269, [⟨0,360⟩]⟩,
    ⟨269, [⟨0,364⟩]⟩, ⟨270, [⟨0,369⟩]⟩,
    ⟨269, [⟨0,374⟩]⟩,
    ⟨269, [⟨0,378⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment011_448 : Segment quarter 11 448 480 21352 :=
  Segment.checked 448 480 21352 [
    ⟨269, [⟨0,381⟩, ⟨381,382⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,387⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,391⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,395⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,399⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,403⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,407⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,411⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,415⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,418⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,422⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,426⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,429⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨215, [⟨0,192⟩, ⟨192,457⟩]⟩,
    ⟨211, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨206, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨202, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨197, [⟨0,192⟩, ⟨192,468⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨187, [⟨0,192⟩, ⟨192,473⟩]⟩,
    ⟨182, [⟨0,192⟩, ⟨192,475⟩]⟩, ⟨177, [⟨0,192⟩, ⟨192,478⟩]⟩,
    ⟨171, [⟨0,192⟩, ⟨192,480⟩]⟩,
    ⟨166, [⟨0,192⟩, ⟨192,482⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment011_480 : Segment quarter 11 480 512 17551 :=
  Segment.checked 480 512 17551 [
    ⟨160, [⟨0,192⟩, ⟨192,484⟩]⟩, ⟨154, [⟨0,192⟩, ⟨192,486⟩]⟩,
    ⟨149, [⟨0,192⟩, ⟨192,488⟩]⟩, ⟨143, [⟨0,192⟩, ⟨192,490⟩]⟩,
    ⟨137, [⟨0,192⟩, ⟨192,492⟩]⟩, ⟨131, [⟨0,192⟩, ⟨192,493⟩]⟩,
    ⟨124, [⟨0,192⟩, ⟨192,495⟩]⟩, ⟨118, [⟨0,192⟩, ⟨192,496⟩]⟩,
    ⟨112, [⟨0,192⟩, ⟨192,498⟩]⟩, ⟨105, [⟨0,192⟩, ⟨192,499⟩]⟩,
    ⟨99, [⟨0,192⟩, ⟨192,501⟩]⟩, ⟨92, [⟨0,192⟩, ⟨192,502⟩]⟩,
    ⟨85, [⟨0,192⟩, ⟨192,503⟩]⟩, ⟨79, [⟨0,192⟩, ⟨192,504⟩]⟩,
    ⟨72, [⟨0,192⟩, ⟨192,505⟩]⟩, ⟨65, [⟨25,506⟩]⟩,
    ⟨58, [⟨33,507⟩]⟩, ⟨51, [⟨36,508⟩]⟩,
    ⟨44, [⟨37,508⟩]⟩, ⟨37, [⟨38,509⟩]⟩,
    ⟨29, [⟨39,509⟩]⟩, ⟨21, [⟨39,510⟩]⟩,
    ⟨13, [⟨40,510⟩]⟩, ⟨0, [⟨40,511⟩]⟩,
    ⟨0, [⟨41,511⟩]⟩, ⟨0, [⟨43,511⟩]⟩,
    ⟨0, [⟨44,511⟩]⟩, ⟨0, [⟨46,511⟩]⟩,
    ⟨5, [⟨48,511⟩]⟩, ⟨16, [⟨49,510⟩]⟩,
    ⟨24, [⟨51,510⟩]⟩,
    ⟨31, [⟨53,510⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row011 : Segment quarter 11 0 512 147092 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment011_000 segment011_032) (Segment.join segment011_064 segment011_096)) (Segment.join (Segment.join segment011_128 segment011_160) (Segment.join segment011_192 segment011_224))) (Segment.join (Segment.join (Segment.join segment011_256 segment011_288) (Segment.join segment011_320 segment011_352)) (Segment.join (Segment.join segment011_384 segment011_416) (Segment.join segment011_448 segment011_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment012_000 : Segment quarter 12 0 32 19912 :=
  Segment.checked 0 32 19912 [
    ⟨42, [⟨56,509⟩]⟩, ⟨50, [⟨56,508⟩]⟩,
    ⟨57, [⟨56,507⟩]⟩, ⟨64, [⟨0,22⟩, ⟨56,507⟩]⟩,
    ⟨71, [⟨0,36⟩, ⟨53,506⟩]⟩, ⟨78, [⟨0,48⟩, ⟨48,96⟩, ⟨96,505⟩]⟩,
    ⟨84, [⟨0,48⟩, ⟨48,96⟩, ⟨96,504⟩]⟩, ⟨91, [⟨0,48⟩, ⟨48,96⟩, ⟨96,503⟩]⟩,
    ⟨98, [⟨0,48⟩, ⟨48,96⟩, ⟨96,502⟩]⟩, ⟨104, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨111, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨117, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨124, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨130, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨136, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨143, [⟨0,96⟩, ⟨96,492⟩]⟩,
    ⟨149, [⟨0,96⟩, ⟨96,490⟩]⟩, ⟨154, [⟨0,96⟩, ⟨96,488⟩]⟩,
    ⟨160, [⟨0,96⟩, ⟨96,486⟩]⟩, ⟨166, [⟨0,96⟩, ⟨96,484⟩]⟩,
    ⟨172, [⟨0,96⟩, ⟨96,384⟩, ⟨384,482⟩]⟩, ⟨177, [⟨0,192⟩, ⟨192,480⟩]⟩,
    ⟨183, [⟨0,192⟩, ⟨192,478⟩]⟩, ⟨188, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨193, [⟨0,192⟩, ⟨192,473⟩]⟩, ⟨198, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨203, [⟨0,192⟩, ⟨192,468⟩]⟩, ⟨208, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨217, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,455⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment012_032 : Segment quarter 12 32 64 21131 :=
  Segment.checked 32 64 21131 [
    ⟨230, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,427⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,409⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,405⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,397⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,393⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,389⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,385⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,381⟩]⟩, ⟨277, [⟨0,336⟩, ⟨336,376⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,372⟩]⟩, ⟨277, [⟨0,336⟩, ⟨336,368⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,363⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,359⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,354⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,349⟩]⟩,
    ⟨273, [⟨0,345⟩]⟩, ⟨272, [⟨0,340⟩]⟩,
    ⟨270, [⟨0,335⟩]⟩,
    ⟨268, [⟨0,330⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment012_064 : Segment quarter 12 64 96 13240 :=
  Segment.checked 64 96 13240 [
    ⟨266, [⟨0,325⟩]⟩, ⟨264, [⟨0,320⟩]⟩,
    ⟨262, [⟨0,314⟩]⟩, ⟨259, [⟨0,309⟩]⟩,
    ⟨256, [⟨0,304⟩]⟩, ⟨253, [⟨0,298⟩]⟩,
    ⟨250, [⟨0,293⟩]⟩, ⟨246, [⟨0,287⟩]⟩,
    ⟨242, [⟨0,281⟩]⟩, ⟨238, [⟨0,275⟩]⟩,
    ⟨234, [⟨0,269⟩]⟩, ⟨229, [⟨0,263⟩]⟩,
    ⟨225, [⟨0,256⟩]⟩, ⟨220, [⟨0,250⟩]⟩,
    ⟨214, [⟨0,243⟩]⟩, ⟨209, [⟨0,237⟩]⟩,
    ⟨203, [⟨0,230⟩]⟩, ⟨197, [⟨0,222⟩]⟩,
    ⟨191, [⟨0,215⟩]⟩, ⟨184, [⟨0,207⟩]⟩,
    ⟨177, [⟨0,199⟩]⟩, ⟨170, [⟨0,191⟩]⟩,
    ⟨162, [⟨0,182⟩]⟩, ⟨154, [⟨0,173⟩]⟩,
    ⟨145, [⟨0,163⟩]⟩, ⟨136, [⟨0,153⟩]⟩,
    ⟨126, [⟨0,142⟩]⟩, ⟨115, [⟨0,130⟩]⟩,
    ⟨103, [⟨0,116⟩]⟩, ⟨89, [⟨0,101⟩]⟩,
    ⟨74, [⟨0,84⟩]⟩,
    ⟨54, [⟨0,61⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment012_096 : Segment quarter 12 96 128 1390 :=
  Segment.checked 96 128 1390 [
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
    ⟨0, []⟩, ⟨0, [⟨198,247⟩]⟩,
    ⟨0, [⟨185,257⟩]⟩, ⟨0, [⟨175,265⟩]⟩,
    ⟨0, [⟨166,270⟩]⟩, ⟨0, [⟨158,275⟩]⟩,
    ⟨0, [⟨151,279⟩]⟩, ⟨0, [⟨144,283⟩]⟩,
    ⟨0, [⟨137,286⟩]⟩, ⟨0, [⟨131,289⟩]⟩,
    ⟨0, [⟨125,292⟩]⟩,
    ⟨0, [⟨119,294⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment012_128 : Segment quarter 12 128 160 7973 :=
  Segment.checked 128 160 7973 [
    ⟨0, [⟨114,296⟩]⟩, ⟨0, [⟨109,298⟩]⟩,
    ⟨0, [⟨103,300⟩]⟩, ⟨0, [⟨98,301⟩]⟩,
    ⟨0, [⟨93,302⟩]⟩, ⟨0, [⟨89,303⟩]⟩,
    ⟨0, [⟨84,304⟩]⟩, ⟨0, [⟨80,305⟩]⟩,
    ⟨0, [⟨75,306⟩]⟩, ⟨0, [⟨71,306⟩]⟩,
    ⟨0, [⟨67,307⟩]⟩, ⟨0, [⟨63,307⟩]⟩,
    ⟨0, [⟨59,307⟩]⟩, ⟨0, [⟨55,307⟩]⟩,
    ⟨0, [⟨51,306⟩]⟩, ⟨0, [⟨48,306⟩]⟩,
    ⟨0, [⟨44,306⟩]⟩, ⟨0, [⟨41,305⟩]⟩,
    ⟨0, [⟨37,304⟩]⟩, ⟨0, [⟨34,303⟩]⟩,
    ⟨0, [⟨31,302⟩]⟩, ⟨0, [⟨28,301⟩]⟩,
    ⟨0, [⟨25,300⟩]⟩, ⟨0, [⟨23,298⟩]⟩,
    ⟨0, [⟨20,297⟩]⟩, ⟨0, [⟨18,295⟩]⟩,
    ⟨0, [⟨16,294⟩]⟩, ⟨0, [⟨14,292⟩]⟩,
    ⟨0, [⟨12,290⟩]⟩, ⟨0, [⟨11,288⟩]⟩,
    ⟨0, [⟨10,286⟩]⟩,
    ⟨0, [⟨9,283⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment012_160 : Segment quarter 12 160 192 9958 :=
  Segment.checked 160 192 9958 [
    ⟨0, [⟨9,281⟩]⟩, ⟨0, [⟨8,279⟩]⟩,
    ⟨0, [⟨8,276⟩]⟩, ⟨21, [⟨8,273⟩]⟩,
    ⟨43, [⟨8,270⟩]⟩, ⟨57, [⟨8,267⟩]⟩,
    ⟨67, [⟨8,264⟩]⟩, ⟨76, [⟨7,261⟩]⟩,
    ⟨84, [⟨6,257⟩]⟩, ⟨90, [⟨2,254⟩]⟩,
    ⟨96, [⟨0,250⟩]⟩, ⟨101, [⟨0,246⟩]⟩,
    ⟨106, [⟨0,242⟩]⟩, ⟨110, [⟨0,238⟩]⟩,
    ⟨113, [⟨0,234⟩]⟩, ⟨116, [⟨0,229⟩]⟩,
    ⟨119, [⟨0,225⟩]⟩, ⟨121, [⟨0,220⟩]⟩,
    ⟨123, [⟨0,215⟩]⟩, ⟨124, [⟨0,210⟩]⟩,
    ⟨125, [⟨0,205⟩]⟩, ⟨126, [⟨0,200⟩]⟩,
    ⟨126, [⟨0,194⟩]⟩, ⟨125, [⟨0,188⟩]⟩,
    ⟨124, [⟨0,182⟩]⟩, ⟨122, [⟨0,176⟩]⟩,
    ⟨120, [⟨0,169⟩]⟩, ⟨118, [⟨0,163⟩]⟩,
    ⟨115, [⟨0,155⟩]⟩, ⟨111, [⟨0,148⟩]⟩,
    ⟨107, [⟨0,140⟩]⟩,
    ⟨102, [⟨0,131⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment012_192 : Segment quarter 12 192 224 1076 :=
  Segment.checked 192 224 1076 [
    ⟨97, [⟨0,122⟩]⟩, ⟨90, [⟨0,112⟩]⟩,
    ⟨83, [⟨0,101⟩]⟩, ⟨74, [⟨0,89⟩]⟩,
    ⟨64, [⟨0,75⟩]⟩, ⟨50, [⟨0,57⟩]⟩,
    ⟨31, [⟨0,31⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment012_224 : Segment quarter 12 224 256 0 :=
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
theorem segment012_256 : Segment quarter 12 256 288 0 :=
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
theorem segment012_288 : Segment quarter 12 288 320 3483 :=
  Segment.checked 288 320 3483 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨28, [⟨0,25⟩]⟩,
    ⟨46, [⟨0,51⟩]⟩, ⟨58, [⟨0,68⟩]⟩,
    ⟨67, [⟨0,81⟩]⟩, ⟨75, [⟨0,92⟩]⟩,
    ⟨81, [⟨0,103⟩]⟩, ⟨87, [⟨0,112⟩]⟩,
    ⟨91, [⟨0,120⟩]⟩, ⟨95, [⟨0,128⟩]⟩,
    ⟨98, [⟨0,135⟩]⟩, ⟨100, [⟨0,142⟩]⟩,
    ⟨102, [⟨0,149⟩]⟩, ⟨103, [⟨0,155⟩]⟩,
    ⟨104, [⟨0,161⟩]⟩, ⟨104, [⟨0,167⟩]⟩,
    ⟨103, [⟨0,172⟩]⟩,
    ⟨102, [⟨0,178⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment012_320 : Segment quarter 12 320 352 7821 :=
  Segment.checked 320 352 7821 [
    ⟨101, [⟨0,183⟩]⟩, ⟨98, [⟨0,188⟩]⟩,
    ⟨96, [⟨0,192⟩]⟩, ⟨92, [⟨0,197⟩]⟩,
    ⟨89, [⟨0,201⟩]⟩, ⟨84, [⟨3,205⟩]⟩,
    ⟨79, [⟨7,209⟩]⟩, ⟨72, [⟨8,213⟩]⟩,
    ⟨65, [⟨9,216⟩]⟩, ⟨56, [⟨9,220⟩]⟩,
    ⟨45, [⟨10,223⟩]⟩, ⟨28, [⟨10,226⟩]⟩,
    ⟨0, [⟨10,229⟩]⟩, ⟨0, [⟨9,232⟩]⟩,
    ⟨0, [⟨10,235⟩]⟩, ⟨0, [⟨10,238⟩]⟩,
    ⟨0, [⟨11,240⟩]⟩, ⟨0, [⟨12,242⟩]⟩,
    ⟨0, [⟨13,244⟩]⟩, ⟨0, [⟨15,246⟩]⟩,
    ⟨0, [⟨16,248⟩]⟩, ⟨0, [⟨19,250⟩]⟩,
    ⟨0, [⟨21,252⟩]⟩, ⟨0, [⟨24,253⟩]⟩,
    ⟨0, [⟨26,255⟩]⟩, ⟨0, [⟨29,256⟩]⟩,
    ⟨0, [⟨33,257⟩]⟩, ⟨0, [⟨36,258⟩]⟩,
    ⟨0, [⟨39,259⟩]⟩, ⟨0, [⟨43,259⟩]⟩,
    ⟨0, [⟨47,260⟩]⟩,
    ⟨0, [⟨51,260⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment012_352 : Segment quarter 12 352 384 2654 :=
  Segment.checked 352 384 2654 [
    ⟨0, [⟨55,260⟩]⟩, ⟨0, [⟨59,260⟩]⟩,
    ⟨0, [⟨63,260⟩]⟩, ⟨0, [⟨68,259⟩]⟩,
    ⟨0, [⟨72,259⟩]⟩, ⟨0, [⟨77,258⟩]⟩,
    ⟨0, [⟨82,257⟩]⟩, ⟨0, [⟨88,255⟩]⟩,
    ⟨0, [⟨93,254⟩]⟩, ⟨0, [⟨99,252⟩]⟩,
    ⟨0, [⟨105,250⟩]⟩, ⟨0, [⟨111,247⟩]⟩,
    ⟨0, [⟨118,244⟩]⟩, ⟨0, [⟨125,240⟩]⟩,
    ⟨0, [⟨133,236⟩]⟩, ⟨0, [⟨142,231⟩]⟩,
    ⟨0, [⟨152,224⟩]⟩, ⟨0, [⟨165,215⟩]⟩,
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
theorem segment012_384 : Segment quarter 12 384 416 2547 :=
  Segment.checked 384 416 2547 [
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨55, [⟨0,62⟩]⟩, ⟨75, [⟨0,86⟩]⟩,
    ⟨91, [⟨0,104⟩]⟩, ⟨104, [⟨0,119⟩]⟩,
    ⟨116, [⟨0,133⟩]⟩, ⟨127, [⟨0,145⟩]⟩,
    ⟨137, [⟨0,156⟩]⟩, ⟨146, [⟨0,167⟩]⟩,
    ⟨155, [⟨0,177⟩]⟩,
    ⟨163, [⟨0,186⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment012_416 : Segment quarter 12 416 448 17149 :=
  Segment.checked 416 448 17149 [
    ⟨171, [⟨0,195⟩]⟩, ⟨178, [⟨0,204⟩]⟩,
    ⟨185, [⟨0,212⟩]⟩, ⟨191, [⟨0,220⟩]⟩,
    ⟨198, [⟨0,228⟩]⟩, ⟨203, [⟨0,235⟩]⟩,
    ⟨209, [⟨0,242⟩]⟩, ⟨214, [⟨0,249⟩]⟩,
    ⟨219, [⟨0,256⟩]⟩, ⟨224, [⟨0,263⟩]⟩,
    ⟨228, [⟨0,269⟩]⟩, ⟨233, [⟨0,276⟩]⟩,
    ⟨237, [⟨0,282⟩]⟩, ⟨240, [⟨0,288⟩]⟩,
    ⟨244, [⟨0,294⟩]⟩, ⟨247, [⟨0,300⟩]⟩,
    ⟨250, [⟨0,305⟩]⟩, ⟨253, [⟨0,311⟩]⟩,
    ⟨255, [⟨0,316⟩]⟩, ⟨258, [⟨0,322⟩]⟩,
    ⟨260, [⟨0,327⟩]⟩, ⟨262, [⟨0,332⟩]⟩,
    ⟨263, [⟨0,337⟩]⟩, ⟨265, [⟨0,343⟩]⟩,
    ⟨266, [⟨0,347⟩]⟩, ⟨267, [⟨0,352⟩]⟩,
    ⟨268, [⟨0,357⟩]⟩, ⟨269, [⟨0,362⟩]⟩,
    ⟨269, [⟨0,366⟩]⟩, ⟨269, [⟨0,371⟩]⟩,
    ⟨269, [⟨0,376⟩]⟩,
    ⟨268, [⟨0,380⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment012_448 : Segment quarter 12 448 480 21337 :=
  Segment.checked 448 480 21337 [
    ⟨268, [⟨0,192⟩, ⟨192,384⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,389⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,393⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,397⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,401⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,405⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,409⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,413⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,420⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,424⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,444⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,447⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,456⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨204, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨199, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨194, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨189, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨184, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨179, [⟨0,192⟩, ⟨192,476⟩]⟩, ⟨174, [⟨0,192⟩, ⟨192,479⟩]⟩,
    ⟨168, [⟨0,192⟩, ⟨192,481⟩]⟩,
    ⟨163, [⟨0,192⟩, ⟨192,483⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment012_480 : Segment quarter 12 480 512 17455 :=
  Segment.checked 480 512 17455 [
    ⟨157, [⟨0,192⟩, ⟨192,485⟩]⟩, ⟨151, [⟨0,192⟩, ⟨192,487⟩]⟩,
    ⟨145, [⟨0,192⟩, ⟨192,489⟩]⟩, ⟨139, [⟨0,192⟩, ⟨192,491⟩]⟩,
    ⟨133, [⟨0,192⟩, ⟨192,492⟩]⟩, ⟨127, [⟨0,192⟩, ⟨192,494⟩]⟩,
    ⟨121, [⟨0,192⟩, ⟨192,496⟩]⟩, ⟨115, [⟨0,192⟩, ⟨192,497⟩]⟩,
    ⟨108, [⟨0,192⟩, ⟨192,498⟩]⟩, ⟨102, [⟨0,192⟩, ⟨192,500⟩]⟩,
    ⟨95, [⟨0,192⟩, ⟨192,501⟩]⟩, ⟨88, [⟨0,192⟩, ⟨192,502⟩]⟩,
    ⟨82, [⟨0,192⟩, ⟨192,503⟩]⟩, ⟨75, [⟨0,384⟩, ⟨384,504⟩]⟩,
    ⟨68, [⟨16,505⟩]⟩, ⟨61, [⟨29,506⟩]⟩,
    ⟨54, [⟨34,507⟩]⟩, ⟨47, [⟨36,508⟩]⟩,
    ⟨40, [⟨37,509⟩]⟩, ⟨32, [⟨38,509⟩]⟩,
    ⟨25, [⟨39,510⟩]⟩, ⟨16, [⟨39,510⟩]⟩,
    ⟨5, [⟨40,510⟩]⟩, ⟨0, [⟨40,511⟩]⟩,
    ⟨0, [⟨42,511⟩]⟩, ⟨0, [⟨43,511⟩]⟩,
    ⟨0, [⟨45,511⟩]⟩, ⟨0, [⟨47,511⟩]⟩,
    ⟨11, [⟨49,510⟩]⟩, ⟨20, [⟨51,510⟩]⟩,
    ⟨28, [⟨53,510⟩]⟩,
    ⟨35, [⟨54,509⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row012 : Segment quarter 12 0 512 147126 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment012_000 segment012_032) (Segment.join segment012_064 segment012_096)) (Segment.join (Segment.join segment012_128 segment012_160) (Segment.join segment012_192 segment012_224))) (Segment.join (Segment.join (Segment.join segment012_256 segment012_288) (Segment.join segment012_320 segment012_352)) (Segment.join (Segment.join segment012_384 segment012_416) (Segment.join segment012_448 segment012_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment013_000 : Segment quarter 13 0 32 20016 :=
  Segment.checked 0 32 20016 [
    ⟨46, [⟨57,508⟩]⟩, ⟨53, [⟨57,508⟩]⟩,
    ⟨60, [⟨0,15⟩, ⟨57,507⟩]⟩, ⟨67, [⟨0,29⟩, ⟨56,506⟩]⟩,
    ⟨74, [⟨0,48⟩, ⟨48,72⟩, ⟨72,505⟩]⟩, ⟨81, [⟨0,48⟩, ⟨48,96⟩, ⟨96,504⟩]⟩,
    ⟨88, [⟨0,48⟩, ⟨48,96⟩, ⟨96,503⟩]⟩, ⟨95, [⟨0,48⟩, ⟨48,96⟩, ⟨96,502⟩]⟩,
    ⟨101, [⟨0,96⟩, ⟨96,501⟩]⟩, ⟨108, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨114, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨121, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨127, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨133, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨140, [⟨0,96⟩, ⟨96,492⟩]⟩, ⟨146, [⟨0,96⟩, ⟨96,491⟩]⟩,
    ⟨152, [⟨0,96⟩, ⟨96,489⟩]⟩, ⟨158, [⟨0,96⟩, ⟨96,487⟩]⟩,
    ⟨163, [⟨0,96⟩, ⟨96,485⟩]⟩, ⟨169, [⟨0,96⟩, ⟨96,384⟩, ⟨384,483⟩]⟩,
    ⟨175, [⟨0,96⟩, ⟨96,384⟩, ⟨384,481⟩]⟩, ⟨180, [⟨0,192⟩, ⟨192,479⟩]⟩,
    ⟨186, [⟨0,192⟩, ⟨192,477⟩]⟩, ⟨191, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨196, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨201, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨206, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨210, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨215, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨219, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,454⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment013_032 : Segment quarter 13 32 64 21097 :=
  Segment.checked 32 64 21097 [
    ⟨232, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,418⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,411⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,407⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,403⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,395⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,391⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,387⟩]⟩, ⟨277, [⟨0,336⟩, ⟨336,383⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,379⟩]⟩, ⟨278, [⟨0,336⟩, ⟨336,374⟩]⟩,
    ⟨278, [⟨0,336⟩, ⟨336,370⟩]⟩, ⟨278, [⟨0,336⟩, ⟨336,365⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,361⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,356⟩]⟩,
    ⟨275, [⟨0,336⟩, ⟨336,352⟩]⟩, ⟨274, [⟨0,345⟩, ⟨345,347⟩]⟩,
    ⟨273, [⟨0,342⟩]⟩, ⟨271, [⟨0,337⟩]⟩,
    ⟨270, [⟨0,332⟩]⟩,
    ⟨268, [⟨0,327⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment013_064 : Segment quarter 13 64 96 13024 :=
  Segment.checked 64 96 13024 [
    ⟨266, [⟨0,322⟩]⟩, ⟨263, [⟨0,317⟩]⟩,
    ⟨261, [⟨0,312⟩]⟩, ⟨258, [⟨0,307⟩]⟩,
    ⟨255, [⟨0,301⟩]⟩, ⟨252, [⟨0,296⟩]⟩,
    ⟨248, [⟨0,290⟩]⟩, ⟨245, [⟨0,284⟩]⟩,
    ⟨241, [⟨0,278⟩]⟩, ⟨237, [⟨0,272⟩]⟩,
    ⟨232, [⟨0,266⟩]⟩, ⟨228, [⟨0,260⟩]⟩,
    ⟨223, [⟨0,254⟩]⟩, ⟨218, [⟨0,247⟩]⟩,
    ⟨212, [⟨0,240⟩]⟩, ⟨207, [⟨0,233⟩]⟩,
    ⟨201, [⟨0,226⟩]⟩, ⟨195, [⟨0,219⟩]⟩,
    ⟨188, [⟨0,212⟩]⟩, ⟨181, [⟨0,204⟩]⟩,
    ⟨174, [⟨0,196⟩]⟩, ⟨167, [⟨0,187⟩]⟩,
    ⟨159, [⟨0,178⟩]⟩, ⟨150, [⟨0,169⟩]⟩,
    ⟨141, [⟨0,159⟩]⟩, ⟨132, [⟨0,148⟩]⟩,
    ⟨121, [⟨0,137⟩]⟩, ⟨110, [⟨0,124⟩]⟩,
    ⟨98, [⟨0,110⟩]⟩, ⟨83, [⟨0,95⟩]⟩,
    ⟨67, [⟨0,75⟩]⟩,
    ⟨44, [⟨0,49⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment013_096 : Segment quarter 13 96 128 1534 :=
  Segment.checked 96 128 1534 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨199,249⟩]⟩, ⟨0, [⟨186,259⟩]⟩,
    ⟨0, [⟨176,266⟩]⟩, ⟨0, [⟨167,272⟩]⟩,
    ⟨0, [⟨159,276⟩]⟩, ⟨0, [⟨152,281⟩]⟩,
    ⟨0, [⟨145,284⟩]⟩, ⟨0, [⟨139,288⟩]⟩,
    ⟨0, [⟨132,290⟩]⟩, ⟨0, [⟨126,293⟩]⟩,
    ⟨0, [⟨121,295⟩]⟩,
    ⟨0, [⟨115,298⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment013_128 : Segment quarter 13 128 160 8095 :=
  Segment.checked 128 160 8095 [
    ⟨0, [⟨110,299⟩]⟩, ⟨0, [⟨105,301⟩]⟩,
    ⟨0, [⟨100,303⟩]⟩, ⟨0, [⟨95,304⟩]⟩,
    ⟨0, [⟨90,305⟩]⟩, ⟨0, [⟨85,306⟩]⟩,
    ⟨0, [⟨81,307⟩]⟩, ⟨0, [⟨76,307⟩]⟩,
    ⟨0, [⟨72,308⟩]⟩, ⟨0, [⟨68,308⟩]⟩,
    ⟨0, [⟨64,309⟩]⟩, ⟨0, [⟨60,309⟩]⟩,
    ⟨0, [⟨56,309⟩]⟩, ⟨0, [⟨52,308⟩]⟩,
    ⟨0, [⟨49,308⟩]⟩, ⟨0, [⟨45,307⟩]⟩,
    ⟨0, [⟨42,307⟩]⟩, ⟨0, [⟨38,306⟩]⟩,
    ⟨0, [⟨35,305⟩]⟩, ⟨0, [⟨32,304⟩]⟩,
    ⟨0, [⟨29,303⟩]⟩, ⟨0, [⟨26,302⟩]⟩,
    ⟨0, [⟨24,301⟩]⟩, ⟨0, [⟨21,299⟩]⟩,
    ⟨0, [⟨19,298⟩]⟩, ⟨0, [⟨17,296⟩]⟩,
    ⟨0, [⟨15,294⟩]⟩, ⟨0, [⟨13,292⟩]⟩,
    ⟨0, [⟨11,290⟩]⟩, ⟨0, [⟨10,288⟩]⟩,
    ⟨0, [⟨9,286⟩]⟩,
    ⟨0, [⟨9,284⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment013_160 : Segment quarter 13 160 192 10000 :=
  Segment.checked 160 192 10000 [
    ⟨0, [⟨8,281⟩]⟩, ⟨0, [⟨8,279⟩]⟩,
    ⟨0, [⟨8,276⟩]⟩, ⟨37, [⟨8,273⟩]⟩,
    ⟨53, [⟨8,270⟩]⟩, ⟨64, [⟨8,267⟩]⟩,
    ⟨74, [⟨8,264⟩]⟩, ⟨81, [⟨6,260⟩]⟩,
    ⟨88, [⟨4,257⟩]⟩, ⟨94, [⟨0,253⟩]⟩,
    ⟨100, [⟨0,249⟩]⟩, ⟨105, [⟨0,245⟩]⟩,
    ⟨109, [⟨0,241⟩]⟩, ⟨112, [⟨0,237⟩]⟩,
    ⟨116, [⟨0,233⟩]⟩, ⟨118, [⟨0,228⟩]⟩,
    ⟨121, [⟨0,224⟩]⟩, ⟨123, [⟨0,219⟩]⟩,
    ⟨124, [⟨0,214⟩]⟩, ⟨125, [⟨0,209⟩]⟩,
    ⟨126, [⟨0,204⟩]⟩, ⟨127, [⟨0,198⟩]⟩,
    ⟨126, [⟨0,192⟩]⟩, ⟨125, [⟨0,187⟩]⟩,
    ⟨124, [⟨0,180⟩]⟩, ⟨122, [⟨0,174⟩]⟩,
    ⟨120, [⟨0,167⟩]⟩, ⟨117, [⟨0,160⟩]⟩,
    ⟨114, [⟨0,153⟩]⟩, ⟨110, [⟨0,145⟩]⟩,
    ⟨106, [⟨0,137⟩]⟩,
    ⟨101, [⟨0,128⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment013_192 : Segment quarter 13 192 224 986 :=
  Segment.checked 192 224 986 [
    ⟨95, [⟨0,118⟩]⟩, ⟨88, [⟨0,108⟩]⟩,
    ⟨80, [⟨0,97⟩]⟩, ⟨71, [⟨0,84⟩]⟩,
    ⟨59, [⟨0,68⟩]⟩, ⟨44, [⟨0,49⟩]⟩,
    ⟨17, [⟨0,8⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment013_224 : Segment quarter 13 224 256 0 :=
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
theorem segment013_256 : Segment quarter 13 256 288 0 :=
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
theorem segment013_288 : Segment quarter 13 288 320 3567 :=
  Segment.checked 288 320 3567 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨36, [⟨0,37⟩]⟩,
    ⟨51, [⟨0,58⟩]⟩, ⟨62, [⟨0,73⟩]⟩,
    ⟨70, [⟨0,85⟩]⟩, ⟨77, [⟨0,96⟩]⟩,
    ⟨83, [⟨0,106⟩]⟩, ⟨88, [⟨0,115⟩]⟩,
    ⟨92, [⟨0,123⟩]⟩, ⟨95, [⟨0,131⟩]⟩,
    ⟨98, [⟨0,138⟩]⟩, ⟨101, [⟨0,145⟩]⟩,
    ⟨102, [⟨0,151⟩]⟩, ⟨103, [⟨0,157⟩]⟩,
    ⟨103, [⟨0,163⟩]⟩, ⟨103, [⟨0,169⟩]⟩,
    ⟨102, [⟨0,174⟩]⟩,
    ⟨101, [⟨0,179⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment013_320 : Segment quarter 13 320 352 7694 :=
  Segment.checked 320 352 7694 [
    ⟨99, [⟨0,184⟩]⟩, ⟨96, [⟨0,189⟩]⟩,
    ⟨93, [⟨0,193⟩]⟩, ⟨89, [⟨0,197⟩]⟩,
    ⟨85, [⟨0,202⟩]⟩, ⟨80, [⟨6,206⟩]⟩,
    ⟨74, [⟨8,209⟩]⟩, ⟨67, [⟨9,213⟩]⟩,
    ⟨59, [⟨9,217⟩]⟩, ⟨49, [⟨10,220⟩]⟩,
    ⟨34, [⟨10,223⟩]⟩, ⟨0, [⟨10,226⟩]⟩,
    ⟨0, [⟨10,229⟩]⟩, ⟨0, [⟨10,232⟩]⟩,
    ⟨0, [⟨10,235⟩]⟩, ⟨0, [⟨10,237⟩]⟩,
    ⟨0, [⟨11,240⟩]⟩, ⟨0, [⟨12,242⟩]⟩,
    ⟨0, [⟨14,244⟩]⟩, ⟨0, [⟨16,246⟩]⟩,
    ⟨0, [⟨18,248⟩]⟩, ⟨0, [⟨20,249⟩]⟩,
    ⟨0, [⟨23,251⟩]⟩, ⟨0, [⟨26,252⟩]⟩,
    ⟨0, [⟨29,253⟩]⟩, ⟨0, [⟨32,255⟩]⟩,
    ⟨0, [⟨35,256⟩]⟩, ⟨0, [⟨38,256⟩]⟩,
    ⟨0, [⟨42,257⟩]⟩, ⟨0, [⟨46,258⟩]⟩,
    ⟨0, [⟨49,258⟩]⟩,
    ⟨0, [⟨53,258⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment013_352 : Segment quarter 13 352 384 2439 :=
  Segment.checked 352 384 2439 [
    ⟨0, [⟨58,258⟩]⟩, ⟨0, [⟨62,258⟩]⟩,
    ⟨0, [⟨67,257⟩]⟩, ⟨0, [⟨71,257⟩]⟩,
    ⟨0, [⟨76,256⟩]⟩, ⟨0, [⟨81,255⟩]⟩,
    ⟨0, [⟨86,254⟩]⟩, ⟨0, [⟨92,252⟩]⟩,
    ⟨0, [⟨98,250⟩]⟩, ⟨0, [⟨104,248⟩]⟩,
    ⟨0, [⟨110,245⟩]⟩, ⟨0, [⟨117,242⟩]⟩,
    ⟨0, [⟨124,239⟩]⟩, ⟨0, [⟨132,235⟩]⟩,
    ⟨0, [⟨141,230⟩]⟩, ⟨0, [⟨151,223⟩]⟩,
    ⟨0, [⟨164,214⟩]⟩, ⟨0, []⟩,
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
theorem segment013_384 : Segment quarter 13 384 416 2693 :=
  Segment.checked 384 416 2693 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨39, [⟨0,43⟩]⟩,
    ⟨64, [⟨0,73⟩]⟩, ⟨82, [⟨0,93⟩]⟩,
    ⟨97, [⟨0,110⟩]⟩, ⟨109, [⟨0,125⟩]⟩,
    ⟨121, [⟨0,138⟩]⟩, ⟨131, [⟨0,150⟩]⟩,
    ⟨141, [⟨0,161⟩]⟩, ⟨150, [⟨0,171⟩]⟩,
    ⟨158, [⟨0,181⟩]⟩,
    ⟨166, [⟨0,190⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment013_416 : Segment quarter 13 416 448 17268 :=
  Segment.checked 416 448 17268 [
    ⟨174, [⟨0,199⟩]⟩, ⟨181, [⟨0,207⟩]⟩,
    ⟨188, [⟨0,215⟩]⟩, ⟨194, [⟨0,223⟩]⟩,
    ⟨200, [⟨0,231⟩]⟩, ⟨206, [⟨0,238⟩]⟩,
    ⟨211, [⟨0,245⟩]⟩, ⟨216, [⟨0,252⟩]⟩,
    ⟨221, [⟨0,259⟩]⟩, ⟨226, [⟨0,266⟩]⟩,
    ⟨230, [⟨0,272⟩]⟩, ⟨234, [⟨0,278⟩]⟩,
    ⟨238, [⟨0,284⟩]⟩, ⟨242, [⟨0,290⟩]⟩,
    ⟨245, [⟨0,296⟩]⟩, ⟨248, [⟨0,302⟩]⟩,
    ⟨251, [⟨0,308⟩]⟩, ⟨254, [⟨0,313⟩]⟩,
    ⟨256, [⟨0,319⟩]⟩, ⟨258, [⟨0,324⟩]⟩,
    ⟨260, [⟨0,329⟩]⟩, ⟨262, [⟨0,335⟩]⟩,
    ⟨264, [⟨0,340⟩]⟩, ⟨265, [⟨0,345⟩]⟩,
    ⟨266, [⟨0,350⟩]⟩, ⟨267, [⟨0,355⟩]⟩,
    ⟨268, [⟨0,359⟩]⟩, ⟨269, [⟨0,364⟩]⟩,
    ⟨269, [⟨0,369⟩]⟩, ⟨269, [⟨0,373⟩]⟩,
    ⟨268, [⟨0,378⟩]⟩,
    ⟨268, [⟨0,382⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment013_448 : Segment quarter 13 448 480 21317 :=
  Segment.checked 448 480 21317 [
    ⟨267, [⟨0,385⟩, ⟨385,386⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,390⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,395⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,403⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,407⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,411⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,418⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,422⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨244, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,439⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨219, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨215, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨210, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨206, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨201, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨196, [⟨0,192⟩, ⟨192,468⟩]⟩, ⟨191, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨186, [⟨0,192⟩, ⟨192,473⟩]⟩, ⟨181, [⟨0,192⟩, ⟨192,475⟩]⟩,
    ⟨176, [⟨0,192⟩, ⟨192,478⟩]⟩, ⟨171, [⟨0,192⟩, ⟨192,480⟩]⟩,
    ⟨165, [⟨0,192⟩, ⟨192,482⟩]⟩,
    ⟨160, [⟨0,192⟩, ⟨192,484⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment013_480 : Segment quarter 13 480 512 17375 :=
  Segment.checked 480 512 17375 [
    ⟨154, [⟨0,192⟩, ⟨192,486⟩]⟩, ⟨148, [⟨0,192⟩, ⟨192,488⟩]⟩,
    ⟨142, [⟨0,192⟩, ⟨192,490⟩]⟩, ⟨136, [⟨0,192⟩, ⟨192,491⟩]⟩,
    ⟨130, [⟨0,192⟩, ⟨192,493⟩]⟩, ⟨124, [⟨0,192⟩, ⟨192,495⟩]⟩,
    ⟨117, [⟨0,192⟩, ⟨192,496⟩]⟩, ⟨111, [⟨0,192⟩, ⟨192,498⟩]⟩,
    ⟨105, [⟨0,192⟩, ⟨192,499⟩]⟩, ⟨98, [⟨0,192⟩, ⟨192,500⟩]⟩,
    ⟨91, [⟨0,192⟩, ⟨192,502⟩]⟩, ⟨85, [⟨0,192⟩, ⟨192,503⟩]⟩,
    ⟨78, [⟨0,504⟩]⟩, ⟨71, [⟨0,505⟩]⟩,
    ⟨64, [⟨25,506⟩]⟩, ⟨57, [⟨31,507⟩]⟩,
    ⟨50, [⟨34,507⟩]⟩, ⟨43, [⟨36,508⟩]⟩,
    ⟨35, [⟨37,509⟩]⟩, ⟨28, [⟨38,509⟩]⟩,
    ⟨20, [⟨38,510⟩]⟩, ⟨10, [⟨39,510⟩]⟩,
    ⟨0, [⟨39,510⟩]⟩, ⟨0, [⟨41,511⟩]⟩,
    ⟨0, [⟨42,511⟩]⟩, ⟨0, [⟨44,511⟩]⟩,
    ⟨0, [⟨46,511⟩]⟩, ⟨1, [⟨48,510⟩]⟩,
    ⟨15, [⟨50,510⟩]⟩, ⟨24, [⟨52,510⟩]⟩,
    ⟨31, [⟨54,509⟩]⟩,
    ⟨39, [⟨56,509⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row013 : Segment quarter 13 0 512 147105 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment013_000 segment013_032) (Segment.join segment013_064 segment013_096)) (Segment.join (Segment.join segment013_128 segment013_160) (Segment.join segment013_192 segment013_224))) (Segment.join (Segment.join (Segment.join segment013_256 segment013_288) (Segment.join segment013_320 segment013_352)) (Segment.join (Segment.join segment013_384 segment013_416) (Segment.join segment013_448 segment013_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment014_000 : Segment quarter 14 0 32 20099 :=
  Segment.checked 0 32 20099 [
    ⟨50, [⟨58,508⟩]⟩, ⟨57, [⟨0,2⟩, ⟨58,507⟩]⟩,
    ⟨64, [⟨0,23⟩, ⟨58,506⟩]⟩, ⟨71, [⟨0,37⟩, ⟨56,506⟩]⟩,
    ⟨78, [⟨0,48⟩, ⟨48,72⟩, ⟨72,505⟩]⟩, ⟨85, [⟨0,48⟩, ⟨48,96⟩, ⟨96,504⟩]⟩,
    ⟨91, [⟨0,48⟩, ⟨48,96⟩, ⟨96,503⟩]⟩, ⟨98, [⟨0,48⟩, ⟨48,96⟩, ⟨96,501⟩]⟩,
    ⟨105, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨111, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨118, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨124, [⟨0,96⟩, ⟨96,496⟩]⟩,
    ⟨130, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨137, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨143, [⟨0,96⟩, ⟨96,491⟩]⟩, ⟨149, [⟨0,96⟩, ⟨96,490⟩]⟩,
    ⟨155, [⟨0,96⟩, ⟨96,488⟩]⟩, ⟨161, [⟨0,96⟩, ⟨96,486⟩]⟩,
    ⟨166, [⟨0,96⟩, ⟨96,384⟩, ⟨384,484⟩]⟩, ⟨172, [⟨0,96⟩, ⟨96,384⟩, ⟨384,482⟩]⟩,
    ⟨178, [⟨0,192⟩, ⟨192,480⟩]⟩, ⟨183, [⟨0,192⟩, ⟨192,478⟩]⟩,
    ⟨188, [⟨0,192⟩, ⟨192,475⟩]⟩, ⟨194, [⟨0,192⟩, ⟨192,473⟩]⟩,
    ⟨199, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨203, [⟨0,192⟩, ⟨192,468⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,452⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment014_032 : Segment quarter 14 32 64 21060 :=
  Segment.checked 32 64 21060 [
    ⟨234, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,423⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,420⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,409⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,405⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,401⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,397⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,393⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,389⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,385⟩]⟩, ⟨277, [⟨0,336⟩, ⟨336,381⟩]⟩,
    ⟨278, [⟨0,336⟩, ⟨336,376⟩]⟩, ⟨278, [⟨0,336⟩, ⟨336,372⟩]⟩,
    ⟨278, [⟨0,336⟩, ⟨336,368⟩]⟩, ⟨278, [⟨0,336⟩, ⟨336,363⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,359⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,354⟩]⟩,
    ⟨275, [⟨0,336⟩, ⟨336,349⟩]⟩, ⟨274, [⟨0,342⟩, ⟨342,345⟩]⟩,
    ⟨273, [⟨0,340⟩]⟩, ⟨271, [⟨0,335⟩]⟩,
    ⟨269, [⟨0,330⟩]⟩,
    ⟨267, [⟨0,325⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment014_064 : Segment quarter 14 64 96 12789 :=
  Segment.checked 64 96 12789 [
    ⟨265, [⟨0,320⟩]⟩, ⟨262, [⟨0,315⟩]⟩,
    ⟨260, [⟨0,309⟩]⟩, ⟨257, [⟨0,304⟩]⟩,
    ⟨254, [⟨0,299⟩]⟩, ⟨250, [⟨0,293⟩]⟩,
    ⟨247, [⟨0,287⟩]⟩, ⟨243, [⟨0,282⟩]⟩,
    ⟨239, [⟨0,276⟩]⟩, ⟨235, [⟨0,270⟩]⟩,
    ⟨230, [⟨0,263⟩]⟩, ⟨226, [⟨0,257⟩]⟩,
    ⟨221, [⟨0,251⟩]⟩, ⟨215, [⟨0,244⟩]⟩,
    ⟨210, [⟨0,237⟩]⟩, ⟨204, [⟨0,230⟩]⟩,
    ⟨198, [⟨0,223⟩]⟩, ⟨192, [⟨0,216⟩]⟩,
    ⟨185, [⟨0,208⟩]⟩, ⟨178, [⟨0,200⟩]⟩,
    ⟨171, [⟨0,192⟩]⟩, ⟨163, [⟨0,183⟩]⟩,
    ⟨155, [⟨0,174⟩]⟩, ⟨147, [⟨0,165⟩]⟩,
    ⟨137, [⟨0,155⟩]⟩, ⟨128, [⟨0,144⟩]⟩,
    ⟨117, [⟨0,132⟩]⟩, ⟨105, [⟨0,119⟩]⟩,
    ⟨92, [⟨0,104⟩]⟩, ⟨77, [⟨0,87⟩]⟩,
    ⟨58, [⟨0,66⟩]⟩,
    ⟨30, [⟨0,33⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment014_096 : Segment quarter 14 96 128 1726 :=
  Segment.checked 96 128 1726 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨200,250⟩]⟩,
    ⟨0, [⟨187,260⟩]⟩, ⟨0, [⟨177,267⟩]⟩,
    ⟨0, [⟨168,273⟩]⟩, ⟨0, [⟨160,278⟩]⟩,
    ⟨0, [⟨153,282⟩]⟩, ⟨0, [⟨146,286⟩]⟩,
    ⟨0, [⟨140,289⟩]⟩, ⟨0, [⟨134,292⟩]⟩,
    ⟨0, [⟨128,294⟩]⟩, ⟨0, [⟨122,297⟩]⟩,
    ⟨0, [⟨116,299⟩]⟩,
    ⟨0, [⟨111,301⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment014_128 : Segment quarter 14 128 160 8213 :=
  Segment.checked 128 160 8213 [
    ⟨0, [⟨106,302⟩]⟩, ⟨0, [⟨101,304⟩]⟩,
    ⟨0, [⟨96,305⟩]⟩, ⟨0, [⟨91,307⟩]⟩,
    ⟨0, [⟨87,308⟩]⟩, ⟨0, [⟨82,308⟩]⟩,
    ⟨0, [⟨78,309⟩]⟩, ⟨0, [⟨73,310⟩]⟩,
    ⟨0, [⟨69,310⟩]⟩, ⟨0, [⟨65,310⟩]⟩,
    ⟨0, [⟨61,310⟩]⟩, ⟨0, [⟨57,310⟩]⟩,
    ⟨0, [⟨53,310⟩]⟩, ⟨0, [⟨50,310⟩]⟩,
    ⟨0, [⟨46,309⟩]⟩, ⟨0, [⟨43,309⟩]⟩,
    ⟨0, [⟨39,308⟩]⟩, ⟨0, [⟨36,307⟩]⟩,
    ⟨0, [⟨33,306⟩]⟩, ⟨0, [⟨30,305⟩]⟩,
    ⟨0, [⟨27,304⟩]⟩, ⟨0, [⟨24,303⟩]⟩,
    ⟨0, [⟨22,301⟩]⟩, ⟨0, [⟨19,300⟩]⟩,
    ⟨0, [⟨17,298⟩]⟩, ⟨0, [⟨15,297⟩]⟩,
    ⟨0, [⟨13,295⟩]⟩, ⟨0, [⟨12,293⟩]⟩,
    ⟨0, [⟨11,291⟩]⟩, ⟨0, [⟨10,288⟩]⟩,
    ⟨0, [⟨9,286⟩]⟩,
    ⟨0, [⟨9,284⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment014_160 : Segment quarter 14 160 192 10059 :=
  Segment.checked 160 192 10059 [
    ⟨0, [⟨8,281⟩]⟩, ⟨0, [⟨8,278⟩]⟩,
    ⟨30, [⟨8,276⟩]⟩, ⟨48, [⟨8,273⟩]⟩,
    ⟨61, [⟨8,270⟩]⟩, ⟨71, [⟨8,266⟩]⟩,
    ⟨79, [⟨7,263⟩]⟩, ⟨86, [⟨5,260⟩]⟩,
    ⟨93, [⟨0,256⟩]⟩, ⟨98, [⟨0,252⟩]⟩,
    ⟨103, [⟨0,249⟩]⟩, ⟨108, [⟨0,245⟩]⟩,
    ⟨112, [⟨0,240⟩]⟩, ⟨115, [⟨0,236⟩]⟩,
    ⟨118, [⟨0,232⟩]⟩, ⟨121, [⟨0,227⟩]⟩,
    ⟨123, [⟨0,223⟩]⟩, ⟨124, [⟨0,218⟩]⟩,
    ⟨126, [⟨0,213⟩]⟩, ⟨127, [⟨0,207⟩]⟩,
    ⟨127, [⟨0,202⟩]⟩, ⟨127, [⟨0,196⟩]⟩,
    ⟨127, [⟨0,191⟩]⟩, ⟨126, [⟨0,185⟩]⟩,
    ⟨124, [⟨0,178⟩]⟩, ⟨122, [⟨0,172⟩]⟩,
    ⟨119, [⟨0,165⟩]⟩, ⟨116, [⟨0,158⟩]⟩,
    ⟨113, [⟨0,150⟩]⟩, ⟨109, [⟨0,142⟩]⟩,
    ⟨104, [⟨0,134⟩]⟩,
    ⟨99, [⟨0,125⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment014_192 : Segment quarter 14 192 224 899 :=
  Segment.checked 192 224 899 [
    ⟨92, [⟨0,115⟩]⟩, ⟨85, [⟨0,104⟩]⟩,
    ⟨77, [⟨0,92⟩]⟩, ⟨67, [⟨0,78⟩]⟩,
    ⟨54, [⟨0,61⟩]⟩, ⟨36, [⟨0,38⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment014_224 : Segment quarter 14 224 256 0 :=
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
theorem segment014_256 : Segment quarter 14 256 288 0 :=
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
theorem segment014_288 : Segment quarter 14 288 320 3672 :=
  Segment.checked 288 320 3672 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨22, [⟨0,13⟩]⟩, ⟨43, [⟨0,46⟩]⟩,
    ⟨55, [⟨0,64⟩]⟩, ⟨65, [⟨0,78⟩]⟩,
    ⟨73, [⟨0,89⟩]⟩, ⟨79, [⟨0,100⟩]⟩,
    ⟨85, [⟨0,109⟩]⟩, ⟨89, [⟨0,118⟩]⟩,
    ⟨93, [⟨0,126⟩]⟩, ⟨96, [⟨0,133⟩]⟩,
    ⟨99, [⟨0,140⟩]⟩, ⟨101, [⟨0,147⟩]⟩,
    ⟨102, [⟨0,153⟩]⟩, ⟨102, [⟨0,159⟩]⟩,
    ⟨102, [⟨0,165⟩]⟩, ⟨102, [⟨0,170⟩]⟩,
    ⟨100, [⟨0,175⟩]⟩,
    ⟨99, [⟨0,180⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment014_320 : Segment quarter 14 320 352 7581 :=
  Segment.checked 320 352 7581 [
    ⟨96, [⟨0,185⟩]⟩, ⟨94, [⟨0,190⟩]⟩,
    ⟨90, [⟨0,194⟩]⟩, ⟨86, [⟨0,198⟩]⟩,
    ⟨82, [⟨5,202⟩]⟩, ⟨76, [⟨7,206⟩]⟩,
    ⟨70, [⟨9,210⟩]⟩, ⟨62, [⟨9,214⟩]⟩,
    ⟨52, [⟨10,217⟩]⟩, ⟨40, [⟨10,220⟩]⟩,
    ⟨19, [⟨10,224⟩]⟩, ⟨0, [⟨10,227⟩]⟩,
    ⟨0, [⟨10,229⟩]⟩, ⟨0, [⟨10,232⟩]⟩,
    ⟨0, [⟨10,235⟩]⟩, ⟨0, [⟨11,237⟩]⟩,
    ⟨0, [⟨12,239⟩]⟩, ⟨0, [⟨13,241⟩]⟩,
    ⟨0, [⟨15,243⟩]⟩, ⟨0, [⟨17,245⟩]⟩,
    ⟨0, [⟨20,247⟩]⟩, ⟨0, [⟨22,248⟩]⟩,
    ⟨0, [⟨25,250⟩]⟩, ⟨0, [⟨28,251⟩]⟩,
    ⟨0, [⟨31,252⟩]⟩, ⟨0, [⟨34,253⟩]⟩,
    ⟨0, [⟨37,254⟩]⟩, ⟨0, [⟨41,255⟩]⟩,
    ⟨0, [⟨45,256⟩]⟩, ⟨0, [⟨48,256⟩]⟩,
    ⟨0, [⟨52,256⟩]⟩,
    ⟨0, [⟨57,256⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment014_352 : Segment quarter 14 352 384 2231 :=
  Segment.checked 352 384 2231 [
    ⟨0, [⟨61,256⟩]⟩, ⟨0, [⟨65,256⟩]⟩,
    ⟨0, [⟨70,255⟩]⟩, ⟨0, [⟨75,254⟩]⟩,
    ⟨0, [⟨80,253⟩]⟩, ⟨0, [⟨85,252⟩]⟩,
    ⟨0, [⟨91,250⟩]⟩, ⟨0, [⟨96,248⟩]⟩,
    ⟨0, [⟨102,246⟩]⟩, ⟨0, [⟨109,244⟩]⟩,
    ⟨0, [⟨115,241⟩]⟩, ⟨0, [⟨123,237⟩]⟩,
    ⟨0, [⟨131,233⟩]⟩, ⟨0, [⟨139,228⟩]⟩,
    ⟨0, [⟨150,221⟩]⟩, ⟨0, [⟨163,212⟩]⟩,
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
theorem segment014_384 : Segment quarter 14 384 416 2816 :=
  Segment.checked 384 416 2816 [
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨72, [⟨0,82⟩]⟩, ⟨88, [⟨0,100⟩]⟩,
    ⟨102, [⟨0,116⟩]⟩, ⟨114, [⟨0,130⟩]⟩,
    ⟨125, [⟨0,143⟩]⟩, ⟨135, [⟨0,154⟩]⟩,
    ⟨145, [⟨0,165⟩]⟩, ⟨153, [⟨0,175⟩]⟩,
    ⟨162, [⟨0,185⟩]⟩,
    ⟨169, [⟨0,194⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment014_416 : Segment quarter 14 416 448 17384 :=
  Segment.checked 416 448 17384 [
    ⟨177, [⟨0,202⟩]⟩, ⟨184, [⟨0,211⟩]⟩,
    ⟨190, [⟨0,219⟩]⟩, ⟨196, [⟨0,226⟩]⟩,
    ⟨202, [⟨0,234⟩]⟩, ⟨208, [⟨0,241⟩]⟩,
    ⟨213, [⟨0,248⟩]⟩, ⟨218, [⟨0,255⟩]⟩,
    ⟨223, [⟨0,262⟩]⟩, ⟨227, [⟨0,268⟩]⟩,
    ⟨232, [⟨0,275⟩]⟩, ⟨236, [⟨0,281⟩]⟩,
    ⟨239, [⟨0,287⟩]⟩, ⟨243, [⟨0,293⟩]⟩,
    ⟨246, [⟨0,299⟩]⟩, ⟨249, [⟨0,305⟩]⟩,
    ⟨252, [⟨0,310⟩]⟩, ⟨255, [⟨0,316⟩]⟩,
    ⟨257, [⟨0,321⟩]⟩, ⟨259, [⟨0,327⟩]⟩,
    ⟨261, [⟨0,332⟩]⟩, ⟨263, [⟨0,337⟩]⟩,
    ⟨264, [⟨0,342⟩]⟩, ⟨265, [⟨0,347⟩]⟩,
    ⟨267, [⟨0,352⟩]⟩, ⟨267, [⟨0,357⟩]⟩,
    ⟨268, [⟨0,361⟩]⟩, ⟨268, [⟨0,366⟩]⟩,
    ⟨268, [⟨0,371⟩]⟩, ⟨268, [⟨0,375⟩]⟩,
    ⟨268, [⟨0,380⟩]⟩,
    ⟨267, [⟨0,384⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment014_448 : Segment quarter 14 448 480 21296 :=
  Segment.checked 448 480 21296 [
    ⟨266, [⟨0,387⟩, ⟨387,388⟩]⟩, ⟨265, [⟨0,384⟩, ⟨384,392⟩]⟩,
    ⟨264, [⟨0,384⟩, ⟨384,397⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,405⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,408⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,427⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨224, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,453⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨212, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨208, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨203, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨198, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨194, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨189, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨184, [⟨0,192⟩, ⟨192,474⟩]⟩, ⟨178, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨173, [⟨0,192⟩, ⟨192,479⟩]⟩, ⟨168, [⟨0,192⟩, ⟨192,481⟩]⟩,
    ⟨162, [⟨0,192⟩, ⟨192,483⟩]⟩,
    ⟨156, [⟨0,192⟩, ⟨192,485⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment014_480 : Segment quarter 14 480 512 17281 :=
  Segment.checked 480 512 17281 [
    ⟨151, [⟨0,192⟩, ⟨192,487⟩]⟩, ⟨145, [⟨0,192⟩, ⟨192,489⟩]⟩,
    ⟨139, [⟨0,192⟩, ⟨192,490⟩]⟩, ⟨133, [⟨0,192⟩, ⟨192,492⟩]⟩,
    ⟨126, [⟨0,192⟩, ⟨192,494⟩]⟩, ⟨120, [⟨0,192⟩, ⟨192,495⟩]⟩,
    ⟨114, [⟨0,192⟩, ⟨192,497⟩]⟩, ⟨107, [⟨0,192⟩, ⟨192,498⟩]⟩,
    ⟨101, [⟨0,192⟩, ⟨192,500⟩]⟩, ⟨94, [⟨0,192⟩, ⟨192,501⟩]⟩,
    ⟨88, [⟨0,502⟩]⟩, ⟨81, [⟨0,503⟩]⟩,
    ⟨74, [⟨0,504⟩]⟩, ⟨67, [⟨19,505⟩]⟩,
    ⟨60, [⟨29,506⟩]⟩, ⟨53, [⟨32,507⟩]⟩,
    ⟨46, [⟨34,508⟩]⟩, ⟨39, [⟨36,508⟩]⟩,
    ⟨31, [⟨37,509⟩]⟩, ⟨23, [⟨37,509⟩]⟩,
    ⟨14, [⟨38,510⟩]⟩, ⟨0, [⟨39,510⟩]⟩,
    ⟨0, [⟨40,510⟩]⟩, ⟨0, [⟨41,511⟩]⟩,
    ⟨0, [⟨43,511⟩]⟩, ⟨0, [⟨45,511⟩]⟩,
    ⟨0, [⟨47,510⟩]⟩, ⟨9, [⟨49,510⟩]⟩,
    ⟨19, [⟨51,510⟩]⟩, ⟨27, [⟨53,510⟩]⟩,
    ⟨35, [⟨55,509⟩]⟩,
    ⟨42, [⟨57,509⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row014 : Segment quarter 14 0 512 147106 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment014_000 segment014_032) (Segment.join segment014_064 segment014_096)) (Segment.join (Segment.join segment014_128 segment014_160) (Segment.join segment014_192 segment014_224))) (Segment.join (Segment.join (Segment.join segment014_256 segment014_288) (Segment.join segment014_320 segment014_352)) (Segment.join (Segment.join segment014_384 segment014_416) (Segment.join segment014_448 segment014_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment015_000 : Segment quarter 15 0 32 20190 :=
  Segment.checked 0 32 20190 [
    ⟨53, [⟨59,507⟩]⟩, ⟨60, [⟨0,17⟩, ⟨59,507⟩]⟩,
    ⟨67, [⟨0,30⟩, ⟨58,506⟩]⟩, ⟨74, [⟨0,45⟩, ⟨54,96⟩, ⟨96,505⟩]⟩,
    ⟨81, [⟨0,48⟩, ⟨48,72⟩, ⟨72,504⟩]⟩, ⟨88, [⟨0,48⟩, ⟨48,96⟩, ⟨96,503⟩]⟩,
    ⟨95, [⟨0,48⟩, ⟨48,96⟩, ⟨96,502⟩]⟩, ⟨102, [⟨0,96⟩, ⟨96,501⟩]⟩,
    ⟨108, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨115, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨121, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨127, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨134, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨140, [⟨0,96⟩, ⟨96,492⟩]⟩,
    ⟨146, [⟨0,96⟩, ⟨96,490⟩]⟩, ⟨152, [⟨0,96⟩, ⟨96,489⟩]⟩,
    ⟨158, [⟨0,96⟩, ⟨96,487⟩]⟩, ⟨164, [⟨0,96⟩, ⟨96,384⟩, ⟨384,485⟩]⟩,
    ⟨169, [⟨0,96⟩, ⟨96,192⟩, ⟨192,483⟩]⟩, ⟨175, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩,
    ⟨181, [⟨0,192⟩, ⟨192,479⟩]⟩, ⟨186, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨191, [⟨0,192⟩, ⟨192,474⟩]⟩, ⟨196, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨201, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨206, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨211, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨215, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨224, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,451⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment015_032 : Segment quarter 15 32 64 21023 :=
  Segment.checked 32 64 21023 [
    ⟨236, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨244, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,421⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,418⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,414⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,411⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,407⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,403⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,399⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,395⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,391⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,387⟩]⟩,
    ⟨277, [⟨0,288⟩, ⟨288,383⟩]⟩, ⟨278, [⟨0,336⟩, ⟨336,379⟩]⟩,
    ⟨278, [⟨0,336⟩, ⟨336,374⟩]⟩, ⟨278, [⟨0,336⟩, ⟨336,370⟩]⟩,
    ⟨278, [⟨0,336⟩, ⟨336,366⟩]⟩, ⟨278, [⟨0,336⟩, ⟨336,361⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,357⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,352⟩]⟩,
    ⟨275, [⟨0,342⟩, ⟨342,347⟩]⟩, ⟨274, [⟨0,342⟩]⟩,
    ⟨272, [⟨0,338⟩]⟩, ⟨270, [⟨0,333⟩]⟩,
    ⟨269, [⟨0,328⟩]⟩,
    ⟨266, [⟨0,323⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment015_064 : Segment quarter 15 64 96 12519 :=
  Segment.checked 64 96 12519 [
    ⟨264, [⟨0,317⟩]⟩, ⟨261, [⟨0,312⟩]⟩,
    ⟨259, [⟨0,307⟩]⟩, ⟨256, [⟨0,301⟩]⟩,
    ⟨252, [⟨0,296⟩]⟩, ⟨249, [⟨0,290⟩]⟩,
    ⟨245, [⟨0,285⟩]⟩, ⟨242, [⟨0,279⟩]⟩,
    ⟨237, [⟨0,273⟩]⟩, ⟨233, [⟨0,267⟩]⟩,
    ⟨229, [⟨0,261⟩]⟩, ⟨224, [⟨0,254⟩]⟩,
    ⟨219, [⟨0,248⟩]⟩, ⟨213, [⟨0,241⟩]⟩,
    ⟨208, [⟨0,234⟩]⟩, ⟨202, [⟨0,227⟩]⟩,
    ⟨196, [⟨0,220⟩]⟩, ⟨189, [⟨0,213⟩]⟩,
    ⟨183, [⟨0,205⟩]⟩, ⟨175, [⟨0,197⟩]⟩,
    ⟨168, [⟨0,188⟩]⟩, ⟨160, [⟨0,180⟩]⟩,
    ⟨152, [⟨0,170⟩]⟩, ⟨143, [⟨0,161⟩]⟩,
    ⟨133, [⟨0,150⟩]⟩, ⟨123, [⟨0,139⟩]⟩,
    ⟨112, [⟨0,127⟩]⟩, ⟨100, [⟨0,113⟩]⟩,
    ⟨86, [⟨0,98⟩]⟩, ⟨70, [⟨0,79⟩]⟩,
    ⟨49, [⟨0,55⟩]⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment015_096 : Segment quarter 15 96 128 1919 :=
  Segment.checked 96 128 1919 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨201,251⟩]⟩, ⟨0, [⟨189,261⟩]⟩,
    ⟨0, [⟨178,268⟩]⟩, ⟨0, [⟨170,274⟩]⟩,
    ⟨0, [⟨162,279⟩]⟩, ⟨0, [⟨154,283⟩]⟩,
    ⟨0, [⟨148,287⟩]⟩, ⟨0, [⟨141,290⟩]⟩,
    ⟨0, [⟨135,293⟩]⟩, ⟨0, [⟨129,296⟩]⟩,
    ⟨0, [⟨123,298⟩]⟩, ⟨0, [⟨118,300⟩]⟩,
    ⟨0, [⟨112,302⟩]⟩,
    ⟨0, [⟨107,304⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment015_128 : Segment quarter 15 128 160 8329 :=
  Segment.checked 128 160 8329 [
    ⟨0, [⟨102,305⟩]⟩, ⟨0, [⟨97,307⟩]⟩,
    ⟨0, [⟨92,308⟩]⟩, ⟨0, [⟨88,309⟩]⟩,
    ⟨0, [⟨83,310⟩]⟩, ⟨0, [⟨79,311⟩]⟩,
    ⟨0, [⟨74,311⟩]⟩, ⟨0, [⟨70,312⟩]⟩,
    ⟨0, [⟨66,312⟩]⟩, ⟨0, [⟨62,312⟩]⟩,
    ⟨0, [⟨58,312⟩]⟩, ⟨0, [⟨54,312⟩]⟩,
    ⟨0, [⟨51,312⟩]⟩, ⟨0, [⟨47,311⟩]⟩,
    ⟨0, [⟨44,311⟩]⟩, ⟨0, [⟨40,310⟩]⟩,
    ⟨0, [⟨37,309⟩]⟩, ⟨0, [⟨34,308⟩]⟩,
    ⟨0, [⟨31,307⟩]⟩, ⟨0, [⟨28,306⟩]⟩,
    ⟨0, [⟨25,305⟩]⟩, ⟨0, [⟨23,304⟩]⟩,
    ⟨0, [⟨20,302⟩]⟩, ⟨0, [⟨18,301⟩]⟩,
    ⟨0, [⟨16,299⟩]⟩, ⟨0, [⟨14,297⟩]⟩,
    ⟨0, [⟨12,295⟩]⟩, ⟨0, [⟨11,293⟩]⟩,
    ⟨0, [⟨10,291⟩]⟩, ⟨0, [⟨9,289⟩]⟩,
    ⟨0, [⟨9,286⟩]⟩,
    ⟨0, [⟨8,284⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment015_160 : Segment quarter 15 160 192 10108 :=
  Segment.checked 160 192 10108 [
    ⟨0, [⟨8,281⟩]⟩, ⟨21, [⟨8,278⟩]⟩,
    ⟨43, [⟨8,275⟩]⟩, ⟨57, [⟨8,272⟩]⟩,
    ⟨68, [⟨8,269⟩]⟩, ⟨77, [⟨7,266⟩]⟩,
    ⟨84, [⟨6,263⟩]⟩, ⟨91, [⟨2,259⟩]⟩,
    ⟨97, [⟨0,255⟩]⟩, ⟨102, [⟨0,252⟩]⟩,
    ⟨107, [⟨0,248⟩]⟩, ⟨111, [⟨0,244⟩]⟩,
    ⟨114, [⟨0,240⟩]⟩, ⟨118, [⟨0,235⟩]⟩,
    ⟨120, [⟨0,231⟩]⟩, ⟨123, [⟨0,226⟩]⟩,
    ⟨125, [⟨0,221⟩]⟩, ⟨126, [⟨0,216⟩]⟩,
    ⟨127, [⟨0,211⟩]⟩, ⟨128, [⟨0,206⟩]⟩,
    ⟨128, [⟨0,200⟩]⟩, ⟨128, [⟨0,195⟩]⟩,
    ⟨127, [⟨0,189⟩]⟩, ⟨126, [⟨0,183⟩]⟩,
    ⟨124, [⟨0,176⟩]⟩, ⟨122, [⟨0,170⟩]⟩,
    ⟨119, [⟨0,163⟩]⟩, ⟨116, [⟨0,155⟩]⟩,
    ⟨112, [⟨0,147⟩]⟩, ⟨107, [⟨0,139⟩]⟩,
    ⟨102, [⟨0,130⟩]⟩,
    ⟨97, [⟨0,121⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment015_192 : Segment quarter 15 192 224 827 :=
  Segment.checked 192 224 827 [
    ⟨90, [⟨0,111⟩]⟩, ⟨82, [⟨0,100⟩]⟩,
    ⟨73, [⟨0,87⟩]⟩, ⟨62, [⟨0,72⟩]⟩,
    ⟨48, [⟨0,54⟩]⟩, ⟨25, [⟨0,23⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment015_224 : Segment quarter 15 224 256 0 :=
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
theorem segment015_256 : Segment quarter 15 256 288 0 :=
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
theorem segment015_288 : Segment quarter 15 288 320 3755 :=
  Segment.checked 288 320 3755 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨32, [⟨0,31⟩]⟩, ⟨48, [⟨0,54⟩]⟩,
    ⟨59, [⟨0,69⟩]⟩, ⟨68, [⟨0,82⟩]⟩,
    ⟨75, [⟨0,93⟩]⟩, ⟨81, [⟨0,103⟩]⟩,
    ⟨86, [⟨0,112⟩]⟩, ⟨90, [⟨0,120⟩]⟩,
    ⟨94, [⟨0,128⟩]⟩, ⟨97, [⟨0,135⟩]⟩,
    ⟨99, [⟨0,142⟩]⟩, ⟨100, [⟨0,148⟩]⟩,
    ⟨101, [⟨0,155⟩]⟩, ⟨102, [⟨0,160⟩]⟩,
    ⟨101, [⟨0,166⟩]⟩, ⟨100, [⟨0,171⟩]⟩,
    ⟨99, [⟨0,176⟩]⟩,
    ⟨97, [⟨0,181⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment015_320 : Segment quarter 15 320 352 7457 :=
  Segment.checked 320 352 7457 [
    ⟨94, [⟨0,186⟩]⟩, ⟨91, [⟨0,191⟩]⟩,
    ⟨87, [⟨0,195⟩]⟩, ⟨83, [⟨4,199⟩]⟩,
    ⟨78, [⟨7,203⟩]⟩, ⟨72, [⟨8,207⟩]⟩,
    ⟨64, [⟨9,211⟩]⟩, ⟨56, [⟨10,214⟩]⟩,
    ⟨44, [⟨10,217⟩]⟩, ⟨28, [⟨10,221⟩]⟩,
    ⟨0, [⟨10,224⟩]⟩, ⟨0, [⟨10,227⟩]⟩,
    ⟨0, [⟨10,229⟩]⟩, ⟨0, [⟨10,232⟩]⟩,
    ⟨0, [⟨11,234⟩]⟩, ⟨0, [⟨12,237⟩]⟩,
    ⟨0, [⟨13,239⟩]⟩, ⟨0, [⟨15,241⟩]⟩,
    ⟨0, [⟨17,243⟩]⟩, ⟨0, [⟨19,244⟩]⟩,
    ⟨0, [⟨21,246⟩]⟩, ⟨0, [⟨24,248⟩]⟩,
    ⟨0, [⟨27,249⟩]⟩, ⟨0, [⟨30,250⟩]⟩,
    ⟨0, [⟨33,251⟩]⟩, ⟨0, [⟨36,252⟩]⟩,
    ⟨0, [⟨40,253⟩]⟩, ⟨0, [⟨43,253⟩]⟩,
    ⟨0, [⟨47,254⟩]⟩, ⟨0, [⟨51,254⟩]⟩,
    ⟨0, [⟨55,254⟩]⟩,
    ⟨0, [⟨60,254⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment015_352 : Segment quarter 15 352 384 2035 :=
  Segment.checked 352 384 2035 [
    ⟨0, [⟨64,254⟩]⟩, ⟨0, [⟨69,253⟩]⟩,
    ⟨0, [⟨74,252⟩]⟩, ⟨0, [⟨79,251⟩]⟩,
    ⟨0, [⟨84,250⟩]⟩, ⟨0, [⟨89,249⟩]⟩,
    ⟨0, [⟨95,247⟩]⟩, ⟨0, [⟨101,245⟩]⟩,
    ⟨0, [⟨107,242⟩]⟩, ⟨0, [⟨114,239⟩]⟩,
    ⟨0, [⟨121,236⟩]⟩, ⟨0, [⟨129,232⟩]⟩,
    ⟨0, [⟨138,227⟩]⟩, ⟨0, [⟨148,220⟩]⟩,
    ⟨0, [⟨161,211⟩]⟩, ⟨0, []⟩,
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
theorem segment015_384 : Segment quarter 15 384 416 2996 :=
  Segment.checked 384 416 2996 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,34⟩]⟩, ⟨60, [⟨0,68⟩]⟩,
    ⟨79, [⟨0,90⟩]⟩, ⟨94, [⟨0,107⟩]⟩,
    ⟨107, [⟨0,122⟩]⟩, ⟨119, [⟨0,135⟩]⟩,
    ⟨129, [⟨0,148⟩]⟩, ⟨139, [⟨0,159⟩]⟩,
    ⟨148, [⟨0,169⟩]⟩, ⟨157, [⟨0,179⟩]⟩,
    ⟨165, [⟨0,188⟩]⟩,
    ⟨172, [⟨0,197⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment015_416 : Segment quarter 15 416 448 17498 :=
  Segment.checked 416 448 17498 [
    ⟨180, [⟨0,206⟩]⟩, ⟨186, [⟨0,214⟩]⟩,
    ⟨193, [⟨0,222⟩]⟩, ⟨199, [⟨0,230⟩]⟩,
    ⟨204, [⟨0,237⟩]⟩, ⟨210, [⟨0,244⟩]⟩,
    ⟨215, [⟨0,251⟩]⟩, ⟨220, [⟨0,258⟩]⟩,
    ⟨225, [⟨0,265⟩]⟩, ⟨229, [⟨0,271⟩]⟩,
    ⟨233, [⟨0,277⟩]⟩, ⟨237, [⟨0,284⟩]⟩,
    ⟨241, [⟨0,290⟩]⟩, ⟨244, [⟨0,296⟩]⟩,
    ⟨247, [⟨0,301⟩]⟩, ⟨250, [⟨0,307⟩]⟩,
    ⟨253, [⟨0,313⟩]⟩, ⟨255, [⟨0,318⟩]⟩,
    ⟨258, [⟨0,324⟩]⟩, ⟨260, [⟨0,329⟩]⟩,
    ⟨261, [⟨0,334⟩]⟩, ⟨263, [⟨0,339⟩]⟩,
    ⟨264, [⟨0,344⟩]⟩, ⟨266, [⟨0,349⟩]⟩,
    ⟨267, [⟨0,354⟩]⟩, ⟨267, [⟨0,359⟩]⟩,
    ⟨268, [⟨0,364⟩]⟩, ⟨268, [⟨0,368⟩]⟩,
    ⟨268, [⟨0,373⟩]⟩, ⟨268, [⟨0,377⟩]⟩,
    ⟨267, [⟨0,382⟩]⟩,
    ⟨266, [⟨0,386⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment015_448 : Segment quarter 15 448 480 21273 :=
  Segment.checked 448 480 21273 [
    ⟨265, [⟨0,384⟩, ⟨384,390⟩]⟩, ⟨264, [⟨0,384⟩, ⟨384,394⟩]⟩,
    ⟨263, [⟨0,384⟩, ⟨384,398⟩]⟩, ⟨262, [⟨0,384⟩, ⟨384,402⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,406⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,410⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,414⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,418⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,421⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,429⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨214, [⟨0,192⟩, ⟨192,457⟩]⟩,
    ⟨210, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨205, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨200, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨196, [⟨0,192⟩, ⟨192,468⟩]⟩,
    ⟨191, [⟨0,192⟩, ⟨192,470⟩]⟩, ⟨186, [⟨0,192⟩, ⟨192,473⟩]⟩,
    ⟨181, [⟨0,192⟩, ⟨192,475⟩]⟩, ⟨175, [⟨0,192⟩, ⟨192,477⟩]⟩,
    ⟨170, [⟨0,192⟩, ⟨192,480⟩]⟩, ⟨164, [⟨0,192⟩, ⟨192,482⟩]⟩,
    ⟨159, [⟨0,192⟩, ⟨192,484⟩]⟩,
    ⟨153, [⟨0,192⟩, ⟨192,486⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment015_480 : Segment quarter 15 480 512 17205 :=
  Segment.checked 480 512 17205 [
    ⟨147, [⟨0,192⟩, ⟨192,488⟩]⟩, ⟨141, [⟨0,192⟩, ⟨192,489⟩]⟩,
    ⟨135, [⟨0,192⟩, ⟨192,491⟩]⟩, ⟨129, [⟨0,192⟩, ⟨192,493⟩]⟩,
    ⟨123, [⟨0,192⟩, ⟨192,495⟩]⟩, ⟨117, [⟨0,192⟩, ⟨192,496⟩]⟩,
    ⟨110, [⟨0,192⟩, ⟨192,498⟩]⟩, ⟨104, [⟨0,192⟩, ⟨192,499⟩]⟩,
    ⟨97, [⟨0,500⟩]⟩, ⟨91, [⟨0,501⟩]⟩,
    ⟨84, [⟨0,503⟩]⟩, ⟨77, [⟨0,504⟩]⟩,
    ⟨70, [⟨4,505⟩]⟩, ⟨63, [⟨25,506⟩]⟩,
    ⟨56, [⟨30,506⟩]⟩, ⟨49, [⟨33,507⟩]⟩,
    ⟨42, [⟨34,508⟩]⟩, ⟨34, [⟨35,509⟩]⟩,
    ⟨26, [⟨36,509⟩]⟩, ⟨18, [⟨37,510⟩]⟩,
    ⟨6, [⟨38,510⟩]⟩, ⟨0, [⟨39,510⟩]⟩,
    ⟨0, [⟨40,510⟩]⟩, ⟨0, [⟨42,511⟩]⟩,
    ⟨0, [⟨43,511⟩]⟩, ⟨0, [⟨46,510⟩]⟩,
    ⟨0, [⟨48,510⟩]⟩, ⟨14, [⟨50,510⟩]⟩,
    ⟨23, [⟨52,510⟩]⟩, ⟨31, [⟨55,509⟩]⟩,
    ⟨39, [⟨57,509⟩]⟩,
    ⟨46, [⟨58,508⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row015 : Segment quarter 15 0 512 147134 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment015_000 segment015_032) (Segment.join segment015_064 segment015_096)) (Segment.join (Segment.join segment015_128 segment015_160) (Segment.join segment015_192 segment015_224))) (Segment.join (Segment.join (Segment.join segment015_256 segment015_288) (Segment.join segment015_320 segment015_352)) (Segment.join (Segment.join segment015_384 segment015_416) (Segment.join segment015_448 segment015_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(8:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+8
  have hk0 : 8 ≤ k := by dsimp [k]; omega
  have hk1 : k < 16 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row008,by decide⟩
    · exact ⟨_,row009,by decide⟩
    · exact ⟨_,row010,by decide⟩
    · exact ⟨_,row011,by decide⟩
    · exact ⟨_,row012,by decide⟩
    · exact ⟨_,row013,by decide⟩
    · exact ⟨_,row014,by decide⟩
    · exact ⟨_,row015,by decide⟩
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

